-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Semantics

/-!
# Multimodal logic: syntax, semantics and the three embeddings

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_multi.thy`.

The language has one box `□ᵢ` for every agent `i : Agent`, and a model one
accessibility relation per agent, `Relations Agent World` being
`Agent → Relation World`.  As in the unimodal development there are three
embeddings: the deep one, with formulas as data and `eval` ranging over the
admitted worlds `W`; the maximal shallow one, whose formulas are functions of
the universe, the relations, the valuation and the world; and the minimal
shallow one, with the relations and the valuation fixed.  Both translations
are faithful (`eval_iff_toMax`, `eval_full_iff_toMin`), and so is validity
(`valid_iff_maxValid`).

**No suffix, because `PML.Multi` is a namespace.**  Most names of the parallel
theory carry a suffix `N`, under a rule its header states at length.  The
reason is Isabelle's name space: a theory and everything it imports share one
flat space, so a multimodal `Formula`, `Schema`, `Hyps` or `Deriv` would
shadow the unimodal declaration of the same name.  `PML.Multi` is a namespace,
and the unimodal development lives in `PML.Deep`, reached from here as
`Deep.Formula` or `Deep.eval`, so the multimodal names are spelled exactly as
the unimodal ones.  The two name lists differ because the host systems differ,
not the formalizations: deleting the `N` and restoring the namespace recovers
the Lean name.

Namespaces do the same work twice more here.  `MaxShallow.Formula` and
`MinShallow.Formula` reuse the name the datatype already holds, the four
`MaxShallow` connectives reuse the names of its constructors, and `Valid` is
declared three times over, once per embedding; Isabelle names each separately,
as `FormulaMaxN`, `atomMaxN`, `boxMinN`, `ValidMaxN` and `ValidMinN`.  Its
`eval` and `Valid` need no suffix at all, the unimodal row having taken
`evalP` and `ValidP`.

**Reading the proofs.**  `Atom`, `Agent` and `World` live at independent
universes `v`, `w` and `u`, so `Formula Atom Agent` is a `Type (max v w)`, and
`Valid` takes the world type as an explicit `Type u` argument, a type being a
term here, where Isabelle threads `TYPE('w)` through a `'w itself` argument.
`Relations` and the two shallow `Formula`s are `abbrev`s and unfold during
elaboration.  `eval`, `toMax` and `toMin` are structural recursions, so every
proof about them is an `induction φ with` over the four constructors closed by
`simp only` on their equation lemmas; where a bounded box must become
unbounded, `fullUniverse` is unfolded and the premise discharged by
`forall_const`.  `eval_diamond` opens with `classical`, the diamond being the
double negation of a box.  The object language gets no notation here: `□ᵢφ` is
`box i φ` in plain application, and only derivability is given notation, in
`PML.Multi.Calculus`; Isabelle marks the constructors with the superscript
`np` so that both vocabularies can be in scope at once.

The unimodal modules are not generalised: they mirror the AFP entry, and
`PML.Multi.Bridge` embeds them into the case of one agent.
-/

namespace PML.Multi

universe u v w

/-! ## Multimodal syntax -/

/-- The deeply embedded multimodal object language, polymorphic in the atoms
`Atom` and in the agents `Agent`.  There is one box `□ᵢ` per agent. -/
inductive Formula (Atom : Type v) (Agent : Type w) where
  | atom : Atom → Formula Atom Agent
  | neg : Formula Atom Agent → Formula Atom Agent
  | imp : Formula Atom Agent → Formula Atom Agent → Formula Atom Agent
  | box : Agent → Formula Atom Agent → Formula Atom Agent

namespace Formula

variable {Atom : Type v} {Agent : Type w}

/-- Disjunction, as `¬φ → ψ`. -/
def disj (φ ψ : Formula Atom Agent) : Formula Atom Agent := imp (neg φ) ψ
/-- Conjunction, as `¬(φ → ¬ψ)`. -/
def conj (φ ψ : Formula Atom Agent) : Formula Atom Agent := neg (imp φ (neg ψ))
/-- Possibility for agent `i`, as `¬□ᵢ¬φ`. -/
def diamond (i : Agent) (φ : Formula Atom Agent) : Formula Atom Agent := neg (box i (neg φ))

/-- Every formula has an atom at a leaf, so over an empty atom type there is
no formula.  The counterpart of `PML.Deep.Formula.elim_empty`, and used in the
same place: it keeps the canonical-frame result for the agents whose schemata
contain D free of an assumption on the atoms. -/
theorem elim_empty (h : Atom → False) (φ : Formula Atom Agent) : False := by
  induction φ with
  | atom a => exact h a
  | neg _ ih => exact ih
  | imp _ _ ih _ => exact ih
  | box _ _ ih => exact ih

end Formula

open Formula

/-! ## Bounded Kripke semantics -/

/-- One accessibility relation per agent. -/
abbrev Relations (Agent : Type w) (World : Type u) := Agent → Relation World

variable {Atom : Type v} {Agent : Type w} {World : Type u}

/-- Truth of a multimodal formula relative to a model `⟨W, R, V⟩` and a world
`w`.  The box of agent `i` ranges over the `R i`-successors admitted by `W`. -/
def eval (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World) (w : World) :
    Formula Atom Agent → Prop
  | .atom a => V a w
  | .neg φ => ¬ eval W R V w φ
  | .imp φ ψ => eval W R V w φ → eval W R V w ψ
  | .box i φ => ∀ v, W v → R i w v → eval W R V v φ

/-- Truth of a diamond: some admitted successor of `w` under `R i` satisfies
`φ`. -/
theorem eval_diamond (W : Universe World) (R : Relations Agent World)
    (V : Valuation Atom World) (w : World) (i : Agent) (φ : Formula Atom Agent) :
    eval W R V w (diamond i φ) ↔ ∃ v, W v ∧ R i w v ∧ eval W R V v φ := by
  classical
  simp only [diamond, eval]
  constructor
  · intro h
    exact Classical.byContradiction fun hn => h fun v hv hwv hφ => hn ⟨v, hv, hwv, hφ⟩
  · rintro ⟨v, hv, hwv, hφ⟩ hbox
    exact hbox v hv hwv hφ

/-- Validity in all models over one fixed world type, which is an explicit
argument. -/
def Valid (World : Type u) (φ : Formula Atom Agent) : Prop :=
  ∀ (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World) (w : World),
    W w → eval W R V w φ

/-! ## The maximal shallow embedding -/

namespace MaxShallow

/-- A maximally explicit shallow formula. -/
abbrev Formula (Atom : Type v) (Agent : Type w) (World : Type u) :=
  Universe World → Relations Agent World → Valuation Atom World → World → Prop

def atom (a : Atom) : Formula Atom Agent World := fun _ _ V w => V a w
def neg (φ : Formula Atom Agent World) : Formula Atom Agent World := fun W R V w => ¬ φ W R V w
def imp (φ ψ : Formula Atom Agent World) : Formula Atom Agent World :=
  fun W R V w => φ W R V w → ψ W R V w
def box (i : Agent) (φ : Formula Atom Agent World) : Formula Atom Agent World :=
  fun W R V w => ∀ v, W v → R i w v → φ W R V v

/-- Validity in the maximal shallow embedding. -/
def Valid (φ : Formula Atom Agent World) : Prop :=
  ∀ (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World) (w : World),
    W w → φ W R V w

end MaxShallow

/-! ## The minimal shallow embedding -/

namespace MinShallow

/-- A minimally explicit shallow formula is a predicate on worlds.  The
relation of the agent and the valuation are parameters of the connectives that
need them. -/
abbrev Formula (World : Type u) := World → Prop

def atom (V : Valuation Atom World) (a : Atom) : Formula World := fun w => V a w
def neg (φ : Formula World) : Formula World := fun w => ¬ φ w
def imp (φ ψ : Formula World) : Formula World := fun w => φ w → ψ w
def box (R : Relation World) (φ : Formula World) : Formula World := fun w => ∀ v, R w v → φ v

/-- Validity for the fixed relations and valuation built into a formula: truth
at every world, with no universe to bound the boxes. -/
def Valid (φ : Formula World) : Prop := ∀ w, φ w

end MinShallow

/-! ## The two translations and their faithfulness -/

/-- The translation into the maximal shallow embedding. -/
def toMax (World : Type u) : Formula Atom Agent → MaxShallow.Formula Atom Agent World
  | .atom a => MaxShallow.atom a
  | .neg φ => MaxShallow.neg (toMax World φ)
  | .imp φ ψ => MaxShallow.imp (toMax World φ) (toMax World ψ)
  | .box i φ => MaxShallow.box i (toMax World φ)

/-- The translation into the minimal shallow embedding. -/
def toMin (R : Relations Agent World) (V : Valuation Atom World) :
    Formula Atom Agent → MinShallow.Formula World
  | .atom a => MinShallow.atom V a
  | .neg φ => MinShallow.neg (toMin R V φ)
  | .imp φ ψ => MinShallow.imp (toMin R V φ) (toMin R V ψ)
  | .box i φ => MinShallow.box (R i) (toMin R V φ)

/-- Faithfulness of the maximal shallow embedding, pointwise. -/
theorem eval_iff_toMax (φ : Formula Atom Agent) :
    ∀ (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World) (w : World),
      eval W R V w φ ↔ toMax World φ W R V w := by
  induction φ with
  | atom a => intro W R V w; rfl
  | neg φ ih => intro W R V w; simp only [eval, toMax, MaxShallow.neg, ih]
  | imp φ ψ ihφ ihψ => intro W R V w; simp only [eval, toMax, MaxShallow.imp, ihφ, ihψ]
  | box i φ ih => intro W R V w; simp only [eval, toMax, MaxShallow.box, ih]

/-- Faithfulness of the minimal shallow embedding, on the full universe. -/
theorem eval_full_iff_toMin (R : Relations Agent World) (V : Valuation Atom World)
    (φ : Formula Atom Agent) : ∀ w, eval (fullUniverse World) R V w φ ↔ toMin R V φ w := by
  induction φ with
  | atom a => intro w; rfl
  | neg φ ih => intro w; simp only [eval, toMin, MinShallow.neg, ih]
  | imp φ ψ ihφ ihψ => intro w; simp only [eval, toMin, MinShallow.imp, ihφ, ihψ]
  | box i φ ih =>
      intro w
      simp only [eval, toMin, MinShallow.box, ih, fullUniverse, forall_const]

/-- Validity is preserved and reflected by the maximal shallow embedding. -/
theorem valid_iff_maxValid (φ : Formula Atom Agent) :
    Valid World φ ↔ MaxShallow.Valid (toMax World φ) :=
  ⟨fun h W R V w hw => (eval_iff_toMax φ W R V w).mp (h W R V w hw),
   fun h W R V w hw => (eval_iff_toMax φ W R V w).mpr (h W R V w hw)⟩

end PML.Multi
