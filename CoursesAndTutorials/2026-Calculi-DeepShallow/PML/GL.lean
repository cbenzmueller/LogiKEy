-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Sahlqvist
import PML.FiniteModelProperty

/-!
# Gödel–Löb logic GL

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_gl.thy`.

GL is K4 with Löb's schema `□(□φ → φ) → □φ`.  It is sound and complete for the
transitive, conversely well-founded frames.  Unlike every other logic of the
development, GL is **not canonical**: its canonical relation is not conversely
well-founded, so the generic completeness theorems of `PML.Completeness` and
`PML.Logic` do not apply.  Completeness is proved instead on a finite model
over the subformulas of the formula, a second completeness argument on the same
embedding; the canonical machinery is used only to supply maximal consistent
sets.

The worlds of the finite model are the traces `{χ ∈ S | χ ∈ H}` of maximal
GL-consistent sets `H` on the subformula list `S`; a trace sees another when
every boxed member passes on with its box, and some boxed member is gained.  The
relation is transitive, and conversely well-founded because the number of boxed
members grows strictly along it.  The truth lemma for the box needs the
consistency of `{θ, □θ | □θ ∈ H} ∪ {□ψ, ¬ψ}` for `□ψ ∉ H`, which is where Löb's
schema enters.

Completeness holds over every atom type, and the model gives the finite model property
with the bound
`2 ^ n`, `n` the number of distinct subformulas, since the subformula list of
`PML.Subformulas` is duplicate-free.

**Three namespaces in one module.**  Löb's schema and the logic are added to
`PML.Deep.Calculus`, soundness to `PML.Deep.Soundness`, and the trace model,
the truth lemma, completeness, the finite model property and the two shallow
transfers to `PML.Deep.Completeness`.  Each declaration joins the namespace of
the layer it belongs to rather than one of its own, which is why `Check.lean`
names them `Deep.Soundness.Loeb_sound` and `Deep.Completeness.GL_iff`.  Isabelle
has one flat theory and spells the dotted names out as `SchemaLoeb` and
`SchemaLoeb_intro`.

**That GL is not canonical shows in what is *not* declared.**  The logics of
`PML.Logic` each come with a `Logic` bundle value and a `Canonical` instance,
from which `PML.Logic` delivers completeness, the cube theorems and the
shallow transfers by instantiation.  GL has neither, and cannot: the
`Canonical` instance would have to place the canonical relation in the frame
class, and converse well-foundedness fails there.  So `GL_iff` is assembled by
hand from `GL_valid` and `GL_complete_full`, where the other logics go through
the bundle.  Of the
canonical construction only the maximal consistent sets are used: `Canon (GL)`
and `consistent_acc` of `PML.Completeness`, with the `lindenbaum` of
`PML.AbstractConsistency`.

**The measure, and the induction principle it buys.**  `boxCount S T` is the
number of boxed members of `S` that the trace `T` contains, a `Nat`: the length
of `S` filtered by `(∃ ψ, χ = box ψ) ∧ T.1 χ`, a predicate decided by
`Classical.propDecidable`, which is what makes `boxCount` `noncomputable`.
`boxCount_lt` says that it grows strictly along `glR S`, by `length_filter_lt`
of `PML.Subformulas`, and `boxCount_le` bounds it by `S.length`.
`glR_converseWellFounded` then manufactures well-foundedness out of `Nat`: it
is `Subrelation.wf` over `(measure fun T => S.length - boxCount S T).rel`,
whose `.wf` is the well-foundedness of `<` on `Nat` pulled back along the
measure, and the step `S.length - boxCount S x < S.length - boxCount S y` is
left to `omega`, which needs both facts above: truncated subtraction is not
monotone without the bound.  In the other direction, `ConverseWellFounded R`
unfolds to `WellFounded (fun x y => R y x)`, so a hypothesis of it *is* an
induction principle: `Loeb_sound` is `induction x using hwf.induction` followed
by one application of the premise and one of transitivity, with no
contradiction, no choice and nothing of the Lindenbaum construction in it.  The
audit in `Check.lean` records that: `Loeb_sound` depends on no axioms at all,
where `GL_iff`, `GL_iff_maxValid`, `GL_iff_minValid` and `GL_fmp` depend on
`propext`, `Classical.choice` and `Quot.sound`.  Isabelle counts with the same
`nat` and the same two lemmas, with `measure_induct_rule` where
`Subrelation.wf` stands here and `simp` with `diff_less_mono2` where `omega`
does.

**The traces are a subtype.**  `GLWorld S` is
`{T // ∃ H : Canon GL, ∀ χ, T χ ↔ (χ ∈ S ∧ H.1 χ)}`, so a trace carries the
maximal consistent set behind it: `T'.2` produces the `H'` that the box case of
the truth lemma recurses on, and `glR` can be the bare conjunction of its two
clauses, `h.1` for the passing and `h.2` for the gain.  The model is read in
`fullUniverse (GLWorld S)`, the universe being the whole type.  Isabelle renders
`GLWorld S` as a universe predicate on the type of formula predicates and
carries two admittedness conjuncts inside its `glR`, so the uses of `h.1` and
`h.2` here become `glR_world2`, `glR_pass` and `glR_gain` there,
the subtype constructor and projection become `GLWorldI` and `GLWorldD`, and
`glEval_full_iff` is needed to pass between the bounded model and the full one.
In the universes: `GLWorld S` lies in `Type v`, that of the atoms, which is
what lets `GL_fmp` hand it to the `∃ World : Type v` of `FiniteCountermodel`.
Unlike the logics of the cube in `PML.FiniteModelProperty`, GL needs no filtration
for that: the completeness proof already produces a finite model.

**Sections.**  `section GLModel` fixes the subformula list `S` over which the
trace model is built.  No theorem constrains the atom type, on either side.

**What has no counterpart.**  `glEval`, `glEval_full_iff`, `glTrace_apply`,
`glTrace_mem`, `GLWorldI`, `GLWorldD`, the three `glR_` projections and
`glR_frame` are what the universe encoding and forward chaining cost there.
The remaining names are shared verbatim.
-/

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## Löb's schema and the logic GL -/

/-- Löb's schema `□(□φ → φ) → □φ`. -/
def Schema.Loeb : Schema Atom := fun χ => ∃ φ, χ = imp (box (imp (box φ) φ)) (box φ)

theorem Schema.Loeb.intro (φ : Formula Atom) :
    Schema.Loeb (imp (box (imp (box φ) φ)) (box φ)) := ⟨φ, rfl⟩

/-- GL in the K4-plus-Löb presentation. -/
def GL : Schema Atom := Schema.Four ∪ Schema.Loeb

/-- K4 is contained in GL. -/
theorem K4_sub_GL : ∀ χ : Formula Atom, K4 χ → GL χ := fun _ h => Or.inl h

/-- Löb's schema is closed under substitution. -/
theorem Schema.Loeb_substClosed : (Schema.Loeb (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

end PML.Deep.Calculus

namespace PML.Deep.Soundness

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-! ## Soundness -/

/-- Löb's schema is valid on transitive conversely well-founded frames, by
well-founded induction along `R`.  No axioms are used. -/
theorem Loeb_sound :
    SchemaSound World (fun R => Transitive R ∧ ConverseWellFounded R)
      (Schema.Loeb (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w ⟨htr, hwf⟩ _ hpre
  have key : ∀ x, R w x → W x → eval W R V x φ := by
    intro x
    induction x using hwf.induction with
    | _ x ih =>
      intro hwx hx
      exact hpre x hx hwx (fun y hy hxy => ih y hxy (htr hwx hxy) hy)
  exact fun v hv hwv => key v hwv hv

/-- GL is sound for the transitive conversely well-founded frames. -/
theorem GL_sound :
    SchemaSound World (fun R => Transitive R ∧ ConverseWellFounded R) (GL (Atom := Atom)) :=
  SchemaSound.union (Four_sound.mono fun _ h => h.1) Loeb_sound

/-- Theorems of GL are valid on the transitive conversely well-founded
frames. -/
theorem GL_valid {φ : Formula Atom} (h : ⊢[GL] φ) :
    ValidOnClass World (fun R => Transitive R ∧ ConverseWellFounded R) φ :=
  soundness_theorem GL_sound h

end PML.Deep.Soundness

namespace PML.Deep.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Calculus.Deriv
open PML.Deep.AbstractConsistency
open PML.Deep.ModelExistence
open PML.Deep.Soundness
open PML.Deep.FiniteModelProperty
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## The finite model of traces -/

section GLModel

variable (S : List (Formula Atom))

/-- The worlds of the finite model: the traces of maximal GL-consistent sets on
the list `S`, as a subtype of the formula predicates. -/
def GLWorld : Type v :=
  {T : Formula Atom → Prop // ∃ H : Canon (GL (Atom := Atom)), ∀ χ, T χ ↔ (χ ∈ S ∧ H.1 χ)}

/-- A trace sees another when every boxed member of `S` passes on with its box,
and some boxed member of `S` is gained.  The first clause gives transitivity and
the box case of the truth lemma; the second makes `boxCount` grow strictly along
the relation, and with it converse well-foundedness.  Unlike `canonR` of
`PML.ModelExistence` the relation has no reflexive fallback, converse
well-foundedness forbidding loops. -/
def glR : Relation (GLWorld S) := fun T T' =>
  (∀ χ, box χ ∈ S → T.1 (box χ) → T'.1 χ ∧ T'.1 (box χ)) ∧
    (∃ χ, box χ ∈ S ∧ T'.1 (box χ) ∧ ¬ T.1 (box χ))

/-- The valuation of the trace model: an atom holds at a trace when it belongs
to it. -/
def glV : Valuation Atom (GLWorld S) := fun a T => T.1 (atom a)

/-- The trace of a maximal consistent set. -/
def glTrace (H : Canon (GL (Atom := Atom))) : GLWorld S :=
  ⟨fun χ => χ ∈ S ∧ H.1 χ, H, fun _ => Iff.rfl⟩

/-- The number of boxed members of `S` that a trace contains, as the length of a
filter of `S`. -/
noncomputable def boxCount (T : GLWorld S) : Nat :=
  (S.filter fun χ => @decide ((∃ ψ, χ = box ψ) ∧ T.1 χ) (Classical.propDecidable _)).length

variable {S}

/-- The trace relation is transitive. -/
theorem glR_transitive : Transitive (glR S) := by
  intro T T' T'' h₁ h₂
  refine ⟨fun χ hχ hb => h₂.1 χ hχ (h₁.1 χ hχ hb).2, ?_⟩
  obtain ⟨χ, hχ, hb, hnb⟩ := h₂.2
  exact ⟨χ, hχ, hb, fun h => hnb (h₁.1 χ hχ h).2⟩

/-- Along the relation the number of boxed members grows strictly. -/
theorem boxCount_lt {T T' : GLWorld S} (h : glR S T T') : boxCount S T < boxCount S T' := by
  unfold boxCount
  apply length_filter_lt
  · intro ξ hξ hp
    simp only [decide_eq_true_eq] at hp ⊢
    obtain ⟨⟨ψ, rfl⟩, hT⟩ := hp
    exact ⟨⟨ψ, rfl⟩, (h.1 ψ hξ hT).2⟩
  · obtain ⟨χ, hχ, hb, hnb⟩ := h.2
    exact ⟨box χ, hχ, by simp [hb], by simp [hnb]⟩

/-- The number of boxed members is bounded by the length of `S`, which is what
the subtraction in the measure below needs. -/
theorem boxCount_le (T : GLWorld S) : boxCount S T ≤ S.length := List.length_filter_le _ _

/-- The trace relation is conversely well-founded: `S.length - boxCount S`
strictly decreases along it, by `boxCount_lt` and `boxCount_le`, so the
well-founded induction on `<` for `Nat` gives the induction principle that
`ConverseWellFounded` is. -/
theorem glR_converseWellFounded : ConverseWellFounded (glR S) :=
  Subrelation.wf (r := (measure fun T : GLWorld S => S.length - boxCount S T).rel)
    (fun {x y} (h : glR S y x) => by
      have h₁ := boxCount_lt h
      have h₂ := boxCount_le x
      show S.length - boxCount S x < S.length - boxCount S y
      omega)
    (measure fun T : GLWorld S => S.length - boxCount S T).wf

/-! ## The truth lemma -/

/-- The truth lemma of the trace model: for members of `S`, membership in
`H` is truth at its trace, and membership of the negation is falsity.  The box
case is where Löb's schema enters: if `□ψ ∉ H` then the box projection of `H`
together with its boxes, with `□ψ` and `¬ψ` adjoined, is consistent, for
otherwise the calculus derives `□(□ψ → ψ)` from the boxed hypotheses and Löb's
schema turns that into `□ψ`. -/
theorem gl_truth_lemma (hS : SubClosed S) :
    ∀ χ, χ ∈ S → ∀ (T : GLWorld S) (H : Canon (GL (Atom := Atom))),
      (∀ ξ, T.1 ξ ↔ (ξ ∈ S ∧ H.1 ξ)) →
        (H.1 χ → eval (fullUniverse _) (glR S) (glV S) T χ) ∧
          (H.1 (neg χ) → ¬ eval (fullUniverse _) (glR S) (glV S) T χ) := by
  intro χ
  induction χ with
  | atom a =>
      intro hχ T H hT
      exact ⟨fun h => (hT _).mpr ⟨hχ, h⟩,
        fun hn h => H.2.not_both consistent_acc ((hT _).mp h).2 hn⟩
  | neg φ ih =>
      intro hχ T H hT
      have ih' := ih (hS.neg hχ) T H hT
      exact ⟨fun h => ih'.2 h, fun hnn h => h (ih'.1 (H.2.negneg consistent_acc hnn))⟩
  | imp φ ψ ihφ ihψ =>
      intro hχ T H hT
      have iφ := ihφ (hS.imp_left hχ) T H hT
      have iψ := ihψ (hS.imp_right hχ) T H hT
      constructor
      · intro himp hφ
        rcases H.2.imp_elim consistent_acc himp with h | h
        · exact False.elim (iφ.2 h hφ)
        · exact iψ.1 h
      · intro hneg h
        obtain ⟨hφ, hnψ⟩ := H.2.negimp consistent_acc hneg
        exact iψ.2 hnψ (h (iφ.1 hφ))
  | box ψ ih =>
      intro hχ T H hT
      have hψS := hS.box hχ
      constructor
      · intro hb T' _ hTT'
        obtain ⟨H', hH'⟩ := T'.2
        have hT'ψ := (hTT'.1 ψ hχ ((hT _).mpr ⟨hχ, hb⟩)).1
        exact (ih hψS T' H' hH').1 ((hH' ψ).mp hT'ψ).2
      · intro hnb heval
        have hnot : ¬ H.1 (box ψ) := fun h => H.2.not_both consistent_acc h hnb
        let S₀ : FormulaSet Atom := fun ξ => ∃ θ, H.1 (box θ) ∧ (ξ = θ ∨ ξ = box θ)
        have hcons : Consistent GL ((S₀.insert (box ψ)).insert (neg ψ)) := by
          intro hinc
          obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hinc
          obtain ⟨L₁, hL₁, e⟩ := extract hL (impList_apply _ (dne ψ) d)
          have hbb : H.1 (box (imp (box ψ) ψ)) :=
            maximal_mem_of_impList H.2 (L := L₁.map box)
              (fun ξ hξ => by
                obtain ⟨ξ', hξ', rfl⟩ := List.mem_map.mp hξ
                obtain ⟨θ, hθ, rfl | rfl⟩ := hL₁ ξ' hξ'
                · exact hθ
                · exact H.2.mp consistent_acc
                    (H.2.ax consistent_acc (Or.inl (Schema.Four.intro θ))) hθ)
              (impList_box _ e)
          exact hnot (H.2.mp consistent_acc
            (H.2.ax consistent_acc (Or.inr (Schema.Loeb.intro ψ))) hbb)
        obtain ⟨H', hH', hsub⟩ := lindenbaum consistent_acc hcons
        let K' : Canon (GL (Atom := Atom)) := ⟨H', hH'⟩
        have hR : glR S T (glTrace S K') := by
          refine ⟨fun θ hθ hb => ?_,
            ⟨ψ, hχ, ⟨hχ, hsub _ (Or.inr (Or.inl rfl))⟩, fun h => hnot ((hT _).mp h).2⟩⟩
          have hHθ : H.1 (box θ) := ((hT _).mp hb).2
          exact ⟨⟨hS.box hθ, hsub _ (Or.inr (Or.inr ⟨θ, hHθ, Or.inl rfl⟩))⟩,
            ⟨hθ, hsub _ (Or.inr (Or.inr ⟨θ, hHθ, Or.inr rfl⟩))⟩⟩
        exact (ih hψS (glTrace S K') K' fun _ => Iff.rfl).2 (hsub _ (Or.inl rfl))
          (heval _ True.intro hR)

end GLModel

/-! ## Completeness -/

/-- Completeness of GL, full-universe form: a non-theorem fails at the trace
of a maximal consistent set containing its negation, in the finite trace model
over its subformulas. -/
theorem GL_complete_full {φ : Formula Atom}
    (h : ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World) (w : World),
      Transitive R ∧ ConverseWellFounded R → eval (fullUniverse World) R V w φ) :
    ⊢[GL] φ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨H, hH, hsub⟩ := lindenbaum consistent_acc (consistent_single_neg hn)
  let K : Canon (GL (Atom := Atom)) := ⟨H, hH⟩
  exact (gl_truth_lemma (subClosed_subformulas φ) φ (mem_subformulas_self φ)
    (glTrace _ K) K fun _ => Iff.rfl).2 (hsub _ rfl)
    (h _ (glR _) (glV _) (glTrace _ K) ⟨glR_transitive, glR_converseWellFounded⟩)

/-! ## The finite model property -/

/-- The finite model property of GL: a non-theorem fails in a finite
transitive conversely well-founded model with at most `2 ^ n` worlds, `n` the
number of its distinct subformulas.  Unlike the logics of the cube in
`PML.FiniteModelProperty`, GL needs no filtration: the completeness proof above
already produces a finite model. -/
theorem GL_fmp {φ : Formula Atom} (h : ¬ (⊢[GL] φ)) :
    FiniteCountermodel (fun _ R => Transitive R ∧ ConverseWellFounded R) φ := by
  obtain ⟨H, hH, hsub⟩ := lindenbaum consistent_acc (consistent_single_neg h)
  let K : Canon (GL (Atom := Atom)) := ⟨H, hH⟩
  obtain ⟨L, hL, hlen⟩ := finite_preds (subformulas φ)
    (P := fun T => ∃ H : Canon (GL (Atom := Atom)), ∀ χ, T χ ↔ (χ ∈ subformulas φ ∧ H.1 χ))
    fun T ⟨H, hT⟩ a ha => ((hT a).mp ha).1
  exact ⟨GLWorld (subformulas φ), L, glR _, glV _, glTrace _ K, hL, hlen,
    ⟨glR_transitive, glR_converseWellFounded⟩,
    (gl_truth_lemma (subClosed_subformulas φ) φ (mem_subformulas_self φ)
      (glTrace _ K) K fun _ => Iff.rfl).2 (hsub _ rfl)⟩

/-! ## Soundness and completeness with respect to the shallow embeddings -/

/-- Soundness and completeness of GL, over an arbitrary atom type: the finite
model of `GL_complete_full` is built from maximal consistent sets, which
`AbstractConsistency.zorn` supplies without an assumption on the atoms. -/
theorem GL_iff {φ : Formula Atom} :
    (⊢[GL] φ) ↔ ∀ World : Type v,
      ValidOnClass World (fun R => Transitive R ∧ ConverseWellFounded R) φ :=
  ⟨fun h _ => GL_valid h,
   fun h => GL_complete_full fun World R V w hR => h World _ R V w hR True.intro⟩

/-- Shallow transfer for GL, maximal shallow embedding, which carries the
universe. -/
theorem GL_iff_maxValid {φ : Formula Atom} :
    (⊢[GL] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Transitive R ∧ ConverseWellFounded R) → W w → Translation.toMax World φ W R V w :=
  GL_iff.trans
    ⟨fun h World W R V w hR hw =>
      (PML.Faithfulness.deep_max_pointwise φ W R V w).mp (h World W R V w hR hw),
     fun h World W R V w hR hw =>
      (PML.Faithfulness.deep_max_pointwise φ W R V w).mpr (h World W R V w hR hw)⟩

/-- Shallow transfer for GL, minimal shallow embedding, which has the full
universe. -/
theorem GL_iff_minValid {φ : Formula Atom} :
    (⊢[GL] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Transitive R ∧ ConverseWellFounded R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  ⟨fun h World R V hR w => (PML.Faithfulness.deep_min_pointwise R V φ w).mp
      (GL_valid h (fullUniverse World) R V w hR True.intro),
   fun h => GL_complete_full fun World R V w hR =>
      (PML.Faithfulness.deep_min_pointwise R V φ w).mpr (h World R V hR w)⟩

end PML.Deep.Completeness
