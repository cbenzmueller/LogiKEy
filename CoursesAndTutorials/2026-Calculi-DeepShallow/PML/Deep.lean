-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Semantics

/-!
Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_deep.thy`.
-/

namespace PML.Deep

universe u v

/-- The object language of propositional modal logic. -/
inductive Formula (Atom : Type v) where
  | atom : Atom → Formula Atom
  | neg  : Formula Atom → Formula Atom
  | imp  : Formula Atom → Formula Atom → Formula Atom
  | box  : Formula Atom → Formula Atom

namespace Formula

/-- Disjunction, defined from negation and implication. -/
def disj (φ ψ : Formula Atom) : Formula Atom := imp (neg φ) ψ

/-- Conjunction, defined from negation and implication. -/
def conj (φ ψ : Formula Atom) : Formula Atom := neg (imp φ (neg ψ))

/-- Possibility, defined by modal duality. -/
def diamond (φ : Formula Atom) : Formula Atom := neg (box (neg φ))

/-- Truth, using an arbitrary atom as in the Isabelle development. -/
def top (p : Atom) : Formula Atom := imp (atom p) (atom p)

/-- Falsity, using an arbitrary atom as in the Isabelle development. -/
def bottom (p : Atom) : Formula Atom := neg (top p)

/-- Every formula has an atom at a leaf, so over an empty atom type there is
no formula.  The Isabelle development needs no such lemma: every HOL type is
non-empty, so an arbitrary atom is always at hand.  Here it is what keeps the
canonical-frame results for the logics containing D free of an assumption on
the atoms (`PML.Deep.ModelExistence.canonR_serial`). -/
theorem elim_empty (h : Atom → False) (φ : Formula Atom) : False := by
  induction φ with
  | atom a => exact h a
  | neg _ ih => exact ih
  | imp _ _ ih _ => exact ih
  | box _ ih => exact ih

end Formula

/-- Kripke truth of a deeply embedded formula at a world.

`W` restricts the worlds quantified over by `box`; this mirrors the bounded
quantification used in the Isabelle/HOL development.
-/
def eval
    (W : PML.Universe World)
    (R : PML.Relation World)
    (V : PML.Valuation Atom World)
    (w : World) : Formula Atom → Prop
  | .atom a  => V a w
  | .neg φ   => ¬ eval W R V w φ
  | .imp φ ψ => eval W R V w φ → eval W R V w ψ
  | .box φ   => ∀ v, W v → R w v → eval W R V v φ

/-- Validity in all models over one fixed world type. -/
def Valid (World : Type u) (φ : Formula Atom) : Prop :=
  ∀ (W : PML.Universe World)
    (R : PML.Relation World)
    (V : PML.Valuation Atom World)
    (w : World),
    W w → eval W R V w φ

/-- Validity when every element of the world type is admitted. -/
def ValidFull (World : Type u) (φ : Formula Atom) : Prop :=
  ∀ (R : PML.Relation World)
    (V : PML.Valuation Atom World)
    (w : World),
    eval (PML.fullUniverse World) R V w φ

/-- The universe is the set of worlds of a model.  If the image of `rep` is
exactly the universe `W`, then truth at an admitted world `rep x` is truth at
`x` in the model over the domain of `rep` in which every world is admitted and
the relation and the valuation are pulled back along `rep`.  `rep` need not be
injective.  The counterpart of `evalP_rep`. -/
theorem eval_rep {World' : Type u'}
    (W : PML.Universe World) (R : PML.Relation World) (V : PML.Valuation Atom World)
    (rep : World' → World) (hrep : ∀ w, W w ↔ ∃ x, rep x = w)
    (φ : Formula Atom) (x : World') :
    eval W R V (rep x) φ ↔
      eval (PML.fullUniverse World') (fun x y => R (rep x) (rep y)) (fun a x => V a (rep x)) x φ := by
  induction φ generalizing x with
  | atom a => exact Iff.rfl
  | neg φ ih => exact not_congr (ih x)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ x) (ihψ x)
  | box φ ih =>
    constructor
    · intro h y _ hy
      exact (ih y).1 (h (rep y) ((hrep _).2 ⟨y, rfl⟩) hy)
    · intro h v hv hxv
      obtain ⟨y, rfl⟩ := (hrep v).1 hv
      exact (ih y).2 (h y trivial hxv)

/-- Remark "The universe" of the paper: truth at an admitted world is the usual
Kripke truth in the model whose worlds are the admitted ones, with the relation
and the valuation restricted to them.  The counterpart of `evalP_restrict`. -/
theorem eval_restrict
    (W : PML.Universe World) (R : PML.Relation World) (V : PML.Valuation Atom World)
    (φ : Formula Atom) (w : World) (hw : W w) :
    eval W R V w φ ↔
      eval (PML.fullUniverse {v // W v}) (fun x y => R x.1 y.1) (fun a x => V a x.1) ⟨w, hw⟩ φ :=
  eval_rep W R V Subtype.val (fun w => ⟨fun h => ⟨⟨w, h⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩) φ ⟨w, hw⟩

end PML.Deep
