-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.SemanticBridge

/-!
# Löb's axiom at the predicate level

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`.

Löb's axiom `□(□φ → φ) → □φ` is valid on exactly the frames whose
accessibility relation is transitive and converse well-founded.  The
characterisation is proved first at the predicate level and then, unchanged in
substance, in each of the three embeddings.

Isabelle, without the namespaces, writes `FormulaLoebP`, `FormulaLoebMax` and
`FormulaLoebMin`.
-/

namespace PML.Tests.Loeb

universe u v

open PML
open PML.Kripke

variable {World : Type u} {R : Relation World}

/-- Predicate semantics of Löb's axiom `□(□φ → φ) → □φ`. -/
def Scheme (W : Universe World) (R : Relation World)
    (φ : World → Prop) (w : World) : Prop :=
  Box W R (fun x => Box W R φ x → φ x) w → Box W R φ w

/-- Converse well-foundedness plus transitivity validates Löb's axiom. -/
theorem scheme_of_converseWellFounded_transitive
    (hwf : ConverseWellFounded R) (htrans : Transitive R)
    (W : Universe World) (φ : World → Prop) (w : World) (_hw : W w) :
    Scheme W R φ w := by
  intro hstep
  have hs : ∀ x : World, R w x → W x → φ x := by
    intro x
    refine hwf.induction (C := fun z => R w z → W z → φ z) x ?_
    intro x ih hwx hxW
    apply hstep x hxW hwx
    intro y hyW hxy
    exact ih y hxy (htrans hwx hxy) hyW
  intro x hxW hwx
  exact hs x hwx hxW

/-- Validity of Löb's scheme for all predicates entails converse
well-foundedness.  The valuation used in the proof is accessibility itself:
`Acc (converse R)`. -/
theorem converseWellFounded_of_scheme
    (h : ∀ (φ : World → Prop) (w : World),
      Scheme (fullUniverse World) R φ w) :
    ConverseWellFounded R := by
  unfold ConverseWellFounded
  apply WellFounded.intro
  intro x
  apply Acc.intro x
  intro y hyx
  let S : World → World → Prop := fun a b => R b a
  have hbox : Box (fullUniverse World) R (fun z => Acc S z) x := by
    apply h (fun z => Acc S z) x
    intro z _ hxz hzBox
    apply Acc.intro z
    intro t htz
    exact hzBox t True.intro htz
  exact hbox y True.intro hyx

private theorem acc_not_self {α : Sort u} {r : α → α → Prop} {x : α}
    (hx : Acc r x) : ¬ r x x := by
  induction hx with
  | intro x h ih =>
      intro hxx
      exact ih x hxx hxx

/-- Validity of Löb's scheme for all predicates also entails transitivity. -/
theorem transitive_of_scheme
    (h : ∀ (φ : World → Prop) (w : World),
      Scheme (fullUniverse World) R φ w) :
    Transitive R := by
  intro x y z hxy hyz
  classical
  apply Classical.byContradiction
  intro hnot
  let φ : World → Prop := fun u => u ≠ y ∧ u ≠ z
  have hstep : Box (fullUniverse World) R
      (fun u => Box (fullUniverse World) R φ u → φ u) x := by
    intro u _huW hxu huBox
    constructor
    · intro huy
      subst u
      have hpz := huBox z True.intro hyz
      exact hpz.2 rfl
    · intro huz
      subst u
      exact hnot hxu
  have hbox := h φ x hstep
  have hpy := hbox y True.intro hxy
  exact hpy.1 rfl

/-- Converse well-founded relations are irreflexive. -/
theorem irreflexive_of_converseWellFounded
    (hwf : ConverseWellFounded R) : Irreflexive R := by
  change WellFounded (fun x y => R y x) at hwf
  intro x hxx
  exact acc_not_self (hwf.apply x) hxx

/-- Hence the unrestricted Löb scheme also forces irreflexivity. -/
theorem irreflexive_of_scheme
    (h : ∀ (φ : World → Prop) (w : World),
      Scheme (fullUniverse World) R φ w) :
    Irreflexive R :=
  irreflexive_of_converseWellFounded (converseWellFounded_of_scheme h)

/-! ## Löb's axiom in the deep embedding -/

namespace Deep

open PML.Deep
open PML.Deep.Formula

variable {Atom : Type v}

/-- Löb's axiom in the deep embedding. -/
def FormulaLoeb (φ : Formula Atom) : Formula Atom :=
  imp (box (imp (box φ) φ)) (box φ)

theorem valid_of_frame
    (hwf : ConverseWellFounded R) (htrans : Transitive R)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w)
    (φ : Formula Atom) : eval W R V w (FormulaLoeb φ) := by
  simpa [FormulaLoeb, eval, Scheme] using
    (scheme_of_converseWellFounded_transitive (R := R) hwf htrans W
      (fun x => eval W R V x φ) w hw)

/-- Frame-level validity of the deep Löb schema. -/
def FrameValid (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → eval W R V w (FormulaLoeb φ)

theorem frameValid_of_conditions
    (hwf : ConverseWellFounded R) (htrans : Transitive R) :
    FrameValid (Atom := Atom) R := by
  intro φ W V w hw
  exact valid_of_frame hwf htrans W V w hw φ

theorem converseWellFounded_of_frameValidity (p : Atom)
    (h : FrameValid (Atom := Atom) R) : ConverseWellFounded R := by
  apply PML.Tests.Loeb.converseWellFounded_of_scheme
  intro χ w hstep
  let V : Valuation Atom World := fun _ x => χ x
  simpa [V, FormulaLoeb, eval, Scheme] using
    (h (atom p) (fullUniverse World) V w True.intro hstep)

theorem transitive_of_frameValidity (p : Atom)
    (h : FrameValid (Atom := Atom) R) : Transitive R := by
  apply PML.Tests.Loeb.transitive_of_scheme
  intro χ w hstep
  let V : Valuation Atom World := fun _ x => χ x
  simpa [V, FormulaLoeb, eval, Scheme] using
    (h (atom p) (fullUniverse World) V w True.intro hstep)

theorem irreflexive_of_frameValidity (p : Atom)
    (h : FrameValid (Atom := Atom) R) : Irreflexive R :=
  irreflexive_of_converseWellFounded
    (converseWellFounded_of_frameValidity p h)

/-- The frame characterisation: the deep Löb schema is valid on `R` exactly
when `R` is converse well-founded and transitive. The atom `p` supplies the
witness formula for the reverse direction. -/
theorem frame_characterization (p : Atom) :
    (ConverseWellFounded R ∧ Transitive R) ↔ FrameValid (Atom := Atom) R := by
  constructor
  · rintro ⟨hwf, htrans⟩
    exact frameValid_of_conditions hwf htrans
  · intro h
    exact ⟨converseWellFounded_of_frameValidity p h,
      transitive_of_frameValidity p h⟩

end Deep

/-! ## Löb's axiom in the maximal shallow embedding -/

namespace Maximal

open PML.MaximalShallow

variable {Atom : Type v}

/-- Löb's axiom in the maximal shallow embedding. -/
def FormulaLoeb (φ : Formula Atom World) : Formula Atom World :=
  imp (box (imp (box φ) φ)) (box φ)

theorem valid_of_frame
    (hwf : ConverseWellFounded R) (htrans : Transitive R)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w)
    (φ : Formula Atom World) : FormulaLoeb φ W R V w := by
  simpa [FormulaLoeb, imp, box, Scheme] using
    (scheme_of_converseWellFounded_transitive (R := R) hwf htrans W
      (fun x => φ W R V x) w hw)

/-- Frame-level validity of the maximal-shallow Löb schema. -/
def FrameValid (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom World) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → FormulaLoeb φ W R V w

theorem frameValid_of_conditions
    (hwf : ConverseWellFounded R) (htrans : Transitive R) :
    FrameValid (Atom := Atom) R := by
  intro φ W V w hw
  exact valid_of_frame hwf htrans W V w hw φ

theorem converseWellFounded_of_frameValidity
    (h : FrameValid (Atom := Atom) R) : ConverseWellFounded R := by
  apply PML.Tests.Loeb.converseWellFounded_of_scheme
  intro χ w hstep
  let φ : Formula Atom World := fun _W _R _V x => χ x
  simpa [φ, FormulaLoeb, imp, box, Scheme] using
    (h φ (fullUniverse World) (fun _ _ => True) w True.intro hstep)

theorem transitive_of_frameValidity
    (h : FrameValid (Atom := Atom) R) : Transitive R := by
  apply PML.Tests.Loeb.transitive_of_scheme
  intro χ w hstep
  let φ : Formula Atom World := fun _W _R _V x => χ x
  simpa [φ, FormulaLoeb, imp, box, Scheme] using
    (h φ (fullUniverse World) (fun _ _ => True) w True.intro hstep)

theorem irreflexive_of_frameValidity
    (h : FrameValid (Atom := Atom) R) : Irreflexive R :=
  irreflexive_of_converseWellFounded
    (converseWellFounded_of_frameValidity h)

theorem frame_characterization :
    (ConverseWellFounded R ∧ Transitive R) ↔ FrameValid (Atom := Atom) R := by
  constructor
  · rintro ⟨hwf, htrans⟩
    exact frameValid_of_conditions hwf htrans
  · intro h
    exact ⟨converseWellFounded_of_frameValidity h,
      transitive_of_frameValidity h⟩

end Maximal

/-! ## Löb's axiom in the minimal shallow embedding -/

namespace Minimal

open PML.MinimalShallow

/-- Löb's axiom in the minimal shallow embedding. -/
def FormulaLoeb (R : Relation World) (φ : Formula World) : Formula World :=
  imp (box R (imp (box R φ) φ)) (box R φ)

theorem valid_of_frame
    (hwf : ConverseWellFounded R) (htrans : Transitive R)
    (φ : Formula World) : Valid (FormulaLoeb R φ) := by
  intro w hstep
  have hgenericStep : Box (fullUniverse World) R
      (fun x => Box (fullUniverse World) R φ x → φ x) w := by
    intro x _hxW hwx hxbox
    exact hstep x hwx (fun y hxy => hxbox y True.intro hxy)
  have hgenericBox :=
    scheme_of_converseWellFounded_transitive (R := R) hwf htrans
      (fullUniverse World) φ w True.intro hgenericStep
  intro x hwx
  exact hgenericBox x True.intro hwx

theorem converseWellFounded_of_validity
    (h : ∀ φ : Formula World, Valid (FormulaLoeb R φ)) :
    ConverseWellFounded R := by
  apply converseWellFounded_of_scheme
  intro φ w hgenericStep
  have hshallowStep : box R (imp (box R φ) φ) w := by
    intro x hwx hxbox
    exact hgenericStep x True.intro hwx
      (fun y _hyW hxy => hxbox y hxy)
  have hshallowBox := h φ w hshallowStep
  intro x _hxW hwx
  exact hshallowBox x hwx

theorem transitive_of_validity
    (h : ∀ φ : Formula World, Valid (FormulaLoeb R φ)) :
    Transitive R := by
  apply PML.Tests.Loeb.transitive_of_scheme
  intro φ w hgenericStep
  have hshallowStep : box R (imp (box R φ) φ) w := by
    intro x hwx hxbox
    exact hgenericStep x True.intro hwx
      (fun y _hyW hxy => hxbox y hxy)
  have hshallowBox := h φ w hshallowStep
  intro x _hxW hwx
  exact hshallowBox x hwx

theorem irreflexive_of_validity
    (h : ∀ φ : Formula World, Valid (FormulaLoeb R φ)) :
    Irreflexive R :=
  irreflexive_of_converseWellFounded (converseWellFounded_of_validity h)

/-- The frame characterisation for the minimal shallow embedding: the Löb
schema is valid on `R` for every formula exactly when `R` is converse
well-founded and transitive. -/
theorem frame_characterization :
    (ConverseWellFounded R ∧ Transitive R) ↔
      (∀ φ : Formula World, Valid (FormulaLoeb R φ)) := by
  constructor
  · rintro ⟨hwf, htrans⟩ φ
    exact valid_of_frame hwf htrans φ
  · intro h
    exact ⟨converseWellFounded_of_validity h, transitive_of_validity h⟩

end Minimal

end PML.Tests.Loeb
