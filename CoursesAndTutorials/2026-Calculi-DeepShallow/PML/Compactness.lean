-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Cube

/-!
# Compactness

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_compactness.thy`.

Compactness is a corollary of model existence: a set of formulas each of whose
finite subsets is satisfiable on a frame class is consistent, by soundness,
and therefore satisfiable at a world of the canonical model, by model
existence.  The theorem is stated for every logic of the modal cube whose
canonical relation lies in the frame class; the satisfying model is always the
canonical one, over the canonical world type.

**The world type is quantified inside `Satisfiable`.**  `Satisfiable Cls Γ`
begins `∃ (World : Type v)`, so the frame class is a *family*
`∀ World : Type v, FrameClass World`: soundness is assumed at every world
type, `hs : ∀ World, SchemaSoundOn World (Cls World) Ax`, and canonicity at
the one type `Canon Ax`.  Because the family absorbs the type, `compactness`
and `satisfiable_iff_finitelySatisfiable` have the same shape here, one class
argument each, and no world type has to be named on either side of the
equivalence.  Isabelle/HOL cannot quantify over a type inside a formula, so
its `SatisfiableP` fixes the world type through the type of the class and its
`compactness` takes the class *twice*, at an arbitrary `'w` for the hypothesis
and at `'a Canon` for the conclusion, while its equivalence has to collapse
the two to the canonical world type, an equivalence not holding between two
types at once.

**Finite collections are lists.**  A finite subset is a `List`, turned into a
`FormulaSet` by `ofList`, and `eval_impList` of `PML.HilbertLemmas` reads a
nested implication back as a local consequence.

**Names.**  `Satisfiable` becomes `SatisfiableP` there, and
`FinitelySatisfiable.of_satisfiable` becomes
`FinitelySatisfiable_of_satisfiable`, the namespace being flattened;
everything else is spelled alike.  `Logic.compactness` is declared in this
module but *in* the `Logic` namespace, through
`_root_.PML.Deep.Logic.compactness`, so it is reached by dot notation on a
bundled logic, `Logic.K.compactness h`; its arguments are the field `L.sound`
and `L.canon_self`, from the `Logic.Canonical` instance.  The bundle is taken
at `Logic.{v, v} Atom`, both universe parameters pinned to the atom universe,
so that `L.frames` is a family of the shape `Satisfiable` expects.  The
parallel theory states `LogicP_compactness` outside the locale, which is not
that theory's to extend, taking `CanonicalLogicP Ax C` as an assumption.  No
theorem here constrains the atom type, on either side.
-/

namespace PML.Deep.Compactness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Calculus.Deriv
open PML.Deep.AbstractConsistency
open PML.Deep.AbstractConsistency.FormulaSet
open PML.Deep.ModelExistence
open PML.Deep.Soundness
open PML.Deep.Completeness
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## Satisfiability and finite satisfiability -/

/-- Satisfiability of a set of formulas at an admitted world of some model over
the class `Cls`.  The world type is quantified inside the definition, so `Cls`
is a family of frame classes, one for each world type. -/
def Satisfiable (Cls : ∀ World : Type v, FrameClass World) (Γ : FormulaSet Atom) : Prop :=
  ∃ (World : Type v) (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), Cls World W R ∧ W w ∧ ∀ χ, Γ χ → eval W R V w χ

/-- Every finite subset is satisfiable.  A finite subset is a `List` of
members, turned into a formula set by `ofList`. -/
def FinitelySatisfiable (Cls : ∀ World : Type v, FrameClass World) (Γ : FormulaSet Atom) :
    Prop :=
  ∀ L : List (Formula Atom), (∀ χ ∈ L, Γ χ) → Satisfiable Cls (ofList L)

/-- A satisfiable set is finitely satisfiable. -/
theorem FinitelySatisfiable.of_satisfiable {Cls : ∀ World : Type v, FrameClass World}
    {Γ : FormulaSet Atom} (h : Satisfiable Cls Γ) : FinitelySatisfiable Cls Γ := by
  intro L hL
  obtain ⟨World, W, R, V, w, hR, hw, hΓ⟩ := h
  exact ⟨World, W, R, V, w, hR, hw, fun χ hχ => hΓ χ (hL χ hχ)⟩

/-! ## Finite satisfiability implies consistency -/

/-- A finitely satisfiable set is consistent in every logic that is sound for
the class. -/
theorem consistent_of_finitelySatisfiable {Ax : Schema Atom}
    {Cls : ∀ World : Type v, FrameClass World}
    (hs : ∀ World : Type v, SchemaSoundOn World (Cls World) Ax)
    {Γ : FormulaSet Atom} (h : FinitelySatisfiable Cls Γ) : Consistent Ax Γ := by
  intro ⟨L, φ, hL, d₁, d₂⟩
  obtain ⟨World, W, R, V, w, hR, hw, hsat⟩ := h L hL
  have hL' : ∀ χ ∈ L, eval W R V w χ := fun χ hχ => hsat χ hχ
  have e₁ := (eval_impList W R V w L φ).mp
    (soundness_theorem_on (hs World) d₁ W R V w hR hw) hL'
  have e₂ := (eval_impList W R V w L (neg φ)).mp
    (soundness_theorem_on (hs World) d₂ W R V w hR hw) hL'
  exact e₂ e₁

/-! ## The compactness theorem -/

/-- Compactness: a finitely satisfiable set is satisfiable, namely at an
admitted world of the canonical model of any logic that is sound for the class
and whose canonical relation lies in it. -/
theorem compactness {Ax : Schema Atom}
    {Cls : ∀ World : Type v, FrameClass World}
    (hs : ∀ World : Type v, SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax)))
    {Γ : FormulaSet Atom} (h : FinitelySatisfiable Cls Γ) : Satisfiable Cls Γ := by
  obtain ⟨H, hH⟩ := model_existence consistent_acc (consistent_of_finitelySatisfiable hs h)
  exact ⟨Canon Ax, fullUniverse _, canonR _, canonV _, H, hc, True.intro, hH⟩

/-- Satisfiability and finite satisfiability coincide on the class.  The world
type stays quantified inside `Satisfiable` on both sides of the equivalence, so
no world type has to be named. -/
theorem satisfiable_iff_finitelySatisfiable {Ax : Schema Atom}
    {Cls : ∀ World : Type v, FrameClass World}
    (hs : ∀ World : Type v, SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax)))
    (Γ : FormulaSet Atom) : Satisfiable Cls Γ ↔ FinitelySatisfiable Cls Γ :=
  ⟨FinitelySatisfiable.of_satisfiable, compactness hs hc⟩

/-- Compactness for a bundled logic.  The soundness field and the canonicity
fact of the bundle are exactly the two hypotheses of `compactness`, so every one
of the fifteen bundled logics is compact by one application of this theorem. -/
theorem _root_.PML.Deep.Logic.compactness (L : Logic.{v, v} Atom) [L.Canonical]
    {Γ : FormulaSet Atom} (h : FinitelySatisfiable L.frames Γ) : Satisfiable L.frames Γ :=
  PML.Deep.Compactness.compactness L.sound L.canon_self h

/-! ## Instances for the modal cube -/

/-! Five instances, each one application of `Logic.compactness` to the bundle of
the logic concerned.  The frame classes are all frames for K, and the reflexive,
the serial bounded, the reflexive transitive and the equivalence frames for the
four logics above it. -/

section Instances

/-- Compactness on all frames (the logic K). -/
theorem K_compactness {Γ : FormulaSet Atom}
    (h : FinitelySatisfiable (fun _ _ _ => True) Γ) : Satisfiable (fun _ _ _ => True) Γ :=
  Logic.K.compactness h

/-- Compactness on the reflexive frames (KT). -/
theorem KT_compactness {Γ : FormulaSet Atom}
    (h : FinitelySatisfiable (fun _ _ R => Reflexive R) Γ) :
    Satisfiable (fun _ _ R => Reflexive R) Γ :=
  Logic.KT.compactness h

/-- Compactness on the serial bounded frames (KD). -/
theorem KD_compactness {Γ : FormulaSet Atom}
    (h : FinitelySatisfiable (fun _ W R => SerialOn W R) Γ) :
    Satisfiable (fun _ W R => SerialOn W R) Γ :=
  Logic.KD.compactness h

/-- Compactness on the reflexive transitive frames (S4). -/
theorem S4_compactness {Γ : FormulaSet Atom}
    (h : FinitelySatisfiable (fun _ _ R => Reflexive R ∧ Transitive R) Γ) :
    Satisfiable (fun _ _ R => Reflexive R ∧ Transitive R) Γ :=
  Logic.S4.compactness h

/-- Compactness on the equivalence frames (S5). -/
theorem S5_compactness {Γ : FormulaSet Atom}
    (h : FinitelySatisfiable (fun _ _ R => EquivalenceFrame R) Γ) :
    Satisfiable (fun _ _ R => EquivalenceFrame R) Γ :=
  Logic.S5.compactness h

end Instances

end PML.Deep.Compactness
