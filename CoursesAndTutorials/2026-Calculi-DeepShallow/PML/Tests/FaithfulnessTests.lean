-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Faithfulness
import PML.Tests.Correspondence
import PML.Tests.Countermodels

/-!
Parallel Isabelle/HOL theory: none in `Calculi/`; this module ports released AFP test
theories of `Isabelle/FaithfulPMLinHOL/`, which the session leaves unchanged.
-/

namespace PML.Tests.FaithfulnessTests

universe u v

open PML

/-- Source-compatible names for the four central faithfulness results. -/
theorem Faithful1a {Atom : Type v} {World : Type u}
    (φ : PML.Deep.Formula Atom) :
    ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
      (w : World),
      PML.Deep.eval W R V w φ ↔
        PML.Translation.toMax World φ W R V w :=
  PML.Faithfulness.deep_max_pointwise φ

theorem Faithful1b {Atom : Type v} {World : Type u}
    (φ : PML.Deep.Formula Atom) :
    PML.Deep.Valid World φ ↔
      PML.MaximalShallow.Valid (PML.Translation.toMax World φ) :=
  PML.Faithfulness.deepValid_iff_maxValid φ

theorem Faithful2 {Atom : Type v} {World : Type u}
    (R : Relation World) (V : Valuation Atom World)
    (φ : PML.Deep.Formula Atom) :
    ∀ w : World,
      PML.Deep.eval (fullUniverse World) R V w φ ↔
        PML.Translation.toMin R V φ w :=
  PML.Faithfulness.deep_min_pointwise R V φ

theorem Faithful3 {Atom : Type v} {World : Type u}
    (R : Relation World) (V : Valuation Atom World)
    (φ : PML.Deep.Formula Atom) (w : World) :
    PML.Translation.toMax World φ (fullUniverse World) R V w ↔
      PML.Translation.toMin R V φ w :=
  PML.Faithfulness.max_min_pointwise R V φ w

namespace MinimalSoundness

open PML.Deep
open PML.Deep.Formula
open PML.MinimalShallow

/-- The source's `Sound1` is valid for a nonempty propositional signature.
A valid minimal formula is extensionally `True`, hence it is the translation of
any deeply embedded tautology. -/
theorem Sound1 (p : Atom) (R : Relation World) (V : Valuation Atom World)
    (ψ : PML.MinimalShallow.Formula World) :
    PML.MinimalShallow.Valid ψ ↔
      ∃ φ : PML.Deep.Formula Atom,
        ψ = PML.Translation.toMin R V φ ∧ PML.Deep.Valid World φ := by
  constructor
  · intro hψ
    refine ⟨PML.Deep.Formula.top p, ?_, ?_⟩
    · apply funext
      intro w
      apply propext
      constructor
      · intro _
        change V p w → V p w
        intro hp
        exact hp
      · intro _
        exact hψ w
    · intro W R' V' w hw hp
      exact hp
  · rintro ⟨φ, rfl, hφ⟩ w
    exact (PML.Faithfulness.deep_min_pointwise R V φ w).mp
      (hφ (fullUniverse World) R V w True.intro)

/-- The source's `Sound2`: validity is exactly validity of some translated
formula, again using a tautology for the forward direction. -/
theorem Sound2 (p : Atom) (R : Relation World) (V : Valuation Atom World)
    (ψ : PML.MinimalShallow.Formula World) :
    PML.MinimalShallow.Valid ψ ↔
      ∃ φ : PML.Deep.Formula Atom,
        ψ = PML.Translation.toMin R V φ ∧
          PML.MinimalShallow.Valid (PML.Translation.toMin R V φ) := by
  constructor
  · intro hψ
    refine ⟨PML.Deep.Formula.top p, ?_, ?_⟩
    · apply funext
      intro w
      apply propext
      constructor
      · intro _
        change V p w → V p w
        intro hp
        exact hp
      · intro _
        exact hψ w
    · intro w
      change V p w → V p w
      intro hp
      exact hp
  · rintro ⟨φ, rfl, hφ⟩
    exact hφ

end MinimalSoundness

namespace MaximalImage

/-- Corrected maximal-shallow soundness statement: it holds exactly on the
translation image. -/
theorem sound_on_image {Atom : Type v} {World : Type u}
    (φ : PML.Deep.Formula Atom) :
    PML.MaximalShallow.Valid (PML.Translation.toMax World φ) ↔
      PML.Deep.Valid World φ :=
  (PML.Faithfulness.deepValid_iff_maxValid φ).symm

section Refutation

variable {Atom : Type v} {World : Type u}

/-- With the empty accessibility relation every box is vacuously true, so the
truth value of a deep formula does not depend on the admitted worlds `W`. -/
theorem eval_emptyR_indep (φ : PML.Deep.Formula Atom) (W W' : Universe World)
    (V : Valuation Atom World) (w : World) :
    PML.Deep.eval W (fun _ _ => False) V w φ ↔
      PML.Deep.eval W' (fun _ _ => False) V w φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | neg φ ih => exact not_congr (ih w)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ w) (ihψ w)
  | box φ _ =>
      exact ⟨fun _ v _ h => False.elim h, fun _ v _ h => False.elim h⟩

/-- The valid maximal-shallow formula `λW R V w. W w` is not the translation of
any deep formula: at an admitted world it is true, and for `W = ∅` it is false,
whereas every translated formula takes the same value for both choices of `W`
under the empty relation. -/
theorem admitted_not_in_image (w : World) :
    ¬ ∃ φ : PML.Deep.Formula Atom,
      (fun (W : Universe World) (_R : Relation World)
          (_V : Valuation Atom World) (x : World) => W x) =
        PML.Translation.toMax World φ := by
  rintro ⟨φ, hφ⟩
  let V : Valuation Atom World := fun _ _ => False
  have at_ (W : Universe World) :
      W w ↔ PML.Translation.toMax World φ W (fun _ _ => False) V w := by
    rw [← hφ]
  have hfull := (at_ (fullUniverse World)).mp True.intro
  have hempty : ¬ PML.Translation.toMax World φ (fun _ => False)
      (fun _ _ => False) V w := fun h => (at_ (fun _ => False)).mpr h
  apply hempty
  rw [← PML.Faithfulness.deep_max_pointwise] at hfull ⊢
  exact (eval_emptyR_indep φ _ _ V w).mp hfull

/-- The commented-out source lemma `Sound3`
(`⊨ˢ ψ ⟶ (∃φ. ψ = ⦇φ⦈ ∧ ⊨ᵈ φ)`) is false on every nonempty world type, for
every atom type; the witness is `ψ := λW R V w. W w`. -/
theorem Sound3_fails [Nonempty World] :
    ¬ ∀ ψ : PML.MaximalShallow.Formula Atom World,
      PML.MaximalShallow.Valid ψ →
        ∃ φ : PML.Deep.Formula Atom,
          ψ = PML.Translation.toMax World φ ∧ PML.Deep.Valid World φ := by
  intro h
  rcases h (fun W _ _ x => W x) (fun _ _ _ _ hw => hw) with ⟨φ, hφ, _⟩
  exact admitted_not_in_image (Classical.choice inferInstance) ⟨φ, hφ⟩

/-- Likewise the commented-out source lemma `Sound4`
(`⊨ˢ ψ ⟶ (∃φ. ψ = ⦇φ⦈ ∧ ⊨ˢ ⦇φ⦈)`) is false. -/
theorem Sound4_fails [Nonempty World] :
    ¬ ∀ ψ : PML.MaximalShallow.Formula Atom World,
      PML.MaximalShallow.Valid ψ →
        ∃ φ : PML.Deep.Formula Atom,
          ψ = PML.Translation.toMax World φ ∧
            PML.MaximalShallow.Valid (PML.Translation.toMax World φ) := by
  intro h
  rcases h (fun W _ _ x => W x) (fun _ _ _ _ hw => hw) with ⟨φ, hφ, _⟩
  exact admitted_not_in_image (Classical.choice inferInstance) ⟨φ, hφ⟩

end Refutation

end MaximalImage

namespace EmptySignatureWitnesses

open PML.Tests.Countermodels

/-- There is no finite deeply embedded formula over an atomless signature. -/
theorem no_deep_formula_empty : PML.Deep.Formula Empty → False := by
  intro φ
  induction φ with
  | atom a => exact nomatch a
  | neg _ ih => exact ih
  | imp _ _ ih₁ _ => exact ih₁
  | box _ ih => exact ih

/-- Without the HOL-style nonemptiness assumption on atom types, the minimal
image statement fails for the trivial reason that the deep syntax is empty. -/
theorem minimal_image_requires_nonempty_signature :
    ∃ ψ : PML.MinimalShallow.Formula One,
      PML.MinimalShallow.Valid ψ ∧
      ¬ ∃ φ : PML.Deep.Formula Empty,
        ψ = PML.Translation.toMin
          (PML.Tests.Countermodels.Frames.emptyOne)
          (fun a => nomatch a) φ := by
  refine ⟨fun _ => True, ?_, ?_⟩
  · intro _x
    trivial
  · rintro ⟨φ, _h⟩
    exact no_deep_formula_empty φ

/-- The analogous atomless-signature witness for maximal shallow formulas.
(For the maximal embedding the image statement fails even for nonempty
signatures; see `MaximalImage.Sound3_fails`.) -/
theorem maximal_image_requires_nonempty_signature :
    ∃ ψ : PML.MaximalShallow.Formula Empty One,
      PML.MaximalShallow.Valid ψ ∧
      ¬ ∃ φ : PML.Deep.Formula Empty,
        ψ = PML.Translation.toMax One φ := by
  refine ⟨(fun _W _R _V _w => True), ?_, ?_⟩
  · intro _W _R _V _x _hx
    trivial
  · rintro ⟨φ, _h⟩
    exact no_deep_formula_empty φ

end EmptySignatureWitnesses

namespace SatisfiabilityExperiments

open PML.Deep
open PML.Deep.Formula
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames

abbrev Atom := Unit
abbrev World := Two

/-- Global versions of the three axiom-schema propositions used by the
Nitpick satisfiability experiments. -/
def AxT : Prop :=
  ∀ φ : Formula Atom, Valid World (imp (box φ) φ)

def AxB : Prop :=
  ∀ φ : Formula Atom, Valid World (imp φ (box (diamond φ)))

def Ax4 : Prop :=
  ∀ φ : Formula Atom, Valid World (imp (box φ) (box (box φ)))

theorem not_AxT : ¬ AxT := by
  intro h
  have hfixed : PML.Tests.Correspondence.Deep.AxTdOn
      (Atom := Atom) (World := World) (fun _ _ => False) := by
    intro φ W V w hw
    exact h φ W (fun _ _ => False) V w hw
  have hrefl := PML.Tests.Correspondence.Deep.cM_reverse ()
    (fun _ _ : World => False) hfixed
  exact hrefl Two.a

theorem not_AxB : ¬ AxB := by
  intro h
  have hfixed : PML.Tests.Correspondence.Deep.AxBdOn
      (Atom := Atom) arrow := by
    intro φ W V w hw
    exact h φ W arrow V w hw
  have hsym := PML.Tests.Correspondence.Deep.cB_reverse () arrow hfixed
  exact hsym (x := Two.a) (y := Two.b) True.intro

theorem not_Ax4 : ¬ Ax4 := by
  intro h
  have hfixed : PML.Tests.Correspondence.Deep.Ax4dOn
      (Atom := Atom) twoCycle := by
    intro φ W V w hw
    exact h φ W twoCycle V w hw
  have htrans := PML.Tests.Correspondence.Deep.c4_reverse () twoCycle hfixed
  exact htrans (x := Two.a) (y := Two.b) (z := Two.a)
    True.intro True.intro

theorem top_is_valid : ∃ ψ : Formula Atom, Valid World ψ := by
  exact ⟨top (), by intro W R V w hw h; exact h⟩

private theorem atom_not_valid : ¬ Valid World (atom ()) := by
  intro h
  exact h (fullUniverse World) (fun _ _ => False) (fun _ _ => False)
    Two.a True.intro

/-- Explicit counterparts of the first five satisfiability probes. -/
theorem axT_vacuous_nonvalid_witness :
    ∃ ψ : Formula Atom, ¬ Valid World ψ ∧ (AxT → Valid World ψ) := by
  refine ⟨atom (), atom_not_valid, ?_⟩
  intro h
  exact False.elim (not_AxT h)

theorem axB_vacuous_nonvalid_witness :
    ∃ ψ : Formula Atom, ¬ Valid World ψ ∧ (AxB → Valid World ψ) := by
  refine ⟨atom (), atom_not_valid, ?_⟩
  intro h
  exact False.elim (not_AxB h)

theorem ax4_vacuous_nonvalid_witness :
    ∃ ψ : Formula Atom, ¬ Valid World ψ ∧ (Ax4 → Valid World ψ) := by
  refine ⟨atom (), atom_not_valid, ?_⟩
  intro h
  exact False.elim (not_Ax4 h)

/-- The last two `nitpick[satisfy]` commands do not establish satisfiability.
In fact their first conjunct is impossible because global AxT is false. -/
theorem no_witness_for_sixth_probe :
    ¬ ∃ ψ : Formula Atom,
      ¬ (AxT → Valid World ψ) ∧ (AxB → Valid World ψ) := by
  rintro ⟨ψ, hnot, _hB⟩
  apply hnot
  intro hT
  exact False.elim (not_AxT hT)

theorem no_witness_for_seventh_probe :
    ¬ ∃ ψ : Formula Atom,
      ¬ (AxT → Valid World ψ) ∧ ((AxT ∧ AxB) → Valid World ψ) := by
  rintro ⟨ψ, hnot, _hTB⟩
  apply hnot
  intro hT
  exact False.elim (not_AxT hT)

/-- The second probe `∃ψ. AxT ⟶ ⊨ᵈ ψ` (Nitpick `satisfy`) is provable outright:
any valid formula is a witness (and so is any formula, since `AxT` is false). -/
theorem exists_valid_under_AxT : ∃ ψ : Formula Atom, AxT → Valid World ψ :=
  ⟨top (), fun _ _ _ _ _ _ h => h⟩

/-- The same probe for arbitrary world and (nonempty) atom types. -/
theorem exists_valid_under_AxT_general {A : Type v} {Wd : Type u} (p : A) :
    ∃ ψ : Formula A, PML.Tests.Correspondence.Deep.AxTd (Atom := A) Wd →
      Valid Wd ψ :=
  ⟨top p, fun _ _ _ _ _ _ h => h⟩

/-- An atom occurring in a deep formula (deep formulas over an empty signature
do not exist). -/
def someAtom {A : Type v} : Formula A → A
  | .atom a => a
  | .neg φ => someAtom φ
  | .imp φ _ => someAtom φ
  | .box φ => someAtom φ

/-- The sixth probe has no witness for *any* world and atom types. If `World`
is empty every formula is valid; otherwise the global T schema is false. -/
theorem no_witness_for_sixth_probe_general {A : Type v} {Wd : Type u} :
    ¬ ∃ ψ : Formula A,
      ¬ (PML.Tests.Correspondence.Deep.AxTd (Atom := A) Wd → Valid Wd ψ) ∧
        (PML.Tests.Correspondence.Deep.AxBd (Atom := A) Wd → Valid Wd ψ) := by
  rintro ⟨ψ, hnot, _hB⟩
  apply hnot
  intro hT _W _R _V w _hw
  haveI : Nonempty Wd := ⟨w⟩
  exact absurd hT (PML.Tests.Correspondence.Deep.not_AxTd (someAtom ψ))

/-- The seventh probe has no witness for any world and atom types. -/
theorem no_witness_for_seventh_probe_general {A : Type v} {Wd : Type u} :
    ¬ ∃ ψ : Formula A,
      ¬ (PML.Tests.Correspondence.Deep.AxTd (Atom := A) Wd → Valid Wd ψ) ∧
        ((PML.Tests.Correspondence.Deep.AxTd (Atom := A) Wd ∧
            PML.Tests.Correspondence.Deep.AxBd (Atom := A) Wd) →
          Valid Wd ψ) := by
  rintro ⟨ψ, hnot, _hTB⟩
  apply hnot
  intro hT _W _R _V w _hw
  haveI : Nonempty Wd := ⟨w⟩
  exact absurd hT (PML.Tests.Correspondence.Deep.not_AxTd (someAtom ψ))

end SatisfiabilityExperiments

end PML.Tests.FaithfulnessTests
