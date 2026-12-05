-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Faithfulness
import PML.Tests.Basic
import PML.Tests.Countermodels

/-!
The four test formulas of the source theory `PMLinHOL_joint_tests.thy`, stated
at the predicate level and in each of the three embeddings, together with the
modal cube in the three embeddings and the refutations the source leaves to a
model finder: its global schemata are false, its `S4` definitions axiomatize
KB4, and its reverse fixed-model S5 transfer fails.

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`.
-/

namespace PML.Tests.Joint

universe u v

open PML
open PML.Kripke

/-- Validity of a predicate-level formula throughout every frame in a class. -/
def ValidOnClass (C : Relation World → Prop) (φ : Relation World → World → Prop) : Prop :=
  ∀ (R : Relation World) (w : World), C R → φ R w

/-! ## The four formulas of the source joint tests, predicate level -/

namespace Predicate

variable {World : Type u} {R : Relation World}

/-- Joint-test F1: composition of boxed implications. -/
def F1 (W : Universe World) (R : Relation World)
    (φ ψ γ : World → Prop) (w : World) : Prop :=
  (Box W R (fun x => φ x → ψ x) w ∧
      Box W R (fun x => ψ x → γ x) w) →
    Box W R (fun x => φ x → γ x) w

/-- Joint-test F2 (the B principle already used in the F1--F10 suite). -/
def F2 (W : Universe World) (R : Relation World)
    (φ : World → Prop) (w : World) : Prop :=
  Dia W R (Box W R φ) w → Box W R (Dia W R φ) w

/-- Joint-test F3. It is invalid even on S5 frames. -/
def F3 (W : Universe World) (R : Relation World)
    (φ : World → Prop) (w : World) : Prop :=
  Box W R (Dia W R φ) w → Dia W R (Box W R φ) w

/-- Joint-test F4. -/
def F4 (W : Universe World) (R : Relation World)
    (φ : World → Prop) (w : World) : Prop :=
  Dia W R φ w → Dia W R (Dia W R φ) w

theorem F1_valid (W : Universe World) (R : Relation World)
    (φ ψ γ : World → Prop) (w : World) : F1 W R φ ψ γ w := by
  rintro ⟨h₁, h₂⟩
  exact PML.Kripke.boxed_implication_transitive h₁ h₂

theorem F2_of_symmetric (hsym : Symmetric R)
    (W : Universe World) (φ : World → Prop) (w : World) (hw : W w) :
    F2 W R φ w :=
  PML.Kripke.f2_of_symmetric hsym φ w hw

theorem F4_of_reflexive (hrefl : Reflexive R)
    (W : Universe World) (φ : World → Prop) (w : World) (_hw : W w) :
    F4 W R φ w := by
  rintro ⟨v, hvW, hwv, hφv⟩
  exact ⟨v, hvW, hwv, v, hvW, hrefl v, hφv⟩

/-- KB4 also proves F4, even though neither KB nor K4 proves it separately. -/
theorem F4_of_symmetric_transitive (hsym : Symmetric R) (htrans : Transitive R)
    (W : Universe World) (φ : World → Prop) (w : World) (_hw : W w) :
    F4 W R φ w := by
  rintro ⟨v, hvW, hwv, hφv⟩
  have hvv : R v v := htrans (hsym hwv) hwv
  exact ⟨v, hvW, hwv, v, hvW, hvv, hφv⟩

end Predicate

/-! ## The four formulas of the source joint tests, deep -/

namespace Deep

open PML.Deep
open PML.Deep.Formula

variable {Atom : Type v} {World : Type u}

/-- Deep versions of the four formulas in `PMLinHOL_joint_tests.thy`. -/
def F1 (φ ψ γ : Formula Atom) : Formula Atom :=
  imp (conj (box (imp φ ψ)) (box (imp ψ γ))) (box (imp φ γ))

def F2 (φ : Formula Atom) : Formula Atom :=
  imp (diamond (box φ)) (box (diamond φ))

def F3 (φ : Formula Atom) : Formula Atom :=
  imp (box (diamond φ)) (diamond (box φ))

def F4 (φ : Formula Atom) : Formula Atom :=
  imp (diamond φ) (diamond (diamond φ))

theorem F1_K (φ ψ γ : Formula Atom) : Valid World (F1 φ ψ γ) := by
  classical
  intro W R V w hw hconj
  have hs := (PML.ModalSimp.Deep.eval_conj W R V w
    (box (imp φ ψ)) (box (imp ψ γ))).mp hconj
  exact PML.Kripke.boxed_implication_transitive hs.1 hs.2

theorem F2_KB (hsym : Symmetric R) (φ : Formula Atom)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w) :
    eval W R V w (F2 φ) :=
  PML.Tests.FormulaSuite.Deep.f2_of_symmetric W R V w hsym φ hw

theorem F4_KT (hrefl : Reflexive R) (φ : Formula Atom)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w) :
    eval W R V w (F4 φ) := by
  classical
  simpa [F4, eval, Predicate.F4, PML.Kripke.Box] using
    (Predicate.F4_of_reflexive (R := R) hrefl W
      (fun x => eval W R V x φ) w hw)

theorem F4_KB4 (hsym : Symmetric R) (htrans : Transitive R)
    (φ : Formula Atom) (W : Universe World) (V : Valuation Atom World)
    (w : World) (hw : W w) : eval W R V w (F4 φ) := by
  classical
  simpa [F4, eval, Predicate.F4, PML.Kripke.Box] using
    (Predicate.F4_of_symmetric_transitive (R := R) hsym htrans W
      (fun x => eval W R V x φ) w hw)

/-- S5 validity for a deeply embedded formula. -/
def S5Valid (φ : Formula Atom) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), W w → PML.Tests.Correspondence.S5 R → eval W R V w φ

end Deep

namespace Maximal

open PML.MaximalShallow

variable {Atom : Type v} {World : Type u}

def F1 (φ ψ γ : Formula Atom World) : Formula Atom World :=
  imp (conj (box (imp φ ψ)) (box (imp ψ γ))) (box (imp φ γ))

def F2 (φ : Formula Atom World) : Formula Atom World :=
  imp (diamond (box φ)) (box (diamond φ))

def F3 (φ : Formula Atom World) : Formula Atom World :=
  imp (box (diamond φ)) (diamond (box φ))

def F4 (φ : Formula Atom World) : Formula Atom World :=
  imp (diamond φ) (diamond (diamond φ))

theorem F1_K (φ ψ γ : Formula Atom World) : Valid (F1 φ ψ γ) := by
  classical
  intro W R V w hw hconj
  have hs := (PML.ModalSimp.Maximal.holds_conj W R V w
    (box (imp φ ψ)) (box (imp ψ γ))).mp hconj
  exact PML.Kripke.boxed_implication_transitive hs.1 hs.2

theorem F2_KB (hsym : Symmetric R) (φ : Formula Atom World)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w) :
    F2 φ W R V w :=
  PML.Tests.FormulaSuite.Maximal.f2_of_symmetric W R V w hsym φ hw

theorem F4_KT (hrefl : Reflexive R) (φ : Formula Atom World)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w) :
    F4 φ W R V w := by
  classical
  simpa [F4, imp, box, Predicate.F4, PML.Kripke.Box] using
    (Predicate.F4_of_reflexive (R := R) hrefl W
      (fun x => φ W R V x) w hw)

theorem F4_KB4 (hsym : Symmetric R) (htrans : Transitive R)
    (φ : Formula Atom World) (W : Universe World) (V : Valuation Atom World)
    (w : World) (hw : W w) : F4 φ W R V w := by
  classical
  simpa [F4, imp, box, Predicate.F4, PML.Kripke.Box] using
    (Predicate.F4_of_symmetric_transitive (R := R) hsym htrans W
      (fun x => φ W R V x) w hw)

def S5Valid (φ : Formula Atom World) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), W w → PML.Tests.Correspondence.S5 R → φ W R V w

end Maximal

namespace Minimal

open PML.MinimalShallow

variable {World : Type u}

/-- The joint test formulas in the minimal shallow embedding: `(□(φ → ψ) ∧
□(ψ → γ)) → □(φ → γ)`. -/
def F1 (R : Relation World) (φ ψ γ : Formula World) : Formula World :=
  imp (conj (box R (imp φ ψ)) (box R (imp ψ γ))) (box R (imp φ γ))

/-- `◇□φ → □◇φ`. -/
def F2 (R : Relation World) (φ : Formula World) : Formula World :=
  imp (diamond R (box R φ)) (box R (diamond R φ))

def F3 (R : Relation World) (φ : Formula World) : Formula World :=
  imp (box R (diamond R φ)) (diamond R (box R φ))

def F4 (R : Relation World) (φ : Formula World) : Formula World :=
  imp (diamond R φ) (diamond R (diamond R φ))

theorem F1_K (R : Relation World) (φ ψ γ : Formula World) :
    Valid (F1 R φ ψ γ) := by
  classical
  intro w hconj
  have hs := (PML.ModalSimp.Minimal.holds_conj w
    (box R (imp φ ψ)) (box R (imp ψ γ))).mp hconj
  intro x hwx hφx
  exact hs.2 x hwx (hs.1 x hwx hφx)

theorem F2_KB (R : Relation World) (hsym : Symmetric R) (φ : Formula World) :
    Valid (F2 R φ) := by
  intro w
  exact PML.Tests.FormulaSuite.Minimal.f2_of_symmetric R w hsym φ

theorem F4_KT (R : Relation World) (hrefl : Reflexive R) (φ : Formula World) :
    Valid (F4 R φ) := by
  classical
  intro w hd
  have hd' := (PML.Tests.SemanticBridge.Minimal.holds_diamond R w φ).mp hd
  rcases hd' with ⟨v, _hvW, hwv, hφv⟩
  apply (PML.Tests.SemanticBridge.Minimal.holds_diamond R w (diamond R φ)).mpr
  exact ⟨v, True.intro, hwv,
    (PML.Tests.SemanticBridge.Minimal.holds_diamond R v φ).mpr
      ⟨v, True.intro, hrefl v, hφv⟩⟩

theorem F4_KB4 (R : Relation World) (hsym : Symmetric R) (htrans : Transitive R)
    (φ : Formula World) : Valid (F4 R φ) := by
  classical
  intro w hd
  have hd' := (PML.Tests.SemanticBridge.Minimal.holds_diamond R w φ).mp hd
  rcases hd' with ⟨v, _hvW, hwv, hφv⟩
  have hvv : R v v := htrans (hsym hwv) hwv
  apply (PML.Tests.SemanticBridge.Minimal.holds_diamond R w (diamond R φ)).mpr
  exact ⟨v, True.intro, hwv,
    (PML.Tests.SemanticBridge.Minimal.holds_diamond R v φ).mpr
      ⟨v, True.intro, hvv, hφv⟩⟩

/-- The source's minimal S5 validity keeps `R` and `V` fixed. -/
def S5Valid (R : Relation World) (φ : Formula World) : Prop :=
  PML.Tests.Correspondence.S5 R → Valid φ

end Minimal

/-! ## S5 validity in the three embeddings -/

section FaithfulnessAcrossS5

variable {Atom : Type v} {World : Type u}

/-- Deep and maximal-shallow S5 validity are equivalent. -/
theorem deepS5_iff_maxS5 (φ : PML.Deep.Formula Atom) :
    Deep.S5Valid (World := World) φ ↔
      Maximal.S5Valid (PML.Translation.toMax World φ) := by
  constructor
  · intro h W R V w hw hS5
    exact (PML.Faithfulness.deep_max_pointwise φ W R V w).mp
      (h W R V w hw hS5)
  · intro h W R V w hw hS5
    exact (PML.Faithfulness.deep_max_pointwise φ W R V w).mpr
      (h W R V w hw hS5)

/-- Deep S5 validity implies validity of the minimal translation in every
fixed S5 model. This is the valid one-way statement in the source. -/
theorem deepS5_to_minS5 (φ : PML.Deep.Formula Atom)
    (R : Relation World) (V : Valuation Atom World) :
    Deep.S5Valid (World := World) φ →
      Minimal.S5Valid R (PML.Translation.toMin R V φ) := by
  intro h hS5 w
  exact (PML.Faithfulness.deep_min_pointwise R V φ w).mp
    (h (fullUniverse World) R V w True.intro hS5)

end FaithfulnessAcrossS5

/-! ## The modal cube in the three embeddings -/

namespace Cube

/-- Combined modal-cube schemas for the minimal embedding. -/
def MinimalKTB (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Minimal.AxTm R ∧
    PML.Tests.Correspondence.Minimal.AxBm R

def MinimalS4 (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Minimal.AxTm R ∧
    PML.Tests.Correspondence.Minimal.Ax4m R

def MinimalKB4 (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Minimal.AxBm R ∧
    PML.Tests.Correspondence.Minimal.Ax4m R

def MinimalS5 (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Minimal.AxTm R ∧
    PML.Tests.Correspondence.Minimal.AxBm R ∧
    PML.Tests.Correspondence.Minimal.Ax4m R

theorem minimalKTB_iff (R : Relation World) :
    MinimalKTB R ↔ PML.Tests.Correspondence.KTB R := by
  constructor
  · rintro ⟨hT, hB⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cM R).mpr hT,
      (PML.Tests.Correspondence.Minimal.cB R).mpr hB⟩
  · rintro ⟨hr, hs⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cM R).mp hr,
      (PML.Tests.Correspondence.Minimal.cB R).mp hs⟩

theorem minimalS4_iff (R : Relation World) :
    MinimalS4 R ↔ PML.Tests.Correspondence.S4 R := by
  constructor
  · rintro ⟨hT, h4⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cM R).mpr hT,
      (PML.Tests.Correspondence.Minimal.c4 R).mpr h4⟩
  · rintro ⟨hr, ht⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cM R).mp hr,
      (PML.Tests.Correspondence.Minimal.c4 R).mp ht⟩

theorem minimalKB4_iff (R : Relation World) :
    MinimalKB4 R ↔ PML.Tests.Correspondence.KB4 R := by
  constructor
  · rintro ⟨hB, h4⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cB R).mpr hB,
      (PML.Tests.Correspondence.Minimal.c4 R).mpr h4⟩
  · rintro ⟨hs, ht⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cB R).mp hs,
      (PML.Tests.Correspondence.Minimal.c4 R).mp ht⟩

theorem minimalS5_iff (R : Relation World) :
    MinimalS5 R ↔ PML.Tests.Correspondence.S5 R := by
  constructor
  · rintro ⟨hT, hB, h4⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cM R).mpr hT,
      (PML.Tests.Correspondence.Minimal.cB R).mpr hB,
      (PML.Tests.Correspondence.Minimal.c4 R).mpr h4⟩
  · rintro ⟨hr, hs, ht⟩
    exact ⟨(PML.Tests.Correspondence.Minimal.cM R).mp hr,
      (PML.Tests.Correspondence.Minimal.cB R).mp hs,
      (PML.Tests.Correspondence.Minimal.c4 R).mp ht⟩

/-- Combined modal-cube schemas for the maximal embedding, built from the
*fixed-frame* notions `AxTsOn`/`AxBsOn`/`Ax4sOn` (quantifying over `W` and `V`
only).  The source abbreviations `KTBs`, `S4s`, … of `PMLinHOL_joint_tests.thy`
use the global notions `AxTs`, … instead, which are false; see
`GlobalSource` below. -/
def MaximalKTB {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Maximal.AxTsOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Maximal.AxBsOn (Atom := Atom) R

def MaximalS4 {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Maximal.AxTsOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Maximal.Ax4sOn (Atom := Atom) R

def MaximalKB4 {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Maximal.AxBsOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Maximal.Ax4sOn (Atom := Atom) R

def MaximalS5 {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Maximal.AxTsOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Maximal.AxBsOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Maximal.Ax4sOn (Atom := Atom) R

/-- `MaximalKTB` is the frame class `PML.Tests.Correspondence.KTB`. The
correspondences are used from right to left, since their left-hand sides do not
fix the atom type. -/
theorem maximalKTB_iff {Atom : Type v} (R : Relation World) :
    MaximalKTB (Atom := Atom) R ↔ PML.Tests.Correspondence.KTB R := by
  constructor
  · rintro ⟨hT, hB⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cM (Atom := Atom) R).mpr hT,
      (PML.Tests.Correspondence.Maximal.cB (Atom := Atom) R).mpr hB⟩
  · rintro ⟨hr, hs⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cM (Atom := Atom) R).mp hr,
      (PML.Tests.Correspondence.Maximal.cB (Atom := Atom) R).mp hs⟩

theorem maximalS4_iff {Atom : Type v} (R : Relation World) :
    MaximalS4 (Atom := Atom) R ↔ PML.Tests.Correspondence.S4 R := by
  constructor
  · rintro ⟨hT, h4⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cM (Atom := Atom) R).mpr hT,
      (PML.Tests.Correspondence.Maximal.c4 (Atom := Atom) R).mpr h4⟩
  · rintro ⟨hr, ht⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cM (Atom := Atom) R).mp hr,
      (PML.Tests.Correspondence.Maximal.c4 (Atom := Atom) R).mp ht⟩

theorem maximalKB4_iff {Atom : Type v} (R : Relation World) :
    MaximalKB4 (Atom := Atom) R ↔ PML.Tests.Correspondence.KB4 R := by
  constructor
  · rintro ⟨hB, h4⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cB (Atom := Atom) R).mpr hB,
      (PML.Tests.Correspondence.Maximal.c4 (Atom := Atom) R).mpr h4⟩
  · rintro ⟨hs, ht⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cB (Atom := Atom) R).mp hs,
      (PML.Tests.Correspondence.Maximal.c4 (Atom := Atom) R).mp ht⟩

theorem maximalS5_iff {Atom : Type v} (R : Relation World) :
    MaximalS5 (Atom := Atom) R ↔ PML.Tests.Correspondence.S5 R := by
  constructor
  · rintro ⟨hT, hB, h4⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cM (Atom := Atom) R).mpr hT,
      (PML.Tests.Correspondence.Maximal.cB (Atom := Atom) R).mpr hB,
      (PML.Tests.Correspondence.Maximal.c4 (Atom := Atom) R).mpr h4⟩
  · rintro ⟨hr, hs, ht⟩
    exact ⟨(PML.Tests.Correspondence.Maximal.cM (Atom := Atom) R).mp hr,
      (PML.Tests.Correspondence.Maximal.cB (Atom := Atom) R).mp hs,
      (PML.Tests.Correspondence.Maximal.c4 (Atom := Atom) R).mp ht⟩

/-- Combined modal-cube schemas for the deep embedding, built from the
*fixed-frame* notions `AxTdOn`/`AxBdOn`/`Ax4dOn` (quantifying over `W` and `V`
only). Reverse directions use one atom, matching HOL's nonempty type
semantics.  The source abbreviations `KTBd`, `S4d`, … of
`PMLinHOL_joint_tests.thy` use the global notions `AxTd`, … instead, which are
false; see `GlobalSource` below. -/
def DeepKTB {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Deep.AxTdOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Deep.AxBdOn (Atom := Atom) R

def DeepS4 {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Deep.AxTdOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Deep.Ax4dOn (Atom := Atom) R

def DeepKB4 {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Deep.AxBdOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Deep.Ax4dOn (Atom := Atom) R

def DeepS5 {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Deep.AxTdOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Deep.AxBdOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Deep.Ax4dOn (Atom := Atom) R

theorem deepKTB_iff {Atom : Type v} (p : Atom) (R : Relation World) :
    DeepKTB (Atom := Atom) R ↔ PML.Tests.Correspondence.KTB R := by
  constructor
  · rintro ⟨hT, hB⟩
    exact ⟨PML.Tests.Correspondence.Deep.cM_reverse p R hT,
      PML.Tests.Correspondence.Deep.cB_reverse p R hB⟩
  · rintro ⟨hr, hs⟩
    exact ⟨PML.Tests.Correspondence.Deep.cM_forward R hr,
      PML.Tests.Correspondence.Deep.cB_forward R hs⟩

theorem deepS4_iff {Atom : Type v} (p : Atom) (R : Relation World) :
    DeepS4 (Atom := Atom) R ↔ PML.Tests.Correspondence.S4 R := by
  constructor
  · rintro ⟨hT, h4⟩
    exact ⟨PML.Tests.Correspondence.Deep.cM_reverse p R hT,
      PML.Tests.Correspondence.Deep.c4_reverse p R h4⟩
  · rintro ⟨hr, ht⟩
    exact ⟨PML.Tests.Correspondence.Deep.cM_forward R hr,
      PML.Tests.Correspondence.Deep.c4_forward R ht⟩

theorem deepKB4_iff {Atom : Type v} (p : Atom) (R : Relation World) :
    DeepKB4 (Atom := Atom) R ↔ PML.Tests.Correspondence.KB4 R := by
  constructor
  · rintro ⟨hB, h4⟩
    exact ⟨PML.Tests.Correspondence.Deep.cB_reverse p R hB,
      PML.Tests.Correspondence.Deep.c4_reverse p R h4⟩
  · rintro ⟨hs, ht⟩
    exact ⟨PML.Tests.Correspondence.Deep.cB_forward R hs,
      PML.Tests.Correspondence.Deep.c4_forward R ht⟩

theorem deepS5_iff {Atom : Type v} (p : Atom) (R : Relation World) :
    DeepS5 (Atom := Atom) R ↔ PML.Tests.Correspondence.S5 R := by
  constructor
  · rintro ⟨hT, hB, h4⟩
    exact ⟨PML.Tests.Correspondence.Deep.cM_reverse p R hT,
      PML.Tests.Correspondence.Deep.cB_reverse p R hB,
      PML.Tests.Correspondence.Deep.c4_reverse p R h4⟩
  · rintro ⟨hr, hs, ht⟩
    exact ⟨PML.Tests.Correspondence.Deep.cM_forward R hr,
      PML.Tests.Correspondence.Deep.cB_forward R hs,
      PML.Tests.Correspondence.Deep.c4_forward R ht⟩

end Cube

/-! ## The S4 typo of the source joint tests -/

namespace SourceS4Typo

/-- In `PMLinHOL_joint_tests.thy`, the object-level definitions named `S4d`,
`S4s`, and `S4m` accidentally combine B and 4, not T and 4. These definitions
make that source-level choice explicit. -/
def MinimalSchema (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Minimal.AxBm R ∧
    PML.Tests.Correspondence.Minimal.Ax4m R

theorem minimalSchema_iff_KB4 (R : Relation World) :
    MinimalSchema R ↔ PML.Tests.Correspondence.KB4 R :=
  PML.Tests.Joint.Cube.minimalKB4_iff R

def MaximalSchema {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Maximal.AxBsOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Maximal.Ax4sOn (Atom := Atom) R

theorem maximalSchema_iff_KB4 {Atom : Type v} (R : Relation World) :
    MaximalSchema (Atom := Atom) R ↔ PML.Tests.Correspondence.KB4 R :=
  PML.Tests.Joint.Cube.maximalKB4_iff R

def DeepSchema {Atom : Type v} (R : Relation World) : Prop :=
  PML.Tests.Correspondence.Deep.AxBdOn (Atom := Atom) R ∧
    PML.Tests.Correspondence.Deep.Ax4dOn (Atom := Atom) R

theorem deepSchema_iff_KB4 {Atom : Type v} (p : Atom) (R : Relation World) :
    DeepSchema (Atom := Atom) R ↔ PML.Tests.Correspondence.KB4 R :=
  PML.Tests.Joint.Cube.deepKB4_iff p R

end SourceS4Typo

namespace GlobalSource

/-!
## The global schemata of the source joint tests are false

The source abbreviations `KTd ≡ AxTd`, `KBd ≡ AxBd`, `S5d ≡ AxTd ∧ AxBd ∧ Ax4d`
(and their maximal-shallow analogues) quantify over every accessibility
relation, because `⊨ᵈ`/`⊨ˢ` do.  They are therefore false, and every lemma of
`PMLinHOL_joint_tests.thy` of the form `assumes KTd shows …` is vacuous.  The
following facts make this explicit for the concrete two-world, one-atom
instance used by Nitpick.
-/

open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates

/-- Source `S5d` with the global schemata. -/
def S5d : Prop :=
  PML.Tests.Correspondence.Deep.AxTd (Atom := Unit) Two ∧
    PML.Tests.Correspondence.Deep.AxBd (Atom := Unit) Two ∧
    PML.Tests.Correspondence.Deep.Ax4d (Atom := Unit) Two

/-- Source `S5s` with the global schemata. -/
def S5s : Prop :=
  PML.Tests.Correspondence.Maximal.AxTs (Atom := Unit) (World := Two) ∧
    PML.Tests.Correspondence.Maximal.AxBs (Atom := Unit) (World := Two) ∧
    PML.Tests.Correspondence.Maximal.Ax4s (Atom := Unit) (World := Two)

/-- Source `F3d ≡ ∀φ. ⊨ᵈ □ᵈ◇ᵈφ ⊃ᵈ ◇ᵈ□ᵈφ`. -/
def F3d : Prop := ∀ φ : PML.Deep.Formula Unit, PML.Deep.Valid Two (Deep.F3 φ)

/-! Each of the three global deep schemata fails on the two-world frame, and
with it every conjunction of them that the source theory uses as a
hypothesis. -/

theorem not_KTd : ¬ PML.Tests.Correspondence.Deep.AxTd (Atom := Unit) Two :=
  PML.Tests.Correspondence.Deep.not_AxTd ()

theorem not_KBd : ¬ PML.Tests.Correspondence.Deep.AxBd (Atom := Unit) Two :=
  PML.Tests.Correspondence.Deep.not_AxBd () (a := Two.a) (b := Two.b) (by
    intro h; cases h)

theorem not_K4d : ¬ PML.Tests.Correspondence.Deep.Ax4d (Atom := Unit) Two :=
  PML.Tests.Correspondence.Deep.not_Ax4d () (a := Two.a) (b := Two.b) (by
    intro h; cases h)

theorem not_S5d : ¬ S5d := fun h => not_KTd h.1

theorem not_S5s : ¬ S5s :=
  fun h => PML.Tests.Correspondence.Maximal.not_AxTs (Atom := Unit)
    (World := Two) h.1

/-- `F3d` is false (S5 countermodel on the universal two-world frame) … -/
theorem not_F3d : ¬ F3d := by
  intro h
  apply PML.Tests.Countermodels.boxDiamond_to_diamondBox_fails_in_S5
  have := h (PML.Deep.Formula.atom ()) (fullUniverse Two) universalTwo
    (fun _ => onlyA2) Two.a True.intro
  simpa [Deep.F3, PML.Deep.eval, PML.Kripke.Box] using this

/-- … yet the source lemma `assumes S5d shows F3d` holds, vacuously. -/
theorem S5d_proves_F3d : S5d → F3d := fun h => absurd h not_S5d

end GlobalSource

/-! ## Joint counterexamples -/

namespace Counterexamples

open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates

/-- The reverse fixed-model S5 transfer in the source is false. A minimal
translation can be true in one fixed S5 model while the deep formula is not
valid in all S5 models. -/
theorem minS5_does_not_imply_deepS5 :
    ∃ (R : Relation One) (V : Valuation Unit One) (φ : PML.Deep.Formula Unit),
      Minimal.S5Valid R (PML.Translation.toMin R V φ) ∧
      ¬ Deep.S5Valid (World := One) φ := by
  refine ⟨loopOne, (fun _ _ => True), PML.Deep.Formula.atom (), ?_, ?_⟩
  · intro _hS5 x
    trivial
  · intro h
    have hS5 : PML.Tests.Correspondence.S5 loopOne := by
      refine ⟨loopOne_reflexive, ?_, ?_⟩
      · intro x y hxy
        trivial
      · intro x y z hxy hyz
        trivial
    exact h (fullUniverse One) loopOne (fun _ _ => False) One.w
      True.intro hS5

/-- Joint F3 fails even in S5. -/
theorem F3_fails_even_S5 :
    ¬ Predicate.F3 (fullUniverse Two) universalTwo onlyA2 Two.a :=
  PML.Tests.Countermodels.boxDiamond_to_diamondBox_fails_in_S5

/-- Joint F4 fails in K4. -/
theorem F4_fails_K4 :
    ¬ Predicate.F4 (fullUniverse Two) arrow onlyB2 Two.a :=
  PML.Tests.Countermodels.diamond_to_diamondDiamond_fails_in_K4

/-- Joint F4 also fails in KB. -/
theorem F4_fails_KB :
    ¬ Predicate.F4 (fullUniverse Two) twoCycle onlyB2 Two.a :=
  PML.Tests.Countermodels.diamond_to_diamondDiamond_fails_in_KB

end Counterexamples

end PML.Tests.Joint
