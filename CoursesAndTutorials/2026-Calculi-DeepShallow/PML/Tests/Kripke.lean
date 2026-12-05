-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Semantics

/-!
# The predicate-level modal operators

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`.

The bounded box and diamond as operators on world predicates, together with
the two notions of validity on a fixed frame.  No embedding is involved: this
is the layer in which the ten CADE test formulas and the frame conditions that
validate them are stated, and to which the three embeddings are related by
`PML.Tests.SemanticBridge`.
-/

namespace PML.Kripke

universe u

/-- Predicate-level necessity, bounded by the admissible-world predicate `W`. -/
abbrev Box (W : Universe World) (R : Relation World)
    (φ : World → Prop) (w : World) : Prop :=
  ∀ v, W v → R w v → φ v

/-- Predicate-level possibility.  This existential presentation is classically
identical to the dual definition used by all three embeddings. -/
def Dia (W : Universe World) (R : Relation World)
    (φ : World → Prop) (w : World) : Prop :=
  ∃ v, W v ∧ R w v ∧ φ v

/-- Validity in one bounded Kripke frame.  The relation is carried only to fix
the world type; it does not occur in the statement. -/
def ValidOn (W : Universe World) (_R : Relation World)
    (φ : World → Prop) : Prop :=
  ∀ w, W w → φ w

/-- Validity on the full carrier of a fixed frame, with the relation again
only fixing the world type. -/
def Valid (_R : Relation World) (φ : World → Prop) : Prop :=
  ∀ w, φ w

/-! ## The ten test formulas at the predicate level -/

namespace FormulaSuite

variable (W : Universe World) (R : Relation World)

/-- `◇◇φ → ◇φ`. -/
def F1 (φ : World → Prop) (w : World) : Prop :=
  Dia W R (Dia W R φ) w → Dia W R φ w

/-- `◇□φ → □◇φ`. -/
def F2 (φ : World → Prop) (w : World) : Prop :=
  Dia W R (Box W R φ) w → Box W R (Dia W R φ) w

/-- `◇□φ → □φ`. -/
def F3 (φ : World → Prop) (w : World) : Prop :=
  Dia W R (Box W R φ) w → Box W R φ w

/-- `□◇□◇φ → □◇φ`. -/
def F4 (φ : World → Prop) (w : World) : Prop :=
  Box W R (Dia W R (Box W R (Dia W R φ))) w →
    Box W R (Dia W R φ) w

/-- `◇(φ ∧ ◇ψ) → (◇φ ∧ ◇ψ)`. -/
def F5 (φ ψ : World → Prop) (w : World) : Prop :=
  Dia W R (fun x => φ x ∧ Dia W R ψ x) w →
    Dia W R φ w ∧ Dia W R ψ w

/-- `(□(φ → ψ) ∧ ◇□¬ψ) → ¬◇ψ`. -/
def F6 (φ ψ : World → Prop) (w : World) : Prop :=
  (Box W R (fun x => φ x → ψ x) w ∧
      Dia W R (Box W R (fun x => ¬ ψ x)) w) →
    ¬ Dia W R ψ w

/-- `◇φ → □(φ ∨ ◇φ)`. -/
def F7 (φ : World → Prop) (w : World) : Prop :=
  Dia W R φ w → Box W R (fun x => φ x ∨ Dia W R φ x) w

/-- `◇□φ → (φ ∨ ◇φ)`. -/
def F8 (φ : World → Prop) (w : World) : Prop :=
  Dia W R (Box W R φ) w → φ w ∨ Dia W R φ w

/-- `(□◇φ ∧ □◇¬φ) → ◇◇φ`. -/
def F9 (φ : World → Prop) (w : World) : Prop :=
  (Box W R (Dia W R φ) w ∧
      Box W R (Dia W R (fun x => ¬ φ x)) w) →
    Dia W R (Dia W R φ) w

/-- `(□(φ → □ψ) ∧ □◇¬ψ) → ¬□ψ`. -/
def F10 (φ ψ : World → Prop) (w : World) : Prop :=
  (Box W R (fun x => φ x → Box W R ψ x) w ∧
      Box W R (Dia W R (fun x => ¬ ψ x)) w) →
    ¬ Box W R ψ w

end FormulaSuite

open FormulaSuite

variable {World : Type u} {W : Universe World} {R : Relation World}

/-! ## Frame conditions that validate the test formulas -/

/-- F1 is valid on transitive frames (K4). -/
theorem f1_of_transitive (htrans : Transitive R)
    (φ : World → Prop) (w : World) (_hw : W w) : F1 W R φ w := by
  rintro ⟨v, hvW, hwv, u, huW, hvu, hφu⟩
  exact ⟨u, huW, htrans hwv hvu, hφu⟩

/-- F2 is valid on symmetric frames (KB). -/
theorem f2_of_symmetric (hsym : Symmetric R)
    (φ : World → Prop) (w : World) (hw : W w) : F2 W R φ w := by
  rintro ⟨v, hvW, hwv, hvBox⟩ u huW hwu
  have hvw : R v w := hsym hwv
  have hφw : φ w := hvBox w hw hvw
  exact ⟨w, hw, hsym hwu, hφw⟩

/-- F3 is valid on symmetric and transitive frames (KB4). -/
theorem f3_of_symmetric_transitive (hsym : Symmetric R) (htrans : Transitive R)
    (φ : World → Prop) (w : World) (_hw : W w) : F3 W R φ w := by
  rintro ⟨v, hvW, hwv, hvBox⟩ u huW hwu
  exact hvBox u huW (htrans (hsym hwv) hwu)

/-- F3 is also valid on Euclidean frames (K5): two successors of a world see
each other. -/
theorem f3_of_euclidean (heucl : Euclidean R)
    (φ : World → Prop) (w : World) (_hw : W w) : F3 W R φ w := by
  rintro ⟨v, hvW, hwv, hvBox⟩ u huW hwu
  exact hvBox u huW (heucl hwv hwu)

/-- F4 is valid on symmetric frames. -/
theorem f4_of_symmetric (hsym : Symmetric R)
    (φ : World → Prop) (w : World) (_hw : W w) : F4 W R φ w := by
  intro h u huW hwu
  rcases h u huW hwu with ⟨x, hxW, hux, hxBox⟩
  exact hxBox u huW (hsym hux)

/-- F4 is also valid on transitive frames. -/
theorem f4_of_transitive (htrans : Transitive R)
    (φ : World → Prop) (w : World) (_hw : W w) : F4 W R φ w := by
  intro h u huW hwu
  rcases h u huW hwu with ⟨x, hxW, hux, hxBox⟩
  have hwx : R w x := htrans hwu hux
  rcases h x hxW hwx with ⟨y, hyW, hxy, hyBox⟩
  have hDiaY : Dia W R φ y := hxBox y hyW hxy
  rcases hDiaY with ⟨z, hzW, hyz, hφz⟩
  exact ⟨z, hzW, htrans hux (htrans hxy hyz), hφz⟩

/-- F5 is valid on transitive frames. -/
theorem f5_of_transitive (htrans : Transitive R)
    (φ ψ : World → Prop) (w : World) (_hw : W w) : F5 W R φ ψ w := by
  rintro ⟨v, hvW, hwv, hφv, u, huW, hvu, hψu⟩
  exact ⟨⟨v, hvW, hwv, hφv⟩, ⟨u, huW, htrans hwv hvu, hψu⟩⟩

/-- F6 is valid on symmetric and transitive frames. -/
theorem f6_of_symmetric_transitive (hsym : Symmetric R) (htrans : Transitive R)
    (φ ψ : World → Prop) (w : World) (_hw : W w) : F6 W R φ ψ w := by
  rintro ⟨_hImp, v, hvW, hwv, hvNot⟩ ⟨u, huW, hwu, hψu⟩
  exact hvNot u huW (htrans (hsym hwv) hwu) hψu

/-- F7 is valid on symmetric and transitive frames. -/
theorem f7_of_symmetric_transitive (hsym : Symmetric R) (htrans : Transitive R)
    (φ : World → Prop) (w : World) (_hw : W w) : F7 W R φ w := by
  rintro ⟨v, hvW, hwv, hφv⟩ u huW hwu
  exact Or.inr ⟨v, hvW, htrans (hsym hwu) hwv, hφv⟩

/-- F8 is valid on reflexive frames. -/
theorem f8_of_reflexive (hrefl : Reflexive R)
    (φ : World → Prop) (w : World) (_hw : W w) : F8 W R φ w := by
  rintro ⟨v, hvW, hwv, hvBox⟩
  exact Or.inr ⟨v, hvW, hwv, hvBox v hvW (hrefl v)⟩

/-- F8 is also valid on symmetric frames. -/
theorem f8_of_symmetric (hsym : Symmetric R)
    (φ : World → Prop) (w : World) (hw : W w) : F8 W R φ w := by
  rintro ⟨v, hvW, hwv, hvBox⟩
  exact Or.inl (hvBox w hw (hsym hwv))

/-- F9 is valid on reflexive frames. -/
theorem f9_of_reflexive (hrefl : Reflexive R)
    (φ : World → Prop) (w : World) (hw : W w) : F9 W R φ w := by
  rintro ⟨hBoxDia, _hBoxDiaNeg⟩
  exact ⟨w, hw, hrefl w, hBoxDia w hw (hrefl w)⟩

/-- F10 is valid on reflexive frames. -/
theorem f10_of_reflexive (hrefl : Reflexive R)
    (φ ψ : World → Prop) (w : World) (hw : W w) : F10 W R φ ψ w := by
  rintro ⟨_hImp, hBoxDiaNeg⟩ hBoxPsi
  rcases hBoxDiaNeg w hw (hrefl w) with ⟨v, hvW, hwv, hnψv⟩
  exact hnψv (hBoxPsi v hvW hwv)

/-! ## Further predicate-level theorems -/

/-- Normal modal distribution for possibility. -/
theorem k_diamond {φ ψ : World → Prop} {w : World}
    (hBox : Box W R (fun x => φ x → ψ x) w)
    (hDia : Dia W R φ w) : Dia W R ψ w := by
  rcases hDia with ⟨v, hvW, hwv, hφv⟩
  exact ⟨v, hvW, hwv, hBox v hvW hwv hφv⟩

/-- Sider's example 6.10: `□p → (◇q → ◇(p ∧ q))`. -/
theorem sider_6_10 {p q : World → Prop} {w : World}
    (hBoxP : Box W R p w) (hDiaQ : Dia W R q w) :
    Dia W R (fun x => p x ∧ q x) w := by
  rcases hDiaQ with ⟨v, hvW, hwv, hqv⟩
  exact ⟨v, hvW, hwv, hBoxP v hvW hwv, hqv⟩

/-- Boxed implication is compositionally transitive in every K-frame. -/
theorem boxed_implication_transitive
    {φ ψ γ : World → Prop} {w : World}
    (h₁ : Box W R (fun x => φ x → ψ x) w)
    (h₂ : Box W R (fun x => ψ x → γ x) w) :
    Box W R (fun x => φ x → γ x) w := by
  intro v hvW hwv hφv
  exact h₂ v hvW hwv (h₁ v hvW hwv hφv)

/-- On symmetric and transitive frames, boxed propositions are linearly
comparable at every world. This is the `K4B` test from the source theories. -/
theorem box_linearity_of_symmetric_transitive
    (hsym : Symmetric R) (htrans : Transitive R)
    (φ ψ : World → Prop) (w : World) (_hw : W w) :
    Box W R (fun x => Box W R φ x → Box W R ψ x) w ∨
      Box W R (fun x => Box W R ψ x → Box W R φ x) w := by
  classical
  have box_equiv (χ : World → Prop) (v : World) (hv : W v) (hwv : R w v) :
      Box W R χ v ↔ Box W R χ w := by
    constructor
    · intro hvBox u hu hwu
      exact hvBox u hu (htrans (hsym hwv) hwu)
    · intro hwBox u hu hvu
      exact hwBox u hu (htrans hwv hvu)
  by_cases hφw : Box W R φ w
  · by_cases hψw : Box W R ψ w
    · exact Or.inl (by
        intro v hv hwv _hvφ
        exact (box_equiv ψ v hv hwv).mpr hψw)
    · exact Or.inr (by
        intro v hv hwv hvψ
        exact False.elim (hψw ((box_equiv ψ v hv hwv).mp hvψ)))
  · exact Or.inl (by
      intro v hv hwv hvφ
      exact False.elim (hφw ((box_equiv φ v hv hwv).mp hvφ)))

end PML.Kripke
