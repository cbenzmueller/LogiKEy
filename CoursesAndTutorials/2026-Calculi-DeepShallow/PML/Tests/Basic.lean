-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Correspondence
import PML.Tests.FormulaSuite
import PML.Tactics

/-!
Parallel Isabelle/HOL theory: none in `Calculi/`; this module ports released AFP test
theories of `Isabelle/FaithfulPMLinHOL/`, which the session leaves unchanged.
-/

namespace PML.Tests.Basic

universe u v

open PML

namespace Deep

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-! Precedence of the scoped notation agrees with the Isabelle sources
(`∨` 92 < `⊃` 93 < `∧` 95): implication binds tighter than disjunction. -/
example (φ ψ χ : Formula Atom) : (φ ∨ᵈ ψ ⟶ᵈ χ) = disj φ (imp ψ χ) := rfl
example (φ ψ χ : Formula Atom) : (φ ⟶ᵈ ψ ∨ᵈ χ) = disj (imp φ ψ) χ := rfl
example (φ ψ χ : Formula Atom) : (φ ⟶ᵈ ψ ∧ᵈ χ) = imp φ (conj ψ χ) := rfl
example (φ ψ χ : Formula Atom) : (φ ∧ᵈ ψ ∨ᵈ χ) = disj (conj φ ψ) χ := rfl
/-- The `.3` formula of `PMLinHOL_deep_tests.thy`, written as in the source. -/
example (φ ψ : Formula Atom) :
    (□ᵈ(□ᵈφ ⟶ᵈ □ᵈψ) ∨ᵈ □ᵈ(□ᵈψ ⟶ᵈ □ᵈφ)) =
      disj (box (imp (box φ) (box ψ))) (box (imp (box ψ) (box φ))) := rfl

 theorem H1 (φ ψ : Formula Atom) : Valid World (φ ⟶ᵈ (ψ ⟶ᵈ φ)) := by
  modal_grind

 theorem H2 (φ ψ γ : Formula Atom) :
    Valid World ((φ ⟶ᵈ (ψ ⟶ᵈ γ)) ⟶ᵈ ((φ ⟶ᵈ ψ) ⟶ᵈ (φ ⟶ᵈ γ))) := by
  modal_grind

 theorem H3 (φ ψ : Formula Atom) :
    Valid World ((¬ᵈ φ ⟶ᵈ ¬ᵈ ψ) ⟶ᵈ (ψ ⟶ᵈ φ)) := by
  modal_grind

 theorem MP {φ ψ : Formula Atom} (hφ : Valid World φ)
    (himp : Valid World (φ ⟶ᵈ ψ)) : Valid World ψ := by
  intro W R V w hw
  exact himp W R V w hw (hφ W R V w hw)

 theorem HCderived1 (φ : Formula Atom) : Valid World (φ ⟶ᵈ φ) := by
  modal_grind

 theorem HCderived1_hilbert (φ ψ : Formula Atom) : Valid World (imp φ φ) := by
  have h₁ : Valid World (imp φ (imp (imp ψ φ) φ)) := H1 φ (imp ψ φ)
  have h₂ : Valid World
      (imp (imp φ (imp (imp ψ φ) φ))
        (imp (imp φ (imp ψ φ)) (imp φ φ))) := H2 φ (imp ψ φ) φ
  have h₃ : Valid World (imp (imp φ (imp ψ φ)) (imp φ φ)) := MP h₁ h₂
  exact MP (H1 φ ψ) h₃

 theorem HCderived2 (φ ψ : Formula Atom) :
    Valid World (φ ⟶ᵈ (¬ᵈ φ ⟶ᵈ ψ)) := by
  modal_grind

 theorem HCderived3 (φ : Formula Atom) :
    Valid World ((¬ᵈ φ ⟶ᵈ φ) ⟶ᵈ φ) := by
  modal_grind

 theorem HCderived4 (φ ψ : Formula Atom) :
    Valid World ((φ ⟶ᵈ ψ) ⟶ᵈ (¬ᵈ ψ ⟶ᵈ ¬ᵈ φ)) := by
  modal_grind

 theorem Nec {φ : Formula Atom} (hφ : Valid World φ) :
    Valid World (□ᵈ φ) := by
  modal_grind

 theorem Dist (φ ψ : Formula Atom) :
    Valid World (□ᵈ (φ ⟶ᵈ ψ) ⟶ᵈ (□ᵈ φ ⟶ᵈ □ᵈ ψ)) := by
  modal_grind

 theorem K_Dia (φ ψ : Formula Atom) :
    Valid World (imp (box (imp φ ψ)) (imp (diamond φ) (diamond ψ))) := by
  classical
  intro W R V w hw hbox hdia
  have hdia' : PML.Kripke.Dia W R (fun x => eval W R V x φ) w :=
    (PML.Tests.SemanticBridge.Deep.eval_diamond W R V w φ).mp hdia
  have : PML.Kripke.Dia W R (fun x => eval W R V x ψ) w :=
    PML.Kripke.k_diamond (W := W) (R := R) hbox hdia'
  exact (PML.Tests.SemanticBridge.Deep.eval_diamond W R V w ψ).mpr this

 theorem Sider610 (p q : Formula Atom) :
    Valid World (imp (box p) (imp (diamond q) (diamond (conj p q)))) := by
  classical
  intro W R V w hw hp hq
  have hq' := (PML.Tests.SemanticBridge.Deep.eval_diamond W R V w q).mp hq
  have h := PML.Kripke.sider_6_10 (W := W) (R := R)
    (p := fun x => eval W R V x p) (q := fun x => eval W R V x q) hp hq'
  exact (PML.Tests.SemanticBridge.Deep.eval_diamond W R V w (conj p q)).mpr (by
    simpa using h)

 /-- The same Sider 6.10 principle, factored through necessitation,
distribution, and the diamond form of K as in the interactive Isabelle proof. -/
 theorem Sider610_hilbert (p q : Formula Atom) :
    Valid World (imp (box p) (imp (diamond q) (diamond (conj p q)))) := by
  have h₁ : Valid World (imp p (imp q (conj p q))) := by
    intro W R V w hw hp hq
    exact (PML.ModalSimp.Deep.eval_conj W R V w p q).mpr ⟨hp, hq⟩
  have h₂ : Valid World (box (imp p (imp q (conj p q)))) := Nec h₁
  have h₃ : Valid World (imp (box p) (box (imp q (conj p q)))) := by
    exact MP h₂ (Dist p (imp q (conj p q)))
  have h₄ : Valid World
      (imp (box (imp q (conj p q))) (imp (diamond q) (diamond (conj p q)))) :=
    K_Dia q (conj p q)
  intro W R V w hw hp hq
  exact h₄ W R V w hw (h₃ W R V w hw hp) hq

 theorem KB (hsym : Symmetric R) (φ : Formula Atom)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w) :
    eval W R V w (FormulaSuite.Deep.F2 φ) :=
  FormulaSuite.Deep.f2_of_symmetric W R V w hsym φ hw

 theorem K4B (hsym : Symmetric R) (htrans : Transitive R)
    (φ ψ : Formula Atom) (W : Universe World) (V : Valuation Atom World)
    (w : World) (hw : W w) :
    eval W R V w
      (disj (box (imp (box φ) (box ψ))) (box (imp (box ψ) (box φ)))) := by
  classical
  have h := PML.Kripke.box_linearity_of_symmetric_transitive
    (W := W) (R := R) hsym htrans
    (fun x => eval W R V x φ) (fun x => eval W R V x ψ) w hw
  simpa [eval] using h

end Deep

namespace Maximal

open PML.MaximalShallow
open scoped PML.MaxModal

variable {Atom : Type v} {World : Type u}

example (φ ψ χ : Formula Atom World) : (φ ∨ˢ ψ ⟶ˢ χ) = disj φ (imp ψ χ) := rfl
example (φ ψ χ : Formula Atom World) : (φ ⟶ˢ ψ ∧ˢ χ) = imp φ (conj ψ χ) := rfl

 theorem H1 (φ ψ : Formula Atom World) : Valid (φ ⟶ˢ (ψ ⟶ˢ φ)) := by
  modal_grind

 theorem H2 (φ ψ γ : Formula Atom World) :
    Valid ((φ ⟶ˢ (ψ ⟶ˢ γ)) ⟶ˢ ((φ ⟶ˢ ψ) ⟶ˢ (φ ⟶ˢ γ))) := by
  modal_grind

 theorem H3 (φ ψ : Formula Atom World) :
    Valid ((¬ˢ φ ⟶ˢ ¬ˢ ψ) ⟶ˢ (ψ ⟶ˢ φ)) := by
  modal_grind

 theorem MP {φ ψ : Formula Atom World} (hφ : Valid φ)
    (himp : Valid (imp φ ψ)) : Valid ψ := by
  intro W R V w hw
  exact himp W R V w hw (hφ W R V w hw)

 theorem HCderived1 (φ : Formula Atom World) : Valid (φ ⟶ˢ φ) := by
  modal_grind

 theorem HCderived1_hilbert (φ ψ : Formula Atom World) : Valid (imp φ φ) := by
  have h₁ : Valid (imp φ (imp (imp ψ φ) φ)) := H1 φ (imp ψ φ)
  have h₂ : Valid
      (imp (imp φ (imp (imp ψ φ) φ))
        (imp (imp φ (imp ψ φ)) (imp φ φ))) := H2 φ (imp ψ φ) φ
  have h₃ : Valid (imp (imp φ (imp ψ φ)) (imp φ φ)) := MP h₁ h₂
  exact MP (H1 φ ψ) h₃

 theorem HCderived2 (φ ψ : Formula Atom World) :
    Valid (φ ⟶ˢ (¬ˢ φ ⟶ˢ ψ)) := by
  modal_grind

 theorem HCderived3 (φ : Formula Atom World) :
    Valid ((¬ˢ φ ⟶ˢ φ) ⟶ˢ φ) := by
  modal_grind

 theorem HCderived4 (φ ψ : Formula Atom World) :
    Valid ((φ ⟶ˢ ψ) ⟶ˢ (¬ˢ ψ ⟶ˢ ¬ˢ φ)) := by
  modal_grind

 theorem Nec {φ : Formula Atom World} (hφ : Valid φ) : Valid (□ˢ φ) := by
  intro W R V w hw v hv hwv
  exact hφ W R V v hv

 theorem Dist (φ ψ : Formula Atom World) :
    Valid (□ˢ (φ ⟶ˢ ψ) ⟶ˢ (□ˢ φ ⟶ˢ □ˢ ψ)) := by
  intro W R V w hw hboximp hboxφ v hv hwv
  exact hboximp v hv hwv (hboxφ v hv hwv)

 theorem K_Dia (φ ψ : Formula Atom World) :
    Valid (imp (box (imp φ ψ)) (imp (diamond φ) (diamond ψ))) := by
  classical
  intro W R V w hw hbox hdia
  have hdia' := (PML.Tests.SemanticBridge.Maximal.holds_diamond W R V w φ).mp hdia
  have h := PML.Kripke.k_diamond (W := W) (R := R) hbox hdia'
  exact (PML.Tests.SemanticBridge.Maximal.holds_diamond W R V w ψ).mpr h

 theorem Sider610 (p q : Formula Atom World) :
    Valid (imp (box p) (imp (diamond q) (diamond (conj p q)))) := by
  classical
  intro W R V w hw hp hq
  have hq' := (PML.Tests.SemanticBridge.Maximal.holds_diamond W R V w q).mp hq
  have h := PML.Kripke.sider_6_10 (W := W) (R := R)
    (p := fun x => p W R V x) (q := fun x => q W R V x) hp hq'
  exact (PML.Tests.SemanticBridge.Maximal.holds_diamond W R V w (conj p q)).mpr (by
    simpa using h)

 /-- Interactive Hilbert-style reconstruction of Sider 6.10. -/
 theorem Sider610_hilbert (p q : Formula Atom World) :
    Valid (imp (box p) (imp (diamond q) (diamond (conj p q)))) := by
  have h₁ : Valid (imp p (imp q (conj p q))) := by
    intro W R V w hw hp hq
    exact (PML.ModalSimp.Maximal.holds_conj W R V w p q).mpr ⟨hp, hq⟩
  have h₂ : Valid (box (imp p (imp q (conj p q)))) := Nec h₁
  have h₃ : Valid (imp (box p) (box (imp q (conj p q)))) := by
    exact MP h₂ (Dist p (imp q (conj p q)))
  have h₄ : Valid
      (imp (box (imp q (conj p q))) (imp (diamond q) (diamond (conj p q)))) :=
    K_Dia q (conj p q)
  intro W R V w hw hp hq
  exact h₄ W R V w hw (h₃ W R V w hw hp) hq

 theorem KB (hsym : Symmetric R) (φ : Formula Atom World)
    (W : Universe World) (V : Valuation Atom World) (w : World) (hw : W w) :
    FormulaSuite.Maximal.F2 φ W R V w :=
  FormulaSuite.Maximal.f2_of_symmetric W R V w hsym φ hw

 theorem K4B (hsym : Symmetric R) (htrans : Transitive R)
    (φ ψ : Formula Atom World) (W : Universe World) (V : Valuation Atom World)
    (w : World) (hw : W w) :
    disj (box (imp (box φ) (box ψ))) (box (imp (box ψ) (box φ))) W R V w := by
  classical
  have h := PML.Kripke.box_linearity_of_symmetric_transitive
    (W := W) (R := R) hsym htrans
    (fun x => φ W R V x) (fun x => ψ W R V x) w hw
  apply (PML.ModalSimp.Maximal.holds_disj W R V w
    (box (imp (box φ) (box ψ))) (box (imp (box ψ) (box φ)))).mpr
  simpa [box, imp, PML.Kripke.Box] using h

end Maximal

namespace Minimal

open PML.MinimalShallow
open scoped PML.MinModal

variable {World : Type u}

example (φ ψ χ : Formula World) : (φ ∨ᵐ ψ ⟶ᵐ χ) = disj φ (imp ψ χ) := rfl
example (φ ψ χ : Formula World) : (φ ⟶ᵐ ψ ∧ᵐ χ) = imp φ (conj ψ χ) := rfl

 theorem H1 (φ ψ : Formula World) : Valid (φ ⟶ᵐ (ψ ⟶ᵐ φ)) := by
  modal_grind

 theorem H2 (φ ψ γ : Formula World) :
    Valid ((φ ⟶ᵐ (ψ ⟶ᵐ γ)) ⟶ᵐ ((φ ⟶ᵐ ψ) ⟶ᵐ (φ ⟶ᵐ γ))) := by
  modal_grind

 theorem H3 (φ ψ : Formula World) :
    Valid ((¬ᵐ φ ⟶ᵐ ¬ᵐ ψ) ⟶ᵐ (ψ ⟶ᵐ φ)) := by
  modal_grind

 theorem MP {φ ψ : Formula World} (hφ : Valid φ)
    (himp : Valid (imp φ ψ)) : Valid ψ := by
  intro w
  exact himp w (hφ w)

 theorem HCderived1 (φ : Formula World) : Valid (φ ⟶ᵐ φ) := by
  modal_grind

 theorem HCderived1_hilbert (φ ψ : Formula World) : Valid (imp φ φ) := by
  have h₁ : Valid (imp φ (imp (imp ψ φ) φ)) := H1 φ (imp ψ φ)
  have h₂ : Valid
      (imp (imp φ (imp (imp ψ φ) φ))
        (imp (imp φ (imp ψ φ)) (imp φ φ))) := H2 φ (imp ψ φ) φ
  have h₃ : Valid (imp (imp φ (imp ψ φ)) (imp φ φ)) := MP h₁ h₂
  exact MP (H1 φ ψ) h₃

 theorem HCderived2 (φ ψ : Formula World) : Valid (φ ⟶ᵐ (¬ᵐ φ ⟶ᵐ ψ)) := by
  modal_grind

 theorem HCderived3 (φ : Formula World) : Valid ((¬ᵐ φ ⟶ᵐ φ) ⟶ᵐ φ) := by
  modal_grind

 theorem HCderived4 (φ ψ : Formula World) :
    Valid ((φ ⟶ᵐ ψ) ⟶ᵐ (¬ᵐ ψ ⟶ᵐ ¬ᵐ φ)) := by
  modal_grind

 theorem Nec (R : Relation World) {φ : Formula World} (hφ : Valid φ) :
    Valid (□[R] φ) := by
  intro w v hwv
  exact hφ v

 theorem Dist (R : Relation World) (φ ψ : Formula World) :
    Valid (□[R] (φ ⟶ᵐ ψ) ⟶ᵐ (□[R] φ ⟶ᵐ □[R] ψ)) := by
  intro w hboximp hboxφ v hwv
  exact hboximp v hwv (hboxφ v hwv)

 theorem K_Dia (R : Relation World) (φ ψ : Formula World) :
    Valid (imp (box R (imp φ ψ)) (imp (diamond R φ) (diamond R ψ))) := by
  classical
  intro w hbox hdia
  have hdia' := (PML.Tests.SemanticBridge.Minimal.holds_diamond R w φ).mp hdia
  have hbox' : PML.Kripke.Box (fullUniverse World) R
      (fun x => φ x → ψ x) w := by
    intro v _hv hwv
    exact hbox v hwv
  have h := PML.Kripke.k_diamond (W := fullUniverse World) (R := R) hbox' hdia'
  exact (PML.Tests.SemanticBridge.Minimal.holds_diamond R w ψ).mpr h

 theorem Sider610 (R : Relation World) (p q : Formula World) :
    Valid (imp (box R p) (imp (diamond R q) (diamond R (conj p q)))) := by
  classical
  intro w hp hq
  have hq' := (PML.Tests.SemanticBridge.Minimal.holds_diamond R w q).mp hq
  have hp' : PML.Kripke.Box (fullUniverse World) R p w := by
    intro v _hv hwv
    exact hp v hwv
  have h := PML.Kripke.sider_6_10 (W := fullUniverse World) (R := R)
    (p := p) (q := q) hp' hq'
  apply (PML.Tests.SemanticBridge.Minimal.holds_diamond R w (conj p q)).mpr
  rcases h with ⟨v, hv, hwv, hpv, hqv⟩
  exact ⟨v, hv, hwv,
    (PML.ModalSimp.Minimal.holds_conj v p q).mpr ⟨hpv, hqv⟩⟩

 /-- Interactive Hilbert-style reconstruction of Sider 6.10. -/
 theorem Sider610_hilbert (R : Relation World) (p q : Formula World) :
    Valid (imp (box R p) (imp (diamond R q) (diamond R (conj p q)))) := by
  have h₁ : Valid (imp p (imp q (conj p q))) := by
    intro w hp hq
    exact (PML.ModalSimp.Minimal.holds_conj w p q).mpr ⟨hp, hq⟩
  have h₂ : Valid (box R (imp p (imp q (conj p q)))) := Nec R h₁
  have h₃ : Valid (imp (box R p) (box R (imp q (conj p q)))) := by
    exact MP h₂ (Dist R p (imp q (conj p q)))
  have h₄ : Valid
      (imp (box R (imp q (conj p q)))
        (imp (diamond R q) (diamond R (conj p q)))) :=
    K_Dia R q (conj p q)
  intro w hp hq
  exact h₄ w (h₃ w hp) hq

 theorem KB (R : Relation World) (hsym : Symmetric R) (φ : Formula World) :
    Valid (FormulaSuite.Minimal.F2 R φ) := by
  intro w
  exact FormulaSuite.Minimal.f2_of_symmetric R w hsym φ

 theorem K4B (R : Relation World) (hsym : Symmetric R) (htrans : Transitive R)
    (φ ψ : Formula World) :
    Valid (disj (box R (imp (box R φ) (box R ψ)))
      (box R (imp (box R ψ) (box R φ)))) := by
  classical
  intro w
  have h := PML.Kripke.box_linearity_of_symmetric_transitive
    (W := fullUniverse World) (R := R) hsym htrans φ ψ w True.intro
  apply (PML.ModalSimp.Minimal.holds_disj w
    (box R (imp (box R φ) (box R ψ)))
    (box R (imp (box R ψ) (box R φ)))).mpr
  simpa [box, imp, PML.Kripke.Box, fullUniverse] using h

end Minimal

end PML.Tests.Basic
