-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.SemanticBridge

/-!
Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`, which
carries the deep test formulas `F1P` to `F10P` and the frame conditions that
validate them.

The ten CADE test formulas, written out in each of the three embeddings, with
the frame conditions that validate them.  Each group is the image of the
predicate-level suite of `PML.Tests.Kripke` under the embedding, so the frame
theorems are the predicate-level ones transported along
`PML.Tests.SemanticBridge`.  The deep group is the one that has an Isabelle
counterpart in `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`;
the two shallow groups face the source theories `PMLinHOL_shallow_tests.thy`
and `PMLinHOL_shallow_minimal_tests.thy` instead.

**Names.**  Four families of test formulas are called `F1`, kept apart by
namespace alone and flattened in Isabelle to `SuiteF1`…, `F1P`… and
`JointF1`….
-/

namespace PML.Tests.FormulaSuite

universe u v

open PML

/-! ## The ten test formulas in the deep embedding -/

namespace Deep

open PML.Deep
open PML.Deep.Formula

variable {Atom : Type v}

/-- The ten CADE test formulas in the deep embedding. -/
def F1 (φ : Formula Atom) : Formula Atom := imp (diamond (diamond φ)) (diamond φ)
def F2 (φ : Formula Atom) : Formula Atom := imp (diamond (box φ)) (box (diamond φ))
def F3 (φ : Formula Atom) : Formula Atom := imp (diamond (box φ)) (box φ)
def F4 (φ : Formula Atom) : Formula Atom :=
  imp (box (diamond (box (diamond φ)))) (box (diamond φ))
def F5 (φ ψ : Formula Atom) : Formula Atom :=
  imp (diamond (conj φ (diamond ψ))) (conj (diamond φ) (diamond ψ))
def F6 (φ ψ : Formula Atom) : Formula Atom :=
  imp (conj (box (imp φ ψ)) (diamond (box (neg ψ)))) (neg (diamond ψ))
def F7 (φ : Formula Atom) : Formula Atom :=
  imp (diamond φ) (box (disj φ (diamond φ)))
def F8 (φ : Formula Atom) : Formula Atom :=
  imp (diamond (box φ)) (disj φ (diamond φ))
def F9 (φ : Formula Atom) : Formula Atom :=
  imp (conj (box (diamond φ)) (box (diamond (neg φ)))) (diamond (diamond φ))
def F10 (φ ψ : Formula Atom) : Formula Atom :=
  imp (conj (box (imp φ (box ψ))) (box (diamond (neg ψ)))) (neg (box ψ))

section FrameTheorems

variable {World : Type u} (W : Universe World) (R : Relation World)
  (V : Valuation Atom World) (w : World)

/-! The frame conditions that validate the deep test formulas, transported
from the predicate-level theorems of `PML.Tests.Kripke` along the diamond
bridge of `PML.Tests.SemanticBridge`. -/

 theorem f1_of_transitive (h : Transitive R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F1 φ) := by
  classical
  simpa [F1, eval, PML.Kripke.FormulaSuite.F1, PML.Kripke.Box] using
    (PML.Kripke.f1_of_transitive (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f2_of_symmetric (h : Symmetric R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F2 φ) := by
  classical
  simpa [F2, eval, PML.Kripke.FormulaSuite.F2, PML.Kripke.Box] using
    (PML.Kripke.f2_of_symmetric (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f3_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ : Formula Atom) (hw : W w) : eval W R V w (F3 φ) := by
  classical
  simpa [F3, eval, PML.Kripke.FormulaSuite.F3, PML.Kripke.Box] using
    (PML.Kripke.f3_of_symmetric_transitive (W := W) (R := R) hs ht
      (fun x => eval W R V x φ) w hw)

 theorem f3_of_euclidean (h : Euclidean R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F3 φ) := by
  classical
  simpa [F3, eval, PML.Kripke.FormulaSuite.F3, PML.Kripke.Box] using
    (PML.Kripke.f3_of_euclidean (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f4_of_symmetric (h : Symmetric R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F4 φ) := by
  classical
  simpa [F4, eval, PML.Kripke.FormulaSuite.F4, PML.Kripke.Box] using
    (PML.Kripke.f4_of_symmetric (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f4_of_transitive (h : Transitive R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F4 φ) := by
  classical
  simpa [F4, eval, PML.Kripke.FormulaSuite.F4, PML.Kripke.Box] using
    (PML.Kripke.f4_of_transitive (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f5_of_transitive (h : Transitive R) (φ ψ : Formula Atom) (hw : W w) :
    eval W R V w (F5 φ ψ) := by
  classical
  simpa [F5, eval, PML.Kripke.FormulaSuite.F5, PML.Kripke.Box] using
    (PML.Kripke.f5_of_transitive (W := W) (R := R) h
      (fun x => eval W R V x φ) (fun x => eval W R V x ψ) w hw)

 theorem f6_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ ψ : Formula Atom) (hw : W w) : eval W R V w (F6 φ ψ) := by
  classical
  simpa [F6, eval, PML.Kripke.FormulaSuite.F6, PML.Kripke.Box] using
    (PML.Kripke.f6_of_symmetric_transitive (W := W) (R := R) hs ht
      (fun x => eval W R V x φ) (fun x => eval W R V x ψ) w hw)

 theorem f7_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ : Formula Atom) (hw : W w) : eval W R V w (F7 φ) := by
  classical
  simpa [F7, eval, PML.Kripke.FormulaSuite.F7, PML.Kripke.Box] using
    (PML.Kripke.f7_of_symmetric_transitive (W := W) (R := R) hs ht
      (fun x => eval W R V x φ) w hw)

 theorem f8_of_reflexive (h : Reflexive R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F8 φ) := by
  classical
  simpa [F8, eval, PML.Kripke.FormulaSuite.F8, PML.Kripke.Box] using
    (PML.Kripke.f8_of_reflexive (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f8_of_symmetric (h : Symmetric R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F8 φ) := by
  classical
  simpa [F8, eval, PML.Kripke.FormulaSuite.F8, PML.Kripke.Box] using
    (PML.Kripke.f8_of_symmetric (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f9_of_reflexive (h : Reflexive R) (φ : Formula Atom) (hw : W w) :
    eval W R V w (F9 φ) := by
  classical
  simpa [F9, eval, PML.Kripke.FormulaSuite.F9, PML.Kripke.Box] using
    (PML.Kripke.f9_of_reflexive (W := W) (R := R) h
      (fun x => eval W R V x φ) w hw)

 theorem f10_of_reflexive (h : Reflexive R) (φ ψ : Formula Atom) (hw : W w) :
    eval W R V w (F10 φ ψ) := by
  classical
  simpa [F10, eval, PML.Kripke.FormulaSuite.F10, PML.Kripke.Box] using
    (PML.Kripke.f10_of_reflexive (W := W) (R := R) h
      (fun x => eval W R V x φ) (fun x => eval W R V x ψ) w hw)

end FrameTheorems

end Deep

namespace Maximal

open PML.MaximalShallow

variable {Atom : Type v} {World : Type u}

/-- The ten CADE test formulas in the maximal shallow embedding. -/
def F1 (φ : Formula Atom World) := imp (diamond (diamond φ)) (diamond φ)
def F2 (φ : Formula Atom World) := imp (diamond (box φ)) (box (diamond φ))
def F3 (φ : Formula Atom World) := imp (diamond (box φ)) (box φ)
def F4 (φ : Formula Atom World) :=
  imp (box (diamond (box (diamond φ)))) (box (diamond φ))
def F5 (φ ψ : Formula Atom World) :=
  imp (diamond (conj φ (diamond ψ))) (conj (diamond φ) (diamond ψ))
def F6 (φ ψ : Formula Atom World) :=
  imp (conj (box (imp φ ψ)) (diamond (box (neg ψ)))) (neg (diamond ψ))
def F7 (φ : Formula Atom World) :=
  imp (diamond φ) (box (disj φ (diamond φ)))
def F8 (φ : Formula Atom World) :=
  imp (diamond (box φ)) (disj φ (diamond φ))
def F9 (φ : Formula Atom World) :=
  imp (conj (box (diamond φ)) (box (diamond (neg φ)))) (diamond (diamond φ))
def F10 (φ ψ : Formula Atom World) :=
  imp (conj (box (imp φ (box ψ))) (box (diamond (neg ψ)))) (neg (box ψ))

section FrameTheorems

variable (W : Universe World) (R : Relation World) (V : Valuation Atom World)
  (w : World)

 /-! The frame conditions that validate the maximal-shallow test formulas,
transported from the predicate-level theorems of `PML.Tests.Kripke` along the
diamond bridge of `PML.Tests.SemanticBridge`. -/

theorem f1_of_transitive (h : Transitive R) (φ : Formula Atom World) (hw : W w) :
    F1 φ W R V w := by
  classical
  simpa [F1, imp, box, PML.Kripke.FormulaSuite.F1, PML.Kripke.Box] using
    (PML.Kripke.f1_of_transitive (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f2_of_symmetric (h : Symmetric R) (φ : Formula Atom World) (hw : W w) :
    F2 φ W R V w := by
  classical
  simpa [F2, imp, box, PML.Kripke.FormulaSuite.F2, PML.Kripke.Box] using
    (PML.Kripke.f2_of_symmetric (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f3_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ : Formula Atom World) (hw : W w) : F3 φ W R V w := by
  classical
  simpa [F3, imp, box, PML.Kripke.FormulaSuite.F3, PML.Kripke.Box] using
    (PML.Kripke.f3_of_symmetric_transitive (W := W) (R := R) hs ht
      (fun x => φ W R V x) w hw)

 theorem f4_of_symmetric (h : Symmetric R) (φ : Formula Atom World) (hw : W w) :
    F4 φ W R V w := by
  classical
  simpa [F4, imp, box, PML.Kripke.FormulaSuite.F4, PML.Kripke.Box] using
    (PML.Kripke.f4_of_symmetric (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f4_of_transitive (h : Transitive R) (φ : Formula Atom World) (hw : W w) :
    F4 φ W R V w := by
  classical
  simpa [F4, imp, box, PML.Kripke.FormulaSuite.F4, PML.Kripke.Box] using
    (PML.Kripke.f4_of_transitive (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f5_of_transitive (h : Transitive R) (φ ψ : Formula Atom World) (hw : W w) :
    F5 φ ψ W R V w := by
  classical
  simpa [F5, imp, box, PML.Kripke.FormulaSuite.F5, PML.Kripke.Box] using
    (PML.Kripke.f5_of_transitive (W := W) (R := R) h
      (fun x => φ W R V x) (fun x => ψ W R V x) w hw)

 theorem f6_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ ψ : Formula Atom World) (hw : W w) : F6 φ ψ W R V w := by
  classical
  simpa [F6, imp, neg, box, PML.Kripke.FormulaSuite.F6, PML.Kripke.Box] using
    (PML.Kripke.f6_of_symmetric_transitive (W := W) (R := R) hs ht
      (fun x => φ W R V x) (fun x => ψ W R V x) w hw)

 theorem f7_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ : Formula Atom World) (hw : W w) : F7 φ W R V w := by
  classical
  simpa [F7, imp, box, PML.Kripke.FormulaSuite.F7, PML.Kripke.Box] using
    (PML.Kripke.f7_of_symmetric_transitive (W := W) (R := R) hs ht
      (fun x => φ W R V x) w hw)

 theorem f8_of_reflexive (h : Reflexive R) (φ : Formula Atom World) (hw : W w) :
    F8 φ W R V w := by
  classical
  simpa [F8, imp, box, PML.Kripke.FormulaSuite.F8, PML.Kripke.Box] using
    (PML.Kripke.f8_of_reflexive (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f8_of_symmetric (h : Symmetric R) (φ : Formula Atom World) (hw : W w) :
    F8 φ W R V w := by
  classical
  simpa [F8, imp, box, PML.Kripke.FormulaSuite.F8, PML.Kripke.Box] using
    (PML.Kripke.f8_of_symmetric (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f9_of_reflexive (h : Reflexive R) (φ : Formula Atom World) (hw : W w) :
    F9 φ W R V w := by
  classical
  simpa [F9, imp, neg, box, PML.Kripke.FormulaSuite.F9, PML.Kripke.Box] using
    (PML.Kripke.f9_of_reflexive (W := W) (R := R) h
      (fun x => φ W R V x) w hw)

 theorem f10_of_reflexive (h : Reflexive R) (φ ψ : Formula Atom World) (hw : W w) :
    F10 φ ψ W R V w := by
  classical
  simpa [F10, imp, neg, box, PML.Kripke.FormulaSuite.F10, PML.Kripke.Box] using
    (PML.Kripke.f10_of_reflexive (W := W) (R := R) h
      (fun x => φ W R V x) (fun x => ψ W R V x) w hw)

end FrameTheorems

end Maximal

namespace Minimal

open PML.MinimalShallow

variable {World : Type u}

/-- The ten CADE test formulas in the minimal shallow embedding. -/
def F1 (R : Relation World) (φ : Formula World) := imp (diamond R (diamond R φ)) (diamond R φ)
def F2 (R : Relation World) (φ : Formula World) := imp (diamond R (box R φ)) (box R (diamond R φ))
def F3 (R : Relation World) (φ : Formula World) := imp (diamond R (box R φ)) (box R φ)
def F4 (R : Relation World) (φ : Formula World) :=
  imp (box R (diamond R (box R (diamond R φ)))) (box R (diamond R φ))
def F5 (R : Relation World) (φ ψ : Formula World) :=
  imp (diamond R (conj φ (diamond R ψ))) (conj (diamond R φ) (diamond R ψ))
def F6 (R : Relation World) (φ ψ : Formula World) :=
  imp (conj (box R (imp φ ψ)) (diamond R (box R (neg ψ)))) (neg (diamond R ψ))
def F7 (R : Relation World) (φ : Formula World) :=
  imp (diamond R φ) (box R (disj φ (diamond R φ)))
def F8 (R : Relation World) (φ : Formula World) :=
  imp (diamond R (box R φ)) (disj φ (diamond R φ))
def F9 (R : Relation World) (φ : Formula World) :=
  imp (conj (box R (diamond R φ)) (box R (diamond R (neg φ)))) (diamond R (diamond R φ))
def F10 (R : Relation World) (φ ψ : Formula World) :=
  imp (conj (box R (imp φ (box R ψ))) (box R (diamond R (neg ψ)))) (neg (box R ψ))

section FrameTheorems

variable (R : Relation World) (w : World)

/-! The frame conditions that validate the minimal-shallow test formulas,
transported from the predicate-level theorems of `PML.Tests.Kripke` along the
diamond bridge of `PML.Tests.SemanticBridge`. -/

 theorem f1_of_transitive (h : Transitive R) (φ : Formula World) : F1 R φ w := by
  classical
  intro hdd
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdd ⊢
  rcases hdd with ⟨v, _hvW, hwv, hdv⟩
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdv
  rcases hdv with ⟨u, _huW, hvu, hφu⟩
  exact ⟨u, True.intro, h hwv hvu, hφu⟩

 theorem f2_of_symmetric (h : Symmetric R) (φ : Formula World) : F2 R φ w := by
  classical
  intro hdb
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdb
  rcases hdb with ⟨v, _hvW, hwv, hbφv⟩
  intro u hwu
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
  exact ⟨w, True.intro, h hwu, hbφv w (h hwv)⟩

 theorem f3_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ : Formula World) : F3 R φ w := by
  classical
  intro hdb u hwu
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdb
  rcases hdb with ⟨v, _hvW, hwv, hbφv⟩
  exact hbφv u (ht (hs hwv) hwu)

 theorem f4_of_symmetric (hs : Symmetric R) (φ : Formula World) : F4 R φ w := by
  classical
  intro hbox u hwu
  have hdu := hbox u hwu
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdu
  rcases hdu with ⟨x, _hxW, hux, hxbd⟩
  exact hxbd u (hs hux)

 theorem f4_of_transitive (h : Transitive R) (φ : Formula World) : F4 R φ w := by
  classical
  intro hbox u hwu
  have hdu := hbox u hwu
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdu
  rcases hdu with ⟨x, _hxW, hux, hxbd⟩
  have hdx := hbox x (h hwu hux)
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdx
  rcases hdx with ⟨y, _hyW, hxy, hybd⟩
  have hdy := hxbd y hxy
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdy
  rcases hdy with ⟨z, _hzW, hyz, hφz⟩
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
  exact ⟨z, True.intro, h hux (h hxy hyz), hφz⟩

 theorem f5_of_transitive (h : Transitive R) (φ ψ : Formula World) : F5 R φ ψ w := by
  classical
  intro hd
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hd
  rcases hd with ⟨v, _hvW, hwv, hconj⟩
  have hφv : φ v := (PML.ModalSimp.Minimal.holds_conj v φ (diamond R ψ)).mp hconj |>.1
  have hdψv : diamond R ψ v := (PML.ModalSimp.Minimal.holds_conj v φ (diamond R ψ)).mp hconj |>.2
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdψv
  rcases hdψv with ⟨u, _huW, hvu, hψu⟩
  apply (PML.ModalSimp.Minimal.holds_conj w (diamond R φ) (diamond R ψ)).mpr
  constructor
  · rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
    exact ⟨v, True.intro, hwv, hφv⟩
  · rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
    exact ⟨u, True.intro, h hwv hvu, hψu⟩

 theorem f6_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ ψ : Formula World) : F6 R φ ψ w := by
  classical
  intro hconj hdψw
  have hdBoxNot : diamond R (box R (neg ψ)) w :=
    (PML.ModalSimp.Minimal.holds_conj w (box R (imp φ ψ))
      (diamond R (box R (neg ψ)))).mp hconj |>.2
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdBoxNot hdψw
  rcases hdBoxNot with ⟨v, _hvW, hwv, hbnot⟩
  rcases hdψw with ⟨u, _huW, hwu, hψu⟩
  exact hbnot u (ht (hs hwv) hwu) hψu

 theorem f7_of_symmetric_transitive (hs : Symmetric R) (ht : Transitive R)
    (φ : Formula World) : F7 R φ w := by
  classical
  intro hdφ u hwu
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdφ
  rcases hdφ with ⟨v, _hvW, hwv, hφv⟩
  apply (PML.ModalSimp.Minimal.holds_disj u φ (diamond R φ)).mpr
  exact Or.inr (by
    rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
    exact ⟨v, True.intro, ht (hs hwu) hwv, hφv⟩)

 theorem f8_of_reflexive (h : Reflexive R) (φ : Formula World) : F8 R φ w := by
  classical
  intro hdb
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdb
  rcases hdb with ⟨v, _hvW, hwv, hbφv⟩
  apply (PML.ModalSimp.Minimal.holds_disj w φ (diamond R φ)).mpr
  exact Or.inr (by
    rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
    exact ⟨v, True.intro, hwv, hbφv v (h v)⟩)

 theorem f8_of_symmetric (h : Symmetric R) (φ : Formula World) : F8 R φ w := by
  classical
  intro hdb
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdb
  rcases hdb with ⟨v, _hvW, hwv, hbφv⟩
  apply (PML.ModalSimp.Minimal.holds_disj w φ (diamond R φ)).mpr
  exact Or.inl (hbφv w (h hwv))

 theorem f9_of_reflexive (h : Reflexive R) (φ : Formula World) : F9 R φ w := by
  classical
  intro hconj
  have hbDia : box R (diamond R φ) w :=
    (PML.ModalSimp.Minimal.holds_conj w (box R (diamond R φ))
      (box R (diamond R (neg φ)))).mp hconj |>.1
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond]
  exact ⟨w, True.intro, h w, hbDia w (h w)⟩

 theorem f10_of_reflexive (h : Reflexive R) (φ ψ : Formula World) : F10 R φ ψ w := by
  classical
  intro hconj hbψ
  have hbDiaNot : box R (diamond R (neg ψ)) w :=
    (PML.ModalSimp.Minimal.holds_conj w (box R (imp φ (box R ψ)))
      (box R (diamond R (neg ψ)))).mp hconj |>.2
  have hdNot := hbDiaNot w (h w)
  rw [PML.Tests.SemanticBridge.Minimal.holds_diamond] at hdNot
  rcases hdNot with ⟨v, _hvW, hwv, hnψv⟩
  exact hnψv (hbψ v hwv)

end FrameTheorems

end Minimal

end PML.Tests.FormulaSuite
