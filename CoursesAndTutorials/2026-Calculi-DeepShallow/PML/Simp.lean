-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Deep
import PML.MaximalShallow
import PML.MinimalShallow

/-!
Parallel Isabelle/HOL theory: none.  The notation, the simp set and the tactics are
Lean-only; Isabelle declares its notation with the constants in `PMLinHOL_poly_deep.thy`
and `PMLinHOL_poly_shallow.thy`, and `auto`, `blast` and `metis` do the work of the tactics.

Canonical semantic simplification lemmas for the three modal embeddings.
Primitive definitions are deliberately not added to Lean's global `simp` set;
the `modal_simp` and `modal_grind` tactics unfold those definitions explicitly.
-/

namespace PML.ModalSimp

universe u v

namespace Deep

/-- Truth condition of the derived disjunction: `φ ∨ ψ` holds at `w` exactly
when `φ` or `ψ` does. -/
@[simp] theorem eval_disj
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ ψ : PML.Deep.Formula Atom) :
    PML.Deep.eval W R V w (PML.Deep.Formula.disj φ ψ) ↔
      (PML.Deep.eval W R V w φ ∨ PML.Deep.eval W R V w ψ) := by
  classical
  simp [PML.Deep.Formula.disj, PML.Deep.eval,
    Classical.or_iff_not_imp_left]

@[simp] theorem eval_conj
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ ψ : PML.Deep.Formula Atom) :
    PML.Deep.eval W R V w (PML.Deep.Formula.conj φ ψ) ↔
      (PML.Deep.eval W R V w φ ∧ PML.Deep.eval W R V w ψ) := by
  classical
  simp [PML.Deep.Formula.conj, PML.Deep.eval]

theorem eval_diamond
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ : PML.Deep.Formula Atom) :
    PML.Deep.eval W R V w (PML.Deep.Formula.diamond φ) ↔
      ∃ x, W x ∧ R w x ∧ PML.Deep.eval W R V x φ := by
  classical
  constructor
  · intro h
    simp only [PML.Deep.Formula.diamond, PML.Deep.eval] at h
    apply Classical.byContradiction
    intro hn
    apply h
    intro x hxW hwx hφx
    exact hn ⟨x, hxW, hwx, hφx⟩
  · rintro ⟨x, hxW, hwx, hφx⟩
    simp only [PML.Deep.Formula.diamond, PML.Deep.eval]
    intro hbox
    exact hbox x hxW hwx hφx

end Deep

namespace Maximal

@[simp] theorem holds_disj
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ ψ : PML.MaximalShallow.Formula Atom World) :
    PML.MaximalShallow.disj φ ψ W R V w ↔
      (φ W R V w ∨ ψ W R V w) := by
  classical
  simp [PML.MaximalShallow.disj, PML.MaximalShallow.neg, PML.MaximalShallow.imp,
    Classical.or_iff_not_imp_left]

@[simp] theorem holds_conj
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ ψ : PML.MaximalShallow.Formula Atom World) :
    PML.MaximalShallow.conj φ ψ W R V w ↔
      (φ W R V w ∧ ψ W R V w) := by
  classical
  simp [PML.MaximalShallow.conj, PML.MaximalShallow.neg,
    PML.MaximalShallow.imp]

theorem holds_diamond
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ : PML.MaximalShallow.Formula Atom World) :
    PML.MaximalShallow.diamond φ W R V w ↔
      ∃ x, W x ∧ R w x ∧ φ W R V x := by
  classical
  constructor
  · intro h
    simp only [PML.MaximalShallow.diamond, PML.MaximalShallow.neg,
      PML.MaximalShallow.box] at h
    apply Classical.byContradiction
    intro hn
    apply h
    intro x hxW hwx hφx
    exact hn ⟨x, hxW, hwx, hφx⟩
  · rintro ⟨x, hxW, hwx, hφx⟩
    simp only [PML.MaximalShallow.diamond, PML.MaximalShallow.neg,
      PML.MaximalShallow.box]
    intro hbox
    exact hbox x hxW hwx hφx

end Maximal

namespace Minimal

@[simp] theorem holds_disj (w : World)
    (φ ψ : PML.MinimalShallow.Formula World) :
    PML.MinimalShallow.disj φ ψ w ↔ (φ w ∨ ψ w) := by
  classical
  simp [PML.MinimalShallow.disj, PML.MinimalShallow.neg, PML.MinimalShallow.imp,
    Classical.or_iff_not_imp_left]

@[simp] theorem holds_conj (w : World)
    (φ ψ : PML.MinimalShallow.Formula World) :
    PML.MinimalShallow.conj φ ψ w ↔ (φ w ∧ ψ w) := by
  classical
  simp [PML.MinimalShallow.conj, PML.MinimalShallow.neg,
    PML.MinimalShallow.imp]

theorem holds_diamond (R : Relation World) (w : World)
    (φ : PML.MinimalShallow.Formula World) :
    PML.MinimalShallow.diamond R φ w ↔ ∃ x, R w x ∧ φ x := by
  classical
  constructor
  · intro h
    simp only [PML.MinimalShallow.diamond, PML.MinimalShallow.neg,
      PML.MinimalShallow.box] at h
    apply Classical.byContradiction
    intro hn
    apply h
    intro x hwx hφx
    exact hn ⟨x, hwx, hφx⟩
  · rintro ⟨x, hwx, hφx⟩
    simp only [PML.MinimalShallow.diamond, PML.MinimalShallow.neg,
      PML.MinimalShallow.box]
    intro hbox
    exact hbox x hwx hφx

end Minimal

end PML.ModalSimp
