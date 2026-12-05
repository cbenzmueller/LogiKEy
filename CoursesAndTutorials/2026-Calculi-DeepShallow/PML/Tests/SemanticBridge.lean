-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Simp
import PML.Tests.Kripke

/-!
# Bridges from the embeddings to the predicate level

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`.

Bridges from the embeddings' diamond to the existential predicate-level
`PML.Kripke.Dia`.  The conjunction and disjunction simp lemmas live in
`PML.Simp` (`PML.ModalSimp.*.eval_conj`, `holds_disj`, …) and are not repeated
here.
-/

namespace PML.Tests.SemanticBridge

universe u v

open PML

namespace Deep

@[simp] theorem eval_diamond
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ : PML.Deep.Formula Atom) :
    PML.Deep.eval W R V w (PML.Deep.Formula.diamond φ) ↔
      PML.Kripke.Dia W R (fun x => PML.Deep.eval W R V x φ) w := by
  simp [PML.Kripke.Dia, PML.ModalSimp.Deep.eval_diamond]

end Deep

namespace Maximal

@[simp] theorem holds_diamond
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (φ : PML.MaximalShallow.Formula Atom World) :
    PML.MaximalShallow.diamond φ W R V w ↔
      PML.Kripke.Dia W R (fun x => φ W R V x) w := by
  simp [PML.Kripke.Dia, PML.ModalSimp.Maximal.holds_diamond]

end Maximal

namespace Minimal

@[simp] theorem holds_diamond (R : Relation World) (w : World)
    (φ : PML.MinimalShallow.Formula World) :
    PML.MinimalShallow.diamond R φ w ↔
      PML.Kripke.Dia (fullUniverse World) R φ w := by
  simp [PML.Kripke.Dia, fullUniverse, PML.ModalSimp.Minimal.holds_diamond]

end Minimal

end PML.Tests.SemanticBridge
