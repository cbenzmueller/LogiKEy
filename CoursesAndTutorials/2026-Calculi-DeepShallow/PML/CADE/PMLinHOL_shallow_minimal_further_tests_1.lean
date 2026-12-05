-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.LocalAxioms

/-! # Minimal F1–F10 axiomatic/semantic experiments

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The source states each row with the schematic axioms `AxT ≡ ∀φ. ⊨ᵐ □ᵐφ ⊃ᵐ φ`,
`AxB`, `Ax4` (faithful here because `R` is a constant).  Lean states the
schematic form directly from the weakest schemata
(`PML.Tests.LocalAxioms.Minimal.F1_of_Ax4m`, …), obtained by composing the
correspondences `cM`/`cB`/`c4` with the frame theorems; the counterexample
rows are covered by the finite countermodels of
`PML.Tests.EmbeddingCountermodels`, which refute the schematic statements too
(e.g. `F1_not_of_KTBm`).

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_shallow_minimal_further_tests_1

example := @PML.Tests.LocalAxioms.Minimal.F1_of_Ax4m
example := @PML.Tests.LocalAxioms.Minimal.F2_of_AxBm
example := @PML.Tests.LocalAxioms.Minimal.F3_of_AxBm_Ax4m
example := @PML.Tests.LocalAxioms.Minimal.F4_of_AxBm
example := @PML.Tests.LocalAxioms.Minimal.F4_of_Ax4m
example := @PML.Tests.LocalAxioms.Minimal.F5_of_Ax4m
example := @PML.Tests.LocalAxioms.Minimal.F6_of_AxBm_Ax4m
example := @PML.Tests.LocalAxioms.Minimal.F7_of_AxBm_Ax4m
example := @PML.Tests.LocalAxioms.Minimal.F8_of_AxTm
example := @PML.Tests.LocalAxioms.Minimal.F8_of_AxBm
example := @PML.Tests.LocalAxioms.Minimal.F9_of_AxTm
example := @PML.Tests.LocalAxioms.Minimal.F10_of_AxTm
example := @PML.Tests.LocalAxioms.Minimal.F1_of_S4m
example := @PML.Tests.LocalAxioms.Minimal.F1_not_of_KTBm
example := @PML.Tests.Correspondence.Minimal.cM
example := @PML.Tests.Correspondence.Minimal.cB
example := @PML.Tests.Correspondence.Minimal.c4
example := @PML.Tests.FormulaSuite.Minimal.F1
example := @PML.Tests.FormulaSuite.Minimal.f1_of_transitive
example := @PML.Tests.FormulaSuite.Minimal.F2
example := @PML.Tests.FormulaSuite.Minimal.f2_of_symmetric
example := @PML.Tests.FormulaSuite.Minimal.F3
example := @PML.Tests.FormulaSuite.Minimal.f3_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Minimal.F4
example := @PML.Tests.FormulaSuite.Minimal.f4_of_symmetric
example := @PML.Tests.FormulaSuite.Minimal.f4_of_transitive
example := @PML.Tests.FormulaSuite.Minimal.F5
example := @PML.Tests.FormulaSuite.Minimal.f5_of_transitive
example := @PML.Tests.FormulaSuite.Minimal.F6
example := @PML.Tests.FormulaSuite.Minimal.f6_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Minimal.F7
example := @PML.Tests.FormulaSuite.Minimal.f7_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Minimal.F8
example := @PML.Tests.FormulaSuite.Minimal.f8_of_reflexive
example := @PML.Tests.FormulaSuite.Minimal.f8_of_symmetric
example := @PML.Tests.FormulaSuite.Minimal.F9
example := @PML.Tests.FormulaSuite.Minimal.f9_of_reflexive
example := @PML.Tests.FormulaSuite.Minimal.F10
example := @PML.Tests.FormulaSuite.Minimal.f10_of_reflexive
example := @PML.Tests.EmbeddingCountermodels.F1_refuted_KTB
example := @PML.Tests.EmbeddingCountermodels.F2_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.F3_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.F3_refuted_KTB
example := @PML.Tests.EmbeddingCountermodels.F4_refuted_KT
example := @PML.Tests.EmbeddingCountermodels.F5_refuted_KTB
example := @PML.Tests.EmbeddingCountermodels.F6_refuted_KTB
example := @PML.Tests.EmbeddingCountermodels.F6_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.F7_refuted_KTB
example := @PML.Tests.EmbeddingCountermodels.F7_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.F8_refuted_K4
example := @PML.Tests.EmbeddingCountermodels.F9_refuted_KB4
example := @PML.Tests.EmbeddingCountermodels.F10_refuted_KB4
example := @PML.Tests.EmbeddingCountermodels.RefutedOn
example := @PML.Tests.EmbeddingCountermodels.refutedOn_of_model
example := @PML.Tests.EmbeddingCountermodels.RefutedOn.mono
example := @PML.Tests.EmbeddingCountermodels.toMin_F1
example := @PML.Tests.EmbeddingCountermodels.toMin_F2
example := @PML.Tests.EmbeddingCountermodels.toMin_F3
example := @PML.Tests.EmbeddingCountermodels.toMin_F4
example := @PML.Tests.EmbeddingCountermodels.toMin_F5
example := @PML.Tests.EmbeddingCountermodels.toMin_F6
example := @PML.Tests.EmbeddingCountermodels.toMin_F7
example := @PML.Tests.EmbeddingCountermodels.toMin_F8
example := @PML.Tests.EmbeddingCountermodels.toMin_F9
example := @PML.Tests.EmbeddingCountermodels.toMin_F10

end PML.CADE.PMLinHOL_shallow_minimal_further_tests_1
