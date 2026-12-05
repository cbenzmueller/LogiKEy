-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.FormulaSuite
import PML.Tests.EmbeddingCountermodels

/-! # Maximal F1–F10 weakest-logic matrix

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

This wrapper covers the complete semantic matrix S5/S4/KB4/KTB/KT/KB/K4/K by
closure: each formula has its weakest positive frame theorem, and each
counterexample row (`ctex`) is covered by a refutation
`PML.Tests.EmbeddingCountermodels.F*_refuted_*` on a finite frame of the weakest
failing class, stated for the deep, maximal, and minimal embeddings
(`RefutedOn.mono` transfers it to every larger class).

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_shallow_further_tests_2

example := @PML.Tests.FormulaSuite.Maximal.F1
example := @PML.Tests.FormulaSuite.Maximal.f1_of_transitive
example := @PML.Tests.FormulaSuite.Maximal.F2
example := @PML.Tests.FormulaSuite.Maximal.f2_of_symmetric
example := @PML.Tests.FormulaSuite.Maximal.F3
example := @PML.Tests.FormulaSuite.Maximal.f3_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Maximal.F4
example := @PML.Tests.FormulaSuite.Maximal.f4_of_symmetric
example := @PML.Tests.FormulaSuite.Maximal.f4_of_transitive
example := @PML.Tests.FormulaSuite.Maximal.F5
example := @PML.Tests.FormulaSuite.Maximal.f5_of_transitive
example := @PML.Tests.FormulaSuite.Maximal.F6
example := @PML.Tests.FormulaSuite.Maximal.f6_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Maximal.F7
example := @PML.Tests.FormulaSuite.Maximal.f7_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Maximal.F8
example := @PML.Tests.FormulaSuite.Maximal.f8_of_reflexive
example := @PML.Tests.FormulaSuite.Maximal.f8_of_symmetric
example := @PML.Tests.FormulaSuite.Maximal.F9
example := @PML.Tests.FormulaSuite.Maximal.f9_of_reflexive
example := @PML.Tests.FormulaSuite.Maximal.F10
example := @PML.Tests.FormulaSuite.Maximal.f10_of_reflexive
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
example := @PML.Tests.EmbeddingCountermodels.toMax_F1
example := @PML.Tests.EmbeddingCountermodels.toMax_F2
example := @PML.Tests.EmbeddingCountermodels.toMax_F3
example := @PML.Tests.EmbeddingCountermodels.toMax_F4
example := @PML.Tests.EmbeddingCountermodels.toMax_F5
example := @PML.Tests.EmbeddingCountermodels.toMax_F6
example := @PML.Tests.EmbeddingCountermodels.toMax_F7
example := @PML.Tests.EmbeddingCountermodels.toMax_F8
example := @PML.Tests.EmbeddingCountermodels.toMax_F9
example := @PML.Tests.EmbeddingCountermodels.toMax_F10

end PML.CADE.PMLinHOL_shallow_further_tests_2
