-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.CADE.PMLinHOL_deep_further_tests_2
import PML.Tests.EmbeddingCountermodels

/-! # Deep weakest-logic alternative automation script

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The source’s alternate theory contains no distinct semantic claims.

The `_alt` theory differs from `PMLinHOL_deep_further_tests_2` only in the
placement of the quantifiers (`C R ⟶ (∀W V. ∀w:W. …)` instead of
`∀w:W. C R ⟶ …`), which is logically equivalent; the Lean statements are the
same.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_deep_further_tests_2_alt

example := @PML.Tests.FormulaSuite.Deep.f1_of_transitive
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

end PML.CADE.PMLinHOL_deep_further_tests_2_alt
