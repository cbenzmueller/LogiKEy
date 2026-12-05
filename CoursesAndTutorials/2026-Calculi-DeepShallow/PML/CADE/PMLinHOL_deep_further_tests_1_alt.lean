-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.LocalAxioms

/-! # Deep F1–F10 with global schematic axioms

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

This is *not* merely a different ATP route for `PMLinHOL_deep_further_tests_1`.
The `_alt` theory uses the global schemata `AxT ≡ ∀φ. ⊨ᵈ □ᵈφ ⊃ᵈ φ`,
`AxB`, `Ax4`, whereas `_1` uses local schemata at the current world.  Since
`⊨ᵈ` quantifies over all accessibility relations, the global schemata are
false whenever there is an atom (T on any nonempty world type, B and 4 on
any world type with two distinct elements), so every `_alt` lemma with a nonempty axiom set is
vacuously true there; only the K rows (no axioms) ask a genuine validity
question, and these are refuted by the finite countermodels.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_deep_further_tests_1_alt

example := @PML.Tests.Correspondence.Deep.AxTd
example := @PML.Tests.Correspondence.Deep.AxBd
example := @PML.Tests.Correspondence.Deep.Ax4d
example := @PML.Tests.Correspondence.Deep.not_AxTd
example := @PML.Tests.Correspondence.Deep.not_AxBd
example := @PML.Tests.Correspondence.Deep.not_Ax4d
example := @PML.Tests.Correspondence.Deep.AxTd_vacuous
example := @PML.Tests.Correspondence.Deep.AxTdOn_refl_but_not_AxTd
example := @PML.Tests.LocalAxioms.Deep.alt_T_vacuous
example := @PML.Tests.LocalAxioms.Deep.alt_B_vacuous
example := @PML.Tests.LocalAxioms.Deep.alt_4_vacuous
example := @PML.Tests.LocalAxioms.Deep.alt_T_F3_vacuous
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

end PML.CADE.PMLinHOL_deep_further_tests_1_alt
