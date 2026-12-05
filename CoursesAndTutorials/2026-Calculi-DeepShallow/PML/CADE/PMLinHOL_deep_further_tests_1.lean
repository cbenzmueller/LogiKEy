-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.LocalAxioms

/-! # Deep F1–F10 axiomatic/semantic experiments

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The source repeats each formula under eight modal classes given by *local*
schematic axioms at the current world:
`∀w:W. (∀φ. ⟨W,R,V⟩,w ⊨ᵈ □ᵈφ ⊃ᵈ φ) ∧ … ⟶ ⟨W,R,V⟩,w ⊨ᵈ F`.  These are
`PML.Tests.LocalAxioms.Deep.LocT/LocB/Loc4`.  Every row for which the source
finds a proof is proved from the weakest single local schema (F1, F5 from
local 4; F2, F8 from local B; F9, F10 from local T).  Every remaining row
(Nitpick counterexample or no result) is refuted: by the frame countermodels,
which carry over because frame conditions imply the local schemata, and, for
the rows that hold on the frame class but not under the local schemata (F3,
F6, F7 under local KB4/S5; F4 under every local class; F8 under local KT/S4),
by finite models satisfying the local schemata only at the evaluation world
(`F*_not_local_*`).  So every row of the source is decided.  The positive frame
theorems are listed as well.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_deep_further_tests_1

example := @PML.Tests.LocalAxioms.Deep.LocT
example := @PML.Tests.LocalAxioms.Deep.LocB
example := @PML.Tests.LocalAxioms.Deep.Loc4
example := @PML.Tests.LocalAxioms.Deep.locT_of_reflexive
example := @PML.Tests.LocalAxioms.Deep.locB_of_symmetric
example := @PML.Tests.LocalAxioms.Deep.loc4_of_transitive
example := @PML.Tests.LocalAxioms.Deep.F1_of_loc4
example := @PML.Tests.LocalAxioms.Deep.F5_of_loc4
example := @PML.Tests.LocalAxioms.Deep.F2_of_locB
example := @PML.Tests.LocalAxioms.Deep.F8_of_locB
example := @PML.Tests.LocalAxioms.Deep.F9_of_locT
example := @PML.Tests.LocalAxioms.Deep.F10_of_locT
example := @PML.Tests.LocalAxioms.Deep.LocalValidOn
example := @PML.Tests.LocalAxioms.Deep.not_localValidOn_of_refuted
example := @PML.Tests.LocalAxioms.Deep.F1_not_local_KTB
example := @PML.Tests.LocalAxioms.Deep.F2_not_local_S4
example := @PML.Tests.LocalAxioms.Deep.F3_not_local_S4
example := @PML.Tests.LocalAxioms.Deep.F3_not_local_KTB
example := @PML.Tests.LocalAxioms.Deep.F4_not_local_KT
example := @PML.Tests.LocalAxioms.Deep.F5_not_local_KTB
example := @PML.Tests.LocalAxioms.Deep.F6_not_local_KTB
example := @PML.Tests.LocalAxioms.Deep.F6_not_local_S4
example := @PML.Tests.LocalAxioms.Deep.F7_not_local_KTB
example := @PML.Tests.LocalAxioms.Deep.F7_not_local_S4
example := @PML.Tests.LocalAxioms.Deep.F8_not_local_K4
example := @PML.Tests.LocalAxioms.Deep.F9_not_local_KB4
example := @PML.Tests.LocalAxioms.Deep.F10_not_local_KB4
example := @PML.Tests.LocalAxioms.Deep.locT_of_refl_at
example := @PML.Tests.LocalAxioms.Deep.locB_of_sym_at
example := @PML.Tests.LocalAxioms.Deep.loc4_of_trans_at
example := @PML.Tests.LocalAxioms.Deep.LocS5
example := @PML.Tests.LocalAxioms.Deep.not_localValidOn_of_model
example := @PML.Tests.LocalAxioms.Deep.star_locS5
example := @PML.Tests.LocalAxioms.Deep.F3_not_local_S5
example := @PML.Tests.LocalAxioms.Deep.F4_not_local_S5
example := @PML.Tests.LocalAxioms.Deep.F6_not_local_S5
example := @PML.Tests.LocalAxioms.Deep.F7_not_local_S5
example := @PML.Tests.LocalAxioms.Deep.F8_not_local_S4
example := @PML.Tests.FormulaSuite.Deep.F1
example := @PML.Tests.FormulaSuite.Deep.f1_of_transitive
example := @PML.Tests.FormulaSuite.Deep.F2
example := @PML.Tests.FormulaSuite.Deep.f2_of_symmetric
example := @PML.Tests.FormulaSuite.Deep.F3
example := @PML.Tests.FormulaSuite.Deep.f3_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Deep.F4
example := @PML.Tests.FormulaSuite.Deep.f4_of_symmetric
example := @PML.Tests.FormulaSuite.Deep.f4_of_transitive
example := @PML.Tests.FormulaSuite.Deep.F5
example := @PML.Tests.FormulaSuite.Deep.f5_of_transitive
example := @PML.Tests.FormulaSuite.Deep.F6
example := @PML.Tests.FormulaSuite.Deep.f6_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Deep.F7
example := @PML.Tests.FormulaSuite.Deep.f7_of_symmetric_transitive
example := @PML.Tests.FormulaSuite.Deep.F8
example := @PML.Tests.FormulaSuite.Deep.f8_of_reflexive
example := @PML.Tests.FormulaSuite.Deep.f8_of_symmetric
example := @PML.Tests.FormulaSuite.Deep.F9
example := @PML.Tests.FormulaSuite.Deep.f9_of_reflexive
example := @PML.Tests.FormulaSuite.Deep.F10
example := @PML.Tests.FormulaSuite.Deep.f10_of_reflexive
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

end PML.CADE.PMLinHOL_deep_further_tests_1
