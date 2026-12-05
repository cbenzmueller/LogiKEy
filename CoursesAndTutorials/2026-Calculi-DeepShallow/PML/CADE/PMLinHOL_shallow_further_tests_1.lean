-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.FormulaSuite
import PML.Tests.EmbeddingCountermodels

/-! # Maximal F1–F10 axiomatic/semantic experiments

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The source repeats each formula under eight modal classes, stated with
*local* schematic axioms at the current world (`∀φ. ⟨W,R,V⟩,w ⊨ˢ □ˢφ ⊃ˢ φ`, …)
ranging over all maximal-shallow formulas `σ`.  Because `σ` contains arbitrary
functions of `W R V w`, such a local schema is equivalent to the corresponding
frame condition *at `w` only* (e.g. take `φ := λ_ _ _ v. R w v`).  This Lean
wrapper lists the weakest positive *frame* theorems and the finite
countermodels of `PML.Tests.EmbeddingCountermodels` (stated for the maximal
embedding); since frame conditions imply the local schemata, these
countermodels also refute the corresponding local-schema rows.
The local-schema rows themselves are formalized only for the deep embedding
(`PML.Tests.LocalAxioms.Deep`), where F3, F4, F6, F7, F8 turn out to fail under
the local schemata although they hold on the frame classes; the same pointwise
models refute the maximal local rows, but this is not restated here.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_shallow_further_tests_1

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

end PML.CADE.PMLinHOL_shallow_further_tests_1
