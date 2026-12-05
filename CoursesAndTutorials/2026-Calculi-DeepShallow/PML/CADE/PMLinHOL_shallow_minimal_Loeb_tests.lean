-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Loeb
import PML.Tests.EmbeddingCountermodels

/-! # Minimal Löb tests

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

Unlike the exploratory `oops` commands, Lean proves the full frame characterization: Löb validity iff transitivity and converse well-foundedness; the unrestricted axiom (`Loeb1`, Nitpick) is explicitly refuted on a reflexive singleton, stated for all three embeddings (`loeb_refuted_S5`, `loeb_refuted_K`).

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_shallow_minimal_Loeb_tests

example := @PML.Tests.Loeb.Minimal.FormulaLoeb
example := @PML.Tests.Loeb.Minimal.valid_of_frame
example := @PML.Tests.Loeb.Minimal.frame_characterization
example := @PML.Tests.Loeb.Minimal.irreflexive_of_validity
example := @PML.Tests.Countermodels.loeb_fails_on_reflexive_singleton
example := @PML.Tests.EmbeddingCountermodels.loeb_refuted_S5
example := @PML.Tests.EmbeddingCountermodels.loeb_refuted_K

end PML.CADE.PMLinHOL_shallow_minimal_Loeb_tests
