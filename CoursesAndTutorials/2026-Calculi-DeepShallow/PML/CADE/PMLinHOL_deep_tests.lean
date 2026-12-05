-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Basic
import PML.Tests.Correspondence
import PML.Tests.Countermodels
import PML.Tests.EmbeddingCountermodels

/-! # Deep basic tests

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

Every Isabelle theorem proved by `simp`/`blast`/`smt` is a Lean theorem.  The
correspondence statements left as `oops` because Sledgehammer found no proof
(`cM`, `cBb`, `c4b`) are proved in Lean.  Every Nitpick counterexample
(`reflexive R ⟶ 4`, modal collapse, the `.3` formula
`□(□φ ⊃ □ψ) ∨ □(□ψ ⊃ □φ)`, and `◇□φ ⊃ □◇φ`) is an explicit finite
countermodel stated for the deep embedding itself (via
`PML.Tests.EmbeddingCountermodels.RefutedOn`, which covers all three
embeddings at once).

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_deep_tests

example := @PML.Tests.Basic.Deep.H1
example := @PML.Tests.Basic.Deep.H2
example := @PML.Tests.Basic.Deep.H3
example := @PML.Tests.Basic.Deep.MP
example := @PML.Tests.Basic.Deep.HCderived1
example := @PML.Tests.Basic.Deep.HCderived2
example := @PML.Tests.Basic.Deep.HCderived3
example := @PML.Tests.Basic.Deep.HCderived4
example := @PML.Tests.Basic.Deep.Nec
example := @PML.Tests.Basic.Deep.Dist
example := @PML.Tests.Basic.Deep.KB
example := @PML.Tests.Basic.Deep.K4B
example := @PML.Tests.Correspondence.Deep.cM_forward
example := @PML.Tests.Correspondence.Deep.cM_reverse
example := @PML.Tests.Correspondence.Deep.cB_forward
example := @PML.Tests.Correspondence.Deep.cB_reverse
example := @PML.Tests.Correspondence.Deep.c4_forward
example := @PML.Tests.Correspondence.Deep.c4_reverse
example := @PML.Tests.EmbeddingCountermodels.RefutedOn
example := @PML.Tests.EmbeddingCountermodels.refutedOn_of_model
example := @PML.Tests.EmbeddingCountermodels.ax4_refuted_KT
example := @PML.Tests.EmbeddingCountermodels.collapse_refuted_K
example := @PML.Tests.EmbeddingCountermodels.dot3_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.dot3_refuted_K
example := @PML.Tests.EmbeddingCountermodels.F2_refuted_K4
example := @PML.Tests.Countermodels.reflexive_not_transitive_witness

end PML.CADE.PMLinHOL_deep_tests
