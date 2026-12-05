-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Basic
import PML.Tests.Correspondence
import PML.Tests.Countermodels
import PML.Tests.EmbeddingCountermodels

/-! # Maximal-shallow basic tests

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

Every Isabelle theorem proved by `simp`/`blast`/`smt` is a Lean theorem.  The
correspondence statements left as `oops` (`cM`, where Sledgehammer found a
proof, and `cBb`, `c4b`, where it did not) are proved in Lean.  Every Nitpick counterexample
(`reflexive R ⟶ 4`, modal collapse, the `.3` formula
`□(□φ ⊃ □ψ) ∨ □(□ψ ⊃ □φ)`, and `◇□φ ⊃ □◇φ`) is an explicit finite
countermodel stated for the maximal shallow embedding itself (via
`PML.Tests.EmbeddingCountermodels.RefutedOn`, which covers all three
embeddings at once).

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_shallow_tests

example := @PML.Tests.Basic.Maximal.H1
example := @PML.Tests.Basic.Maximal.H2
example := @PML.Tests.Basic.Maximal.H3
example := @PML.Tests.Basic.Maximal.MP
example := @PML.Tests.Basic.Maximal.HCderived1
example := @PML.Tests.Basic.Maximal.HCderived2
example := @PML.Tests.Basic.Maximal.HCderived3
example := @PML.Tests.Basic.Maximal.HCderived4
example := @PML.Tests.Basic.Maximal.Nec
example := @PML.Tests.Basic.Maximal.Dist
example := @PML.Tests.Basic.Maximal.KB
example := @PML.Tests.Basic.Maximal.K4B
example := @PML.Tests.Correspondence.Maximal.cM
example := @PML.Tests.Correspondence.Maximal.cB
example := @PML.Tests.Correspondence.Maximal.c4
example := @PML.Tests.EmbeddingCountermodels.RefutedOn
example := @PML.Tests.EmbeddingCountermodels.refutedOn_of_model
example := @PML.Tests.EmbeddingCountermodels.ax4_refuted_KT
example := @PML.Tests.EmbeddingCountermodels.collapse_refuted_K
example := @PML.Tests.EmbeddingCountermodels.dot3_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.dot3_refuted_K
example := @PML.Tests.EmbeddingCountermodels.F2_refuted_K4
example := @PML.Tests.Countermodels.reflexive_not_transitive_witness

end PML.CADE.PMLinHOL_shallow_tests
