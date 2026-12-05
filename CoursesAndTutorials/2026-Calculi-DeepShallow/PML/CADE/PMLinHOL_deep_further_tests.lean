-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Basic

/-! # Deep further tests

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The last declaration follows the source’s interactive Hilbert-style derivation through necessitation, distribution, and the diamond form of K.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_deep_further_tests

example := @PML.Tests.Basic.Deep.K_Dia
example := @PML.Tests.Basic.Deep.Sider610
example := @PML.Tests.Basic.Deep.Sider610_hilbert

end PML.CADE.PMLinHOL_deep_further_tests
