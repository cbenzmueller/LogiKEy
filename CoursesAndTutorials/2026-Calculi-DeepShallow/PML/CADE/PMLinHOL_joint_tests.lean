-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Joint
import PML.Tests.EmbeddingCountermodels

/-! # Joint deep/maximal/minimal tests

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The Lean port also formalizes the source’s fixed-model S5 non-converse and identifies the definitions named `S4d/s/m` as B+4 (KB4), not T+4 (standard S4).

The source abbreviations `AxTd`, `AxTs`, `KTd`, `S5d`, … are written with
`⊨ᵈ`/`⊨ˢ` and therefore quantify over every accessibility relation; they are
false, so every lemma assuming them is vacuous (`GlobalSource`,
`Correspondence.Deep.not_AxTd`, …).  The Lean cube notions `AxTdOn`,
`AxTsOn`, … fix `R` and are the meaningful counterparts.  The F2/F3/F4
countermodels are stated for all three embeddings.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_joint_tests

example := @PML.Tests.Joint.deepS5_iff_maxS5
example := @PML.Tests.Joint.deepS5_to_minS5
example := @PML.Tests.Joint.Counterexamples.minS5_does_not_imply_deepS5
example := @PML.Tests.Joint.Deep.F1_K
example := @PML.Tests.Joint.Maximal.F1_K
example := @PML.Tests.Joint.Minimal.F1_K
example := @PML.Tests.Joint.Deep.F2_KB
example := @PML.Tests.Joint.Maximal.F2_KB
example := @PML.Tests.Joint.Minimal.F2_KB
example := @PML.Tests.Joint.Counterexamples.F3_fails_even_S5
example := @PML.Tests.Joint.Deep.F4_KT
example := @PML.Tests.Joint.Maximal.F4_KT
example := @PML.Tests.Joint.Minimal.F4_KT
example := @PML.Tests.Joint.Deep.F4_KB4
example := @PML.Tests.Joint.Maximal.F4_KB4
example := @PML.Tests.Joint.Minimal.F4_KB4
example := @PML.Tests.Joint.Counterexamples.F4_fails_K4
example := @PML.Tests.Joint.Counterexamples.F4_fails_KB
example := @PML.Tests.Joint.Cube.minimalKTB_iff
example := @PML.Tests.Joint.Cube.minimalS4_iff
example := @PML.Tests.Joint.Cube.minimalKB4_iff
example := @PML.Tests.Joint.Cube.minimalS5_iff
example := @PML.Tests.Joint.Cube.maximalKTB_iff
example := @PML.Tests.Joint.Cube.maximalS4_iff
example := @PML.Tests.Joint.Cube.maximalKB4_iff
example := @PML.Tests.Joint.Cube.maximalS5_iff
example := @PML.Tests.Joint.Cube.deepKTB_iff
example := @PML.Tests.Joint.Cube.deepS4_iff
example := @PML.Tests.Joint.Cube.deepKB4_iff
example := @PML.Tests.Joint.Cube.deepS5_iff
example := @PML.Tests.Joint.SourceS4Typo.minimalSchema_iff_KB4
example := @PML.Tests.Joint.SourceS4Typo.maximalSchema_iff_KB4
example := @PML.Tests.Joint.SourceS4Typo.deepSchema_iff_KB4
example := @PML.Tests.EmbeddingCountermodels.jointF2_refuted_S4
example := @PML.Tests.EmbeddingCountermodels.jointF3_refuted_S5
example := @PML.Tests.EmbeddingCountermodels.jointF4_refuted_K4
example := @PML.Tests.EmbeddingCountermodels.jointF4_refuted_KB
example := @PML.Tests.Joint.GlobalSource.S5d
example := @PML.Tests.Joint.GlobalSource.S5s
example := @PML.Tests.Joint.GlobalSource.F3d
example := @PML.Tests.Joint.GlobalSource.not_KTd
example := @PML.Tests.Joint.GlobalSource.not_KBd
example := @PML.Tests.Joint.GlobalSource.not_K4d
example := @PML.Tests.Joint.GlobalSource.not_S5d
example := @PML.Tests.Joint.GlobalSource.not_S5s
example := @PML.Tests.Joint.GlobalSource.not_F3d
example := @PML.Tests.Joint.GlobalSource.S5d_proves_F3d
example := @PML.Tests.Correspondence.Deep.AxTd
example := @PML.Tests.Correspondence.Deep.not_AxTd
example := @PML.Tests.Correspondence.Deep.AxTd_vacuous
example := @PML.Tests.Correspondence.Maximal.AxTs
example := @PML.Tests.Correspondence.Maximal.not_AxTs
example := @PML.Tests.Correspondence.Maximal.not_AxBs
example := @PML.Tests.Correspondence.Maximal.not_Ax4s
example := @PML.Tests.Correspondence.Maximal.AxTs_vacuous

end PML.CADE.PMLinHOL_joint_tests
