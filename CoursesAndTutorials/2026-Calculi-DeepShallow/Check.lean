-- Christoph Benzmüller and Luca Pasetto, 2026
import PML

open PML
open scoped PML.DeepModal PML.MaxModal PML.MinModal

-- Core embeddings and translations.
#check Deep.Formula
#check Deep.eval
#check Deep.Valid
#check MaximalShallow.Formula
#check MinimalShallow.Formula
#check Translation.toMax
#check Translation.toMin
#check ModalSimp.Deep.eval_conj
#check ModalSimp.Maximal.holds_disj
#check ModalSimp.Minimal.holds_diamond

-- Scoped notation and lightweight automation.
example {Atom : Type} {World : Type} (φ ψ : Deep.Formula Atom) :
    Deep.Valid World (φ ⟶ᵈ (ψ ⟶ᵈ φ)) := by
  modal_grind

example {World : Type} (R : Relation World)
    (φ ψ : MinimalShallow.Formula World) :
    MinimalShallow.Valid (□[R] (φ ⟶ᵐ ψ) ⟶ᵐ (□[R] φ ⟶ᵐ □[R] ψ)) := by
  intro w hboximp hboxφ v hwv
  exact hboximp v hwv (hboxφ v hwv)

-- Faithfulness of the three embeddings.
#check Faithfulness.deep_max_pointwise
#check Faithfulness.deepValid_iff_maxValid
#check Faithfulness.deep_min_pointwise
#check Faithfulness.max_min_pointwise
#check Faithfulness.deepFullValid_iff_minValidAllModels
#check Tests.FaithfulnessTests.MinimalSoundness.Sound1
#check Tests.FaithfulnessTests.MinimalSoundness.Sound2

-- Hilbert and normal-modal-logic tests.
#check Tests.Basic.Deep.H1
#check Tests.Basic.Deep.H2
#check Tests.Basic.Deep.H3
#check Tests.Basic.Deep.MP
#check Tests.Basic.Deep.Nec
#check Tests.Basic.Deep.Dist
#check Tests.Basic.Maximal.K_Dia
#check Tests.Basic.Minimal.Sider610

-- F1--F10 positive and negative tests.
#check Tests.FormulaSuite.Deep.f1_of_transitive
#check Tests.FormulaSuite.Maximal.f3_of_symmetric_transitive
#check Tests.FormulaSuite.Minimal.f10_of_reflexive
#check Tests.Countermodels.F1_fails_on_KTB
#check Tests.Countermodels.F3_fails_on_S4
#check Tests.Countermodels.F6_fails_on_S4
#check Tests.Countermodels.F10_fails_on_KB4

-- Frame correspondences and modal cube.
#check Tests.Correspondence.reflexive_iff_axT
#check Tests.Correspondence.symmetric_iff_axB
#check Tests.Correspondence.transitive_iff_ax4
#check Tests.Correspondence.Deep.cM_reverse
#check Tests.Correspondence.Maximal.cB
#check Tests.Correspondence.Minimal.c4
#check Tests.Joint.Cube.deepS5_iff
#check Tests.Joint.Cube.maximalS5_iff
#check Tests.Joint.Cube.minimalS5_iff

-- Löb correspondence, joint tests, and source-level diagnostics.
#check Tests.Loeb.Deep.frame_characterization
#check Tests.Loeb.Maximal.frame_characterization
#check Tests.Loeb.Minimal.frame_characterization
#check Tests.Countermodels.loeb_fails_on_reflexive_singleton
#check Tests.Joint.deepS5_iff_maxS5
#check Tests.Joint.deepS5_to_minS5
#check Tests.Joint.Counterexamples.minS5_does_not_imply_deepS5
#check Tests.Joint.SourceS4Typo.deepSchema_iff_KB4
#check Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_sixth_probe
#check Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_seventh_probe

-- Hilbert calculi for the deep embedding and their soundness.
#check Deep.Calculus.Deriv
#check Deep.Calculus.Deriv.mono
#check Deep.Calculus.Deriv.imp_trans
#check Deep.Calculus.Deriv.box_mono
#check Deep.Calculus.S4
#check Deep.Calculus.S5
#check Deep.Soundness.soundness
#check Deep.Soundness.soundness_theorem
#check Deep.Soundness.K_valid
#check Deep.Soundness.S4_valid
#check Deep.Soundness.S5_valid
#check Deep.Soundness.K_maxValid
#check Deep.Soundness.S5_minValid
#check Tests.Calculus.T_not_in_K
#check Tests.Calculus.B_not_in_S4
#check Tests.Calculus.Four_not_in_KTB
#check Tests.Calculus.Five_not_in_S4
#check Tests.Calculus.F3_not_in_S4
#check Tests.Calculus.loeb_not_in_K
#check Tests.Calculus.K_lt_KT
#check Tests.Calculus.KT_lt_S4
#check Tests.Calculus.S4_KB4_incomparable
#check Tests.Calculus.deduction_theorem_fails

example {Atom : Type} (φ ψ : Deep.Formula Atom) :
    ⊢[Deep.Calculus.S4] (φ ⟶ᵈ (ψ ⟶ᵈ φ)) :=
  Deep.Calculus.Deriv.h1 φ ψ

-- Abstract consistency, model existence, and completeness.
#check Deep.AbstractConsistency.IsACC
#check Deep.AbstractConsistency.IsACC.not_both
#check Deep.AbstractConsistency.lindenbaum
#check Deep.ModelExistence.truth_lemma
#check Deep.ModelExistence.model_existence
#check Deep.ModelExistence.canonR_equivalence
#check Deep.Calculus.Deriv.dne
#check Deep.Calculus.Deriv.reductio
#check Deep.Calculus.Deriv.impList_box
#check Deep.Completeness.consistent_acc
#check Deep.Completeness.completeness_of_class
#check Deep.Completeness.K_complete
#check Deep.Completeness.S4_complete
#check Deep.Completeness.S5_complete
#check Deep.Completeness.K_iff
#check Deep.Completeness.S5_iff
#check Deep.Completeness.S5_iff_KTB4
#check Deep.Completeness.strong_completeness_of_class
#check Deep.Completeness.S5_strong_complete
#check Tests.Completeness.S5_derives_Four
#check Tests.Completeness.F1_in_K4
#check Tests.Completeness.canon_K_nonempty

-- Soundness and completeness with respect to the shallow embeddings.
#check Deep.Completeness.iff_maxValid_of_class
#check Deep.Completeness.iff_minValid_of_class
#check Deep.Completeness.K_iff_maxValid
#check Deep.Completeness.S4_iff_minValid
#check Deep.Completeness.S5_iff_maxValid
#check Deep.Completeness.S5_iff_minValid

-- Countermodels stated for the embeddings, local schemata, global-schema
-- vacuity, and the refuted maximal-image soundness statements.
#check Tests.EmbeddingCountermodels.RefutedOn
#check Tests.EmbeddingCountermodels.refutedOn_of_model
#check Tests.EmbeddingCountermodels.dot3_refuted_S4
#check Tests.EmbeddingCountermodels.F10_refuted_KB4
#check Tests.EmbeddingCountermodels.loeb_refuted_S5
#check Tests.LocalAxioms.Deep.F1_of_loc4
#check Tests.LocalAxioms.Deep.F9_of_locT
#check Tests.LocalAxioms.Deep.alt_T_vacuous
#check Tests.LocalAxioms.Minimal.F1_of_Ax4m
#check Tests.Correspondence.Deep.not_AxTd
#check Tests.Correspondence.Maximal.not_AxTs
#check Tests.Joint.GlobalSource.S5d_proves_F3d
#check Tests.FaithfulnessTests.MaximalImage.Sound3_fails
#check Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_sixth_probe_general

-- The remaining logics of the modal cube: D, seriality, the bounded frame
-- classes, and the fifteen-logic cube.
#check Serial
#check SerialOn
#check Deep.Calculus.Schema.D
#check Deep.Calculus.KD
#check Deep.Calculus.KD45
#check Deep.Calculus.Examples.KT_D
#check Deep.Calculus.Examples.KT_of_KD
#check Deep.Soundness.FrameClass
#check Deep.Soundness.ValidOnFrames
#check Deep.Soundness.soundness_on
#check Deep.Soundness.D_sound
#check Deep.Soundness.KD45_valid
#check Deep.ModelExistence.canonR_serial
#check Deep.Completeness.completeness_of_frames
#check Deep.Completeness.KD_complete
#check Deep.Completeness.KD_iff
#check Deep.Completeness.KD45_iff
#check Deep.Completeness.KB5_iff_KB4
#check Deep.Completeness.KD_strong_complete
#check Deep.Completeness.KD45_iff_maxValid
#check Deep.Completeness.KD45_iff_minValid
#check Tests.Cube.D_not_in_K
#check Tests.Cube.T_not_in_KD45
#check Tests.Cube.B_not_in_KD45
#check Tests.Cube.Four_not_in_KD5
#check Tests.Cube.KD_lt_KT
#check Tests.Cube.KDB_lt_KTB
#check Tests.Cube.K45_lt_KB4
#check Tests.Cube.KD4_lt_S4
#check Deep.Soundness.G_sound
#check Deep.Soundness.Alt1_sound
#check Deep.ModelExistence.canonR_functional
#check Deep.Completeness.canonR_confluent
#check Deep.Completeness.S4_2_iff
#check Deep.Completeness.KDAlt1_iff
#check Deep.Completeness.S5_of_S4_2
#check Deep.Completeness.S4_2_strong_complete
#check Deep.Completeness.KDAlt1_iff_maxValid
#check Deep.Completeness.S4_2_iff_minValid
#check Tests.Extensions.S4_lt_S4_2
#check Tests.Extensions.S4_2_lt_S5
#check Tests.Extensions.KD_lt_KDAlt1
#check Tests.Extensions.KDAlt1_KT_incomparable
#check @Deep.Calculus.Deriv.weaken_axioms
#check Tests.Cube.K45_lt_KD45
#check Tests.Cube.KD45_lt_S5
#check Tests.Cube.KB5_derives_Four
#check Tests.Cube.F2_in_K5

-- Uniform substitution.
#check Deep.Formula.subst
#check Deep.eval_subst
#check Deep.Soundness.ValidOnFrames.subst
#check Deep.Calculus.Schema.SubstClosed
#check Deep.Calculus.Deriv.subst
#check Deep.Calculus.Deriv.subst_theorem
#check Deep.Calculus.S5_substClosed
#check Deep.Calculus.KD45_substClosed
#check Deep.Calculus.Schema.G_substClosed
#check Deep.Calculus.Schema.Alt1_substClosed
#check Deep.Calculus.S4_2_substClosed
#check Deep.Calculus.KDAlt1_substClosed

-- Bisimulation invariance and the Hennessy–Milner theorem.
#check Deep.Bisimulation.Bisim
#check Deep.Bisimulation.ModEquiv
#check Deep.Bisimulation.invariance
#check Deep.Bisimulation.invariance_max
#check Deep.Bisimulation.invariance_min
#check Deep.Bisimulation.ImageFinite
#check Deep.Bisimulation.hennessy_milner
#check Deep.Bisimulation.modEquiv_iff_bisim
#check Tests.Bisimulation.loop_twoCycle_bisim
#check Tests.Bisimulation.no_formula_separates_irreflexive
#check Tests.Bisimulation.no_bisim_empty_loop
#check Tests.Bisimulation.loop_twoCycle_bisim_of_modEquiv

-- Compactness.
#check Deep.Compactness.Satisfiable
#check Deep.Compactness.FinitelySatisfiable
#check Deep.Compactness.consistent_of_finitelySatisfiable
#check Deep.Compactness.compactness
#check Deep.Compactness.satisfiable_iff_finitelySatisfiable
#check Deep.Compactness.K_compactness
#check Deep.Compactness.KD_compactness
#check Deep.Compactness.S5_compactness

-- Axiom audit: these key results use only Lean's standard axioms
-- (no `sorryAx`, no project-specific `axiom`).
/-- info: 'PML.Faithfulness.deep_max_pointwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Faithfulness.deep_max_pointwise
/-- info: 'PML.Faithfulness.deepValid_iff_maxValid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Faithfulness.deepValid_iff_maxValid
/-- info: 'PML.Faithfulness.deep_min_pointwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Faithfulness.deep_min_pointwise
/-- info: 'PML.Tests.Basic.Deep.H1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Basic.Deep.H1
/-- info: 'PML.Tests.Loeb.Deep.frame_characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Loeb.Deep.frame_characterization
/-- info: 'PML.Tests.Joint.Cube.deepS5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Joint.Cube.deepS5_iff
/-- info: 'PML.Tests.EmbeddingCountermodels.dot3_refuted_S4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.EmbeddingCountermodels.dot3_refuted_S4
/-- info: 'PML.Tests.EmbeddingCountermodels.F1_refuted_KTB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.EmbeddingCountermodels.F1_refuted_KTB
/-- info: 'PML.Tests.LocalAxioms.Deep.F5_of_loc4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.LocalAxioms.Deep.F5_of_loc4
/-- info: 'PML.Tests.FaithfulnessTests.MaximalImage.Sound3_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.FaithfulnessTests.MaximalImage.Sound3_fails
/-- info: 'PML.Tests.Correspondence.Deep.not_AxTd' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Tests.Correspondence.Deep.not_AxTd

-- The soundness, abstract-consistency, model-existence, and completeness
-- results, and the soundness-and-completeness theorems with respect to the
-- shallow embeddings, likewise use only the standard axioms.
/-- info: 'PML.Deep.Soundness.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Soundness.soundness
/-- info: 'PML.Deep.AbstractConsistency.lindenbaum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.AbstractConsistency.lindenbaum
/-- info: 'PML.Deep.ModelExistence.truth_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.ModelExistence.truth_lemma
/-- info: 'PML.Deep.ModelExistence.model_existence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.ModelExistence.model_existence
/-- info: 'PML.Deep.Completeness.consistent_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.consistent_acc
/-- info: 'PML.Deep.Completeness.completeness_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.completeness_of_class
/-- info: 'PML.Deep.Completeness.K_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.K_iff
/-- info: 'PML.Deep.Completeness.S5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S5_iff
/-- info: 'PML.Deep.Completeness.S5_iff_KTB4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S5_iff_KTB4
/-- info: 'PML.Deep.Completeness.strong_completeness_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.strong_completeness_of_class
/-- info: 'PML.Deep.Completeness.local_strong_completeness_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.local_strong_completeness_of_class
/-- info: 'PML.Deep.Completeness.iff_maxValid_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.iff_maxValid_of_class
/-- info: 'PML.Deep.Completeness.iff_minValid_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.iff_minValid_of_class
/-- info: 'PML.Deep.Completeness.S5_iff_minValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S5_iff_minValid

-- The extensions use only the standard axioms as well; the purely syntactic
-- results use none, and bisimulation invariance uses none.
/-- info: 'PML.Deep.Completeness.KD_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KD_iff
/-- info: 'PML.Deep.Completeness.KD45_iff_maxValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KD45_iff_maxValid
/-- info: 'PML.Deep.Completeness.KB5_iff_KB4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KB5_iff_KB4
/-- info: 'PML.Deep.Calculus.Examples.KT_of_KD' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Deep.Calculus.Examples.KT_of_KD
/-- info: 'PML.Deep.ModelExistence.canonR_serial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.ModelExistence.canonR_serial
/-- info: 'PML.Deep.Completeness.canonR_confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.canonR_confluent
/-- info: 'PML.Deep.Completeness.S4_2_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S4_2_iff
/-- info: 'PML.Deep.Completeness.KDAlt1_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KDAlt1_iff
/-- info: 'PML.Tests.Cube.CubeLogic.cube_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Cube.CubeLogic.cube_order
/-- info: 'PML.Tests.Cube.CubeLogic.not_included' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Cube.CubeLogic.not_included
/-- info: 'PML.Tests.Cube.CubeLogic.cube_noninclusions' does not depend on any axioms -/
#guard_msgs in
#print axioms Tests.Cube.CubeLogic.cube_noninclusions
/-- info: 'PML.Deep.eval_restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.eval_restrict
/-- info: 'PML.Tests.Cube.serial_not_enough_for_D' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Tests.Cube.serial_not_enough_for_D
/-- info: 'PML.Tests.Cube.oneWorld_valid_4B5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Cube.oneWorld_valid_4B5
/-- info: 'PML.Deep.Completeness.eval_embed' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Completeness.eval_embed
/-- info: 'PML.Deep.Completeness.complete_of_injection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.complete_of_injection
/-- info: 'PML.Deep.Completeness.KD45_iff_of_injection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KD45_iff_of_injection
/-- info: 'PML.Tests.Cube.CubeLogic.cube_edges_fig' does not depend on any axioms -/
#guard_msgs in
#print axioms Tests.Cube.CubeLogic.cube_edges_fig
/-- info: 'PML.Tests.Bisimulation.hennessy_milner_needs_atoms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Bisimulation.hennessy_milner_needs_atoms
/-- info: 'PML.Tests.Bisimulation.shallow_not_bisim_invariant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Tests.Bisimulation.shallow_not_bisim_invariant
/-- info: 'PML.Deep.Bisimulation.invariance' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Bisimulation.invariance
/-- info: 'PML.Deep.Bisimulation.hennessy_milner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Bisimulation.hennessy_milner
/-- info: 'PML.Deep.Compactness.compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Compactness.compactness
/-- info: 'PML.Deep.eval_subst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Deep.eval_subst
/-- info: 'PML.Deep.Calculus.Deriv.subst_theorem' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Calculus.Deriv.subst_theorem
/-- info: 'PML.Deep.Calculus.S4_2_substClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Calculus.S4_2_substClosed
/-- info: 'PML.Deep.Calculus.KDAlt1_substClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Calculus.KDAlt1_substClosed

-- Normal modal logics as bundles (`PML.Logic`): one structure, generic
-- soundness, completeness, strong completeness, shallow transfer, semantic
-- inclusion and compactness, and one instance per logic.
#check Deep.Logic
#check Deep.Logic.Canonical
#check @Deep.Logic.valid
#check @Deep.Logic.complete
#check @Deep.Logic.iff
#check @Deep.Logic.strong_complete
#check @Deep.Logic.iff_maxValid
#check @Deep.Logic.iff_minValid
#check @Deep.Logic.iff_minValid_of_full
#check @Deep.Logic.le_of_frames
#check @Deep.Logic.iff_of_frames
#check @Deep.Logic.compactness
#check Deep.Logic.KT
#check Deep.Logic.KD45
#check Deep.Logic.S4_2/-- info: 'PML.Deep.Logic.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.valid
/-- info: 'PML.Deep.Logic.iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.iff
/-- info: 'PML.Deep.Logic.strong_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.strong_complete
/-- info: 'PML.Deep.Logic.iff_maxValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.iff_maxValid
/-- info: 'PML.Deep.Logic.iff_minValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.iff_minValid
/-- info: 'PML.Deep.Logic.le_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.le_of_frames
/-- info: 'PML.Deep.Logic.compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.compactness

-- S4.3, density and Tr (PML.Sahlqvist): frame conditions, soundness, canonical
-- frame conditions, completeness, transfer, inclusions and separations.
#check WeaklyConnectedOn
#check DenseOn
#check TrivialOn
#check weaklyConnectedOn_full_iff
#check Deep.Calculus.Schema.Dot3
#check Deep.Calculus.S4_3
#check Deep.Calculus.KDe
#check Deep.Calculus.Triv
#check Deep.Soundness.Dot3_sound
#check Deep.Soundness.Dense_sound
#check Deep.Soundness.Tr_sound
#check Deep.ModelExistence.canonR_weaklyConnected
#check Deep.ModelExistence.canonR_trivial
#check Deep.Completeness.canonR_dense
#check Deep.Completeness.thm_of_valid
#check Deep.Completeness.S4_3_iff
#check Deep.Completeness.KDe_strong_complete
#check Deep.Completeness.Triv_iff_minValid
#check Deep.Completeness.S4_3_of_S4_2
#check Deep.Calculus.Triv_of_S5
#check Deep.Calculus.S4_3_substClosed
#check Tests.Sahlqvist.S4_2_lt_S4_3
#check Tests.Sahlqvist.S4_3_lt_S5
#check Tests.Sahlqvist.S5_lt_Triv
#check Tests.Sahlqvist.K_lt_KDe
#check Tests.Sahlqvist.KDe_lt_KT
#check Tests.Calculus.ProperSublogicOver
/-- info: 'PML.Deep.ModelExistence.canonR_weaklyConnected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.ModelExistence.canonR_weaklyConnected
/-- info: 'PML.Deep.ModelExistence.canonR_trivial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Deep.ModelExistence.canonR_trivial
/-- info: 'PML.Deep.Completeness.canonR_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.canonR_dense
/-- info: 'PML.Deep.Completeness.S4_3_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S4_3_iff
/-- info: 'PML.Deep.Completeness.KDe_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KDe_iff
/-- info: 'PML.Deep.Completeness.Triv_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.Triv_iff
/-- info: 'PML.Deep.Calculus.Triv_of_S5' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Calculus.Triv_of_S5
/-- info: 'PML.Deep.Calculus.S4_3_substClosed' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Calculus.S4_3_substClosed
/-- info: 'PML.Tests.Sahlqvist.S4_2_lt_S4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.Sahlqvist.S4_2_lt_S4_3

-- Completeness over arbitrary atom types.  Nothing to transport: the
-- Lindenbaum lemma runs through the internal Zorn's lemma, which never looks
-- at the atoms, so the X_iff, X_iff_maxValid and X_iff_minValid families and
-- the semantic inclusions hold over an arbitrary atom type as stated.  The
-- renaming layer that used to stand here, and the Uniform wrapper over a
-- family of logics indexed by atom type, are gone with it.
#check Deep.AbstractConsistency.Chain
#check Deep.AbstractConsistency.Union
#check @Deep.AbstractConsistency.list_subset_chain
#check Deep.AbstractConsistency.Infl
#check @Deep.AbstractConsistency.Reach
#check Deep.AbstractConsistency.Normal
#check @Deep.AbstractConsistency.zorn
#check @Deep.Logic.iff
#check @Deep.Logic.iff_maxValid
#check @Deep.Logic.iff_minValid
#check @Deep.Logic.le_of_frames
#check Deep.Completeness.KD45_iff
/-- info: 'PML.Deep.AbstractConsistency.zorn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.AbstractConsistency.zorn
/-- info: 'PML.Deep.AbstractConsistency.lindenbaum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.AbstractConsistency.lindenbaum
/-- info: 'PML.Deep.Logic.iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Logic.iff

-- Subformulas, filtration (smallest, Lemmon, equivalence) and the finite model
-- property with the bound 2 ^ 
-- subformulas
-- , for K, KT, KB, KTB, KD, KDB, K4, S4,
-- KD4, S5 and KTB4; no Enumerable assumption.
#check Deep.Formula.subformulas
#check Deep.Formula.subformulas_trans
#check Deep.Formula.SubClosed
#check Deep.Formula.subClosed_subformulas
#check @Deep.powerList
#check Deep.length_powerList
#check Deep.filter_mem_powerList
#check Deep.Filtration.FWorld
#check Deep.Filtration.IsFiltration
#check @Deep.Filtration.filtration_lemma
#check @Deep.Filtration.fworld_finite
#check Deep.Filtration.smallest
#check Deep.Filtration.lemmon
#check Deep.Filtration.eqv
#check @Deep.Filtration.lemmon_transitive
#check @Deep.Filtration.eqv_equivalence
#check Deep.FiniteModelProperty.FiniteCountermodel
#check Deep.FiniteModelProperty.ValidOnFinite
#check @Deep.FiniteModelProperty.fmp_of_filtration_gen
#check @Deep.FiniteModelProperty.iff_finite_of_filtration_gen
#check @Deep.Completeness.KT_fmp
#check @Deep.Completeness.KD4_fmp
#check @Deep.Completeness.S5_iff_finite
#check @Deep.Completeness.KDB_iff_finite
#check Tests.Filtration.succ_filtered
/-- info: 'PML.Deep.Filtration.filtration_lemma' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Filtration.filtration_lemma
/-- info: 'PML.Deep.Filtration.fworld_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Filtration.fworld_finite
/--
info: 'PML.Deep.FiniteModelProperty.fmp_of_filtration_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Deep.FiniteModelProperty.fmp_of_filtration_gen
/-- info: 'PML.Deep.Completeness.KT_fmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KT_fmp
/-- info: 'PML.Deep.Completeness.KD4_fmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KD4_fmp
/-- info: 'PML.Deep.Completeness.S5_fmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S5_fmp
/-- info: 'PML.Deep.Completeness.K_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.K_iff_finite
/-- info: 'PML.Deep.Completeness.KD_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KD_iff_finite
/-- info: 'PML.Deep.Completeness.S4_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.S4_iff_finite
/-- info: 'PML.Deep.Completeness.KTB4_iff_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.KTB4_iff_finite

-- GL (PML.GL), a non-canonical logic: soundness by well-founded induction,
-- completeness on the finite trace model, over every atom type, transfer, and the
-- finite model property.
#check Deep.Calculus.Schema.Loeb
#check Deep.Calculus.GL
#check Deep.Soundness.Loeb_sound
#check Deep.Soundness.GL_sound
#check Deep.Completeness.GLWorld
#check Deep.Completeness.glR
#check @Deep.Completeness.glR_transitive
#check @Deep.Completeness.glR_converseWellFounded
#check @Deep.Completeness.gl_truth_lemma
#check @Deep.Completeness.GL_iff
#check @Deep.Completeness.GL_iff_maxValid
#check @Deep.Completeness.GL_iff_minValid
#check @Deep.Completeness.GL_fmp
#check @Deep.length_filter_lt
#check @Deep.finite_preds
#check Tests.GL.K4_lt_GL
#check Tests.GL.GL_S4_incomparable
#check Tests.GL.Con_not_in_GL
/-- info: 'PML.Deep.Soundness.Loeb_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Deep.Soundness.Loeb_sound
/-- info: 'PML.Deep.Completeness.glR_converseWellFounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.glR_converseWellFounded
/-- info: 'PML.Deep.Completeness.gl_truth_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.gl_truth_lemma
/-- info: 'PML.Deep.Completeness.GL_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.GL_iff
/-- info: 'PML.Deep.Completeness.GL_iff_maxValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.GL_iff_maxValid
/-- info: 'PML.Deep.Completeness.GL_iff_minValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.GL_iff_minValid
/-- info: 'PML.Deep.Completeness.GL_fmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Completeness.GL_fmp
/-- info: 'PML.Tests.GL.K4_lt_GL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.GL.K4_lt_GL

-- A second calculus (PML.Tableau): abstract consistency without saturation,
-- cut-free tableaux for K, KT, K4 and S4, completeness through the same model existence,
-- equivalence with the Hilbert calculus, admissibility of cut, and saturation
-- back out of cut.
#check Deep.AbstractConsistency.IsACC₀
#check Deep.AbstractConsistency.BoxT
#check @Deep.AbstractConsistency.lindenbaum₀
#check @Deep.ModelExistence.truth_lemma₀
#check @Deep.ModelExistence.model_existence₀
#check @Deep.ModelExistence.canonR_reflexive_of_boxT
#check Deep.Tableau.Closed
#check Deep.Tableau.unbox
#check @Deep.Tableau.Closed.mono
#check Deep.Tableau.TabConsistent
#check @Deep.Tableau.closed_of_insert
#check @Deep.Tableau.tab_acc₀
#check @Deep.Tableau.tab_acc
#check @Deep.Tableau.tab_boxT
#check @Deep.Tableau.tab_box4
#check @Deep.Tableau.Closed.sound
#check @Deep.Tableau.complete_list
#check @Deep.Tableau.tab_iff_hilbert_K
#check @Deep.Tableau.tab_iff_hilbert_KT
#check @Deep.Tableau.tab_iff_hilbert_K4
#check @Deep.Tableau.tab_iff_hilbert_S4
#check @Deep.AbstractConsistency.Box4
#check @Deep.ModelExistence.canonR_transitive_of_box4
#check @Deep.Tableau.cut_admissible_K
#check Tests.Tableau.closed_T
#check Tests.Tableau.not_closed_T
/-- info: 'PML.Deep.ModelExistence.model_existence₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.ModelExistence.model_existence₀
/-- info: 'PML.Deep.Tableau.tab_acc₀' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.tab_acc₀
/-- info: 'PML.Deep.Tableau.tab_acc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.tab_acc
/-- info: 'PML.Deep.Tableau.Closed.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.Closed.sound
/-- info: 'PML.Deep.Tableau.tab_iff_hilbert_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.tab_iff_hilbert_K
/-- info: 'PML.Deep.Tableau.tab_iff_hilbert_KT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.tab_iff_hilbert_KT
/-- info: 'PML.Deep.Tableau.tab_iff_hilbert_K4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.tab_iff_hilbert_K4
/-- info: 'PML.Deep.Tableau.tab_iff_hilbert_S4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.tab_iff_hilbert_S4
/-- info: 'PML.Deep.Tableau.cut_admissible_K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Deep.Tableau.cut_admissible_K

-- Multimodal and epistemic logics (PML.Multi): three embeddings, calculus,
-- soundness, model existence, completeness and strong completeness for Kn, KTn,
-- S4n, S5n, KD45n and the interaction axiom, transfer, and the bridge to the
-- unimodal development.
#check Multi.Formula
#check Multi.eval
#check @Multi.eval_diamond
#check Multi.toMax
#check Multi.toMin
#check @Multi.eval_iff_toMax
#check @Multi.eval_full_iff_toMin
#check Multi.Deriv
#check Multi.Schema.all
#check Multi.S5n
#check Multi.KD45n
#check Multi.KIncl
#check @Multi.Deriv.of_theorem
#check @Multi.Deriv.box_mono
#check @Multi.Deriv.box_mp
#check @Multi.soundness_on
#check @Multi.B_sound
#check @Multi.S5n_sound
#check Multi.IsACC
-- The multimodal abstract consistency class without saturation, and the three
-- theorems that need no more than it.
#check Multi.IsACC₀
#check @Multi.lindenbaum₀
#check @Multi.lindenbaum
#check @Multi.truth_lemma₀
#check @Multi.truth_lemma
#check @Multi.model_existence₀
#check @Multi.model_existence
#check @Multi.canonR_incl
#check @Multi.canonR_serial
#check @Multi.consistent_acc
#check @Multi.S5n_iff
#check @Multi.KD45n_iff
#check @Multi.KIncl_iff
#check @Multi.S5n_strong_complete
#check @Multi.S5n_iff_maxValid
#check @Multi.S5n_iff_minValid
#check Multi.Bridge.embed
#check @Multi.Bridge.embed_dia
#check @Multi.Bridge.eval_embed
#check @Multi.Bridge.deriv_embed
#check @Multi.Bridge.deriv_embed_iff
#check @Multi.Bridge.deriv_embed_iff_S5
#check Tests.Multi.Incl_not_in_S5n
#check Tests.Multi.KIncl_twice
#check Tests.Multi.Incl_not_maxValid
#check @Tests.Multi.k_embed_in_Kn
#check @Tests.Multi.T_in_S5n
#check Tests.Multi.T_in_S5n_one
#check Tests.Multi.collapse_not_in_S5n_one
/-- info: 'PML.Multi.truth_lemma' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.truth_lemma
/-- info: 'PML.Multi.canonR_incl' does not depend on any axioms -/
#guard_msgs in
#print axioms Multi.canonR_incl
/-- info: 'PML.Multi.B_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Multi.B_sound
/--
info: 'PML.Tests.Multi.collapse_not_in_S5n_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Tests.Multi.collapse_not_in_S5n_one
/-- info: 'PML.Multi.S5n_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.S5n_iff
/-- info: 'PML.Multi.KD45n_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.KD45n_iff
/-- info: 'PML.Multi.KIncl_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.KIncl_iff
/-- info: 'PML.Multi.S5n_strong_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.S5n_strong_complete
/-- info: 'PML.Multi.S5n_iff_minValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.S5n_iff_minValid
/-- info: 'PML.Multi.Bridge.deriv_embed' does not depend on any axioms -/
#guard_msgs in
#print axioms Multi.Bridge.deriv_embed
/-- info: 'PML.Multi.Bridge.deriv_embed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.Bridge.deriv_embed_iff
/-- info: 'PML.Multi.Bridge.deriv_embed_iff_S5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Multi.Bridge.deriv_embed_iff_S5

-- Public announcement logic (PML.PAL): announcements restrict the universe W,
-- faithfulness to the maximal shallow embedding, reduction to the static fragment,
-- soundness on relation classes, completeness for K, KT, S4 and S5.
#check PAL.Formula
#check PAL.eval
#check PAL.embed
#check @PAL.eval_embed
#check PAL.annS
#check PAL.toMax
#check @PAL.eval_iff_toMax
#check PAL.annStatic
#check PAL.reduce
#check @PAL.eval_annStatic
#check @PAL.eval_reduce
#check PAL.Deriv
#check PAL.interp
#check @PAL.ofDeep
#check @PAL.ofValid
#check @PAL.deriv_annStatic
#check @PAL.deriv_reduce
#check @PAL.deriv_of_static
#check @PAL.soundness
#check @PAL.completeness_of_class
#check @PAL.K_iff
#check @PAL.KT_iff
#check @PAL.S4_iff
#check @PAL.S5_iff
#check Tests.PAL.moore_unsuccessful
#check Tests.PAL.ann_self_not_valid
#check Tests.PAL.D_not_preserved_by_announcement
/-- info: 'PML.PAL.eval_reduce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PAL.eval_reduce
/-- info: 'PML.PAL.eval_iff_toMax' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PAL.eval_iff_toMax
/-- info: 'PML.PAL.deriv_reduce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PAL.deriv_reduce
/-- info: 'PML.PAL.soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PAL.soundness
/-- info: 'PML.PAL.completeness_of_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PAL.completeness_of_class
/-- info: 'PML.PAL.S5_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PAL.S5_iff
/-- info: 'PML.Tests.PAL.moore_unsuccessful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.PAL.moore_unsuccessful
/-- info: 'PML.Tests.PAL.D_not_preserved_by_announcement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Tests.PAL.D_not_preserved_by_announcement
