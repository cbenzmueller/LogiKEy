-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.FaithfulnessTests

/-! # Faithfulness and soundness tests

Source-aligned Lean 4 test wrapper for the corresponding Isabelle/HOL theory.

The commented-out maximal-shallow soundness statements `Sound3`/`Sound4` are
false (`MaximalImage.Sound3_fails`, `Sound4_fails`, witness `λW R V w. W w`);
the corrected statement holds on the translation image (`sound_on_image`).
All seven `nitpick[satisfy]` probes are settled, the sixth and seventh for
arbitrary world and atom types.

Each `example := @name` line below elaborates the referenced declaration, so
the wrapper fails to build if a name disappears; it produces no output.
-/

namespace PML.CADE.PMLinHOL_faithfulness_tests

example := @PML.Tests.FaithfulnessTests.Faithful1a
example := @PML.Tests.FaithfulnessTests.Faithful1b
example := @PML.Tests.FaithfulnessTests.Faithful2
example := @PML.Tests.FaithfulnessTests.Faithful3
example := @PML.Tests.FaithfulnessTests.MinimalSoundness.Sound1
example := @PML.Tests.FaithfulnessTests.MinimalSoundness.Sound2
example := @PML.Tests.FaithfulnessTests.MaximalImage.sound_on_image
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.top_is_valid
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.axT_vacuous_nonvalid_witness
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.axB_vacuous_nonvalid_witness
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.ax4_vacuous_nonvalid_witness
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_sixth_probe
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_seventh_probe
example := @PML.Tests.FaithfulnessTests.MaximalImage.admitted_not_in_image
example := @PML.Tests.FaithfulnessTests.MaximalImage.Sound3_fails
example := @PML.Tests.FaithfulnessTests.MaximalImage.Sound4_fails
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.exists_valid_under_AxT
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.exists_valid_under_AxT_general
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_sixth_probe_general
example := @PML.Tests.FaithfulnessTests.SatisfiabilityExperiments.no_witness_for_seventh_probe_general

end PML.CADE.PMLinHOL_faithfulness_tests
