(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: the remaining logics of the modal cube\label{sec:poly_cube_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Cube.lean\<close>. Soundness turns every
finite countermodel into a non-derivability theorem, and the schema D and the logics KD, K5, K45,
KD4, KD5, KD45, KDB and KB5 of \<open>PMLinHOL_poly_cube\<close> are thereby separated from their neighbours;
the remaining derivability questions are settled semantically, through completeness. The atom type
is \<open>unit\<close> and the single atom is \<open>p\<close>, as in Lean.

\<^bold>\<open>The carriers.\<close> The Lean module works over the small inductive carriers \<open>One\<close>, \<open>Two\<close> and
\<open>Three\<close> of \<open>PML/Tests/Countermodels.lean\<close> with explicit frames, and so does this theory: they
are the \<^theory_text>\<open>datatype\<close>s of \<open>PMLinHOL_poly_countermodels\<close>, whose header states the naming
convention for their constructors and for the frames and valuations built on them.

\<^bold>\<open>What comes from the shared theory.\<close> As in Lean, the three carriers with their exhaustiveness
lemmas, the frames \<open>emptyOne\<close>, \<open>twoCycle\<close>, \<open>path\<close> and \<open>preorderFork\<close> with their frame
conditions, and the valuations \<open>falseOne\<close>, \<open>onlyA2\<close>, \<open>onlyB2\<close>, \<open>onlyA3\<close> and \<open>onlyB3\<close> are not
declared here but imported from \<open>PMLinHOL_poly_countermodels\<close>, the counterpart of
\<open>PML/Tests/Countermodels.lean\<close>; so are \<open>ProperSublogicOver\<close>, \<open>ProperSublogic\<close> and \<open>p\<close>, which
Lean declares once in \<open>PML/Tests/Calculus.lean\<close> for its later test modules. What is still
declared here for want of a home elsewhere is \<open>F2\<close> of \<open>PML/Tests/FormulaSuite.lean\<close>;
\<open>S5_derives_B\<close> comes from \<open>PMLinHOL_poly_completeness_tests\<close>, which this theory imports for
it, as \<open>PML/Tests/Cube.lean\<close> imports \<open>PML/Tests/Completeness.lean\<close> for its counterpart. Among the
declarations with no Lean counterpart is the introduction rule \<open>ProperSublogicI\<close> of the shared
theory, which Lean builds by hand at each use; the membership lemmas for the characteristic
instances are the others.

\<^bold>\<open>The frames.\<close> Lean's \<open>finite_model\<close> tactic is a \<open>simp\<close> call over the truth definition, the
derived connectives, the frames, the valuations and the exhaustiveness lemmas of the carriers; the
counterpart here is the fact bundle \<open>finite_model_cube\<close>, which collects the \<open>Carriers\<close>,
\<open>FramesP\<close> and \<open>PredsP\<close> bundles of the shared theory together with the equations that \<^theory_text>\<open>fun\<close>
generates for the two frames declared below. Those two frames are
\<open>arrowLoop\<close> --- \<open>a \<rightarrow> b\<close> with a loop at \<open>b\<close>, serial, transitive and Euclidean but neither reflexive
nor symmetric --- and \<open>serialEuclidean\<close> --- \<open>a \<rightarrow> b\<close> with \<open>b\<close> and \<open>c\<close> a reflexive two-cycle, serial
and Euclidean but not transitive.

\<^bold>\<open>Strictness of the cube.\<close> The eighteen \<open>ProperSublogic\<close> theorems below are the strict
inclusions of the fifteen-logic cube that involve the eight logics of \<open>PMLinHOL_poly_cube\<close>; they
are exactly those of \<open>PML/Tests/Cube.lean\<close>. The thirteen that involve only the logics of
\<open>PMLinHOL_poly_calculi\<close> belong to the counterpart of \<open>PML/Tests/Calculus.lean\<close>, and the claim that
every edge of the cube is a strict inclusion is the two sets together, as it is in Lean. The
whole order of the cube, with the 102 non-inclusions, is \<open>cube_order\<close> at the end of the
theory.

No countermodel below is left to a model finder: each is a frame, a valuation and a world given
explicitly, and each non-derivability statement is a proved theorem. That \<open>nitpick\<close> finds these
countermodels with no further input is recorded in the session \<open>FaithfulPMLinHOL_Nitpick\<close>.\<close>

theory PMLinHOL_poly_cube_tests
  imports PMLinHOL_poly_cube PMLinHOL_poly_countermodels PMLinHOL_poly_completeness_tests
begin

subsection\<open>Two further finite frames\<close>

text\<open>\<open>a \<rightarrow> b\<close> with a loop at \<open>b\<close>: serial, transitive and Euclidean, but neither reflexive nor
symmetric. The counterpart of \<open>Frames.arrowLoop\<close>.\<close>

fun arrowLoop :: "Two Relation" where
    "arrowLoop Two_a Two_b = True"
  | "arrowLoop Two_b Two_b = True"
  | "arrowLoop _ _ = False"

text\<open>\<open>a \<rightarrow> b\<close>, with \<open>b\<close> and \<open>c\<close> forming a reflexive two-cycle: serial and Euclidean but not
transitive, since \<open>a\<close> does not see \<open>c\<close>. The counterpart of \<open>Frames.serialEuclidean\<close>.\<close>

fun serialEuclidean :: "Three Relation" where
    "serialEuclidean Three_a Three_b = True"
  | "serialEuclidean Three_b Three_b = True"
  | "serialEuclidean Three_b Three_c = True"
  | "serialEuclidean Three_c Three_b = True"
  | "serialEuclidean Three_c Three_c = True"
  | "serialEuclidean _ _ = False"

subsection\<open>Frame conditions of the finite frames\<close>

text\<open>The counterparts of \<open>Frames.emptyOne_euclidean\<close>, \<open>Frames.twoCycle_serial\<close>,
\<open>Frames.arrowLoop_serial\<close>, \<open>Frames.arrowLoop_transitive\<close>, \<open>Frames.arrowLoop_euclidean\<close>,
\<open>Frames.serialEuclidean_serial\<close>, \<open>Frames.serialEuclidean_euclidean\<close> and
\<open>Frames.serialEuclidean_not_transitive\<close>. The first two concern frames of the shared theory but
are stated here, as they are in Lean, because \<open>Serial\<close> is declared in \<open>PMLinHOL_poly_cube\<close> and
therefore not available there.\<close>

lemma emptyOne_euclidean: "Euclidean emptyOne"
  by (simp add: Euclidean_def emptyOne_def)

lemma twoCycle_serial: "Serial twoCycle"
  by (simp add: Serial_def twoCycle_def Two_forall_iff Two_exists_iff)

lemma arrowLoop_serial: "Serial arrowLoop"
  by (simp add: Serial_def Two_forall_iff Two_exists_iff)
lemma arrowLoop_transitive: "Transitive arrowLoop"
  by (simp add: Transitive_def Two_forall_iff)
lemma arrowLoop_euclidean: "Euclidean arrowLoop"
  by (simp add: Euclidean_def Two_forall_iff)

lemma serialEuclidean_serial: "Serial serialEuclidean"
  by (simp add: Serial_def Three_forall_iff Three_exists_iff)
lemma serialEuclidean_euclidean: "Euclidean serialEuclidean"
  by (simp add: Euclidean_def Three_forall_iff)
lemma serialEuclidean_not_transitive: "\<not> Transitive serialEuclidean"
  by (simp add: Transitive_def Three_forall_iff)

text\<open>The fact bundle for evaluating a deep formula on one of the finite carriers; the counterpart
of the Lean tactic \<open>finite_model_cube\<close>. The carrier expansions, the frames and the valuations
come in through the bundles \<open>Carriers\<close>, \<open>FramesP\<close> and \<open>PredsP\<close> of
\<open>PMLinHOL_poly_countermodels\<close>; the two frames above are \<^theory_text>\<open>fun\<close>s, whose equations \<open>simp\<close> already
has.\<close>

lemmas finite_model_cube =
  evalP_DiaP evalP_TopP evalP_BotP evalP_OrP evalP_AndP
  Carriers FramesP PredsP

text\<open>The CADE test formula F2, \<open>\<diamond>\<box>\<phi> \<supset> \<box>\<diamond>\<phi>\<close>; the counterpart of \<open>FormulaSuite.Deep.F2\<close>.\<close>

definition F2 :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F2 \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"




subsection\<open>Non-derivability of the schemata in the new logics\<close>

text\<open>D is not a theorem of K, of K45 or of KB4: the isolated world has no successor at all, and is
transitive, Euclidean and symmetric.\<close>

theorem D_not_in_K: "\<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF K_sound, where \<rho> = emptyOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (simp_all add: finite_model_cube)

theorem D_not_in_K45: "\<not> (\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF K45_sound, where \<rho> = emptyOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (simp_all add: finite_model_cube Transitive_def Euclidean_def)

theorem D_not_in_KB4: "\<not> (\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF KB4_sound, where \<rho> = emptyOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (simp_all add: finite_model_cube Symmetric_def Transitive_def)

theorem D_not_in_K4: "\<not> (\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)"
  using D_not_in_K45 weaken_logic[OF _ K4_sub_K45] by blast

theorem D_not_in_K5: "\<not> (\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)"
  using D_not_in_K45 weaken_logic[OF _ K5_sub_K45] by blast

theorem D_not_in_KB: "\<not> (\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)"
  using D_not_in_KB4 weaken_logic[OF _ KB_sub_KB4] by blast

text\<open>T is not a theorem of KD45: the arrow with a loop at its target.\<close>

theorem T_not_in_KD45: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample_on[OF KD45_sound, where \<rho> = arrowLoop
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model_cube serialOn_full_iff
                    arrowLoop_serial arrowLoop_transitive arrowLoop_euclidean)

theorem T_not_in_KD: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  using T_not_in_KD45 weaken_logic[OF _ KD_sub_KD45] by blast

theorem T_not_in_KD4: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  using T_not_in_KD45 weaken_logic[OF _ KD4_sub_KD45] by blast

theorem T_not_in_KD5: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  using T_not_in_KD45 weaken_logic[OF _ KD5_sub_KD45] by blast

theorem T_not_in_K45: "\<not> (\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  using T_not_in_KD45 weaken_logic[OF _ K45_sub_KD45] by blast

theorem T_not_in_K5: "\<not> (\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  using T_not_in_KD5 weaken_logic[OF _ K5_sub_KD5] by blast

text\<open>B is not a theorem of KD45: at \<open>a\<close> of the arrow with a loop, \<open>p\<close> holds but \<open>\<box>\<diamond>p\<close> fails, since
\<open>b\<close> only sees itself.\<close>

theorem B_not_in_KD45: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF KD45_sound, where \<rho> = arrowLoop
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
     (simp_all add: finite_model_cube serialOn_full_iff
                    arrowLoop_serial arrowLoop_transitive arrowLoop_euclidean)

theorem B_not_in_KD: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using B_not_in_KD45 weaken_logic[OF _ KD_sub_KD45] by blast

theorem B_not_in_K45: "\<not> (\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using B_not_in_KD45 weaken_logic[OF _ K45_sub_KD45] by blast

theorem B_not_in_K5: "\<not> (\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using B_not_in_K45 weaken_logic[OF _ K5_sub_K45] by blast

theorem B_not_in_KD4: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using B_not_in_KD45 weaken_logic[OF _ KD4_sub_KD45] by blast

theorem B_not_in_KD5: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using B_not_in_KD45 weaken_logic[OF _ KD5_sub_KD45] by blast

text\<open>4 is not a theorem of KDB: the symmetric two-cycle is serial.\<close>

theorem Four_not_in_KDB: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF KDB_sound, where \<rho> = twoCycle
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model_cube serialOn_full_iff twoCycle_serial twoCycle_symmetric)

theorem Four_not_in_KD: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  using Four_not_in_KDB weaken_logic[OF _ KD_sub_KDB] by blast

text\<open>T is not a theorem of KDB: on the symmetric two-cycle, \<open>p\<close> holds at the only successor
of \<open>a\<close> but not at \<open>a\<close>.\<close>

theorem T_not_in_KDB: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample_on[OF KDB_sound, where \<rho> = twoCycle
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model_cube serialOn_full_iff twoCycle_serial twoCycle_symmetric)

text\<open>4 is not a theorem of KD5: the serial Euclidean fork is not transitive.\<close>

theorem Four_not_in_KD5: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF KD5_sound, where \<rho> = serialEuclidean
        and W = fullUniverse and w = Three_a and \<nu> = "\<lambda>_. onlyB3"])
     (simp_all add: finite_model_cube serialOn_full_iff
                    serialEuclidean_serial serialEuclidean_euclidean)

theorem Four_not_in_K5: "\<not> (\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  using Four_not_in_KD5 weaken_logic[OF _ K5_sub_KD5] by blast

text\<open>5 is not a theorem of KD4: the reflexive transitive fork; nor of KDB: the reflexive symmetric
path.\<close>

theorem Five_not_in_KD4: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF KD4_sound, where \<rho> = preorderFork
        and W = fullUniverse and w = Three_a and \<nu> = "\<lambda>_. onlyB3"])
     (simp_all add: finite_model_cube serialOn_of_reflexive
                    preorderFork_reflexive preorderFork_transitive)

theorem Five_not_in_KD: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using Five_not_in_KD4 weaken_logic[OF _ KD_sub_KD4] by blast

theorem Five_not_in_K4: "\<not> (\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using Five_not_in_KD4 weaken_logic[OF _ K4_sub_KD4] by blast

theorem Five_not_in_KDB: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF KDB_sound, where \<rho> = path
        and W = fullUniverse and w = Three_b and \<nu> = "\<lambda>_. onlyA3"])
     (simp_all add: finite_model_cube serialOn_of_reflexive path_reflexive path_symmetric)

theorem Five_not_in_KB: "\<not> (\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using Five_not_in_KDB weaken_logic[OF _ KB_sub_KDB] by blast

text\<open>The theorems above settle, for each of the fifteen logics and each of the five schemata,
whether the instance at \<open>p\<close> is a theorem. \<open>cube_order\<close> at the end of this theory turns this
table into the order of the cube, and with it every one of the 102 non-inclusions between the 51
incomparable pairs.\<close>

subsection\<open>Strict inclusions involving the new logics\<close>

text\<open>Membership of the characteristic instances in the new logics, without unfolding \<open>\<diamond>\<close>.\<close>

lemma D_in_KD: "KDP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)" by (simp add: KDP_def SchemaD_intro)
lemma D_in_KD4: "KD4P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)" by (simp add: KD4P_def SchemaD_intro)
lemma D_in_KD5: "KD5P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)" by (simp add: KD5P_def SchemaD_intro)
lemma D_in_KD45: "KD45P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)" by (simp add: KD45P_def SchemaD_intro)
lemma D_in_KDB: "KDBP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p)" by (simp add: KDBP_def SchemaD_intro)
lemma Four_in_KD4: "KD4P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))" by (simp add: KD4P_def SchemaFour_intro)
lemma Four_in_K45: "K45P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))" by (simp add: K45P_def SchemaFour_intro)
lemma Four_in_KD45: "KD45P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  by (simp add: KD45P_def SchemaFour_intro)
lemma Five_in_K5: "K5P ((\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))" by (simp add: K5P_def SchemaFive_intro)
lemma Five_in_K45: "K45P ((\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))" by (simp add: K45P_def SchemaFive_intro)
lemma Five_in_KD5: "KD5P ((\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))" by (simp add: KD5P_def SchemaFive_intro)
lemma Five_in_KD45: "KD45P ((\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (simp add: KD45P_def SchemaFive_intro)
lemma B_in_KDB: "KDBP (p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))" by (simp add: KDBP_def SchemaB_intro)
lemma T_in_KT: "KTP (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>)" by (simp add: KTP_def SchemaT_intro)
lemma T_in_KTB: "KTBP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)" by (simp add: KTBP_def SchemaT_intro)
lemma T_in_S4: "S4P (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)" by (simp add: S4P_def SchemaT_intro)
lemma B_in_KB4: "KB4P (p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))" by (simp add: KB4P_def SchemaB_intro)

text\<open>K is a proper sublogic of KD: the inclusion is the schema inclusion \<open>K_sub\<close>, and D is not
a theorem of K.\<close>

theorem K_lt_KD: "ProperSublogic KP KDP"
  by (metis D_not_in_K KDP_def KP_def ProperSublogicOverI_of_sub ProperSublogic_def SchemaD_def
      SchemaNone_def ax)

text\<open>KD is a proper sublogic of KT: the inclusion is the syntactic \<open>KT_of_KD\<close>, and T is not a
theorem of KD.\<close>

theorem KD_lt_KT: "ProperSublogic KDP KTP"
  using KT_of_KD ProperSublogicOver_def ProperSublogic_def T_in_KTP T_not_in_KD by blast

theorem K_lt_K5: "ProperSublogic KP K5P"
  by (metis (full_types) Five_not_in_K4 K5P_def KP_def ProperSublogicOverI_of_sub ProperSublogic_def
      SchemaFive_intro SchemaNone_def ax weaken_logic)

theorem KD_lt_KD4: "ProperSublogic KDP KD4P"
  by (metis Four_in_KD4 Four_not_in_KD KD_sub_KD4 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem KD_lt_KD5: "ProperSublogic KDP KD5P"
  by (metis Five_in_KD5 Five_not_in_KD KD_sub_KD5 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem KD_lt_KDB: "ProperSublogic KDP KDBP"
  by (metis B_in_KDB B_not_in_KD KD_sub_KDB ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem K4_lt_KD4: "ProperSublogic K4P KD4P"
  by (metis D_in_KD4 D_not_in_K4 K4_sub_KD4 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem K4_lt_K45: "ProperSublogic K4P K45P"
  by (metis Five_in_K45 Five_not_in_K4 K4_sub_K45 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem K5_lt_K45: "ProperSublogic K5P K45P"
  by (metis Four_in_K45 Four_not_in_K5 K5_sub_K45 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem K5_lt_KD5: "ProperSublogic K5P KD5P"
  by (metis D_in_KD5 D_not_in_K5 K5_sub_KD5 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem K45_lt_KD45: "ProperSublogic K45P KD45P"
  by (metis D_in_KD45 D_not_in_K45 K45_sub_KD45 ProperSublogicOverI_of_sub ProperSublogic_def ax)

theorem KD4_lt_KD45: "ProperSublogic KD4P KD45P"
  by (metis Five_in_KD45 Five_not_in_KD4 KD4_sub_KD45 ProperSublogicOverI_of_sub ProperSublogic_def
      ax)

theorem KD5_lt_KD45: "ProperSublogic KD5P KD45P"
  by (metis Four_in_KD45 Four_not_in_KD5 KD5_sub_KD45 ProperSublogicOverI_of_sub ProperSublogic_def
      ax)

theorem KB_lt_KDB: "ProperSublogic KBP KDBP"
  by (metis D_in_KDB D_not_in_KB KB_sub_KDB ProperSublogicOverI_of_sub ProperSublogic_def ax)

text\<open>KDB is a proper sublogic of KTB: the inclusion is the syntactic \<open>KTB_of_KDB\<close>, and T is not a
theorem of KDB.\<close>

theorem KDB_lt_KTB: "ProperSublogic KDBP KTBP"
  by (smt (verit, best) KTBP.iff KTBP.sound KTBP_def KTB_of_KDB ProperSublogicOver_def
      ProperSublogic_def SchemaSoundOnP_def SchemaT_intro SchemaUnion_apply T_not_in_KDB)

subsection\<open>Derivability settled semantically\<close>

text\<open>The 4 schema is a theorem of KB5 and the 5 schema one of KB4, because the two logics have the
same theorems.\<close>

theorem KB5_derives_Four: "\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> :: unit PMLP) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  using Four_in_KB4P KB5_iff_KB4 by blast

theorem KB4_derives_Five: "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<diamond>\<^sup>d\<^sup>p (\<phi> :: unit PMLP)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (metis KB5P_def KB5_iff_KB4 SchemaFive_intro SchemaUnion_apply ax)

text\<open>Every theorem of K45 is a theorem of KB4: the 4 instances are axioms of KB4 and the 5
instances are theorems of KB4. That is the Lean proof. The proof here is semantic: every symmetric
transitive relation is Euclidean, so the claim follows from the soundness of K45 and the
completeness of KB4.\<close>

theorem KB4_of_K45: assumes h: "\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: unit PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>"
  using K45_iff_maxValid KB4_iff_maxValid euclidean_of_symmetric_transitive h by blast

text\<open>Every theorem of KD4 is a theorem of S4: the D instances are theorems of KT and the 4
instances are axioms of S4.\<close>

theorem S4_of_KD4: assumes h: "\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: unit PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
  by (metis KD4P_def KDP_def KTP_def KT_of_KD S4P_def deriv_iff_deriv_union h)

text\<open>The D schema is a theorem of KT, obtained semantically; the syntactic derivation is
\<open>KT_D\<close> of \<open>PMLinHOL_poly_cube\<close>.\<close>

theorem KT_derives_D: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> :: unit PMLP) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>"
  using KT_D by blast

text\<open>Something is possible in KD: \<open>\<diamond>(\<phi> \<supset> \<phi>)\<close>.\<close>

theorem KD_derives_diamond_top: "\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<diamond>\<^sup>d\<^sup>p ((\<phi> :: unit PMLP) \<supset>\<^sup>d\<^sup>p \<phi>)"
  by (metis DerivP.simps KDP_def SchemaD_intro)

text\<open>The D schema is a theorem of KD45 for every formula, by weakening.\<close>

theorem KD45_derives_D: "\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> :: unit PMLP) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>"
  by (simp add: KDP_def KD_sub_KD45 SchemaD_intro ax)

text\<open>Every theorem of KD45 is a theorem of S5: an equivalence frame is reflexive, hence serial on
every universe, and symmetric and transitive, hence Euclidean.\<close>

theorem S5_of_KD45: assumes h: "\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: unit PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
  using EquivalenceFrame_def KD45P.LogicP_axioms S5P.le_of_frames euclidean_of_symmetric_transitive
      h serialOn_of_reflexive by blast

text\<open>F2, \<open>\<diamond>\<box>\<phi> \<supset> \<box>\<diamond>\<phi>\<close>, is a theorem of K5, since it holds on all Euclidean frames.\<close>

theorem F2_in_K5: "\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> F2 (\<phi> :: unit PMLP)"
proof (rule K5_complete)
  have key: "\<And>(W :: (unit Canon) Universe) \<rho> \<nu> w.
      Euclidean \<rho> \<Longrightarrow> W w \<Longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F2 \<phi>"
  by (smt (verit, best) Euclidean_def F2_def evalP.simps(3,4) evalP_DiaP)
  show "ValidOnClass (Euclidean :: (unit Canon) Relation \<Rightarrow> bool) (F2 \<phi>)"
    unfolding ValidOnClass_def using key by blast
qed

text\<open>The three remaining strict inclusions: KD45 below S5, where the inclusion is the semantic
\<open>S5_of_KD45\<close> and B is not a theorem of KD45; K45 below KB4, where it is \<open>KB4_of_K45\<close> and B is
not a theorem of K45; and KD4 below S4, where it is \<open>S4_of_KD4\<close> and T is not a theorem of KD4.
With these every edge of the fifteen-logic Hasse diagram that involves one of the eight logics of
\<open>PMLinHOL_poly_cube\<close> is a formal theorem.\<close>

theorem KD45_lt_S5: "ProperSublogic KD45P S5P"
  using B_in_KTB4P B_not_in_KD45 KTB4_valid ProperSublogicOver_def ProperSublogic_def S5_iff_bundle
      S5_of_KD45 by blast

theorem K45_lt_KB4: "ProperSublogic K45P KB4P"
  using B_in_KB4P B_not_in_K45 KB4_of_K45 ProperSublogicOver_def ProperSublogic_def by blast

theorem KD4_lt_S4: "ProperSublogic KD4P S4P"
  using ProperSublogicOver_def ProperSublogic_def S4_of_KD4 T_in_S4P T_not_in_KD4 by blast

subsection\<open>The order of the cube\<close>

text\<open>The fifteen logics are compared all at once. The \<^emph>\<open>signature\<close> of a logic is the set of the
five schemata D, T, B, 4 and 5 whose instance at the atom \<open>p\<close> is a theorem of the logic. One logic
is included in another exactly when its signature is included in the other's (\<open>cube_order\<close>). The
inclusions, the 26 edges, the 102 non-inclusions between the 51 incomparable pairs and the
distinctness of the fifteen logics are then statements about fifteen subsets of a five-element
set, settled by simplification. The counterpart of the Lean section of the same name; the
constructors are hidden so that their short names stay free for later theories.\<close>

text\<open>5 is not a theorem of K, since it is not one of KD. The counterpart of
\<open>PML.Tests.Cube.Five_not_in_K\<close>.\<close>

theorem Five_not_in_K: "\<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  using Five_not_in_KD weaken_logic[OF _ K_sub] by blast

text\<open>On a type of worlds with one element the instances of 4, B and 5 at \<open>p\<close> are valid, although
they are not theorems of K: completeness cannot hold at such a type (Sect. ``The polymorphic
reformulation'', reason (1)). The counterpart of \<open>PML.Tests.Cube.oneWorld_valid_4B5\<close>.\<close>

theorem oneWorld_valid_4B5:
  "((\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(unit)\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))
       \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)))
   \<and> ((\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(unit)\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))
       \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)))
   \<and> ((\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(unit)\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))
       \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)))"
  using Four_not_in_KP B_not_in_KP Five_not_in_K by (auto simp: ValidP_def DefDP)

datatype CubeSchema = D | T | B | four | five
datatype CubeLogic = K | KD | KT | KB | K4 | K5 | KDB | KD4 | KD5 | K45 | KTB | KB4 | S4 | KD45 | S5
hide_const (open) CubeSchema.D CubeSchema.T CubeSchema.B CubeSchema.four CubeSchema.five
hide_const (open) CubeLogic.K CubeLogic.KD CubeLogic.KT CubeLogic.KB CubeLogic.K4 CubeLogic.K5
  CubeLogic.KDB CubeLogic.KD4 CubeLogic.KD5 CubeLogic.K45 CubeLogic.KTB CubeLogic.KB4
  CubeLogic.S4 CubeLogic.KD45 CubeLogic.S5

text\<open>The schema as a set of formulas; the counterpart of \<open>CubeSchema.schema\<close>.\<close>
fun CubeSchema_schema :: "CubeSchema \<Rightarrow> unit Schema" where
    "CubeSchema_schema CubeSchema.D = SchemaD"
  | "CubeSchema_schema CubeSchema.T = SchemaT"
  | "CubeSchema_schema CubeSchema.B = SchemaB"
  | "CubeSchema_schema CubeSchema.four = SchemaFour"
  | "CubeSchema_schema CubeSchema.five = SchemaFive"

text\<open>The instance of the schema at \<open>p\<close>; the counterpart of \<open>CubeSchema.inst\<close>.\<close>
fun CubeSchema_inst :: "CubeSchema \<Rightarrow> unit PMLP" where
    "CubeSchema_inst CubeSchema.D = \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  | "CubeSchema_inst CubeSchema.T = \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  | "CubeSchema_inst CubeSchema.B = p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  | "CubeSchema_inst CubeSchema.four = \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  | "CubeSchema_inst CubeSchema.five = (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"

lemma CubeSchema_inst_mem: "CubeSchema_schema s (CubeSchema_inst s)"
  by (cases s) (auto simp: SchemaD_def SchemaT_def SchemaB_def SchemaFour_def SchemaFive_def)

definition CubeSchema_all :: "CubeSchema list" where
  "CubeSchema_all = [CubeSchema.D, CubeSchema.T, CubeSchema.B, CubeSchema.four, CubeSchema.five]"

lemma CubeSchema_mem_all: "s \<in> set CubeSchema_all"
  by (cases s) (simp_all add: CubeSchema_all_def)

text\<open>The presentation of the logic; the counterpart of \<open>CubeLogic.ax\<close>.\<close>
fun CubeLogic_ax :: "CubeLogic \<Rightarrow> unit Schema" where
    "CubeLogic_ax CubeLogic.K = KP" | "CubeLogic_ax CubeLogic.KD = KDP"
  | "CubeLogic_ax CubeLogic.KT = KTP" | "CubeLogic_ax CubeLogic.KB = KBP"
  | "CubeLogic_ax CubeLogic.K4 = K4P" | "CubeLogic_ax CubeLogic.K5 = K5P"
  | "CubeLogic_ax CubeLogic.KDB = KDBP" | "CubeLogic_ax CubeLogic.KD4 = KD4P"
  | "CubeLogic_ax CubeLogic.KD5 = KD5P" | "CubeLogic_ax CubeLogic.K45 = K45P"
  | "CubeLogic_ax CubeLogic.KTB = KTBP" | "CubeLogic_ax CubeLogic.KB4 = KB4P"
  | "CubeLogic_ax CubeLogic.S4 = S4P" | "CubeLogic_ax CubeLogic.KD45 = KD45P"
  | "CubeLogic_ax CubeLogic.S5 = S5P"

text\<open>The signature; the counterpart of \<open>CubeLogic.sig\<close>.\<close>
fun CubeLogic_sig :: "CubeLogic \<Rightarrow> CubeSchema \<Rightarrow> bool" where
    "CubeLogic_sig CubeLogic.K s = False"
  | "CubeLogic_sig CubeLogic.KD s = (s = CubeSchema.D)"
  | "CubeLogic_sig CubeLogic.KT s = (s = CubeSchema.D \<or> s = CubeSchema.T)"
  | "CubeLogic_sig CubeLogic.KB s = (s = CubeSchema.B)"
  | "CubeLogic_sig CubeLogic.K4 s = (s = CubeSchema.four)"
  | "CubeLogic_sig CubeLogic.K5 s = (s = CubeSchema.five)"
  | "CubeLogic_sig CubeLogic.KDB s = (s = CubeSchema.D \<or> s = CubeSchema.B)"
  | "CubeLogic_sig CubeLogic.KD4 s = (s = CubeSchema.D \<or> s = CubeSchema.four)"
  | "CubeLogic_sig CubeLogic.KD5 s = (s = CubeSchema.D \<or> s = CubeSchema.five)"
  | "CubeLogic_sig CubeLogic.K45 s = (s = CubeSchema.four \<or> s = CubeSchema.five)"
  | "CubeLogic_sig CubeLogic.KTB s = (s = CubeSchema.D \<or> s = CubeSchema.T \<or> s = CubeSchema.B)"
  | "CubeLogic_sig CubeLogic.KB4 s = (s = CubeSchema.B \<or> s = CubeSchema.four \<or> s = CubeSchema.five)"
  | "CubeLogic_sig CubeLogic.S4 s = (s = CubeSchema.D \<or> s = CubeSchema.T \<or> s = CubeSchema.four)"
  | "CubeLogic_sig CubeLogic.KD45 s = (s = CubeSchema.D \<or> s = CubeSchema.four \<or> s = CubeSchema.five)"
  | "CubeLogic_sig CubeLogic.S5 s = True"

definition CubeLogic_all :: "CubeLogic list" where
  "CubeLogic_all = [CubeLogic.K, CubeLogic.KD, CubeLogic.KT, CubeLogic.KB, CubeLogic.K4,
    CubeLogic.K5, CubeLogic.KDB, CubeLogic.KD4, CubeLogic.KD5, CubeLogic.K45, CubeLogic.KTB,
    CubeLogic.KB4, CubeLogic.S4, CubeLogic.KD45, CubeLogic.S5]"

text\<open>Inclusion of signatures, as a test over the five schemata; the counterpart of
\<open>CubeLogic.sigLe\<close>.\<close>
definition CubeLogic_sigLe :: "CubeLogic \<Rightarrow> CubeLogic \<Rightarrow> bool" where
  "CubeLogic_sigLe L1 L2 = list_all (\<lambda>s. CubeLogic_sig L1 s \<longrightarrow> CubeLogic_sig L2 s) CubeSchema_all"

lemma sigLe_iff: "CubeLogic_sigLe L1 L2 \<longleftrightarrow> (\<forall>s. CubeLogic_sig L1 s \<longrightarrow> CubeLogic_sig L2 s)"
  using CubeSchema_mem_all by (auto simp: CubeLogic_sigLe_def list_all_iff)

text\<open>Every schema of the signature is a theorem schema of the logic. Beyond the axioms of the
presentations this is D in KT, KTB, S4 and S5, B and 4 in S5, and 5 in KB4. The counterpart of
\<open>CubeLogic.sig_sound\<close>.\<close>

lemma sig_sound:
  assumes "CubeLogic_sig L s" and "CubeSchema_schema s \<chi>"
  shows "\<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L\<^esub> \<chi>"
proof -
  have T_KT: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<psi> :: unit PMLP)" by (simp add: KTP_def ax)
  have T_KTB: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<psi> :: unit PMLP)" by (simp add: KTBP_def ax)
  have T_S4: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<psi> :: unit PMLP)" by (simp add: S4P_def ax)
  have T_S5: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<psi> :: unit PMLP)" by (simp add: S5P_def ax)
  have B_KB4: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<psi> :: unit PMLP)" by (simp add: KB4P_def ax)
  have F_KB4: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<psi> :: unit PMLP)" by (simp add: KB4P_def ax)
  have B_S5: "SchemaB \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>" using S5_derives_B by (auto simp: SchemaB_def)
  have F_S5: "SchemaFour \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>" using S5_derives_Four by (auto simp: SchemaFour_def)
  show ?thesis
    using assms
    by (cases L; cases s)
       (auto simp: KDP_def KTP_def KBP_def K4P_def K5P_def KDBP_def KD4P_def KD5P_def K45P_def
          KTBP_def KB4P_def S4P_def KD45P_def S5P_def
        intro: ax D_thm[OF _ T_KT, unfolded KTP_def] D_thm[OF _ T_KTB, unfolded KTBP_def]
          D_thm[OF _ T_S4, unfolded S4P_def] D_thm[OF _ T_S5, unfolded S5P_def]
          Five_thm_B4[OF _ B_KB4 F_KB4, unfolded KB4P_def] B_S5[unfolded S5P_def]
          F_S5[unfolded S5P_def])
qed

text\<open>No schema outside the signature is a theorem schema: its instance at \<open>p\<close> is not a theorem.
These are the 44 non-derivability theorems of this theory and of \<open>PMLinHOL_poly_calculi_tests\<close>.
The counterpart of \<open>CubeLogic.sig_complete\<close>.\<close>

lemma sig_complete:
  assumes "\<not> CubeLogic_sig L s"
  shows "\<not> (\<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L\<^esub> CubeSchema_inst s)"
  using assms
  by (cases L; cases s)
     (simp_all add: D_not_in_K T_not_in_KP B_not_in_KP Four_not_in_KP Five_not_in_K
       T_not_in_KD B_not_in_KD Four_not_in_KD Five_not_in_KD
       B_not_in_KTP Four_not_in_KTP Five_not_in_KTP
       D_not_in_KB T_not_in_KBP Four_not_in_KBP Five_not_in_KB
       D_not_in_K4 T_not_in_K4P B_not_in_K4P Five_not_in_K4
       D_not_in_K5 T_not_in_K5 B_not_in_K5 Four_not_in_K5
       T_not_in_KDB Four_not_in_KDB Five_not_in_KDB
       T_not_in_KD4 B_not_in_KD4 Five_not_in_KD4
       T_not_in_KD5 B_not_in_KD5 Four_not_in_KD5
       D_not_in_K45 T_not_in_K45 B_not_in_K45
       Four_not_in_KTBP Five_not_in_KTBP
       D_not_in_KB4 T_not_in_KB4P
       B_not_in_S4P Five_not_in_S4P
       T_not_in_KD45 B_not_in_KD45)

text\<open>The counterpart of \<open>CubeLogic.sig_iff\<close>.\<close>
lemma sig_iff: "CubeLogic_sig L s \<longleftrightarrow> \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L\<^esub> CubeSchema_inst s"
  using sig_sound[OF _ CubeSchema_inst_mem] sig_complete by blast

text\<open>Every axiom of a presentation is an instance of a schema of its signature; the counterpart
of \<open>CubeLogic.ax_sig\<close>.\<close>
lemma ax_sig:
  assumes "CubeLogic_ax L \<chi>"
  shows "\<exists>s. CubeLogic_sig L s \<and> CubeSchema_schema s \<chi>"
proof (cases L)
  case K then show ?thesis using assms by (simp add: KP_def SchemaNone_def)
next
  case KD then show ?thesis using assms by (auto simp: KDP_def intro: exI[of _ CubeSchema.D])
next
  case KT then show ?thesis using assms by (auto simp: KTP_def intro: exI[of _ CubeSchema.T])
next
  case KB then show ?thesis using assms by (auto simp: KBP_def intro: exI[of _ CubeSchema.B])
next
  case K4 then show ?thesis using assms by (auto simp: K4P_def intro: exI[of _ CubeSchema.four])
next
  case K5 then show ?thesis using assms by (auto simp: K5P_def intro: exI[of _ CubeSchema.five])
next
  case KDB then show ?thesis using assms
    by (auto simp: KDBP_def intro: exI[of _ CubeSchema.D] exI[of _ CubeSchema.B])
next
  case KD4 then show ?thesis using assms
    by (auto simp: KD4P_def intro: exI[of _ CubeSchema.D] exI[of _ CubeSchema.four])
next
  case KD5 then show ?thesis using assms
    by (auto simp: KD5P_def intro: exI[of _ CubeSchema.D] exI[of _ CubeSchema.five])
next
  case K45 then show ?thesis using assms
    by (auto simp: K45P_def intro: exI[of _ CubeSchema.four] exI[of _ CubeSchema.five])
next
  case KTB then show ?thesis using assms
    by (auto simp: KTBP_def intro: exI[of _ CubeSchema.T] exI[of _ CubeSchema.B])
next
  case KB4 then show ?thesis using assms
    by (auto simp: KB4P_def intro: exI[of _ CubeSchema.B] exI[of _ CubeSchema.four])
next
  case S4 then show ?thesis using assms
    by (auto simp: S4P_def intro: exI[of _ CubeSchema.T] exI[of _ CubeSchema.four])
next
  case KD45 then show ?thesis using assms
    by (auto simp: KD45P_def intro: exI[of _ CubeSchema.D] exI[of _ CubeSchema.four]
        exI[of _ CubeSchema.five])
next
  case S5 then show ?thesis using assms
    by (auto simp: S5P_def intro: exI[of _ CubeSchema.T] exI[of _ CubeSchema.five])
qed

text\<open>\<^bold>\<open>The order of the cube.\<close> One logic of the cube is included in another exactly when its
signature is included in the other's. The counterpart of \<open>CubeLogic.cube_order\<close>.\<close>

theorem cube_order:
  "(\<forall>\<phi>. \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L1\<^esub> \<phi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<phi>) \<longleftrightarrow> CubeLogic_sigLe L1 L2"
proof
  assume "\<forall>\<phi>. \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L1\<^esub> \<phi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<phi>"
  then show "CubeLogic_sigLe L1 L2" using sig_iff sigLe_iff by blast
next
  assume h: "CubeLogic_sigLe L1 L2"
  show "\<forall>\<phi>. \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L1\<^esub> \<phi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<phi>"
  proof (intro allI impI)
    fix \<phi> assume "\<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L1\<^esub> \<phi>"
    then show "\<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<phi>"
    proof (rule weaken_axioms)
      fix \<chi> assume "CubeLogic_ax L1 \<chi>"
      then obtain s where "CubeLogic_sig L1 s" and "CubeSchema_schema s \<chi>" using ax_sig by blast
      then show "\<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<chi>" using h sigLe_iff sig_sound by blast
    qed
  qed
qed

text\<open>Strict inclusion of signatures, and the edges of the cube: strict inclusions with no logic
strictly between. The counterparts of \<open>CubeLogic.sigLt\<close> and \<open>CubeLogic.edge\<close>.\<close>

definition CubeLogic_sigLt :: "CubeLogic \<Rightarrow> CubeLogic \<Rightarrow> bool" where
  "CubeLogic_sigLt L1 L2 = (CubeLogic_sigLe L1 L2 \<and> \<not> CubeLogic_sigLe L2 L1)"

definition CubeLogic_edge :: "CubeLogic \<Rightarrow> CubeLogic \<Rightarrow> bool" where
  "CubeLogic_edge L1 L2 = (CubeLogic_sigLt L1 L2
     \<and> list_all (\<lambda>L. \<not> (CubeLogic_sigLt L1 L \<and> CubeLogic_sigLt L L2)) CubeLogic_all)"

text\<open>The fifteen logics are distinct; the counterpart of \<open>CubeLogic.cube_distinct\<close>.\<close>
theorem cube_distinct:
  assumes "\<forall>\<phi>. \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L1\<^esub> \<phi> \<longleftrightarrow> \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<phi>"
  shows "L1 = L2"
proof -
  have "CubeLogic_sigLe L1 L2" and "CubeLogic_sigLe L2 L1" using assms cube_order by blast+
  then show ?thesis
    by (cases L1; cases L2) (simp_all add: CubeLogic_sigLe_def CubeSchema_all_def)
qed

text\<open>The cube has 26 edges and 102 non-inclusions between incomparable logics; the counterparts
of \<open>CubeLogic.cube_edges\<close> and \<open>CubeLogic.cube_noninclusions\<close>.\<close>

theorem cube_edges:
  "length (filter (\<lambda>(L1, L2). CubeLogic_edge L1 L2) (List.product CubeLogic_all CubeLogic_all)) = 26"
  by code_simp

theorem cube_noninclusions:
  "length (filter (\<lambda>(L1, L2). \<not> CubeLogic_sigLe L1 L2 \<and> \<not> CubeLogic_sigLe L2 L1)
     (List.product CubeLogic_all CubeLogic_all)) = 102"
  by code_simp

text\<open>\<^bold>\<open>Non-inclusion.\<close> If the signature of \<open>L1\<close> is not included in that of \<open>L2\<close>, some theorem of
\<open>L1\<close> is not a theorem of \<open>L2\<close>. The counterpart of \<open>CubeLogic.not_included\<close>.\<close>
theorem not_included:
  assumes "\<not> CubeLogic_sigLe L1 L2"
  shows "\<exists>\<phi>. \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L1\<^esub> \<phi> \<and> \<not> \<turnstile>\<^sup>p\<^bsub>CubeLogic_ax L2\<^esub> \<phi>"
  using assms cube_order by blast

text\<open>The 26 edges as the figure of the paper draws them, and the theorem that the computed edges
are exactly these. The counterparts of Lean's \<open>CubeLogic.figEdges\<close> and
\<open>CubeLogic.cube_edges_fig\<close>.\<close>

definition CubeLogic_figEdges :: "(CubeLogic \<times> CubeLogic) list" where
  "CubeLogic_figEdges = [(CubeLogic.K, CubeLogic.KD), (CubeLogic.K, CubeLogic.KB),
    (CubeLogic.K, CubeLogic.K4), (CubeLogic.K, CubeLogic.K5), (CubeLogic.KD, CubeLogic.KT),
    (CubeLogic.KD, CubeLogic.KDB), (CubeLogic.KD, CubeLogic.KD4), (CubeLogic.KD, CubeLogic.KD5),
    (CubeLogic.KB, CubeLogic.KDB), (CubeLogic.KB, CubeLogic.KB4), (CubeLogic.K4, CubeLogic.KD4),
    (CubeLogic.K4, CubeLogic.K45), (CubeLogic.K5, CubeLogic.KD5), (CubeLogic.K5, CubeLogic.K45),
    (CubeLogic.KT, CubeLogic.KTB), (CubeLogic.KT, CubeLogic.S4), (CubeLogic.KDB, CubeLogic.KTB),
    (CubeLogic.KD4, CubeLogic.S4), (CubeLogic.KD4, CubeLogic.KD45), (CubeLogic.KD5, CubeLogic.KD45),
    (CubeLogic.K45, CubeLogic.KD45), (CubeLogic.K45, CubeLogic.KB4), (CubeLogic.KTB, CubeLogic.S5),
    (CubeLogic.S4, CubeLogic.S5), (CubeLogic.KB4, CubeLogic.S5), (CubeLogic.KD45, CubeLogic.S5)]"

theorem cube_edges_fig:
  "list_all (\<lambda>(L1, L2). CubeLogic_edge L1 L2 = ((L1, L2) \<in> set CubeLogic_figEdges))
     (List.product CubeLogic_all CubeLogic_all)"
  by code_simp

text\<open>Seriality on the whole type does not suffice for D. \<open>arrowLoop\<close> is serial; with the universe
\<open>{a}\<close> the only successor \<open>b\<close> of \<open>a\<close> is not admitted, so \<open>\<box>p\<close> is vacuously true at \<open>a\<close> and
\<open>\<diamond>p\<close> false. The counterpart of Lean's \<open>PML.Tests.Cube.serial_not_enough_for_D\<close>.\<close>

theorem serial_not_enough_for_D:
  "Serial arrowLoop \<and>
   \<not> (\<langle>\<lambda>x. x = Two_a, arrowLoop, \<lambda>_ _. True\<rangle>, Two_a \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p))"
  using arrowLoop_serial by (auto simp: evalP_DiaP)

end
