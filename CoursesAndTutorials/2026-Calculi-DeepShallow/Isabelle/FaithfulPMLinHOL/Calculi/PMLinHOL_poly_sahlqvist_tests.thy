(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: S4.3, density and Tr\label{sec:poly_sahlqvist_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Sahlqvist.lean\<close>. The logics
S4.3, KDe and Triv of \<open>PMLinHOL_poly_sahlqvist\<close> are separated from their neighbours by finite
frames: S4.2 \<open><\<close> S4.3 \<open><\<close> S5 \<open><\<close> Triv and K \<open><\<close> KDe \<open><\<close> KT.

\<^bold>\<open>One atom.\<close> The separation of S4.2 from S4.3 uses an instance of \<open>.3\<close> in which both
arguments are formulas in the one atom \<open>p\<close>: with \<open>\<phi> := \<box>(p \<supset> \<box>p)\<close> and
\<open>\<psi> := p \<or> \<diamond>(p \<and> \<diamond>\<not>p)\<close> it fails at the root of the five-world frame \<open>dot3Frame\<close> with \<open>p\<close> true exactly
at \<open>y1\<close> and \<open>t\<close>. The frame is reflexive, transitive and confluent, since every world sees \<open>t\<close>. So,
like every other separation, \<open>S4_2_lt_S4_3\<close> is a \<open>ProperSublogic\<close> over \<open>unit\<close>, as in Lean. The
instance of \<open>.3\<close> with \<open>\<phi> = \<psi> = p\<close> is a theorem of S4, which is why the obvious witness needs two
atoms.

\<^bold>\<open>The carriers.\<close> The Lean module works over the small inductive carriers \<open>Two\<close> and \<open>Four\<close> of
\<open>PML/Tests/Countermodels.lean\<close> with explicit frames, and so does this theory: they are the
\<^theory_text>\<open>datatype\<close>s of \<open>PMLinHOL_poly_countermodels\<close>, whose header states the naming convention for
their constructors and for the frames and valuations built on them.

\<^bold>\<open>What comes from below.\<close> This theory mirrors the Lean import chain: the two carriers with their
exhaustiveness lemmas, the frames \<open>arrow\<close> and \<open>universalTwo\<close> and the valuations \<open>onlyA2\<close> and
\<open>onlyB2\<close> come from \<open>PMLinHOL_poly_countermodels\<close>, the counterpart of
\<open>PML/Tests/Countermodels.lean\<close>, and so do \<open>ProperSublogicOver\<close>, \<open>ProperSublogic\<close>, their
introduction rules and \<open>p\<close>, which Lean declares in \<open>PML/Tests/Calculus.lean\<close>; the frame
\<open>arrowLoop\<close> and the schema instance \<open>T_in_KT\<close> come from \<open>PMLinHOL_poly_cube_tests\<close> and the frame
\<open>chain\<close> with its reflexivity and transitivity, together with \<open>Five_in_S5\<close> and \<open>G_in_S4_2\<close>, from
\<open>PMLinHOL_poly_extensions_tests\<close>, the counterparts of the \<open>PML/Tests/Cube.lean\<close> and
\<open>PML/Tests/Extensions.lean\<close> that \<open>PML/Tests/Sahlqvist.lean\<close> reaches through its imports. The
declarations with no Lean counterpart at all are the introduction rules \<open>ProperSublogicOverI\<close> and
\<open>ProperSublogicI\<close> of the shared theory, which Lean builds by hand at each use, and the
schema-membership lemmas \<open>Dot3_in_S4_3\<close>, \<open>Dense_in_KDe\<close> and \<open>Tr_in_Triv\<close> below, which Lean
writes inline as \<open>Or.inr (Schema.Dot3.intro \<phi> \<psi>)\<close> and the like.

\<^bold>\<open>The frames.\<close> The frame that the Lean module adds is \<open>diamond4\<close>, the reflexive transitive
diamond \<open>w \<rightarrow> x, y \<rightarrow> z\<close>: confluent, since every world sees \<open>z\<close>, but not weakly connected, since
\<open>x\<close> and \<open>y\<close> are incomparable; it separates \<open>.3\<close> from S4.2. The four it takes from the suite are
\<open>chain\<close>, the reflexive chain, which is weakly connected and separates 5 from S4.3;
\<open>universalTwo\<close>, which is an equivalence frame but not trivial and separates Tr from S5; \<open>arrow\<close>,
which is not dense and separates density from K; and \<open>arrowLoop\<close>, which is dense and irreflexive
at \<open>a\<close> and separates T from KDe. Lean's \<open>finite_model\<close> tactic is a \<open>simp\<close> call over the truth
definition, the derived connectives, the frames, the valuations and the exhaustiveness lemmas of
the carriers; the counterpart here is the fact bundle \<open>finite_model\<close>, which collects the
\<open>Carriers\<close>, \<open>FramesP\<close> and \<open>PredsP\<close> bundles of the shared theory together with the equations that
\<^theory_text>\<open>fun\<close> generates for \<open>diamond4\<close>, \<open>dot3Frame\<close> and \<open>onlyY1T\<close>, and the exhaustiveness
lemmas of the carrier \<open>Five\<close>.

No countermodel below is left to a model finder: each is a frame, a valuation and a world given
explicitly, and each non-derivability statement is a proved theorem.\<close>

theory PMLinHOL_poly_sahlqvist_tests
  imports PMLinHOL_poly_sahlqvist PMLinHOL_poly_extensions_tests
begin

subsection\<open>One further finite frame and a valuation\<close>

text\<open>The reflexive transitive diamond \<open>w \<rightarrow> x, y \<rightarrow> z\<close>: confluent, since every world sees \<open>z\<close>,
but not weakly connected, since \<open>x\<close> and \<open>y\<close> are incomparable, so it separates \<open>.3\<close> from S4.2. The
counterpart of \<open>Frames.diamond4\<close>.\<close>

fun diamond4 :: "Four Relation" where
    "diamond4 Four_w _ = True"
  | "diamond4 Four_x Four_x = True"
  | "diamond4 Four_x Four_z = True"
  | "diamond4 Four_y Four_y = True"
  | "diamond4 Four_y Four_z = True"
  | "diamond4 Four_z Four_z = True"
  | "diamond4 _ _ = False"

text\<open>The five worlds of the one-atom separation of S4.2 from S4.3; the counterpart of
\<open>Frames.Five\<close>.\<close>

datatype Five = Five_w | Five_a | Five_y1 | Five_y2 | Five_t

lemma Five_forall_iff: "(\<forall>x. P x) \<longleftrightarrow> P Five_w \<and> P Five_a \<and> P Five_y1 \<and> P Five_y2 \<and> P Five_t"
  by (metis Five.exhaust)
lemma Five_exists_iff: "(\<exists>x. P x) \<longleftrightarrow> P Five_w \<or> P Five_a \<or> P Five_y1 \<or> P Five_y2 \<or> P Five_t"
  by (metis Five.exhaust)

text\<open>The reflexive transitive closure of \<open>w \<rightarrow> a\<close>, \<open>w \<rightarrow> y1\<close>, \<open>y1 \<leftrightarrow> y2\<close> and of \<open>a\<close>, \<open>y1\<close>,
\<open>y2 \<rightarrow> t\<close>: confluent, since every world sees \<open>t\<close>, but not weakly connected; the counterpart of
\<open>Frames.dot3Frame\<close>.\<close>

fun dot3Frame :: "Five Relation" where
    "dot3Frame Five_w _ = True"
  | "dot3Frame Five_a Five_a = True"
  | "dot3Frame Five_a Five_t = True"
  | "dot3Frame Five_y1 Five_y1 = True"
  | "dot3Frame Five_y1 Five_y2 = True"
  | "dot3Frame Five_y1 Five_t = True"
  | "dot3Frame Five_y2 Five_y1 = True"
  | "dot3Frame Five_y2 Five_y2 = True"
  | "dot3Frame Five_y2 Five_t = True"
  | "dot3Frame Five_t Five_t = True"
  | "dot3Frame _ _ = False"

text\<open>The valuation of the one-atom separation: \<open>p\<close> holds at \<open>y1\<close> and \<open>t\<close>; the counterpart of
\<open>Frames.onlyY1T\<close>.\<close>

fun onlyY1T :: "Five \<Rightarrow> bool" where
    "onlyY1T Five_y1 = True"
  | "onlyY1T Five_t = True"
  | "onlyY1T _ = False"

subsection\<open>Frame conditions of the finite frames\<close>

text\<open>The counterparts of \<open>Frames.diamond4_reflexive\<close>, \<open>Frames.diamond4_transitive\<close>,
\<open>Frames.diamond4_confluent\<close>, \<open>Frames.diamond4_not_weaklyConnected\<close>,
\<open>Frames.chain_weaklyConnected\<close>, \<open>Frames.arrowLoop_dense\<close>, \<open>Frames.arrow_not_dense\<close>,
\<open>Frames.universalTwo_equivalence\<close> and \<open>Frames.universalTwo_not_trivial\<close>. The last five concern
frames of the theories below but are stated here, as they are in Lean, because
\<open>WeaklyConnected\<close>, \<open>Dense\<close> and \<open>Trivial\<close> are declared in \<open>PMLinHOL_poly_sahlqvist\<close>.\<close>

lemma dot3Frame_reflexive: "Reflexive dot3Frame"
  by (simp add: Reflexive_def Five_forall_iff)
lemma dot3Frame_transitive: "Transitive dot3Frame"
  by (simp add: Transitive_def Five_forall_iff)
lemma dot3Frame_confluent: "Confluent dot3Frame"
  by (simp add: Confluent_def Five_forall_iff Five_exists_iff)

lemma diamond4_reflexive: "Reflexive diamond4"
  by (simp add: Reflexive_def Four_forall_iff)
lemma diamond4_transitive: "Transitive diamond4"
  by (simp add: Transitive_def Four_forall_iff)
lemma diamond4_confluent: "Confluent diamond4"
  by (simp add: Confluent_def Four_forall_iff Four_exists_iff)

text\<open>The diamond is not weakly connected: its two middle worlds are incomparable.\<close>
lemma diamond4_not_weaklyConnected: "\<not> WeaklyConnected diamond4"
  by (simp add: WeaklyConnected_def Four_forall_iff)

text\<open>The reflexive chain is weakly connected.\<close>
lemma chain_weaklyConnected: "WeaklyConnected chain"
  by (simp add: WeaklyConnected_def Two_forall_iff)

text\<open>The arrow into a loop is dense: every edge factors through \<open>b\<close>. The plain arrow is not
dense.\<close>
lemma arrowLoop_dense: "Dense arrowLoop"
  by (simp add: Dense_def Two_forall_iff Two_exists_iff)
lemma arrow_not_dense: "\<not> Dense arrow"
  by (simp add: Dense_def arrow_def Two_forall_iff Two_exists_iff)

text\<open>The universal two-world frame is an equivalence frame but not trivial: \<open>a\<close> sees \<open>b\<close>.\<close>
lemma universalTwo_equivalence: "EquivalenceFrame universalTwo"
  by (simp add: EquivalenceFrame_def universalTwo_def
                Reflexive_def Symmetric_def Transitive_def)
lemma universalTwo_not_trivial: "\<not> Trivial universalTwo"
  by (simp add: Trivial_def universalTwo_def Two_forall_iff)

text\<open>The fact bundle for evaluating a deep formula on one of the finite carriers; the counterpart
of the Lean tactic \<open>finite_model\<close>.\<close>

lemmas finite_model =
  evalP_DiaP evalP_TopP evalP_BotP evalP_OrP evalP_AndP
  Carriers FramesP PredsP

subsection\<open>Non-derivability of the new schemata\<close>

text\<open>The two arguments of the one-atom instance of \<open>.3\<close>; the counterparts of \<open>dot3\<phi>\<close> and
\<open>dot3\<psi>\<close>.\<close>

definition dot3\<phi> :: "unit PMLP" where "dot3\<phi> \<equiv> \<box>\<^sup>d\<^sup>p (p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)"
definition dot3\<psi> :: "unit PMLP" where
  "dot3\<psi> \<equiv> p \<or>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (p \<and>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p p))"

text\<open>\<open>.3\<close> is not a theorem of S4.2, already with one atom: on \<open>dot3Frame\<close>, at \<open>w\<close>,
\<open>\<box>(\<box>\<phi> \<supset> \<psi>)\<close> fails at \<open>a\<close> and \<open>\<box>(\<box>\<psi> \<supset> \<phi>)\<close> fails at \<open>y1\<close>.\<close>

theorem Dot3_not_in_S4_2:
  "\<not> (\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p dot3\<phi> \<supset>\<^sup>d\<^sup>p dot3\<psi>))
                \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p dot3\<psi> \<supset>\<^sup>d\<^sup>p dot3\<phi>)))"
  by (rule not_deriv_of_counterexample_on[OF S4_2_sound, where \<rho> = dot3Frame
        and W = fullUniverse and w = Five_w and \<nu> = "\<lambda>_. onlyY1T"])
     (simp_all add: finite_model confluentOn_full_iff dot3\<phi>_def dot3\<psi>_def
                    Five_forall_iff Five_exists_iff
                    dot3Frame_reflexive dot3Frame_transitive dot3Frame_confluent)

text\<open>5 is not a theorem of S4.3: the reflexive chain is weakly connected.\<close>

theorem Five_not_in_S4_3: "\<not> (\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF S4_3_sound, where \<rho> = chain
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
     (simp_all add: finite_model weaklyConnectedOn_full_iff
                    chain_reflexive chain_transitive chain_weaklyConnected)

text\<open>Tr is not a theorem of S5: on the universal two-world frame with \<open>p\<close> only at \<open>a\<close>, \<open>p\<close> holds
at \<open>a\<close> and \<open>\<box>p\<close> does not.\<close>

theorem Tr_not_in_S5: "\<not> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF S5_sound, where \<rho> = universalTwo
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
     (simp_all add: finite_model EquivalenceFrame_def
                    Reflexive_def Symmetric_def Transitive_def)

text\<open>Density is not a theorem of K: on the arrow, \<open>\<box>\<box>p\<close> holds vacuously at \<open>a\<close> and \<open>\<box>p\<close>
fails.\<close>

theorem Dense_not_in_K: "\<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF K_sound, where \<rho> = arrow
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_ _. False"])
     (simp_all add: finite_model)

text\<open>T is not a theorem of KDe: the arrow into a loop is dense and irreflexive at \<open>a\<close>.\<close>

theorem T_not_in_KDe: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample_on[OF KDe_sound, where \<rho> = arrowLoop
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model denseOn_full_iff arrowLoop_dense)

subsection\<open>Derivability settled semantically\<close>

text\<open>Membership of the characteristic instances in the logics concerned, without unfolding
\<open>\<diamond>\<close>.\<close>

lemma Dot3_in_S4_3: "S4_3P ((\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<phi>)))"
  by (simp add: S4_3P_def SchemaDot3_intro)
lemma Dense_in_KDe: "KDeP (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>)"
  by (simp add: KDeP_def SchemaDense_intro)
lemma Tr_in_Triv: "TrivP (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>)"
  by (simp add: TrivP_def SchemaTr_intro)

text\<open>\<open>.3\<close> is a theorem of S5, obtained from the semantic inclusion of S4.3 in S5.\<close>

theorem Dot3_in_S5:
  "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<phi> :: unit PMLP) \<supset>\<^sup>d\<^sup>p \<psi>)) \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<phi>))"
  by (rule S5_of_S4_3, rule ax) (rule Dot3_in_S4_3)

text\<open>Density is a theorem of KT, obtained from the syntactic inclusion of KDe in KT.\<close>

theorem Dense_in_KT: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<phi> :: unit PMLP)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
  by (rule KT_of_KDe, rule ax) (rule Dense_in_KDe)

text\<open>G is a theorem of S4.3, obtained from the semantic inclusion of S4.2 in S4.3.\<close>

theorem G_in_S4_3: "\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<phi> :: unit PMLP))) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (rule S4_3_of_S4_2, rule ax) (rule G_in_S4_2)

subsection\<open>Strictness\<close>

text\<open>S4.2 is a proper sublogic of S4.3: the inclusion is the semantic \<open>S4_3_of_S4_2\<close> of
\<open>PMLinHOL_poly_sahlqvist\<close>, and the one-atom instance of \<open>.3\<close> of \<open>Dot3_not_in_S4_2\<close> is not a
theorem of S4.2.\<close>

theorem S4_2_lt_S4_3: "ProperSublogic S4_2P S4_3P"
  using Dot3_in_S4_3 Dot3_not_in_S4_2 ProperSublogicOver_def ProperSublogic_def S4_3_of_S4_2 ax
  by blast

text\<open>S4.3 is a proper sublogic of S5: the inclusion is the semantic \<open>S5_of_S4_3\<close>, and 5 is not a
theorem of S4.3.\<close>

theorem S4_3_lt_S5: "ProperSublogic S4_3P S5P"
  using Five_in_S5P Five_not_in_S4_3 ProperSublogicOver_def ProperSublogic_def S5_of_S4_3 by blast

text\<open>S5 is a proper sublogic of Triv: the inclusion is the syntactic \<open>Triv_of_S5\<close>, and Tr is not a
theorem of S5.\<close>

theorem S5_lt_Triv: "ProperSublogic S5P TrivP"
  by (metis ProperSublogicI Tr_in_Triv Tr_not_in_S5 Triv_of_S5 ax)

text\<open>K is a proper sublogic of KDe, and KDe a proper sublogic of KT; the latter inclusion is the
syntactic \<open>KT_of_KDe\<close>.\<close>

theorem K_lt_KDe: "ProperSublogic KP KDeP"
  by (metis Dense_not_in_K KDeP_def K_sub ProperSublogicOverI_of_sub ProperSublogic_def
      SchemaDense_intro ax)

theorem KDe_lt_KT: "ProperSublogic KDeP KTP"
  using KT_of_KDe ProperSublogicOver_def ProperSublogic_def T_in_KTP T_not_in_KDe by blast

subsection\<open>The textbook form of weak connectedness is not a frame condition\<close>

text\<open>The textbook form of weak connectedness is not a frame condition for \<open>.3\<close> at all. On the
natural numbers with the single edge \<open>0 \<rightarrow> 1\<close> the two successors of \<open>0\<close> coincide, so the textbook
form holds by its third disjunct; but \<open>1\<close> sees nothing, so \<open>\<box>\<phi>\<close> holds and \<open>\<phi>\<close> fails at \<open>1\<close> under
the empty valuation, and the \<open>.3\<close> instance with \<open>\<phi>\<close> for both sides fails at \<open>0\<close>. This is what
\<open>Dot3_sound\<close> would have to give up were the \<open>y = z\<close> disjunct admitted, and the reason the
development states \<open>WeaklyConnected\<close> without it; the header of \<open>PMLinHOL_poly_sahlqvist\<close> says
why. One edge is the whole of the countermodel; no larger carrier and no second atom are wanted.
The counterpart of \<open>PML.Tests.Sahlqvist.Dot3_not_sound_weaklyConnectedTextbookOn\<close>.\<close>

theorem Dot3_not_sound_weaklyConnectedTextbookOn:
  "\<not> SchemaSoundOnP (WeaklyConnectedTextbookOn :: nat FrameClass) (SchemaDot3 :: unit Schema)"
proof
  let ?\<rho> = "\<lambda>x y. x = (0::nat) \<and> y = (1::nat)"
  let ?\<phi> = "()\<^sup>d\<^sup>p :: unit PMLP"
  assume hs: "SchemaSoundOnP (WeaklyConnectedTextbookOn :: nat FrameClass)
                (SchemaDot3 :: unit Schema)"
  have htb: "WeaklyConnectedTextbookOn (fullUniverse :: nat Universe) ?\<rho>"
    by (auto simp: WeaklyConnectedTextbookOn_def)
  have "\<langle>fullUniverse,?\<rho>,(\<lambda>_ _. False)\<rangle>,(0::nat) \<Turnstile>\<^sup>d\<^sup>p
          (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p ?\<phi> \<supset>\<^sup>d\<^sup>p ?\<phi>)) \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p ?\<phi> \<supset>\<^sup>d\<^sup>p ?\<phi>))"
    using hs htb SchemaDot3_intro
    unfolding SchemaSoundOnP_def ValidOnFrames_def by (metis fullUniverse_apply)
  then show False by (auto simp: evalP_OrP)
qed

end
