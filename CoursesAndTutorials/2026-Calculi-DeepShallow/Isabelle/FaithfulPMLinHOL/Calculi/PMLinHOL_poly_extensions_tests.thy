(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: beyond the modal cube\label{sec:poly_extensions_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Extensions.lean\<close>. The logics
S4.2 and KD! of \<open>PMLinHOL_poly_extensions\<close> are separated from their neighbours S4, S5, KD and KT
by one further finite frame together with four frames of the test suite, and the inclusion of S4.2
in S5 is settled semantically. The atom type is \<open>unit\<close> and the single atom is \<open>p\<close>, as in Lean.

\<^bold>\<open>The carriers.\<close> The Lean module works over the small inductive carriers \<open>Two\<close> and \<open>Three\<close> of
\<open>PML/Tests/Countermodels.lean\<close> with explicit frames, and so does this theory: they are the
\<^theory_text>\<open>datatype\<close>s of \<open>PMLinHOL_poly_countermodels\<close>, whose header states the naming convention for
their constructors and for the frames and valuations built on them.

\<^bold>\<open>What comes from below.\<close> This theory mirrors the Lean import chain: the two carriers with their
exhaustiveness lemmas, the frames \<open>twoCycle\<close>, \<open>universalTwo\<close> and \<open>preorderFork\<close> with their frame
conditions and the valuations \<open>onlyA2\<close>, \<open>onlyB2\<close> and \<open>onlyB3\<close> come from
\<open>PMLinHOL_poly_countermodels\<close>, the counterpart of \<open>PML/Tests/Countermodels.lean\<close>, and so do
\<open>ProperSublogicOver\<close>, \<open>ProperSublogic\<close> and \<open>p\<close>, which Lean declares in
\<open>PML/Tests/Calculus.lean\<close> for its later test modules; the frame \<open>serialEuclidean\<close> and the
schema instance \<open>T_in_KT\<close> come from \<open>PMLinHOL_poly_cube_tests\<close>, the counterpart of the
\<open>PML/Tests/Cube.lean\<close> that \<open>PML/Tests/Extensions.lean\<close> imports. Among the declarations below with
no Lean counterpart is the introduction rule \<open>ProperSublogicI\<close> of the shared theory, which Lean
builds by hand at each use; the membership lemmas for the characteristic instances are the others.

\<^bold>\<open>The frames.\<close> The frame that the Lean module adds is \<open>chain\<close>, the reflexive chain \<open>a \<rightarrow> b\<close>:
reflexive, transitive and confluent, but not Euclidean, so it separates 5 from S4.2. The four it
takes from the suite are \<open>preorderFork\<close>, the reflexive transitive fork, which is not confluent and
separates G from S4; \<open>serialEuclidean\<close>, in which \<open>b\<close> has the two successors \<open>b\<close> and \<open>c\<close> and which
therefore separates Alt1 from KD; \<open>twoCycle\<close>, which is serial and functional and separates T from
KD!; and \<open>universalTwo\<close>, which is reflexive and separates Alt1 from KT. Lean's \<open>finite_model_ext\<close>
tactic is a \<open>simp\<close> call over the truth definition, the derived connectives, the frames, the
valuations and the exhaustiveness lemmas of the carriers; the counterpart here is the fact bundle
\<open>finite_model_ext\<close>, which collects the \<open>Carriers\<close>, \<open>FramesP\<close> and \<open>PredsP\<close> bundles of the shared
theory together with the equations that \<^theory_text>\<open>fun\<close> generates for \<open>chain\<close>.

No countermodel below is left to a model finder: each is a frame, a valuation and a world given
explicitly, and each non-derivability statement is a proved theorem.\<close>

theory PMLinHOL_poly_extensions_tests
  imports PMLinHOL_poly_extensions PMLinHOL_poly_cube_tests
begin

subsection\<open>One further finite frame\<close>

text\<open>The reflexive chain \<open>a \<rightarrow> b\<close>: reflexive, transitive and confluent, but not Euclidean, so it
separates 5 from S4.2. The counterpart of \<open>Frames.chain\<close>.\<close>

fun chain :: "Two Relation" where
    "chain Two_a _ = True"
  | "chain Two_b Two_b = True"
  | "chain Two_b Two_a = False"

subsection\<open>Frame conditions of the finite frames\<close>

text\<open>The counterparts of \<open>Frames.chain_reflexive\<close>, \<open>Frames.chain_transitive\<close>,
\<open>Frames.chain_confluent\<close>, \<open>Frames.preorderFork_not_confluent\<close>, \<open>Frames.twoCycle_functional\<close>,
\<open>Frames.serialEuclidean_not_functional\<close> and \<open>Frames.universalTwo_not_functional\<close>. The last four
concern frames of the theories below but are stated here, as they are in Lean, because
\<open>Confluent\<close> and \<open>Functional\<close> are declared in \<open>PMLinHOL_poly_extensions\<close>.\<close>

lemma chain_reflexive: "Reflexive chain"
  by (simp add: Reflexive_def Two_forall_iff)
lemma chain_transitive: "Transitive chain"
  by (simp add: Transitive_def Two_forall_iff)
lemma chain_confluent: "Confluent chain"
  by (simp add: Confluent_def Two_forall_iff Two_exists_iff)

text\<open>The reflexive transitive fork is not confluent: its two leaves have no common successor.\<close>
lemma preorderFork_not_confluent: "\<not> Confluent preorderFork"
  by (simp add: Confluent_def preorderFork_def Three_forall_iff Three_exists_iff)

lemma twoCycle_functional: "Functional twoCycle"
  by (simp add: Functional_def twoCycle_def Two_forall_iff)

text\<open>The serial Euclidean fork is not functional: \<open>b\<close> sees both \<open>b\<close> and \<open>c\<close>.\<close>
lemma serialEuclidean_not_functional: "\<not> Functional serialEuclidean"
  by (simp add: Functional_def Three_forall_iff)

text\<open>The universal two-world frame is not functional: \<open>a\<close> sees both worlds.\<close>
lemma universalTwo_not_functional: "\<not> Functional universalTwo"
  by (simp add: Functional_def universalTwo_def Two_forall_iff)

text\<open>The fact bundle for evaluating a deep formula on one of the finite carriers; the counterpart
of the Lean tactic \<open>finite_model_ext\<close>.\<close>

lemmas finite_model_ext =
  evalP_DiaP evalP_TopP evalP_BotP evalP_OrP evalP_AndP
  Carriers FramesP PredsP

subsection\<open>Non-derivability of the schemata\<close>

text\<open>G is not a theorem of S4: on the reflexive transitive fork with \<open>p\<close> only at \<open>b\<close>, \<open>\<diamond>\<box>p\<close> holds
at the root via \<open>b\<close> while \<open>\<box>\<diamond>p\<close> fails via \<open>c\<close>.\<close>

theorem G_not_in_S4: "\<not> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample[OF S4_sound, where \<rho> = preorderFork
        and W = fullUniverse and w = Three_a and \<nu> = "\<lambda>_. onlyB3"])
     (simp_all add: finite_model_ext preorderFork_reflexive preorderFork_transitive)

text\<open>5 is not a theorem of S4.2: on the reflexive chain with \<open>p\<close> only at \<open>a\<close>, \<open>\<diamond>p\<close> holds at \<open>a\<close>
but fails at its successor \<open>b\<close>.\<close>

theorem Five_not_in_S4_2: "\<not> (\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample_on[OF S4_2_sound, where \<rho> = chain
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
     (simp_all add: finite_model_ext confluentOn_full_iff
                    chain_reflexive chain_transitive chain_confluent)

text\<open>Alt1 is not a theorem of KD: on the serial Euclidean fork, \<open>b\<close> has the two successors \<open>b\<close> and
\<open>c\<close>.\<close>

theorem Alt1_not_in_KD: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample_on[OF KD_sound, where \<rho> = serialEuclidean
        and W = fullUniverse and w = Three_b and \<nu> = "\<lambda>_. onlyB3"])
     (simp_all add: finite_model_ext serialOn_full_iff serialEuclidean_serial)

text\<open>T is not a theorem of KD!: the two-cycle is serial and functional.\<close>

theorem T_not_in_KDAlt1: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample_on[OF KDAlt1_sound, where \<rho> = twoCycle
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model_ext serialOn_full_iff functionalOn_full_iff
                    twoCycle_serial twoCycle_functional)

text\<open>Alt1 is not a theorem of KT: the universal two-world frame is reflexive.\<close>

theorem Alt1_not_in_KT: "\<not> (\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF KT_sound, where \<rho> = universalTwo
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model_ext Reflexive_def)

subsection\<open>Strictness and incomparability\<close>

text\<open>Membership of the characteristic instances in the logics concerned, without unfolding
\<open>\<diamond>\<close>.\<close>

lemma G_in_S4_2: "S4_2P ((\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))"
  by (simp add: S4_2P_def SchemaG_intro)
lemma Alt1_in_KDAlt1: "KDAlt1P ((\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)"
  by (simp add: KDAlt1P_def SchemaAlt1_intro)
lemma Five_in_S5: "S5P ((\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))"
  by (simp add: S5P_def SchemaFive_intro)

text\<open>S4 is a proper sublogic of S4.2: the inclusion is the schema inclusion \<open>S4_sub_S4_2\<close>, and
G is not a theorem of S4.\<close>

theorem S4_lt_S4_2: "ProperSublogic S4P S4_2P"
  by (metis G_in_S4_2 G_not_in_S4 ProperSublogicOverI_of_sub ProperSublogic_def S4_sub_S4_2 ax)

text\<open>S4.2 is a proper sublogic of S5: the inclusion is the semantic \<open>S5_of_S4_2\<close> of
\<open>PMLinHOL_poly_extensions\<close>, and 5 is not a theorem of S4.2.\<close>

theorem S4_2_lt_S5: "ProperSublogic S4_2P S5P"
  using Five_in_S5P Five_not_in_S4_2 ProperSublogicOver_def ProperSublogic_def S5_of_S4_2 by auto

theorem KD_lt_KDAlt1: "ProperSublogic KDP KDAlt1P"
  by (metis Alt1_in_KDAlt1 Alt1_not_in_KD KD_sub_KDAlt1 ProperSublogicOverI_of_sub
      ProperSublogic_def ax)

text\<open>KD! and KT are incomparable: Alt1 is not a theorem of KT, and T is not a theorem of KD!.\<close>

theorem KDAlt1_KT_incomparable:
  "(\<exists>\<phi>. (\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> (\<phi> :: unit PMLP)) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>))
     \<and> (\<exists>\<phi>. (\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: unit PMLP)) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> \<phi>))"
  using Alt1_in_KDAlt1 Alt1_not_in_KT T_in_KTP T_not_in_KDAlt1 ax by blast

end
