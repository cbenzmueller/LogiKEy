(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: multimodal and epistemic logics\label{sec:poly_multi_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Multi.lean\<close>.

Two agents, \<open>True\<close> and \<open>False\<close>, on the two worlds \<open>Two_a\<close> and \<open>Two_b\<close>. \<open>K\<^sub>n\<close> does not prove the
interaction axiom \<open>\<box>\<^sub>i p \<supset> \<box>\<^sub>j p\<close>; \<open>S5\<^sub>n\<close> proves T for every agent but still not the interaction
axiom, which is therefore a genuine addition and not a consequence of knowledge; the interaction
logic proves a consequence of its axiom by completeness. The bridge transfers unimodal results in
both directions.

\<^bold>\<open>The shared carrier.\<close> The carrier \<open>Two\<close> with its two constructors, the frames \<open>arrow\<close> and
\<open>universalTwo\<close> and the predicates \<open>onlyA2\<close> and \<open>onlyB2\<close> come from
\<open>PMLinHOL_poly_countermodels\<close>, which is the counterpart of the \<open>PML/Tests/Countermodels.lean\<close>
that Lean takes them from. That theory rests on \<open>PMLinHOL_poly_calculi\<close> alone and so sits below
both rows of the polymorphic layer; it brings nothing of the unimodal test row into this theory.
Its carriers and frames are concrete finite types and relations on them, and the multimodal
semantics is polymorphic in the world type, so they serve a \<open>(bool, Two) Relations\<close> as readily as
a \<open>Two Relation\<close>.

\<^bold>\<open>The atom and the agent type.\<close> The atom type is \<open>unit\<close> and the agent type \<open>bool\<close>, as in Lean,
where \<open>p\<close> is \<open>atom ()\<close> of \<open>Formula Unit Bool\<close>. It carries the suffix \<open>N\<close> of the multimodal row,
as \<open>embedN\<close> and \<open>DerivN\<close> do, because the unsuffixed \<open>p\<close> is the unimodal atom of
\<open>PMLinHOL_poly_countermodels\<close>, of the other type \<open>unit PMLP\<close>; Lean keeps the two apart by the
namespaces \<open>PML.Tests.Multi\<close> and \<open>PML.Tests.Calculus\<close>. The single unimodal non-derivability that
the bridge consumes, \<open>T_not_in_K\<close>, is stated for an arbitrary atom \<open>a\<close> of an arbitrary atom
type, where Lean's \<open>PML.Tests.Calculus.T_not_in_K\<close> fixes the atom type to \<open>Unit\<close>; the
countermodel is the same and uses one atom only. It is proved here, and not imported from
\<open>PMLinHOL_poly_calculi_tests\<close>, because the two rows of the polymorphic layer are independent and
neither needs the other; the unimodal row's own instance of it is \<open>T_not_in_KP\<close>, at the atom
type \<open>unit\<close>.

Names follow the suffix rule stated in the header of \<open>PMLinHOL_poly_multi\<close>. The one unnamed
\<^theory_text>\<open>lemma\<close> below states what Lean names \<open>k_embed_in_Kn\<close>.

The carrier \<open>Two\<close> is the two-constructor datatype of \<open>PMLinHOL_poly_countermodels\<close>, and the
quantifications over it are expanded by \<open>Two_forall_iff\<close>, as Lean does with \<open>Two.forall_iff\<close>.\<close>

theory PMLinHOL_poly_multi_tests
  imports PMLinHOL_poly_multi_completeness PMLinHOL_poly_countermodels
begin

subsection\<open>Two agents on two worlds\<close>

text\<open>The test atom; the counterpart of \<open>PML.Tests.Multi.p\<close>.\<close>

definition pN :: "(unit, bool) FormulaN" where "pN \<equiv> ()\<^sup>n\<^sup>p"

text\<open>Agent \<open>True\<close> sees nothing, agent \<open>False\<close> is the single arrow \<open>Two_a \<rightarrow> Two_b\<close>.\<close>

definition RK :: "(bool, Two) Relations" where "RK i \<equiv> if i then (\<lambda>_ _. False) else arrow"

text\<open>Agent \<open>True\<close> is the identity, agent \<open>False\<close> the universal relation: both are
equivalences.\<close>

definition RS :: "(bool, Two) Relations" where "RS i \<equiv> if i then (=) else universalTwo"

text\<open>Every relation of \<open>RS\<close> is an equivalence.\<close>

lemma RS_equivalence: "\<forall>i. EquivalenceFrame (RS i)"
  by (simp add: Euclidean_def RS_def Reflexive_def equivalenceFrame_iff_reflexive_euclidean
      universalTwo_def)

subsection\<open>The interaction axiom is not derivable\<close>

text\<open>The countermodel for the interaction axiom in \<open>K\<^sub>n\<close>, on the frames \<open>RK\<close>. Lean inlines it in
the \<^theory_text>\<open>by simp\<close> of the non-derivability below.\<close>

lemma RK_counterexample:
  "\<not> \<langle>fullUniverse,RK,\<lambda>_. onlyA2\<rangle>,Two_a \<Turnstile>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p True pN \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False pN"
  by (auto simp: pN_def RK_def arrow_def onlyA2_def Two_forall_iff)

text\<open>\<open>K\<^sub>n\<close> does not prove \<open>\<box>\<^sub>T p \<supset> \<box>\<^sub>F p\<close>: at the world \<open>Two_a\<close>, \<open>\<box>\<^sub>T p\<close> holds vacuously because
agent \<open>True\<close> sees nothing, while \<open>\<box>\<^sub>F p\<close> fails because the successor \<open>Two_b\<close> refutes \<open>p\<close>.\<close>

theorem Incl_not_in_Kn: "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> \<box>\<^sup>n\<^sup>p True pN \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False pN)"
  by (rule not_deriv_of_counterexample_onN[OF Kn_sound TrueI _ RK_counterexample]) simp

text\<open>\<open>S5\<^sub>n\<close> proves T for every agent, by one application of \<open>DerivN.axN\<close>.\<close>

theorem T_in_S5n: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> \<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<phi>"
  by (metis DerivN.simps S5n_def SchemaAllN_apply SchemaTN_intro SchemaUnionN_apply)

text\<open>The countermodel for the interaction axiom in \<open>S5\<^sub>n\<close>, on the equivalence frames \<open>RS\<close>.\<close>

lemma RS_counterexample:
  "\<not> \<langle>fullUniverse,RS,\<lambda>_. onlyA2\<rangle>,Two_a \<Turnstile>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p True pN \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False pN"
  by (auto simp: pN_def RS_def universalTwo_def onlyA2_def Two_forall_iff)

text\<open>\<open>S5\<^sub>n\<close> does not prove the interaction axiom: at \<open>Two_a\<close>, \<open>\<box>\<^sub>T p\<close> holds since \<open>Two_a\<close> sees only
itself under the identity, and \<open>\<box>\<^sub>F p\<close> fails at the other world. The axiom is therefore a genuine
addition and not a consequence of knowledge.\<close>

theorem Incl_not_in_S5n: "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> \<box>\<^sup>n\<^sup>p True pN \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False pN)"
  by (rule not_deriv_of_counterexample_onN
        [OF S5n_sound RS_equivalence _ RS_counterexample]) simp

text\<open>The semantic step, with the frame condition instantiated explicitly, in the style of
\<open>PMLinHOL_poly_soundness\<close>; Lean discharges it with the term
\<open>fun _ _ _ _ w hR _ hb v hv hwv u hu hvu => hb v hv (hR w v hwv) u hu (hR v u hvu)\<close>.\<close>

lemma Incl_twice_instance: fixes \<rho> :: "(bool, 'w) Relations" assumes hc: "\<forall>x y. \<rho> False x y \<longrightarrow> \<rho> True
    x y" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p True (\<box>\<^sup>n\<^sup>p True \<chi>) \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False (\<box>\<^sup>n\<^sup>p False \<chi>)"
  using hc by fastforce

text\<open>The interaction logic proves a consequence of its axiom, by completeness: the relation of
\<open>False\<close> is contained in that of \<open>True\<close>, so two nested boxes transfer as well.\<close>

theorem KIncl_twice:
  "\<turnstile>\<^sup>n\<^sup>p\<^bsub>KIncl True False\<^esub>
     \<box>\<^sup>n\<^sup>p True (\<box>\<^sup>n\<^sup>p True pN) \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False (\<box>\<^sup>n\<^sup>p False pN)"
  by (simp add: KIncl_iff ValidOnFramesN_def)

text\<open>By soundness and completeness of \<open>K\<^sub>n\<close> for the maximal shallow embedding, the interaction
axiom is not valid there either; the counterpart of \<open>Incl_not_maxValid\<close>. Isabelle states it at
the canonical type, where \<open>Kn_iff_maxValid\<close> is stated.\<close>

theorem Incl_not_maxValid:
  "\<not> (\<forall>(W::(unit, bool) CanonN Universe) (\<rho> :: (bool, (unit, bool) CanonN) Relations) \<nu> w.
          W w \<longrightarrow> toMaxN (\<box>\<^sup>n\<^sup>p True pN \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p False pN) W \<rho> \<nu> w)"
  using Incl_not_in_Kn Kn_iff_maxValid by blast

subsection\<open>The bridge\<close>

text\<open>Forwards: the unimodal distribution axiom gives the multimodal one for the agent \<open>()\<close>; the
counterpart of \<open>k_embed_in_Kn\<close>.\<close>

lemma k_embed_in_Kn: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> embedN (\<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<psi>))"
  by (rule iffD1[OF deriv_embed_iffN]) (rule DerivP.k)

text\<open>T is not a theorem of the unimodal K: on the frame \<open>arrow\<close> the world \<open>Two_a\<close> has only
\<open>Two_b\<close> as a successor, and \<open>a\<close> holds there and not at \<open>Two_a\<close>. The counterpart of
\<open>PML.Tests.Calculus.T_not_in_K\<close>, for an arbitrary atom.\<close>

lemma arrow_counterexample:
  "\<not> \<langle>fullUniverse,arrow,\<lambda>_. onlyB2\<rangle>,Two_a \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)"
  by (auto simp: arrow_def onlyB2_def Two_forall_iff)

theorem T_not_in_K: "\<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
  by (rule not_deriv_of_counterexample[OF K_sound TrueI _ arrow_counterexample]) simp

text\<open>Backwards: T is not a multimodal theorem of K with one agent, because it is not a unimodal
one.\<close>

theorem T_not_in_Kn_one: "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> embedN (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)))"
  by (meson T_not_in_K deriv_embed_iffN)

text\<open>Forwards for S5: the unimodal T instance becomes the T instance of the agent \<open>()\<close>; the
counterpart of \<open>T_in_S5n_one\<close>.\<close>

theorem T_in_S5n_one: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> embedN (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
  by (rule iffD1[OF deriv_embed_iff_S5N])
     (rule weaken_logic[OF DerivP.ax KT_sub_S5], simp add: KTP_def SchemaT_intro)

text\<open>Tr is not a theorem of S5: on the universal two-world frame with \<open>a\<close> only at \<open>Two_a\<close>, \<open>a\<close>
holds at \<open>Two_a\<close> and \<open>\<box>a\<close> does not. Proved here for an arbitrary atom, as \<open>T_not_in_K\<close> above;
Lean takes it from \<open>PML.Tests.Sahlqvist.Tr_not_in_S5\<close>.\<close>

lemma Tr_not_in_S5_atom: "\<not> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
  by (rule not_deriv_of_counterexample[OF S5_sound, where \<rho> = universalTwo
        and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
     (auto simp: universalTwo_def onlyA2_def Two_forall_iff EquivalenceFrame_def
                 Reflexive_def Symmetric_def Transitive_def)

text\<open>Backwards for S5: modal collapse is not a multimodal theorem of S5 with one agent, because it is
not a unimodal one; the counterpart of \<open>collapse_not_in_S5n_one\<close>.\<close>

theorem collapse_not_in_S5n_one:
  "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> embedN ((a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)))"
  by (meson Tr_not_in_S5_atom deriv_embed_iff_S5N)

end
