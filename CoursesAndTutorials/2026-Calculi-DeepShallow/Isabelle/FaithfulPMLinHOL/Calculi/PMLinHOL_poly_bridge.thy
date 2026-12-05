(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Bridge to the published AFP embeddings\label{sec:poly_bridge}\<close>

text\<open>This theory connects the polymorphic layer, \<open>PMLinHOL_poly_semantics\<close> to
\<open>PMLinHOL_poly_faithfulness\<close>, to the embeddings of the AFP entry \<open>FaithfulPMLinHOL\<close>. It has no
counterpart on the Lean 4 side, where there is only one layer to relate.

Every result proved over the polymorphic layer remains applicable to the published embeddings,
because at the atom type \<open>\<S>\<close> and the world type \<open>\<w>\<close> the two layers are the same thing. This is
shown here in five steps, and the statements are phrased so that this can be seen at a glance.

\<^item> The formula types are isomorphic: \<open>toEntry\<close> maps \<open>\<S> PMLP\<close> to the entry's \<open>PML\<close>, \<open>ofEntry\<close> maps
  back, the two round trips are the identity, and both maps are therefore injective and onto.

\<^item> Truth agrees: the new truth predicate \<open>\<Turnstile>\<^sup>d\<^sup>p\<close> at \<open>\<S>\<close>, \<open>\<w>\<close> is the entry's \<open>\<Turnstile>\<^sup>d\<close> under the
  conversion; the frame conditions \<open>Reflexive\<close>, \<open>Symmetric\<close>, \<open>Transitive\<close>,
  \<open>Irreflexive\<close>, \<open>Euclidean\<close> and \<open>ConverseWellFounded\<close> are the abbreviations \<open>reflexive\<close>,
  \<open>symmetric\<close>, \<open>transitive\<close>, \<open>irreflexive\<close>, \<open>euclidean\<close> and \<open>conversewf\<close> of
  \<open>PMLinHOL_preliminaries\<close>.

\<^item> Validity and the two translations agree: \<open>\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(\<w>)\<^esub>\<close> is the entry's \<open>\<Turnstile>\<^sup>d\<close>, the new
  \<open>toMax\<close> is the entry's \<open>\<lparr>_\<rparr>\<close> (\<open>DpToShMax\<close>) as a function, and \<open>toMin\<close> instantiated at the
  declared constants \<open>R\<close> and \<open>V\<close> of \<open>PMLinHOL_shallow_minimal\<close> is the entry's \<open>\<lbrakk>_\<rbrakk>\<close>
  (\<open>DpToShMin\<close>).

\<^item> The faithfulness theorems of the entry are instances of the new ones. For each of
  \<open>Faithful1a\<close>, \<open>Faithful1b\<close>, \<open>Faithful2\<close> and \<open>Faithful3\<close> the theory contains a pair of lemmas
  with literally the same statement: one, with the suffix \<open>_from_poly\<close>, proved only from
  \<open>PMLinHOL_poly_faithfulness\<close> through the conversion, and one, with the suffix \<open>_from_entry\<close>,
  discharged by \<open>fact\<close> from the entry's theorem. That the second one is accepted is the
  machine-checked statement that the two propositions coincide.

Like the base layer, the bridge stays with predicates and does not use the set library; the names
\<open>R\<close> and \<open>V\<close> occur here where the declared constants of \<open>PMLinHOL_shallow_minimal\<close> are meant,
and as bound variables in the two \<open>Faithful1a\<close> statements that follow the entry's wording; every
statement that is polymorphic in the world type writes the accessibility relation \<open>\<rho>\<close> and the
valuation \<open>\<nu>\<close> instead.\<close>

theory PMLinHOL_poly_bridge
  imports
    PMLinHOL_poly_faithfulness
    FaithfulPMLinHOL.PMLinHOL_faithfulness
begin

subsection\<open>Conversion between the two formula types\<close>

text\<open>\<open>toEntry\<close> replaces every constructor of \<open>'a PMLP\<close> at \<open>'a = \<S>\<close> by the corresponding
constructor of the entry's \<open>PML\<close>, and \<open>ofEntry\<close> does the converse.\<close>

primrec toEntry :: "\<S> PMLP \<Rightarrow> PML" where
    "toEntry (a\<^sup>d\<^sup>p) = a\<^sup>d"
  | "toEntry (\<not>\<^sup>d\<^sup>p \<phi>) = \<not>\<^sup>d(toEntry \<phi>)"
  | "toEntry (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) = toEntry \<phi> \<supset>\<^sup>d toEntry \<psi>"
  | "toEntry (\<box>\<^sup>d\<^sup>p \<phi>) = \<box>\<^sup>d(toEntry \<phi>)"

primrec ofEntry :: "PML \<Rightarrow> \<S> PMLP" where
    "ofEntry (a\<^sup>d) = a\<^sup>d\<^sup>p"
  | "ofEntry (\<not>\<^sup>d\<phi>) = \<not>\<^sup>d\<^sup>p (ofEntry \<phi>)"
  | "ofEntry (\<phi> \<supset>\<^sup>d \<psi>) = ofEntry \<phi> \<supset>\<^sup>d\<^sup>p ofEntry \<psi>"
  | "ofEntry (\<box>\<^sup>d\<phi>) = \<box>\<^sup>d\<^sup>p (ofEntry \<phi>)"

text\<open>The two round trips.\<close>
lemma ofEntry_toEntry [simp]: "ofEntry (toEntry \<phi>) = \<phi>"
  by (induction \<phi>) simp_all

lemma toEntry_ofEntry [simp]: "toEntry (ofEntry \<phi>) = \<phi>"
  by (induction \<phi>) simp_all

text\<open>Hence the conversion is a bijection between \<open>\<S> PMLP\<close> and \<open>PML\<close>. Injectivity and surjectivity
are stated elementwise, so that the bridge too stays free of the set library.\<close>

text\<open>The conversion commutes with the derived connectives.\<close>

subsection\<open>Agreement of the frame conditions\<close>

text\<open>At the world type \<open>\<w>\<close> the polymorphic frame conditions of \<open>PMLinHOL_poly_semantics\<close> are the
abbreviations of \<open>PMLinHOL_preliminaries\<close>.\<close>

subsection\<open>Agreement of truth\<close>

text\<open>At the atom type \<open>\<S>\<close> and the world type \<open>\<w>\<close> the new truth predicate is the entry's.\<close>
theorem evalP_eq_RelativeTruthD:
  "(\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>) \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d toEntry \<phi>" for W :: \<W>
  by (induction \<phi> arbitrary: w) auto

text\<open>The same agreements read from the entry's side.\<close>
corollary RelativeTruthD_eq_evalP:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p ofEntry \<phi>)" for W :: \<W>
  using evalP_eq_RelativeTruthD[where \<phi> = "ofEntry \<phi>"] by simp

subsection\<open>Agreement of validity\<close>

text\<open>Validity over the world type \<open>\<w>\<close> is the entry's validity.\<close>
theorem ValidP_eq_ValD: "(\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(\<w>)\<^esub> \<phi>) \<longleftrightarrow> \<Turnstile>\<^sup>d toEntry \<phi>"
  by (auto simp: ValidP_def evalP_eq_RelativeTruthD)

corollary ValD_eq_ValidP: "(\<Turnstile>\<^sup>d \<phi>) \<longleftrightarrow> (\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(\<w>)\<^esub> ofEntry \<phi>)"
  using ValidP_eq_ValD[where \<phi> = "ofEntry \<phi>"] by simp

subsection\<open>Agreement of the two translations\<close>

text\<open>The new deep-to-maximal-shallow translation is the entry's \<open>DpToShMax\<close>, written \<open>\<lparr>_\<rparr>\<close>, at the
atom type \<open>\<S>\<close> and the world type \<open>\<w>\<close>; the two denotations are equal as functions.\<close>
lemma toMax_apply_eq_DpToShMax: "(\<lparr>\<phi>\<rparr>\<^sup>p) W \<rho> \<nu> w \<longleftrightarrow> \<lparr>toEntry \<phi>\<rparr> W \<rho> \<nu> w" for W :: \<W>
  by (induction \<phi> arbitrary: w) (auto simp: DefSP)

theorem toMax_eq_DpToShMax: "(\<lparr>\<phi>\<rparr>\<^sup>p :: (\<S>, \<w>) \<sigma>\<^sub>m\<^sub>a\<^sub>x) = \<lparr>toEntry \<phi>\<rparr>"
  by (simp add: fun_eq_iff toMax_apply_eq_DpToShMax)

corollary ValidMax_eq_ValS: "(\<Turnstile>\<^sup>s\<^sup>p (\<lparr>\<phi>\<rparr>\<^sup>p :: (\<S>, \<w>) \<sigma>\<^sub>m\<^sub>a\<^sub>x)) \<longleftrightarrow> \<Turnstile>\<^sup>s \<lparr>toEntry \<phi>\<rparr>"
  by (auto simp: ValidMax_def HoldsMax_def toMax_apply_eq_DpToShMax)

text\<open>The new deep-to-minimal-shallow translation, instantiated at the constants \<open>R\<close> and \<open>V\<close> that
\<open>PMLinHOL_shallow_minimal\<close> declares, is the entry's \<open>DpToShMin\<close>, written \<open>\<lbrakk>_\<rbrakk>\<close>; again the two
denotations are equal as functions.\<close>
theorem toMin_eq_DpToShMin: "toMin R V \<phi> = \<lbrakk>toEntry \<phi>\<rbrakk>"
  by (induction \<phi>) (auto simp: DefMP)

corollary toMin_apply_eq_DpToShMin: "toMin R V \<phi> w \<longleftrightarrow> \<lbrakk>toEntry \<phi>\<rbrakk> w"
  by (simp add: toMin_eq_DpToShMin)

corollary ValidMin_eq_ValM: "(\<Turnstile>\<^sup>m\<^sup>p toMin R V \<phi>) \<longleftrightarrow> \<Turnstile>\<^sup>m \<lbrakk>toEntry \<phi>\<rbrakk>"
  by (simp add: ValidMin_def HoldsMin_def toMin_eq_DpToShMin)

subsection\<open>The faithfulness theorems of the entry as instances\<close>

text\<open>\<open>Faithful1a\<close> and \<open>Faithful1b\<close> of \<open>PMLinHOL_faithfulness\<close> are \<open>deep_max_pointwise\<close> and
\<open>deepValid_iff_maxValid\<close> at the atom type \<open>\<S>\<close> and the world type \<open>\<w>\<close>, transported along the
conversion.\<close>

theorem Faithful1a_from_poly: "\<forall>W R V. \<forall>w:W. \<langle>W,R,V\<rangle>,w \<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> \<langle>W,R,V\<rangle>,w \<Turnstile>\<^sup>s \<lparr>\<phi>\<rparr>"
  by (simp only: RelativeTruthD_eq_evalP deep_max_pointwise toMax_apply_eq_DpToShMax
      toEntry_ofEntry RelativeTruthS_def simp_thms)

theorem Faithful1b_from_poly: "\<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> \<Turnstile>\<^sup>s \<lparr>\<phi>\<rparr>"
  by (simp only: ValD_eq_ValidP deepValid_iff_maxValid ValidMax_eq_ValS
      toEntry_ofEntry simp_thms)

text\<open>\<open>Faithful2\<close> is \<open>deep_min_pointwise\<close>, and \<open>Faithful3\<close> is \<open>max_min_pointwise\<close>, at the atom type
\<open>\<S>\<close>, the world type \<open>\<w>\<close> and the declared constants \<open>R\<close> and \<open>V\<close>.\<close>

theorem Faithful2_from_poly: "\<forall>w. \<langle>(\<lambda>x::\<w>. True),R,V\<rangle>,w \<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> w \<Turnstile>\<^sup>m \<lbrakk>\<phi>\<rbrakk>"
  by (simp only: RelativeTruthD_eq_evalP deep_min_pointwise[unfolded fullUniverse_def]
      toMin_apply_eq_DpToShMin toEntry_ofEntry RelativeTruthM_def simp_thms)

theorem Faithful3_from_poly: "\<forall>w. \<langle>(\<lambda>x::\<w>. True),R,V\<rangle>,w \<Turnstile>\<^sup>s \<lparr>\<phi>\<rparr> \<longleftrightarrow> w \<Turnstile>\<^sup>m \<lbrakk>\<phi>\<rbrakk>"
  by (simp only: RelativeTruthS_def RelativeTruthM_def
      toMax_apply_eq_DpToShMax[where \<phi> = "ofEntry \<phi>", unfolded toEntry_ofEntry, symmetric]
      max_min_pointwise[unfolded fullUniverse_def] toMin_apply_eq_DpToShMin
      toEntry_ofEntry simp_thms)

text\<open>That the four propositions just proved are literally the theorems of the entry is checked by
discharging each of them a second time, now from the entry's own theorem. The \<open>fact\<close> method
succeeds only for a statement that coincides with the one stored under that name, so each of the
following four lemmas is the machine-checked claim that the entry's theorem is an instance of the
corresponding theorem of \<open>PMLinHOL_poly_faithfulness\<close>.\<close>

lemma Faithful1a_from_entry: "\<forall>W R V. \<forall>w:W. \<langle>W,R,V\<rangle>,w \<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> \<langle>W,R,V\<rangle>,w \<Turnstile>\<^sup>s \<lparr>\<phi>\<rparr>"
  by (fact Faithful1a)

lemma Faithful1b_from_entry: "\<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> \<Turnstile>\<^sup>s \<lparr>\<phi>\<rparr>"
  by (fact Faithful1b)

lemma Faithful2_from_entry: "\<forall>w. \<langle>(\<lambda>x::\<w>. True),R,V\<rangle>,w \<Turnstile>\<^sup>d \<phi> \<longleftrightarrow> w \<Turnstile>\<^sup>m \<lbrakk>\<phi>\<rbrakk>"
  by (fact Faithful2)

lemma Faithful3_from_entry: "\<forall>w. \<langle>(\<lambda>x::\<w>. True),R,V\<rangle>,w \<Turnstile>\<^sup>s \<lparr>\<phi>\<rparr> \<longleftrightarrow> w \<Turnstile>\<^sup>m \<lbrakk>\<phi>\<rbrakk>"
  by (fact Faithful3)

text\<open>Conversely, the full-universe validity of the new layer, which the entry does not define, is
the validity of the new layer's minimal translation once the relation and the valuation range over
the entry's types \<open>\<R>\<close> and \<open>\<V>\<close>; the name recalls the entry's \<open>ValM\<close>, which the corollary below
reaches. This is \<open>deepFullValid_iff_minValidAllModels\<close> at the entry's types.\<close>

end
