(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Uniform substitution\label{sec:poly_substitution}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Substitution.lean\<close>, polymorphic
in the world type \<open>'w\<close> and the atom type \<open>'a\<close>.

A substitution replaces every atom of a formula by a formula. Two facts are established, both of
which are only expressible for the deep embedding, since only it has formula objects to substitute
into. Semantically, truth of \<open>\<phi>[\<sigma>]\<close> in a model is truth of \<open>\<phi>\<close> in the model whose valuation
interprets each atom by its image under \<open>\<sigma>\<close>; consequently validity, on every frame class, is closed
under uniform substitution. Syntactically, the Hilbert calculi of \<open>PMLinHOL_poly_calculi\<close> are
closed under uniform substitution whenever their schema set is, and the schemata T, B, 4 and 5 all
are. Hence every logic of the modal cube is closed under substitution, which is what makes a set
of schema instances behave as a set of \<^emph>\<open>schemata\<close>.

Under the encoding fixed by \<open>PMLinHOL_poly_calculi\<close> a schema set is a \<^emph>\<open>predicate\<close> on formulas, so
closure under substitution is a pointwise condition, \<open>\<forall>\<sigma> \<phi>. Ax \<phi> \<longrightarrow> Ax (substP \<sigma> \<phi>)\<close>, which is
exactly Lean's \<open>Schema.SubstClosed\<close>. For the same reason the image of a set of hypotheses under a
substitution is not a set-library image but the predicate
\<open>HypsSubst \<sigma> \<Gamma> = (\<lambda>\<chi>. \<exists>\<gamma>. \<Gamma> \<gamma> \<and> \<chi> = substP \<sigma> \<gamma>)\<close>, which is Lean's \<open>Hyps.subst\<close>.

The names are those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> on \<open>substP\<close>
for \<open>Formula.subst\<close> and \<open>substValP\<close> for \<open>substVal\<close> and on the names derived from them, while
\<open>Subst\<close>, \<open>idSubst\<close> and \<open>compSubst\<close> do not need it. Members of Lean's namespaces \<open>Schema\<close> and \<open>Hyps\<close>
become the corresponding prefixed names, as in \<open>PMLinHOL_poly_calculi\<close>: \<open>Schema.SubstClosed\<close> is
\<open>SchemaSubstClosed\<close>, \<open>Schema.T_substClosed\<close> is \<open>SchemaT_substClosed\<close> and \<open>Hyps.subst\<close> is
\<open>HypsSubst\<close>; \<open>Deriv.subst\<close> becomes \<open>DerivP_subst\<close>, after the constant \<open>DerivP\<close>.

Thirteen declarations of the Lean module have their counterpart elsewhere in the chain rather than
here. The schemata D, G and Alt1 and the ten logics \<open>KD\<close>, \<open>K5\<close>, \<open>KDB\<close>, \<open>KD4\<close>, \<open>KD5\<close>, \<open>K45\<close>,
\<open>KB5\<close>, \<open>KD45\<close>, \<open>S4_2\<close> and \<open>KDAlt1\<close> are declared above this theory in the chain, by
\<open>PMLinHOL_poly_cube\<close> and \<open>PMLinHOL_poly_extensions\<close>, which it does not import; the nine logics of
\<open>PMLinHOL_poly_calculi\<close> are all that is in scope here. So \<open>Schema.D_substClosed\<close>,
\<open>Schema.G_substClosed\<close>, \<open>Schema.Alt1_substClosed\<close> and the ten corresponding \<open>_substClosed\<close>
theorems are proved in \<open>PMLinHOL_poly_sahlqvist\<close>, the first theory that imports this one and
\<open>PMLinHOL_poly_extensions\<close> together, exactly as \<open>PMLinHOL_poly_gl\<close> proves the one for Löb's
schema.

Lean's example \<open>Examples.K4_box_imp_box3_of_atom\<close> takes the atom \<open>p\<close> as a parameter that does not
occur in the statement, since the statement is about an arbitrary formula \<open>\<psi>\<close>. The same is done
here with a \<^theory_text>\<open>fixes\<close> declaration: the atom is available inside the proof, where the instance for an
atom is needed, and is absent from the exported theorem, which is sound because every HOL type is
non-empty.\<close>

theory PMLinHOL_poly_substitution
  imports PMLinHOL_poly_soundness
begin

subsection\<open>Substitution\<close>

text\<open>A uniform substitution of formulas for atoms; the counterpart of
\<open>PML.Deep.Subst\<close>.\<close>

type_synonym 'a Subst = "'a \<Rightarrow> 'a PMLP"

text\<open>Application of a substitution; the counterpart of \<open>PML.Deep.Formula.subst\<close>. Lean's simp
lemmas \<open>subst_atom\<close> to \<open>subst_box\<close> are the \<^theory_text>\<open>primrec\<close> equations here.\<close>

primrec substP :: "'a Subst \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP" where
    "substP \<sigma> (a\<^sup>d\<^sup>p) = \<sigma> a"
  | "substP \<sigma> (\<not>\<^sup>d\<^sup>p \<phi>) = \<not>\<^sup>d\<^sup>p (substP \<sigma> \<phi>)"
  | "substP \<sigma> (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) = substP \<sigma> \<phi> \<supset>\<^sup>d\<^sup>p substP \<sigma> \<psi>"
  | "substP \<sigma> (\<box>\<^sup>d\<^sup>p \<phi>) = \<box>\<^sup>d\<^sup>p (substP \<sigma> \<phi>)"

text\<open>The derived connectives commute with substitution; the counterparts of
\<open>subst_diamond\<close> and \<open>subst_disj\<close>.\<close>

lemma substP_diamond: "substP \<sigma> (\<diamond>\<^sup>d\<^sup>p \<phi>) = \<diamond>\<^sup>d\<^sup>p (substP \<sigma> \<phi>)"
  by (simp add: DiaP_def)
lemma substP_disj: "substP \<sigma> (\<phi> \<or>\<^sup>d\<^sup>p \<psi>) = substP \<sigma> \<phi> \<or>\<^sup>d\<^sup>p substP \<sigma> \<psi>"
  by (simp add: OrP_def)

text\<open>The identity substitution; the counterpart of \<open>Formula.idSubst\<close>.\<close>
definition idSubst :: "'a Subst" where "idSubst \<equiv> AtmP"

lemma substP_id [simp]: "substP idSubst \<phi> = \<phi>"
  by (induction \<phi>) (simp_all add: idSubst_def)

text\<open>Composition of substitutions; the counterpart of \<open>Formula.compSubst\<close>.\<close>
definition compSubst :: "'a Subst \<Rightarrow> 'a Subst \<Rightarrow> 'a Subst"
  where "compSubst \<sigma> \<tau> \<equiv> \<lambda>a. substP \<sigma> (\<tau> a)"

lemma substP_subst: "substP \<sigma> (substP \<tau> \<phi>) = substP (compSubst \<sigma> \<tau>) \<phi>"
  by (induction \<phi>) (simp_all add: compSubst_def)

subsection\<open>The semantic substitution lemma\<close>

text\<open>The valuation induced by a substitution: an atom is true where its image is; the counterpart
of \<open>PML.Deep.substVal\<close>.\<close>

definition substValP ::
  "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a Subst \<Rightarrow> ('a, 'w) Valuation"
  where "substValP W \<rho> \<nu> \<sigma> \<equiv> \<lambda>a w. \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<sigma> a"

text\<open>Truth of a substitution instance is truth of the schema under the induced valuation; the
counterpart of \<open>PML.Deep.eval_subst\<close>.\<close>

theorem evalP_subst:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p substP \<sigma> \<phi> \<longleftrightarrow> \<langle>W,\<rho>,substValP W \<rho> \<nu> \<sigma>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  by (induction \<phi> arbitrary: w) (simp_all add: substValP_def)

text\<open>Validity on a class of bounded frames is closed under substitution; the counterpart of
\<open>Soundness.ValidOnFrames.subst\<close>.\<close>
theorem ValidOnFrames_subst: "ValidOnFrames C \<phi> \<Longrightarrow> ValidOnFrames C (substP \<sigma> \<phi>)"
  unfolding ValidOnFrames_def by (simp add: evalP_subst)

subsection\<open>Closure of the calculi under substitution\<close>

text\<open>A schema set is closed under substitution when every substitution instance of an instance is
again an instance; the counterpart of \<open>Calculus.Schema.SubstClosed\<close>. Since a schema set is a
predicate, the condition is pointwise.\<close>

definition SchemaSubstClosed :: "'a Schema \<Rightarrow> bool"
  where "SchemaSubstClosed Ax \<equiv> \<forall>\<sigma> \<phi>. Ax \<phi> \<longrightarrow> Ax (substP \<sigma> \<phi>)"

lemma SchemaSubstClosedD: assumes "SchemaSubstClosed Ax" and "Ax \<phi>" shows "Ax (substP \<sigma> \<phi>)"
  using assms unfolding SchemaSubstClosed_def by blast

lemma SchemaSubstClosed_union:
  "SchemaSubstClosed S1 \<Longrightarrow> SchemaSubstClosed S2 \<Longrightarrow> SchemaSubstClosed (S1 \<squnion>\<^sup>p S2)"
  by (auto simp: SchemaSubstClosed_def)

lemma SchemaNone_substClosed: "SchemaSubstClosed (SchemaNone :: 'a Schema)"
  by (simp add: SchemaSubstClosed_def)

lemma SchemaT_substClosed: "SchemaSubstClosed (SchemaT :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaT_def)

lemma SchemaB_substClosed: "SchemaSubstClosed (SchemaB :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaB_def substP_diamond)

lemma SchemaFour_substClosed: "SchemaSubstClosed (SchemaFour :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaFour_def)

lemma SchemaFive_substClosed: "SchemaSubstClosed (SchemaFive :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaFive_def substP_diamond)

text\<open>The image of a set of hypotheses under a substitution; the counterpart of
\<open>Calculus.Hyps.subst\<close>. Hypotheses are predicates, so the image is the predicate that recognizes
the substitution instances of the members.\<close>

definition HypsSubst :: "'a Subst \<Rightarrow> 'a Hyps \<Rightarrow> 'a Hyps"
  where "HypsSubst \<sigma> \<Gamma> \<equiv> \<lambda>\<chi>. \<exists>\<gamma>. \<Gamma> \<gamma> \<and> \<chi> = substP \<sigma> \<gamma>"

lemma HypsSubst_none: "\<forall>\<chi>. HypsSubst \<sigma> HypsNone \<chi> \<longrightarrow> HypsNone \<chi>"
  by (simp add: HypsSubst_def)

text\<open>Derivability is closed under substitution: a derivation from \<open>\<Gamma>\<close> becomes a derivation of the
substituted conclusion from the substituted hypotheses, provided the schema set is closed under
substitution; the counterpart of \<open>Deriv.subst\<close>.\<close>

theorem DerivP_subst: assumes "SchemaSubstClosed Ax" and "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" shows "HypsSubst \<sigma> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub>
    substP \<sigma> \<phi>"
  using assms(2)
proof (induction rule: DerivP.induct)
  case (ax \<phi>)
  then show ?case by (metis DerivP.ax SchemaSubstClosedD assms(1))
qed (auto intro: DerivP.intros simp: HypsSubst_def)

text\<open>Theorems are closed under substitution; the counterpart of \<open>Deriv.subst_theorem\<close>.\<close>

theorem DerivP_subst_theorem: assumes "SchemaSubstClosed Ax" and "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> substP \<sigma>
    \<phi>"
  by (rule weaken_hyps[OF DerivP_subst[OF assms] HypsSubst_none])

subsection\<open>The logics of the cube are closed under substitution\<close>

text\<open>The nine logics of \<open>PMLinHOL_poly_calculi\<close> are closed under substitution.\<close>

lemma K_substClosed: "SchemaSubstClosed (KP :: 'a Schema)"
  unfolding KP_def by (rule SchemaNone_substClosed)

lemma KT_substClosed: "SchemaSubstClosed (KTP :: 'a Schema)"
  unfolding KTP_def by (rule SchemaT_substClosed)

lemma KB_substClosed: "SchemaSubstClosed (KBP :: 'a Schema)"
  unfolding KBP_def by (rule SchemaB_substClosed)

lemma K4_substClosed: "SchemaSubstClosed (K4P :: 'a Schema)"
  unfolding K4P_def by (rule SchemaFour_substClosed)

lemma KTB_substClosed: "SchemaSubstClosed (KTBP :: 'a Schema)"
  unfolding KTBP_def
  by (simp add: SchemaSubstClosed_union SchemaT_substClosed SchemaB_substClosed)

lemma KB4_substClosed: "SchemaSubstClosed (KB4P :: 'a Schema)"
  unfolding KB4P_def
  by (simp add: SchemaSubstClosed_union SchemaB_substClosed SchemaFour_substClosed)

lemma S4_substClosed: "SchemaSubstClosed (S4P :: 'a Schema)"
  unfolding S4P_def
  by (simp add: SchemaSubstClosed_union SchemaT_substClosed SchemaFour_substClosed)

lemma S5_substClosed: "SchemaSubstClosed (S5P :: 'a Schema)"
  unfolding S5P_def
  by (simp add: SchemaSubstClosed_union SchemaT_substClosed SchemaFive_substClosed)

lemma KTB4_substClosed: "SchemaSubstClosed (KTB4P :: 'a Schema)"
  unfolding KTB4P_def
  by (simp add: SchemaSubstClosed_union SchemaT_substClosed SchemaB_substClosed
      SchemaFour_substClosed)

subsection\<open>An example\<close>

text\<open>From the K4 theorem \<open>\<box>p \<supset> \<box>\<box>\<box>p\<close> for an atom \<open>p\<close>, the instance for an arbitrary formula
follows by substitution; the counterpart of \<open>Examples.K4_box_imp_box3_of_atom\<close>, with the atom
\<^theory_text>\<open>fixes\<close>-bound as the header describes.\<close>

lemma K4_box_imp_box3_of_atom:
  fixes p :: 'a and \<psi> :: "'a PMLP"
  shows "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi>))"
  using DerivP_subst_theorem[OF K4_substClosed
          K4_box_imp_box3[of HypsNone "p\<^sup>d\<^sup>p"], of "\<lambda>_. \<psi>"] by simp

end
