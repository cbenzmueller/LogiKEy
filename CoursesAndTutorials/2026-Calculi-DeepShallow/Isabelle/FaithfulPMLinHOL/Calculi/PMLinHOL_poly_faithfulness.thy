(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Faithfulness of the polymorphic embeddings\label{sec:poly_faithfulness}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Faithfulness.lean\<close>.

It contains the five faithfulness results of that module, under the Lean names
\<open>deep_max_pointwise\<close>, \<open>deepValid_iff_maxValid\<close>, \<open>deep_min_pointwise\<close>, \<open>max_min_pointwise\<close> and
\<open>deepFullValid_iff_minValidAllModels\<close>: the deep embedding and the maximal shallow embedding agree
at every world of every model, hence on validity; the deep embedding and the minimal shallow
embedding agree at every world once the universe is the full one and the relation and the
valuation are those built into the translation, hence the two shallow embeddings agree there as
well; and full-universe deep validity is exactly validity of the minimal translation for every
relation and valuation.

All five hold for an arbitrary atom type and an arbitrary world type. The results of the AFP entry
\<open>PMLinHOL_faithfulness\<close> are the special case of the atom type \<open>\<S>\<close> and the world type \<open>\<w>\<close>; this
is made explicit in \<open>PMLinHOL_poly_bridge\<close>.

As in the entry, the pointwise proofs are a single induction discharged by \<open>auto\<close>, which is the
counterpart of the Lean one-liner \<open>induction \<phi> <;> modal_simp\<close>.\<close>

theory PMLinHOL_poly_faithfulness
  imports PMLinHOL_poly_translations
begin

subsection\<open>Deep and maximal shallow\<close>

text\<open>Pointwise faithfulness of the deep-to-maximal-shallow translation.\<close>
theorem deep_max_pointwise: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w"
  by (induction \<phi> arbitrary: w) (auto simp: DefSP)

text\<open>The same, phrased with the relative truth predicate of the maximal shallow embedding.\<close>

text\<open>Validity is preserved and reflected by the maximal shallow embedding.\<close>
theorem deepValid_iff_maxValid:
  "(\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> \<phi>) \<longleftrightarrow> (\<Turnstile>\<^sup>s\<^sup>p (\<lparr>\<phi>\<rparr>\<^sup>p :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x))"
  by (auto simp: ValidP_def ValidMax_def HoldsMax_def deep_max_pointwise)

subsection\<open>Deep and minimal shallow\<close>

text\<open>Pointwise faithfulness of the deep-to-minimal-shallow translation. The minimal embedding has
no universe, so the deep side is read over the full universe.\<close>
theorem deep_min_pointwise: "\<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> toMin \<rho> \<nu> \<phi> w"
  by (induction \<phi> arbitrary: w) (auto simp: DefMP)

text\<open>The same, phrased with the relative truth predicate of the minimal shallow embedding.\<close>

subsection\<open>The two shallow embeddings\<close>

text\<open>The maximal and the minimal shallow translation agree on the full universe.\<close>
theorem max_min_pointwise: "\<lparr>\<phi>\<rparr>\<^sup>p fullUniverse \<rho> \<nu> w \<longleftrightarrow> toMin \<rho> \<nu> \<phi> w"
  by (metis deep_max_pointwise deep_min_pointwise)

subsection\<open>Validity for the minimal shallow embedding\<close>

text\<open>Full-universe deep validity is equivalent to minimal-shallow validity for every fixed
relation and valuation.\<close>
theorem deepFullValid_iff_minValidAllModels:
  "(\<Turnstile>\<^sup>d\<^sup>p\<^sup>f\<^bsub>TYPE('w)\<^esub> \<phi>) \<longleftrightarrow> (\<forall>(\<rho> :: 'w Relation) \<nu>. \<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>)"
  by (auto simp: ValidFullP_def ValidMin_def HoldsMin_def deep_min_pointwise)

end
