(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Model existence\label{sec:poly_model_existence}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/ModelExistence.lean\<close>. Every member of
an abstract consistency class is satisfiable in a Kripke model whose accessibility relation has
the frame properties corresponding to the schemata admitted by the class (Theorem 6.34 of
Benzmüller, Brown and Kohlhase \<^cite>\<open>benzHOL\<close>, here for propositional modal logic).

The canonical model has the formula predicates themselves as worlds: the world type is
\<open>'a FormulaSetP\<close>, which is \<open>'a PMLP \<Rightarrow> bool\<close>. Lean carves the worlds out as the subtype
\<open>CanonWorld C = {H // Maximal C H}\<close>; here the bounded universe of the semantics of
\<open>PMLinHOL_poly_deep\<close> does that work, so \<open>CanonWorld\<close> is the \<^emph>\<open>universe predicate\<close> \<open>Maximal \<C>\<close> on
the world type and no \<^theory_text>\<open>typedef\<close> is involved. Accessibility between admitted worlds is the
box-projection relation \<open>{\<phi>. \<box>\<phi> \<in> H} \<subseteq> H'\<close>, and the valuation is membership.

The non-admitted formula predicates are invisible to the truth definition; each of them is given
itself as its only successor, so that the frame conditions hold on the whole world type, which is
what the Lean statements \<open>Reflexive (canonR C)\<close> and its companions assert about the subtype.
Requiring a frame condition on the whole type, as \<open>ValidOnClass\<close> of \<open>PMLinHOL_poly_soundness\<close> does,
yields the same valid formulas as requiring it on the admitted worlds only: any model can be
modified outside its universe by giving every non-admitted world a loop and no other edge, which
satisfies reflexivity, symmetry, transitivity and Euclideanness on the whole type exactly when the
original relation satisfies them on the admitted worlds, and does not change truth at admitted
worlds. The lemma \<open>canonEval_full_iff\<close>, which has no Lean counterpart because Lean's worlds are a
subtype, records the last point.

The truth lemma shows that membership and Kripke truth coincide at every admitted world. The
frame conditions are derived from the schema conditions by the usual canonical-model arguments,
which only need the closure properties of maximal members established in
\<open>PMLinHOL_poly_abstract_consistency\<close>. The Lindenbaum lemma is available there without any
countability assumption, and in \<open>PML/AbstractConsistency.lean\<close> likewise, so the truth lemma and
the three model-existence theorems are schematic in the atom type on both sides.

Names are those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> on \<open>canonRP\<close> and
\<open>canonVP\<close> and on the lemmas about them, while \<open>CanonWorld\<close>, \<open>canonEval\<close>, \<open>truth_lemma\<close>,
\<open>mem_iff_canonEval\<close>, \<open>not_box_and_diamond_neg\<close> and \<open>model_existence\<close> do not carry it. The Lean
subscript \<open>\<^sub>0\<close> becomes a trailing \<open>0\<close>, and the Lean hypothesis \<open>hC : IsACC Ax C\<close> is the locale
context, so that Lean's \<open>hC.toIsACC\<^sub>0\<close> is locale import.

The canonical frame conditions are established by \<open>metis\<close> from the abstract-consistency facts and
the schema introduction rules, and the truth lemma by induction followed by \<open>auto\<close>; only the facts
that the search needs are named. The one place where an explicit instantiation remains necessary is
the application of a locale fact to a schematic class, which no search tactic can orient; see
\<open>PMLinHOL_poly_completeness\<close>.\<close>

theory PMLinHOL_poly_model_existence
  imports PMLinHOL_poly_abstract_consistency PMLinHOL_poly_soundness
begin

subsection\<open>The canonical model\<close>

text\<open>Admitted worlds: the maximal members of \<open>\<C>\<close>; the counterpart of
\<open>PML.Deep.ModelExistence.CanonWorld\<close>.\<close>

definition CanonWorld :: "('a FormulaSetP \<Rightarrow> bool) \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool"
  where "CanonWorld \<C> H \<equiv> Maximal \<C> H"

text\<open>Canonical accessibility: between admitted worlds, \<open>H\<close> sees \<open>H'\<close> when the box projection of
\<open>H\<close> is contained in \<open>H'\<close>; a non-admitted formula predicate sees exactly itself. The counterpart
of \<open>PML.Deep.ModelExistence.canonR\<close>, whose Lean domain is the subtype and which therefore needs
no second disjunct.\<close>

definition canonRP :: "('a FormulaSetP \<Rightarrow> bool) \<Rightarrow> ('a FormulaSetP) Relation"
  where "canonRP \<C> H H' \<equiv> (Maximal \<C> H \<and> Maximal \<C> H' \<and> SubsetP (boxProjP H) H')
                            \<or> (\<not> Maximal \<C> H \<and> H' = H)"

text\<open>Canonical valuation: membership of the atom; the counterpart of
\<open>PML.Deep.ModelExistence.canonV\<close>.\<close>

definition canonVP :: "('a, 'a FormulaSetP) Valuation"
  where "canonVP a H \<equiv> H (a\<^sup>d\<^sup>p)"

text\<open>Kripke truth in the canonical model; the counterpart of
\<open>PML.Deep.ModelExistence.canonEval\<close>. Lean's universe is \<open>fullUniverse (CanonWorld C)\<close> because its
worlds are a subtype; here it is the predicate \<open>CanonWorld \<C>\<close> on the type of formula
predicates.\<close>

abbreviation canonEval :: "('a FormulaSetP \<Rightarrow> bool) \<Rightarrow> 'a FormulaSetP \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  where "canonEval \<C> H \<phi> \<equiv> \<langle>CanonWorld \<C>,canonRP \<C>,canonVP\<rangle>,H \<Turnstile>\<^sup>d\<^sup>p \<phi>"

text\<open>Between admitted worlds the canonical relation is the box-projection inclusion, and it never
leads from an admitted world to a non-admitted one.\<close>

lemma canonRP_max: "Maximal \<C> H \<Longrightarrow> Maximal \<C> H' \<Longrightarrow> canonRP \<C> H H' \<longleftrightarrow> SubsetP (boxProjP H) H'"
  by (simp add: canonRP_def)

lemma canonRP_maxD: "canonRP \<C> H H' \<Longrightarrow> Maximal \<C> H \<Longrightarrow> Maximal \<C> H'"
  by (simp add: canonRP_def)

context IsACC0
begin

subsection\<open>The truth lemma\<close>

text\<open>Membership implies truth, and membership of the negation implies falsity, simultaneously by
induction on the formula; saturation is not used. The counterpart of \<open>truth_lemma\<^sub>0\<close>.\<close>

theorem truth_lemma0:
  "Maximal \<C> H \<Longrightarrow> (H \<phi> \<longrightarrow> canonEval \<C> H \<phi>) \<and> (H (\<not>\<^sup>d\<^sup>p \<phi>) \<longrightarrow> \<not> canonEval \<C> H \<phi>)"
proof (induction \<phi> arbitrary: H)
  case (BoxP \<phi>)
  show ?case
  proof (intro conjI impI)
    assume b: "H (\<box>\<^sup>d\<^sup>p \<phi>)"
    have "\<And>H'. CanonWorld \<C> H' \<Longrightarrow> canonRP \<C> H H' \<Longrightarrow> canonEval \<C> H' \<phi>"
  by (simp add: BoxP.IH BoxP.prems CanonWorld_def SubsetP_def b canonRP_max)
    then show "canonEval \<C> H (\<box>\<^sup>d\<^sup>p \<phi>)" by auto
  next
    assume "H (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))"
    then obtain H' where H': "Maximal \<C> H'"
        "SubsetP (insertP (boxProjP H) (\<not>\<^sup>d\<^sup>p \<phi>)) H'"
      using lindenbaum0[OF box[OF Maximal_mem[OF BoxP.prems]]] by blast
    have n: "\<not> canonEval \<C> H' \<phi>"
      using BoxP.IH[OF H'(1)] H'(2) by (auto simp: SubsetP_def)
    have r: "canonRP \<C> H H'"
      using canonRP_max[OF BoxP.prems H'(1)] H'(2) by (auto simp: SubsetP_def)
    show "\<not> canonEval \<C> H (\<box>\<^sup>d\<^sup>p \<phi>)"
  using CanonWorld_def H'(1) n r by auto
  qed
qed (auto simp: canonVP_def dest: Maximal_not_both0 Maximal_negneg0
                Maximal_imp_elim0 Maximal_negimp0)

subsection\<open>The model existence theorem without saturation\<close>

text\<open>Model existence without saturation: every member of an \<open>IsACC0\<close> class is satisfied at some
admitted world of the canonical model. The counterpart of \<open>model_existence\<^sub>0\<close>.\<close>

theorem model_existence0: assumes hS: "\<C> S" shows "\<exists>H. CanonWorld \<C> H \<and> (\<forall>\<phi>. S \<phi> \<longrightarrow> canonEval \<C> H \<phi>)"
  using lindenbaum0[OF hS] truth_lemma0 by (auto simp: CanonWorld_def SubsetP_def)


text\<open>T makes the canonical relation reflexive; the counterpart of \<open>canonR_reflexive\<close>.\<close>

lemma canonRP_reflexive: assumes hT: "\<forall>\<chi>. SchemaT \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP \<C>)"
  unfolding Reflexive_def canonRP_def SubsetP_def
  by (metis Maximal_ax0 Maximal_mp0 SchemaT_intro boxProjP_apply hT[rule_format])

text\<open>4 makes the canonical relation transitive; the counterpart of \<open>canonR_transitive\<close>.\<close>

lemma canonRP_transitive: assumes h4: "\<forall>\<chi>. SchemaFour \<chi> \<longrightarrow> Ax \<chi>" shows "Transitive (canonRP \<C>)"
  unfolding Transitive_def canonRP_def SubsetP_def
  by (metis Maximal_ax0 Maximal_mp0 SchemaFour_intro boxProjP_apply h4[rule_format])

text\<open>The key step for B and 5: an admitted world containing \<open>\<box>\<phi>\<close> and \<open>\<diamond>\<not>\<phi>\<close> is impossible.\<close>

lemma not_box_and_diamond_neg: assumes H: "Maximal \<C> H" and b: "H (\<box>\<^sup>d\<^sup>p \<phi>)" and d: "H (\<diamond>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p
    \<phi>))" shows False
  by (smt (verit, del_insts) H Maximal_mem b d evalP.simps(2,4) evalP_DiaP model_existence0)

end

text\<open>\<^bold>\<open>Truth at admitted worlds does not depend on the universe.\<close> At an admitted world, truth in
the canonical model is the same whether the box ranges over the admitted worlds or over the whole
type of formula predicates: the canonical relation never leads from an admitted world to a
non-admitted one. The lemma has no Lean counterpart, because
Lean's canonical worlds are a subtype and its \<open>canonEval\<close> is therefore already a full-universe
truth; it is the price of replacing the subtype by a universe predicate.\<close>

lemma canonEval_full_iff:
  "Maximal \<C> H \<Longrightarrow>
     \<langle>fullUniverse,canonRP \<C>,canonVP\<rangle>,H \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> canonEval \<C> H \<phi>"
  by (induction \<phi> arbitrary: H) (auto simp: CanonWorld_def dest: canonRP_maxD)

context IsACC
begin

subsection\<open>The truth lemma with saturation\<close>

text\<open>The truth lemma for abstract consistency classes: \<open>truth_lemma0\<close> by locale import, where Lean
composes \<open>truth_lemma\<^sub>0\<close> with \<open>toIsACC\<^sub>0\<close>.\<close>

lemmas truth_lemma = truth_lemma0

text\<open>Membership and truth coincide at every admitted world.\<close>

theorem mem_iff_canonEval:
  "Maximal \<C> H \<Longrightarrow> H \<phi> \<longleftrightarrow> canonEval \<C> H \<phi>"
  using truth_lemma Maximal_complete by blast

subsection\<open>Frame conditions of the canonical model\<close>

text\<open>B makes the canonical relation symmetric; the counterpart of \<open>canonR_symmetric\<close>.\<close>

lemma canonRP_symmetric: assumes hB: "\<forall>\<chi>. SchemaB \<chi> \<longrightarrow> Ax \<chi>" shows "Symmetric (canonRP \<C>)"
  unfolding Symmetric_def canonRP_def SubsetP_def
  by (metis Maximal_ax Maximal_mp Maximal_neg_of_not_mem SchemaB_intro boxProjP_apply
      hB[rule_format] not_box_and_diamond_neg)

text\<open>5 makes the canonical relation Euclidean; the counterpart of \<open>canonR_euclidean\<close>. The step
that derives \<open>\<diamond>\<not>\<phi> \<in> H\<close> needs the completeness of maximal members, so the proof is written out.\<close>

lemma canonRP_euclidean: assumes h5: "\<forall>\<chi>. SchemaFive \<chi> \<longrightarrow> Ax \<chi>" shows "Euclidean (canonRP \<C>)"
  unfolding Euclidean_def
proof (intro allI impI)
  fix H H' H'' :: "'a FormulaSetP"
  assume HH': "canonRP \<C> H H'" and HH'': "canonRP \<C> H H''"
  show "canonRP \<C> H' H''"
  proof (cases "Maximal \<C> H")
    case True
    have m1: "Maximal \<C> H'" and m2: "Maximal \<C> H''"
      using canonRP_maxD HH' HH'' True by blast+
    have s1: "SubsetP (boxProjP H) H'" and s2: "SubsetP (boxProjP H) H''"
      using canonRP_max[OF True m1] canonRP_max[OF True m2] HH' HH'' by blast+
    have "SubsetP (boxProjP H') H''"
      unfolding SubsetP_def
    proof (intro allI impI)
      fix \<phi> assume b: "boxProjP H' \<phi>"
      show "H'' \<phi>"
      proof (rule ccontr)
        assume "\<not> H'' \<phi>"
        then have "H (\<diamond>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>))"
          using Maximal_complete[OF True, of "\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>))"] s2
                Maximal_negneg[OF m2] by (auto simp: DiaP_def SubsetP_def)
        then have "H (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)))"
          by (rule Maximal_mp[OF True Maximal_ax[OF True
                h5[rule_format, OF SchemaFive_intro]]])
        then show False
          using s1 b not_box_and_diamond_neg[OF m1] by (auto simp: SubsetP_def)
      qed
    qed
    then show ?thesis using m1 m2 by (simp add: canonRP_def)
  next
    case False
    then show ?thesis using HH' HH'' by (simp add: canonRP_def)
  qed
qed

text\<open>T and 5 make the canonical relation an equivalence; the counterpart of
\<open>canonR_equivalence\<close>.\<close>

lemma canonRP_equivalence: assumes hT: "\<forall>\<chi>. SchemaT \<chi> \<longrightarrow> Ax \<chi>" and h5: "\<forall>\<chi>. SchemaFive \<chi> \<longrightarrow> Ax \<chi>"
    shows "EquivalenceFrame (canonRP \<C>)"
  by (rule iffD2[OF equivalenceFrame_iff_reflexive_euclidean
        conjI[OF canonRP_reflexive[OF hT] canonRP_euclidean[OF h5]]])

subsection\<open>The model existence theorem\<close>

text\<open>Model existence: every member of an abstract consistency class is satisfied at some admitted
world of the canonical model.\<close>

lemmas model_existence = model_existence0

text\<open>Model existence relative to a frame class: a repackaging of \<open>model_existence\<close> for a class
\<open>Cls\<close> that is assumed to contain the canonical relation. The full universe of the Lean statement
is recovered by \<open>canonEval_full_iff\<close>.\<close>

end

subsection\<open>Reflexivity from Fitting's T condition\<close>

text\<open>Fitting's T condition makes the canonical relation reflexive, without saturation: \<open>\<box>\<phi> \<in> H\<close>
allows adjoining \<open>\<phi>\<close>, so \<open>\<phi> \<in> H\<close> by maximality. The counterpart of
\<open>canonR_reflexive_of_boxT\<close>, which likewise needs no abstract consistency class at all.\<close>

lemma canonRP_reflexive_of_boxT: assumes hT: "BoxT \<C>" shows "Reflexive (canonRP \<C>)"
  unfolding Reflexive_def canonRP_def SubsetP_def
  by (metis BoxT_D Maximal_mem Maximal_of_insertP boxProjP_apply hT)

text\<open>And the condition \<open>Box4\<close> for the schema 4 makes it transitive, by the same step: \<open>\<box>\<phi> \<in> H\<close> allows
adjoining \<open>\<box>\<box>\<phi>\<close>, so \<open>\<box>\<box>\<phi> \<in> H\<close> by maximality, which puts \<open>\<box>\<phi>\<close> in every
successor of \<open>H\<close> and \<open>\<phi>\<close> in every successor of that. Like the T condition it needs no
abstract consistency class. The counterpart of \<open>canonR_transitive_of_box4\<close>.\<close>

lemma canonRP_transitive_of_box4: assumes h4: "Box4 \<C>" shows "Transitive (canonRP \<C>)"
  unfolding Transitive_def canonRP_def SubsetP_def
  by (metis Box4_D Maximal_mem Maximal_of_insertP boxProjP_apply h4)

end
