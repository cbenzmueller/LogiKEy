(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Abstract consistency classes for propositional modal logic\label{sec:poly_acc}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/AbstractConsistency.lean\<close>. It follows
the model-existence method of Benzmüller, Brown and Kohlhase \<^cite>\<open>benzHOL\<close> (BBK, Section 6),
adapted to propositional modal logic in the style of Fitting's consistency properties
\<^cite>\<open>fitting1983proof\<close>.

An abstract consistency class is a collection \<open>\<C>\<close> of formula sets, closed under subsets and of
finite character, that satisfies the closure conditions of Smullyan's uniform notation
\<^cite>\<open>smullyan1968first\<close> for the connectives \<open>\<not>\<close>, \<open>\<supset>\<close> and \<open>\<box>\<close>, is saturated (BBK's \<open>\<nabla>\<^sub>s\<^sub>a\<^sub>t\<close>), and
admits the instances of the chosen axiom schemata \<open>Ax\<close>. The only reference to a proof calculus is
through \<open>Ax\<close>: the schemata are predicates on formulas, as in \<open>PMLinHOL_poly_calculi\<close>.

The main result is the Lindenbaum lemma: every member of such a class extends to a \<^emph>\<open>maximal\<close>
member. Maximal members are the worlds of the canonical model constructed in
\<open>PMLinHOL_poly_model_existence\<close>.

\<^bold>\<open>The encoding.\<close> Everything here inherits the encoding fixed by \<open>PMLinHOL_poly_calculi\<close>, whose
header states it and gives its reason: a collection of formulas is a \<^emph>\<open>predicate\<close> on formulas,
membership is application, inclusion is pointwise implication, and finite collections are \<^emph>\<open>lists\<close>,
with the membership predicate \<open>MemL\<close>. This is where the Lean module declares the abbreviation
\<open>FormulaSet Atom\<close> of \<open>Formula Atom \<Rightarrow> Prop\<close> together with the pointwise operations \<open>insert\<close>,
\<open>ofList\<close>, \<open>single\<close> and \<open>boxProj\<close>, so their counterparts \<open>FormulaSetP\<close>, \<open>insertP\<close>, \<open>ofListP\<close>,
\<open>singleP\<close> and \<open>boxProjP\<close> are declared here; inclusion is \<open>SubsetP\<close> of \<open>PMLinHOL_poly_zorn\<close>,
Lean's \<open>Subset\<close>, pointwise implication on an arbitrary carrier. Finite character is stated over
lists, exactly as Lean's \<open>IsACC\<^sub>0.compact\<close> is, so neither finite sets nor cardinalities occur; and a
class of formula sets is a predicate on predicates, which is what Lean's
\<open>C : FormulaSet Atom \<Rightarrow> Prop\<close> is.

Lean's two structures \<open>IsACC\<^sub>0 Ax C\<close> and \<open>IsACC Ax C\<close>, the second an extension of the first, become
the two locales \<open>IsACC0\<close> and \<open>IsACC\<close>, whose assumptions carry Lean's field names \<open>subset\<close>,
\<open>compact\<close>, \<open>atom\<close>, \<open>negneg\<close>, \<open>imp\<close>, \<open>negimp\<close>, \<open>box\<close>, \<open>ax\<close> and \<open>sat\<close>. Locale import is Lean's
\<open>extends\<close>: the facts of \<open>IsACC0\<close> are available in \<open>IsACC\<close>, which is what Lean's \<open>toIsACC\<^sub>0\<close>
projection provides, so the Lean theorems that are nothing but a re-export along \<open>toIsACC\<^sub>0\<close>
(\<open>IsACC.not_both\<close> and most of the unsubscripted \<open>Maximal\<close> lemmas) are the inherited facts and the
aliases below, while \<open>Maximal_complete\<close> and \<open>Maximal_neg_of_not_mem\<close>, which use \<open>sat\<close>, are proved.
Lean's members of the namespaces \<open>FormulaSet\<close> and \<open>Maximal\<close> are flattened, since
Isabelle has no nested namespaces for constants, and the Lean subscript \<open>\<^sub>0\<close> becomes a trailing
\<open>0\<close>.

\<^bold>\<open>The Lindenbaum lemma.\<close> It runs on Zorn's lemma for the inclusion order of predicates, which is
\<open>zornP\<close> of \<open>PMLinHOL_poly_zorn\<close>, applied to the family of members of \<open>\<C>\<close> above the given set. The
union of a nonempty chain of such members is one of them by finite character, which is
\<open>UnionP_mem\<close> below, and the one fact about chains that this needs is \<open>list_subset_chain\<close> of
that theory: a list of members of the union of a nonempty chain lies in a single member. Why Zorn's
lemma is proved inside the development rather than taken from the library, and why over an
arbitrary carrier, is said in the header of \<open>PMLinHOL_poly_zorn\<close>; the consequence for this theory
is that the construction needs neither an enumeration of the formulas nor the type \<open>nat\<close>, so the
atom type stays arbitrary. Lean's \<open>lindenbaum\<^sub>0\<close> takes its maximal member from the same \<open>zorn\<close>
over the same family.\<close>

theory PMLinHOL_poly_abstract_consistency
  imports PMLinHOL_poly_calculi PMLinHOL_poly_zorn
begin

subsection\<open>Sets of formulas\<close>

text\<open>A set of formulas, as a predicate; the counterpart of
\<open>PML.Deep.AbstractConsistency.FormulaSet\<close>. It is the same type as \<open>'a Hyps\<close> of
\<open>PMLinHOL_poly_calculi\<close>, and Lean likewise declares it as a second abbreviation of
\<open>Formula Atom \<Rightarrow> Prop\<close>.\<close>

type_synonym 'a FormulaSetP = "'a PMLP \<Rightarrow> bool"

text\<open>Adjoining one formula; the counterpart of \<open>FormulaSet.insert\<close>.\<close>
definition insertP :: "'a FormulaSetP \<Rightarrow> 'a PMLP \<Rightarrow> 'a FormulaSetP"
  where "insertP S \<phi> \<equiv> \<lambda>\<chi>. \<chi> = \<phi> \<or> S \<chi>"

text\<open>The set of members of a list; the counterpart of \<open>FormulaSet.ofList\<close>.\<close>
definition ofListP :: "'a PMLP list \<Rightarrow> 'a FormulaSetP"
  where "ofListP L \<equiv> \<lambda>\<chi>. MemL \<chi> L"

text\<open>The singleton set; the counterpart of \<open>FormulaSet.single\<close>.\<close>
definition singleP :: "'a PMLP \<Rightarrow> 'a FormulaSetP"
  where "singleP \<phi> \<equiv> \<lambda>\<chi>. \<chi> = \<phi>"

text\<open>The box projection \<open>{\<phi>. \<box>\<phi> \<in> S}\<close>; the counterpart of \<open>FormulaSet.boxProj\<close>.\<close>
definition boxProjP :: "'a FormulaSetP \<Rightarrow> 'a FormulaSetP"
  where "boxProjP S \<equiv> \<lambda>\<chi>. S (\<box>\<^sup>d\<^sup>p \<chi>)"

lemma insertP_apply [simp]: "insertP S \<phi> \<chi> \<longleftrightarrow> (\<chi> = \<phi> \<or> S \<chi>)"
  by (simp add: insertP_def)
lemma ofListP_apply [simp]: "ofListP L \<chi> \<longleftrightarrow> MemL \<chi> L"
  by (simp add: ofListP_def)
lemma singleP_apply [simp]: "singleP \<phi> \<chi> \<longleftrightarrow> \<chi> = \<phi>"
  by (simp add: singleP_def)
lemma boxProjP_apply [simp]: "boxProjP S \<chi> \<longleftrightarrow> S (\<box>\<^sup>d\<^sup>p \<chi>)"
  by (simp add: boxProjP_def)

text\<open>The counterparts of \<open>FormulaSet.mem_insert_self\<close>, \<open>FormulaSet.mem_insert_of_mem\<close>,
\<open>FormulaSet.subset_insert\<close> and \<open>FormulaSet.insert_mono\<close>.\<close>

lemma insertP_self: "insertP S \<phi> \<phi>"
  by simp

text\<open>The counterpart of \<open>mem_insert_of_mem\<close>.\<close>
lemma insertP_of_mem: "S \<chi> \<Longrightarrow> insertP S \<phi> \<chi>"
  by simp

text\<open>The counterpart of \<open>subset_insert\<close>.\<close>
lemma SubsetP_insertP: "SubsetP S (insertP S \<phi>)"
  by (simp add: SubsetP_def)

lemma insertP_mono: "SubsetP S T \<Longrightarrow> SubsetP (insertP S \<phi>) (insertP T \<phi>)"
  by (auto simp: SubsetP_def)

subsection\<open>Abstract consistency classes\<close>

text\<open>An abstract consistency class without saturation; the counterpart of
\<open>PML.Deep.AbstractConsistency.IsACC\<^sub>0\<close>. The conditions \<open>negneg\<close>, \<open>imp\<close> and \<open>negimp\<close> are the
propositional uniform-notation conditions, \<open>box\<close> is the modal condition (Fitting's K condition),
and \<open>ax\<close> makes the chosen schemata available. The Lindenbaum lemma, the truth lemma and model
existence need no more than this (\<open>lindenbaum0\<close>, \<open>truth_lemma0\<close>, \<open>model_existence0\<close>); saturation
is exactly the cut rule, and a cut-free calculus yields a class of this kind.

Finite character, Lean's \<open>compact\<close>, says that a set all of whose finite subsets are in \<open>\<C>\<close> is in
\<open>\<C>\<close>; as in Lean, a finite subset is given by a list of members.\<close>

locale IsACC0 =
  fixes Ax :: "'a Schema" and \<C> :: "'a FormulaSetP \<Rightarrow> bool"
  assumes subset: "\<C> S \<Longrightarrow> SubsetP T S \<Longrightarrow> \<C> T"
    and compact: "(\<And>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<Longrightarrow> \<C> (ofListP L)) \<Longrightarrow> \<C> S"
    and atom: "\<C> S \<Longrightarrow> \<not> (S (a\<^sup>d\<^sup>p) \<and> S (\<not>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)))"
    and negneg: "\<C> S \<Longrightarrow> S (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)) \<Longrightarrow> \<C> (insertP S \<phi>)"
    and imp: "\<C> S \<Longrightarrow> S (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> \<C> (insertP S (\<not>\<^sup>d\<^sup>p \<phi>)) \<or> \<C> (insertP S \<psi>)"
    and negimp: "\<C> S \<Longrightarrow> S (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<Longrightarrow> \<C> (insertP (insertP S \<phi>) (\<not>\<^sup>d\<^sup>p \<psi>))"
    and box: "\<C> S \<Longrightarrow> S (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<Longrightarrow> \<C> (insertP (boxProjP S) (\<not>\<^sup>d\<^sup>p \<phi>))"
    and ax: "\<C> S \<Longrightarrow> Ax \<phi> \<Longrightarrow> \<C> (insertP S \<phi>)"
begin

text\<open>No member of an abstract consistency class contains a formula together with its negation;
the atom condition lifts to all formulas by induction. The counterpart of
\<open>IsACC\<^sub>0.not_both\<close>.\<close>

lemma not_both: "\<C> S \<Longrightarrow> S \<phi> \<Longrightarrow> S (\<not>\<^sup>d\<^sup>p \<phi>) \<Longrightarrow> False"
proof (induction \<phi> arbitrary: S)
  case (AtmP a)
  then show ?case using atom by blast
next
  case (NotP \<phi>)
  then show ?case by (metis insertP_apply negneg)
next
  case (ImpP \<phi> \<psi>)
  then show ?case by (metis imp insertP_apply negimp)
next
  case (BoxP \<phi>)
  then show ?case by (metis box boxProjP_apply insertP_apply)
qed

end

text\<open>An abstract consistency class for the normal modal logic axiomatized by the schemata \<open>Ax\<close>: an
\<open>IsACC0\<close> that is saturated (BBK's \<open>\<nabla>\<^sub>s\<^sub>a\<^sub>t\<close>); the counterpart of
\<open>PML.Deep.AbstractConsistency.IsACC\<close>. Locale import is Lean's \<open>extends\<close>, so the facts of
\<open>IsACC0\<close>, among them \<open>not_both\<close>, are available here, which is what the Lean theorem
\<open>IsACC.not_both\<close> says.\<close>

locale IsACC = IsACC0 +
  assumes sat: "\<C> S \<Longrightarrow> \<C> (insertP S \<phi>) \<or> \<C> (insertP S (\<not>\<^sup>d\<^sup>p \<phi>))"

text\<open>Fitting's condition for the schema T: \<open>\<box>\<phi> \<in> S\<close> allows adjoining \<open>\<phi>\<close>. For the consistent sets
of the Hilbert calculus it follows from \<open>ax\<close> and modus ponens; for a tableau calculus it is the T
rule read backwards. The counterpart of \<open>PML.Deep.AbstractConsistency.BoxT\<close>.\<close>

definition BoxT :: "('a FormulaSetP \<Rightarrow> bool) \<Rightarrow> bool"
  where "BoxT \<C> \<equiv> \<forall>S \<phi>. \<C> S \<longrightarrow> S (\<box>\<^sup>d\<^sup>p \<phi>) \<longrightarrow> \<C> (insertP S \<phi>)"

lemma BoxT_D: "BoxT \<C> \<Longrightarrow> \<C> S \<Longrightarrow> S (\<box>\<^sup>d\<^sup>p \<phi>) \<Longrightarrow> \<C> (insertP S \<phi>)"
  by (simp add: BoxT_def)

text\<open>A condition for the schema 4, in the same shape: \<open>\<box>\<phi> \<in> S\<close> allows adjoining
\<open>\<box>\<box>\<phi>\<close>. For the consistent sets of the Hilbert calculus it follows from \<open>ax\<close> and modus
ponens; for a tableau calculus it is the 4 rule read backwards. The counterpart of
\<open>PML.Deep.AbstractConsistency.Box4\<close>.\<close>

definition Box4 :: "('a FormulaSetP \<Rightarrow> bool) \<Rightarrow> bool"
  where "Box4 \<C> \<equiv> \<forall>S \<phi>. \<C> S \<longrightarrow> S (\<box>\<^sup>d\<^sup>p \<phi>) \<longrightarrow> \<C> (insertP S (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)))"

lemma Box4_D: "Box4 \<C> \<Longrightarrow> \<C> S \<Longrightarrow> S (\<box>\<^sup>d\<^sup>p \<phi>) \<Longrightarrow> \<C> (insertP S (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)))"
  by (simp add: Box4_def)

subsection\<open>Maximal members\<close>

text\<open>A member of \<open>\<C>\<close> to which no formula can be added without leaving \<open>\<C>\<close>; the counterpart of
\<open>PML.Deep.AbstractConsistency.Maximal\<close>. The two lemmas are the projections of the Lean
conjunction, written \<open>hH.1\<close> and \<open>hH.2\<close> there.\<close>

definition Maximal :: "('a FormulaSetP \<Rightarrow> bool) \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool"
  where "Maximal \<C> H \<equiv> \<C> H \<and> (\<forall>\<phi>. \<C> (insertP H \<phi>) \<longrightarrow> H \<phi>)"

text\<open>The two projections of the conjunction. They have no Lean counterpart: there \<open>Maximal\<close>
is a two-field conjunction destructured as \<open>hH.1\<close> and \<open>hH.2\<close> at the point of use.\<close>

lemma Maximal_mem: "Maximal \<C> H \<Longrightarrow> \<C> H"
  by (simp add: Maximal_def)

lemma Maximal_of_insertP: "Maximal \<C> H \<Longrightarrow> \<C> (insertP H \<phi>) \<Longrightarrow> H \<phi>"
  by (simp add: Maximal_def)

subsubsection\<open>Without saturation\<close>

context IsACC0
begin

text\<open>The closure properties of maximal members that need no saturation; the counterparts of
\<open>Maximal.not_both\<^sub>0\<close>, \<open>Maximal.negneg\<^sub>0\<close>, \<open>Maximal.imp_elim\<^sub>0\<close>, \<open>Maximal.negimp\<^sub>0\<close>, \<open>Maximal.ax\<^sub>0\<close>
and \<open>Maximal.mp\<^sub>0\<close>.\<close>

lemma Maximal_not_both0: "Maximal \<C> H \<Longrightarrow> H \<phi> \<Longrightarrow> H (\<not>\<^sup>d\<^sup>p \<phi>) \<Longrightarrow> False"
  using not_both Maximal_mem by blast

lemma Maximal_negneg0: "Maximal \<C> H \<Longrightarrow> H (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)) \<Longrightarrow> H \<phi>"
  using negneg Maximal_def by blast

lemma Maximal_imp_elim0: "Maximal \<C> H \<Longrightarrow> H (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> H (\<not>\<^sup>d\<^sup>p \<phi>) \<or> H \<psi>"
  using imp Maximal_def by blast

lemma Maximal_negimp0: assumes H: "Maximal \<C> H" and n: "H (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>))" shows "H \<phi> \<and> H (\<not>\<^sup>d\<^sup>p
    \<psi>)"
  by (smt (verit, ccfv_SIG) H IsACC0.negimp IsACC0.subset IsACC0_axioms Maximal_def SubsetP_insertP
      insertP_mono n)

lemma Maximal_ax0: "Maximal \<C> H \<Longrightarrow> Ax \<phi> \<Longrightarrow> H \<phi>"
  using ax Maximal_def by blast

lemma Maximal_mp0: "Maximal \<C> H \<Longrightarrow> H (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> H \<phi> \<Longrightarrow> H \<psi>"
  using Maximal_imp_elim0 Maximal_not_both0 by blast

lemma Maximal_not_mem_of_neg: "Maximal \<C> H \<Longrightarrow> H (\<not>\<^sup>d\<^sup>p \<phi>) \<Longrightarrow> \<not> H \<phi>"
  using Maximal_not_both0 by blast
end

subsubsection\<open>With saturation\<close>

context IsACC
begin

text\<open>Maximal members are complete; the counterpart of \<open>Maximal.complete\<close>.\<close>
lemma Maximal_complete: "Maximal \<C> H \<Longrightarrow> H \<phi> \<or> H (\<not>\<^sup>d\<^sup>p \<phi>)"
  using sat Maximal_def by blast

text\<open>The counterparts of \<open>Maximal.neg_of_not_mem\<close> and \<open>Maximal.not_mem_of_neg\<close>.\<close>

lemma Maximal_neg_of_not_mem: "Maximal \<C> H \<Longrightarrow> \<not> H \<phi> \<Longrightarrow> H (\<not>\<^sup>d\<^sup>p \<phi>)"
  using Maximal_complete by blast

text\<open>The saturated versions of the closure properties; in Lean these are the re-exports of the
subscripted lemmas along \<open>toIsACC\<^sub>0\<close>, and here they are aliases of the inherited facts.\<close>

lemmas Maximal_not_both = Maximal_not_both0
lemmas Maximal_negneg = Maximal_negneg0
lemmas Maximal_imp_elim = Maximal_imp_elim0
lemmas Maximal_negimp = Maximal_negimp0
lemmas Maximal_ax = Maximal_ax0

text\<open>Maximal members are closed under modus ponens; the counterpart of \<open>Maximal.mp\<close>.\<close>
lemmas Maximal_mp = Maximal_mp0

end

subsection\<open>The Lindenbaum lemma\<close>

context IsACC0
begin

text\<open>Finite character makes the family of members of \<open>\<C>\<close> above a fixed \<open>S\<close> closed under unions of
nonempty chains: a list of members of such a union lies in a single member of the chain by
\<open>list_subset_chain\<close>, and that member is in \<open>\<C>\<close>.\<close>

lemma UnionP_mem: assumes ch: "ChainP Ch" and ne: "Ch T\<^sub>0" and mem: "\<And>T. Ch T \<Longrightarrow> \<C> T"
  shows "\<C> (UnionP Ch)"
proof (rule compact)
  fix L :: "'a PMLP list"
  assume L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> UnionP Ch \<chi>"
  obtain T where T: "Ch T" "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> T \<chi>"
    using list_subset_chain[OF ch ne L] by blast
  have "SubsetP (ofListP L) T" using T(2) by (simp add: SubsetP_def)
  then show "\<C> (ofListP L)" by (rule subset[OF mem[OF T(1)]])
qed

text\<open>The Lindenbaum lemma without saturation: it uses only closure under subsets and finite
character. The counterpart of \<open>lindenbaum\<^sub>0\<close>, which takes its maximal member from
\<open>zorn\<close> over the same family, the members of \<open>\<C>\<close> above \<open>S\<close>.\<close>

theorem lindenbaum0: assumes hS: "\<C> S" shows "\<exists>H. Maximal \<C> H \<and> SubsetP S H"
  by (smt (verit) Maximal_def SubsetP_D SubsetP_insertP UnionP_mem hS insertP_self zornP)

end

context IsACC
begin

text\<open>The Lindenbaum lemma: every member of an abstract consistency class extends to a maximal
member.\<close>

lemmas lindenbaum = lindenbaum0

end

end
