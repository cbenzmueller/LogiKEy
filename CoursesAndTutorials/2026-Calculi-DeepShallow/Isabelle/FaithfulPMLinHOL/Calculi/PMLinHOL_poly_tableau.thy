(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>A second calculus: cut-free tableaux for K, KT, K4 and S4\label{sec:poly_tableau}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tableau.lean\<close>.

The abstract-consistency factoring of \<open>PMLinHOL_poly_abstract_consistency\<close> and
\<open>PMLinHOL_poly_model_existence\<close> is a \<^emph>\<open>method\<close>, not a device for one calculus. This theory shows
it on a second kind of calculus: sign-free, list-based tableau calculi \<^emph>\<open>without a cut rule\<close>, for K
and, with Fitting's rule T \<^cite>\<open>fitting1983proof\<close> and a rule 4 switched on by two flags, for KT, K4 and
S4.

\<^bold>\<open>Why \<open>IsACC0\<close> exists.\<close> The tableau-consistent sets form an abstract consistency class
\<^emph>\<open>without saturation\<close>, that is an \<open>IsACC0\<close>, and no rule of the calculus delivers the saturation
condition. Saturation, BBK's \<open>\<nabla>\<^sub>s\<^sub>a\<^sub>t\<close>, says that for every formula \<open>\<phi>\<close> at least one of the two
extensions by \<open>\<phi>\<close> and by \<open>\<not>\<phi>\<close> is again in the class; read as a rule on branches this is exactly
the \<^emph>\<open>cut rule\<close>, and a cut-free calculus cannot deliver it, since a direct proof would need a
case distinction on an arbitrary formula that no rule of the calculus provides. This is the reason
the locale \<open>IsACC0\<close> was split off from \<open>IsACC\<close>, and the reason the Lindenbaum lemma, the truth
lemma and model existence are proved there without saturation
(\<open>lindenbaum0\<close>, \<open>truth_lemma0\<close>, \<open>model_existence0\<close>). The conditions \<open>BoxT\<close> and \<open>Box4\<close>,
which the rules T and 4 yield when read backwards, replace the axiom route to a reflexive and to a
transitive canonical relation.

Hence the tableau calculus is complete through the \<^emph>\<open>same\<close> model-existence theorem as the Hilbert
calculi of \<open>PMLinHOL_poly_calculi\<close>: \<open>complete_list\<close> is \<open>model_existence0\<close> applied to \<open>tab_acc0\<close>.
Soundness is an induction on closed branches. The tableau and the Hilbert calculi
therefore prove the same formulas
(\<open>tab_iff_hilbert_K\<close> to \<open>tab_iff_hilbert_S4\<close>), and the cut rule is admissible
(\<open>cut_admissible\<close>, \<open>cut_admissible_K\<close>); admissibility is obtained
semantically, through soundness and completeness, which is the point of the method.

\<^bold>\<open>And back again.\<close> Saturation and cut are one condition read two ways, and \<open>tab_acc\<close> is the
second reading: from \<open>cut_admissible\<close> the saturation condition \<^emph>\<open>follows\<close>, by weakening the two
closed branches to a common branch and cutting, so the tableau-consistent sets are an \<open>IsACC\<close>
after all. What the split of the locale records is then the \<^emph>\<open>order\<close> of the development, and not
a gap in it: \<open>tab_acc\<close> rests on \<open>cut_admissible\<close>, which rests on \<open>complete_list\<close>, which is
\<open>model_existence0\<close> applied to \<open>tab_acc0\<close>. Saturation is a theorem \<^emph>\<open>about\<close> the finished calculus
and not a condition available to prove it complete, so \<open>IsACC0\<close> stays the layer the proof is
built from. The one step the two readings need beyond weakening is \<open>closed_of_insert\<close>, which
carries a derivation across \<open>split_insert\<close>.

\<^bold>\<open>The encoding.\<close> Everything here inherits the encoding fixed by \<open>PMLinHOL_poly_calculi\<close>: a
collection of formulas is a \<^emph>\<open>predicate\<close> on formulas, membership is application, inclusion is
pointwise implication, the empty schema is \<open>SchemaNone\<close>, adjoining a formula is \<open>insertP\<close>, and
\<^emph>\<open>finite\<close> collections are \<^emph>\<open>lists\<close>, with the membership predicate \<open>MemL\<close>. The encoding matters
more here than anywhere else in the chain, because a tableau branch \<^emph>\<open>is\<close> a list of formulas: the
branch of the Lean inductive predicate \<open>Closed\<close> is a \<open>List (Formula Atom)\<close>, and \<open>Closed.mono\<close>,
\<open>split_insert\<close> and the modal rule are proved from the list facts \<open>cons_sub\<close>, \<open>mem_unbox\<close>,
\<open>filter\<close> and \<open>MemL_map\<close>, the last mirroring \<open>List.mem_map\<close>. The Lean
module measures no branch and performs no numeric induction, and neither does this theory.

\<^bold>\<open>Names.\<close> Those of the Lean module. Members of the Lean namespace \<open>Closed\<close> that are theorems are
flattened, as elsewhere in the polymorphic layer: \<open>Closed.mono\<close> becomes \<open>Closed_mono\<close> and
\<open>Closed.sound\<close> becomes \<open>Closed_sound\<close>; the seven \<^emph>\<open>constructors\<close> of the inductive predicate keep
Lean's spelling exactly, since Isabelle qualifies them by the predicate anyway, so that \<open>Closed.ax\<close>,
\<open>Closed.negneg\<close>, \<open>Closed.imp\<close>, \<open>Closed.negimp\<close>, \<open>Closed.box\<close>, \<open>Closed.t\<close> and \<open>Closed.four\<close>
are written as in
Lean.
\<open>unboxF\<close>, \<open>unbox\<close>, \<open>mem_unbox\<close>, \<open>Closed\<close>, \<open>TabConsistent\<close>, \<open>split_insert\<close>,
\<open>closed_of_insert\<close>, \<open>tab_boxT\<close>, \<open>tab_box4\<close>, \<open>tab_acc\<close>, \<open>complete_list\<close>, \<open>tab_complete_K\<close>,
\<open>tab_complete_KT\<close>, \<open>tab_complete_K4\<close>, \<open>tab_complete_S4\<close>, \<open>tab_iff_hilbert_K\<close>, \<open>tab_iff_hilbert_KT\<close>,
\<open>tab_iff_hilbert_K4\<close>, \<open>tab_iff_hilbert_S4\<close>, \<open>cut_admissible\<close>
and \<open>cut_admissible_K\<close> are Lean's verbatim; no name of this
theory clashes with a name of the AFP entry, so nothing carries the suffix \<open>P\<close>. The Lean subscript
\<open>\<^sub>0\<close> of \<open>tab_acc\<^sub>0\<close> becomes a trailing \<open>0\<close>, as in \<open>lindenbaum0\<close>, \<open>truth_lemma0\<close> and
\<open>model_existence0\<close>. The two rules \<open>TabConsistentI\<close> and \<open>TabConsistentD\<close> have no Lean counterpart:
Lean destructures the negated existential of \<open>TabConsistent\<close> by anonymous-constructor pattern
matching, which Isabelle does with an introduction and an elimination rule. The locale import of
\<open>IsACC\<close> is Lean's \<open>extends\<close> once more: \<open>tab_acc\<close> discharges \<open>IsACC0\<close> by \<open>tab_acc0\<close> and is left
with the single assumption \<open>sat\<close>, which Lean writes as the second field of a two-field \<open>where\<close>
block.

\<^bold>\<open>Validity over an arbitrary world type.\<close> Soundness is polymorphic in the world type, exactly as
in Lean. Completeness is not: Isabelle/HOL cannot quantify over types inside a formula, so the
hypothesis of \<open>complete_list\<close>, whose Lean form is \<open>\<forall> World : Type v, \<dots>\<close>, is stated at the
canonical world type \<open>'a Canon\<close> of \<open>PMLinHOL_poly_completeness\<close>, which is the instance that model
existence provides; this is what the \<open>*_iff\<close> theorems of that theory do as well, and nothing is
lost, since validity at every world type implies validity there. The Lindenbaum lemma of
\<open>PMLinHOL_poly_abstract_consistency\<close> is an internal Zorn argument and needs no countability
assumption on the atoms, and the Lean module is the same way, so the tableau results are schematic
in the atom type on both sides.

Following \<open>PMLinHOL_poly_semantics\<close> and the theories after it, every step that uses a frame
condition instantiates it explicitly instead of leaving it to a search.\<close>

theory PMLinHOL_poly_tableau
  imports PMLinHOL_poly_completeness
begin

subsection\<open>The calculus\<close>

text\<open>The body of a boxed formula, and the bodies of the boxed members of a list. Lean obtains
\<open>unbox\<close> as \<open>\<Gamma>.filterMap unboxF\<close>; the primitive recursion below is the definition of
\<open>List.filterMap\<close> specialised to \<open>unboxF\<close>, which keeps the layer free of any list vocabulary
beyond the constructors.\<close>

primrec unboxF :: "'a PMLP \<Rightarrow> 'a PMLP option" where
    "unboxF (a\<^sup>d\<^sup>p) = None"
  | "unboxF (\<not>\<^sup>d\<^sup>p \<phi>) = None"
  | "unboxF (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) = None"
  | "unboxF (\<box>\<^sup>d\<^sup>p \<phi>) = Some \<phi>"

primrec unbox :: "'a PMLP list \<Rightarrow> 'a PMLP list" where
    "unbox [] = []"
  | "unbox (\<chi> # L) = (case unboxF \<chi> of None \<Rightarrow> unbox L | Some \<psi> \<Rightarrow> \<psi> # unbox L)"

text\<open>A formula is a member of the unboxing of a branch exactly when its box is a member of the
branch.\<close>

lemma mem_unbox [simp]: "MemL \<chi> (unbox \<Gamma>) \<longleftrightarrow> MemL (\<box>\<^sup>d\<^sup>p \<chi>) \<Gamma>"
proof (induction \<Gamma>)
  case Nil
  show ?case by simp
next
  case (Cons \<theta> L)
  show ?case by (cases \<theta>) (auto simp: Cons.IH)
qed

text\<open>Closed tableaux, as an inductive closure predicate on branches; the counterpart of
\<open>PML.Deep.Tableau.Closed\<close>. A branch is a list of formulas and carries no signs. The flags \<open>useT\<close>
and \<open>useFour\<close> switch the rules T and 4 on. \<^bold>\<open>There is no cut rule\<close>: every rule
either closes a branch by an
explicit contradiction on it, or analyses a formula that is already on it.\<close>

inductive Closed :: "bool \<Rightarrow> bool \<Rightarrow> 'a PMLP list \<Rightarrow> bool"
  for useT :: bool and useFour :: bool where
  ax: "MemL \<phi> \<Gamma> \<Longrightarrow> MemL (\<not>\<^sup>d\<^sup>p \<phi>) \<Gamma> \<Longrightarrow> Closed useT useFour \<Gamma>"
| negneg: "MemL (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)) \<Gamma> \<Longrightarrow> Closed useT useFour (\<phi> # \<Gamma>) \<Longrightarrow> Closed useT useFour \<Gamma>"
| imp: "MemL (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Gamma> \<Longrightarrow> Closed useT useFour (\<not>\<^sup>d\<^sup>p \<phi> # \<Gamma>) \<Longrightarrow> Closed useT useFour (\<psi> # \<Gamma>)
         \<Longrightarrow> Closed useT useFour \<Gamma>"
| negimp: "MemL (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<Gamma> \<Longrightarrow> Closed useT useFour (\<not>\<^sup>d\<^sup>p \<psi> # \<phi> # \<Gamma>)
    \<Longrightarrow> Closed useT useFour \<Gamma>"
| box: "MemL (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<Gamma> \<Longrightarrow> Closed useT useFour (\<not>\<^sup>d\<^sup>p \<phi> # unbox \<Gamma>) \<Longrightarrow> Closed useT useFour \<Gamma>"
| t: "useT \<Longrightarrow> MemL (\<box>\<^sup>d\<^sup>p \<phi>) \<Gamma> \<Longrightarrow> Closed useT useFour (\<phi> # \<Gamma>)
       \<Longrightarrow> Closed useT useFour \<Gamma>"
| four: "useFour \<Longrightarrow> MemL (\<box>\<^sup>d\<^sup>p \<phi>) \<Gamma>
          \<Longrightarrow> Closed useT useFour (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # \<Gamma>) \<Longrightarrow> Closed useT useFour \<Gamma>"

text\<open>Weakening is admissible: a closed branch stays closed when formulas are added. The
counterpart of \<open>Closed.mono\<close>. The list lemma \<open>cons_sub\<close> that every case uses --- inclusion of
branches survives adjoining one formula to both --- is declared in \<open>PMLinHOL_poly_calculi\<close> next to
the \<open>MemL\<close> lemmas, as Lean's is in \<open>PML.Calculus\<close>.\<close>

lemma Closed_mono:
  "Closed u u4 \<Gamma> \<Longrightarrow> (\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> MemL \<chi> \<Delta>) \<Longrightarrow> Closed u u4 \<Delta>"
proof (induction arbitrary: \<Delta> rule: Closed.induct)
  case (ax \<phi> \<Gamma>)
  then show ?case by (metis Closed.ax)
next
  case (negneg \<phi> \<Gamma>)
  then show ?case by (metis Closed.negneg cons_sub)
next
  case (imp \<phi> \<psi> \<Gamma>)
  then show ?case by (metis Closed.imp cons_sub)
next
  case (negimp \<phi> \<psi> \<Gamma>)
  then show ?case by (metis Closed.negimp cons_sub)
next
  case (box \<phi> \<Gamma>)
  then show ?case by (metis Closed.box cons_sub mem_unbox)
next
  case (t \<phi> \<Gamma>)
  then show ?case by (metis Closed.t cons_sub)
next
  case (four \<phi> \<Gamma>)
  then show ?case by (metis Closed.four cons_sub)
qed

text\<open>Tableau consistency: no finite subset of the set closes. The finite subset is a \<^emph>\<open>list\<close>, as
in Lean. The two rules below destructure the definition, which Lean does by pattern matching.\<close>

definition TabConsistent :: "bool \<Rightarrow> bool \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool"
  where "TabConsistent u u4 S \<equiv> \<not> (\<exists>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<and> Closed u u4 L)"

lemma TabConsistentI:
  "(\<And>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<Longrightarrow> Closed u u4 L \<Longrightarrow> False) \<Longrightarrow> TabConsistent u u4 S"
  by (auto simp: TabConsistent_def)

lemma TabConsistentD:
  "TabConsistent u u4 S \<Longrightarrow> (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<Longrightarrow> Closed u u4 L \<Longrightarrow> False"
  by (auto simp: TabConsistent_def)

subsection\<open>Tableau consistency is an abstract consistency class without saturation\<close>

text\<open>A list of members of the extension of \<open>S\<close> by \<open>\<phi>\<close> is covered by \<open>\<phi>\<close> together with a list of
members of \<open>S\<close>. The witness is \<open>filter\<close>, the members of the list other than \<open>\<phi>\<close>, and the proof is
\<open>MemL_filter\<close>, Lean's \<open>List.mem_filter\<close>. This is the lemma that lets each tableau rule be read
backwards over an extended set.\<close>

lemma split_insert: assumes hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>" shows "\<exists>\<Gamma>. (\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> S \<chi>) \<and>
    (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (\<phi> # \<Gamma>))"
  using hL by (auto intro!: exI[where x = "filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L"])

text\<open>\<open>split_insert\<close> with the derivation carried across: a closed branch over the extension of
\<open>S\<close> by \<open>\<phi>\<close> yields a list of members of \<open>S\<close> whose extension by \<open>\<phi>\<close> closes. It is \<open>split_insert\<close>
followed by \<open>Closed_mono\<close>, and it is what turns a \<^emph>\<open>set-level\<close> hypothesis into a \<^emph>\<open>branch\<close> of
the shape \<open>\<phi> # \<Gamma>\<close> that a rule --- or \<open>cut_admissible\<close> --- can consume.\<close>

lemma closed_of_insert: assumes hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>" and hc: "Closed u u4 L" shows
    "\<exists>\<Gamma>. (\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> S \<chi>) \<and> Closed u u4 (\<phi> # \<Gamma>)"
  using Closed_mono hL hc split_insert by blast

text\<open>The tableau-consistent sets form an abstract consistency class \<^emph>\<open>without saturation\<close> for the
empty schema; the counterpart of \<open>tab_acc\<^sub>0\<close>. Each condition is the corresponding tableau rule read
backwards: a closed branch over the extended set is turned into a closed branch over the original
set by one application of that rule and by weakening. Saturation is not among the conditions, and
could not be: it is the cut rule.\<close>

theorem tab_acc0:
  "IsACC0 SchemaNone (TabConsistent (u :: bool) (u4 :: bool) :: 'a FormulaSetP \<Rightarrow> bool)"
proof unfold_locales
  show "TabConsistent u u4 T" if hS: "TabConsistent u u4 S" and hTS: "SubsetP T S"
    for S T :: "'a FormulaSetP"
  by (metis (mono_tags, lifting) SubsetP_def TabConsistent_def hS hTS)
next
  show "TabConsistent u u4 S"
    if hfin: "\<And>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<Longrightarrow> TabConsistent u u4 (ofListP L)"
    for S :: "'a FormulaSetP"
  by (metis TabConsistent_def that MemL.simps(2) ofListP_apply ofListP_def insertP_apply)
next
  show "\<not> (S (a\<^sup>d\<^sup>p) \<and> S (\<not>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)))" if hS: "TabConsistent u u4 S"
    for S :: "'a FormulaSetP" and a :: 'a
  proof (rule notI)
    assume h: "S (a\<^sup>d\<^sup>p) \<and> S (\<not>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
    have hc: "Closed u u4 [a\<^sup>d\<^sup>p, \<not>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)]" by (rule Closed.ax[where \<phi> = "a\<^sup>d\<^sup>p"]) simp_all
    show False by (rule TabConsistentD[OF hS _ hc]) (use h in auto)
  qed
next
  show "TabConsistent u u4 (insertP S \<phi>)"
    if hS: "TabConsistent u u4 S" and hnn: "S (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>))"
    for S :: "'a FormulaSetP" and \<phi> :: "'a PMLP"
  proof (rule TabConsistentI)
    fix L assume hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>" and hc: "Closed u u4 L"
    obtain \<Gamma> where \<Gamma>: "\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> S \<chi>" "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (\<phi> # \<Gamma>)"
      using split_insert[OF hL] by blast
    have hmem: "\<forall>\<chi>. MemL \<chi> (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>) # \<Gamma>) \<longrightarrow> S \<chi>" using \<Gamma>(1) hnn by auto
    have "Closed u u4 (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>) # \<Gamma>)"
    proof (rule Closed.negneg[where \<phi> = \<phi>])
      show "MemL (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)) (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>) # \<Gamma>)" by simp
      show "Closed u u4 (\<phi> # \<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>) # \<Gamma>)"
        by (rule Closed_mono[OF hc]) (use \<Gamma>(2) in auto)
    qed
    then show False by (rule TabConsistentD[OF hS hmem])
  qed
next
  show "TabConsistent u u4 (insertP S (\<not>\<^sup>d\<^sup>p \<phi>)) \<or> TabConsistent u u4 (insertP S \<psi>)"
    if hS: "TabConsistent u u4 S" and himp: "S (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)"
    for S :: "'a FormulaSetP" and \<phi> \<psi> :: "'a PMLP"
  proof (rule ccontr)
    assume hboth: "\<not> (TabConsistent u u4 (insertP S (\<not>\<^sup>d\<^sup>p \<phi>)) \<or> TabConsistent u u4 (insertP S \<psi>))"
    obtain L1 where L1: "\<forall>\<chi>. MemL \<chi> L1 \<longrightarrow> insertP S (\<not>\<^sup>d\<^sup>p \<phi>) \<chi>" "Closed u u4 L1"
      using hboth unfolding TabConsistent_def by blast
    obtain L2 where L2: "\<forall>\<chi>. MemL \<chi> L2 \<longrightarrow> insertP S \<psi> \<chi>" "Closed u u4 L2"
      using hboth unfolding TabConsistent_def by blast
    obtain \<Gamma>1 where \<Gamma>1: "\<forall>\<chi>. MemL \<chi> \<Gamma>1 \<longrightarrow> S \<chi>"
        "\<forall>\<chi>. MemL \<chi> L1 \<longrightarrow> MemL \<chi> (\<not>\<^sup>d\<^sup>p \<phi> # \<Gamma>1)"
      using split_insert[OF L1(1)] by blast
    obtain \<Gamma>2 where \<Gamma>2: "\<forall>\<chi>. MemL \<chi> \<Gamma>2 \<longrightarrow> S \<chi>"
        "\<forall>\<chi>. MemL \<chi> L2 \<longrightarrow> MemL \<chi> (\<psi> # \<Gamma>2)"
      using split_insert[OF L2(1)] by blast
    have hmem: "\<forall>\<chi>. MemL \<chi> ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # (\<Gamma>1 @ \<Gamma>2)) \<longrightarrow> S \<chi>"
      using \<Gamma>1(1) \<Gamma>2(1) himp by auto
    have "Closed u u4 ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # (\<Gamma>1 @ \<Gamma>2))"
    proof (rule Closed.imp[where \<phi> = \<phi> and \<psi> = \<psi>])
      show "MemL (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # (\<Gamma>1 @ \<Gamma>2))" by simp
      show "Closed u u4 (\<not>\<^sup>d\<^sup>p \<phi> # (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # (\<Gamma>1 @ \<Gamma>2))"
        by (rule Closed_mono[OF L1(2)]) (use \<Gamma>1(2) in auto)
      show "Closed u u4 (\<psi> # (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # (\<Gamma>1 @ \<Gamma>2))"
        by (rule Closed_mono[OF L2(2)]) (use \<Gamma>2(2) in auto)
    qed
    then show False by (rule TabConsistentD[OF hS hmem])
  qed
next
  show "TabConsistent u u4 (insertP (insertP S \<phi>) (\<not>\<^sup>d\<^sup>p \<psi>))"
    if hS: "TabConsistent u u4 S" and hni: "S (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>))"
    for S :: "'a FormulaSetP" and \<phi> \<psi> :: "'a PMLP"
  proof (rule TabConsistentI)
    fix L
    assume hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP (insertP S \<phi>) (\<not>\<^sup>d\<^sup>p \<psi>) \<chi>" and hc: "Closed u u4 L"
    obtain \<Gamma>1 where \<Gamma>1: "\<forall>\<chi>. MemL \<chi> \<Gamma>1 \<longrightarrow> insertP S \<phi> \<chi>"
        "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (\<not>\<^sup>d\<^sup>p \<psi> # \<Gamma>1)"
      using split_insert[OF hL] by blast
    obtain \<Gamma>2 where \<Gamma>2: "\<forall>\<chi>. MemL \<chi> \<Gamma>2 \<longrightarrow> S \<chi>"
        "\<forall>\<chi>. MemL \<chi> \<Gamma>1 \<longrightarrow> MemL \<chi> (\<phi> # \<Gamma>2)"
      using split_insert[OF \<Gamma>1(1)] by blast
    have hmem: "\<forall>\<chi>. MemL \<chi> (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # \<Gamma>2) \<longrightarrow> S \<chi>" using \<Gamma>2(1) hni by auto
    have "Closed u u4 (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # \<Gamma>2)"
    proof (rule Closed.negimp[where \<phi> = \<phi> and \<psi> = \<psi>])
      show "MemL (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # \<Gamma>2)" by simp
      show "Closed u u4 (\<not>\<^sup>d\<^sup>p \<psi> # \<phi> # \<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # \<Gamma>2)"
        by (rule Closed_mono[OF hc]) (use \<Gamma>1(2) \<Gamma>2(2) in auto)
    qed
    then show False by (rule TabConsistentD[OF hS hmem])
  qed
next
  show "TabConsistent u u4 (insertP (boxProjP S) (\<not>\<^sup>d\<^sup>p \<phi>))"
    if hS: "TabConsistent u u4 S" and hnb: "S (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))"
    for S :: "'a FormulaSetP" and \<phi> :: "'a PMLP"
  proof (rule TabConsistentI)
    fix L
    assume hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP (boxProjP S) (\<not>\<^sup>d\<^sup>p \<phi>) \<chi>" and hc: "Closed u u4 L"
    obtain \<Gamma> where \<Gamma>: "\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> boxProjP S \<chi>"
        "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (\<not>\<^sup>d\<^sup>p \<phi> # \<Gamma>)"
      using split_insert[OF hL] by blast
    have hmem: "\<forall>\<chi>. MemL \<chi> (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # map BoxP \<Gamma>) \<longrightarrow> S \<chi>"
      using \<Gamma>(1) hnb by (auto simp: MemL_map)
    have "Closed u u4 (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # map BoxP \<Gamma>)"
    proof (rule Closed.box[where \<phi> = \<phi>])
      show "MemL (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # map BoxP \<Gamma>)" by simp
      show "Closed u u4 (\<not>\<^sup>d\<^sup>p \<phi> # unbox (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # map BoxP \<Gamma>))"
        by (rule Closed_mono[OF hc]) (use \<Gamma>(2) in \<open>auto simp: MemL_map\<close>)
    qed
    then show False by (rule TabConsistentD[OF hS hmem])
  qed
next
  show "TabConsistent u u4 (insertP S \<phi>)"
    if "TabConsistent u u4 S" and "SchemaNone \<phi>"
    for S :: "'a FormulaSetP" and \<phi> :: "'a PMLP"
    using that by simp
qed

text\<open>With the rule T, tableau consistency satisfies Fitting's T condition. This is the one place
where the flag is switched on, and it is what replaces the axiom route to a reflexive canonical
relation.\<close>

theorem tab_boxT: "BoxT (TabConsistent True u4 :: 'a FormulaSetP \<Rightarrow> bool)"
  unfolding BoxT_def
proof (intro allI impI)
  fix S :: "'a FormulaSetP" and \<phi> :: "'a PMLP"
  assume hS: "TabConsistent True u4 S" and hb: "S (\<box>\<^sup>d\<^sup>p \<phi>)"
  show "TabConsistent True u4 (insertP S \<phi>)"
  proof (rule TabConsistentI)
    fix L assume hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>" and hc: "Closed True u4 L"
    obtain \<Gamma> where \<Gamma>: "\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> S \<chi>" "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (\<phi> # \<Gamma>)"
      using split_insert[OF hL] by blast
    have hmem: "\<forall>\<chi>. MemL \<chi> (\<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>) \<longrightarrow> S \<chi>" using \<Gamma>(1) hb by auto
    have "Closed True u4 (\<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>)"
    proof (rule Closed.t[where \<phi> = \<phi>])
      show "True" by (rule TrueI)
      show "MemL (\<box>\<^sup>d\<^sup>p \<phi>) (\<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>)" by simp
      show "Closed True u4 (\<phi> # \<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>)" by (rule Closed_mono[OF hc]) (use \<Gamma>(2) in auto)
    qed
    then show False by (rule TabConsistentD[OF hS hmem])
  qed
qed

text\<open>And with the rule 4, tableau consistency satisfies the 4 condition, by the same
argument with \<open>\<box>\<box>\<phi>\<close> in place of \<open>\<phi>\<close>. The two are independent, so the four
combinations of the flags give K, KT, K4 and S4.\<close>

theorem tab_box4: "Box4 (TabConsistent u True :: 'a FormulaSetP \<Rightarrow> bool)"
  unfolding Box4_def
proof (intro allI impI)
  fix S :: "'a FormulaSetP" and \<phi> :: "'a PMLP"
  assume hS: "TabConsistent u True S" and hb: "S (\<box>\<^sup>d\<^sup>p \<phi>)"
  show "TabConsistent u True (insertP S (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)))"
  proof (rule TabConsistentI)
    fix L assume hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<chi>"
      and hc: "Closed u True L"
    obtain \<Gamma> where \<Gamma>: "\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> S \<chi>"
        "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # \<Gamma>)"
      using split_insert[OF hL] by blast
    have hmem: "\<forall>\<chi>. MemL \<chi> (\<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>) \<longrightarrow> S \<chi>" using \<Gamma>(1) hb by auto
    have "Closed u True (\<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>)"
    proof (rule Closed.four[where \<phi> = \<phi>])
      show "True" by (rule TrueI)
      show "MemL (\<box>\<^sup>d\<^sup>p \<phi>) (\<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>)" by simp
      show "Closed u True (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) # \<box>\<^sup>d\<^sup>p \<phi> # \<Gamma>)"
        by (rule Closed_mono[OF hc]) (use \<Gamma>(2) in auto)
    qed
    then show False by (rule TabConsistentD[OF hS hmem])
  qed
qed

subsection\<open>Soundness\<close>

text\<open>Soundness: no world of a model satisfies every formula of a closed branch; with the rule T,
no world of a model whose relation is reflexive, and with the rule 4, no world of a model whose
relation is transitive. An induction on closed branches, in which the
world varies, because the modal rule passes to a successor. The counterpart of \<open>Closed.sound\<close>,
and polymorphic in the world type exactly as the Lean theorem is.\<close>

lemma Closed_sound:
  "Closed u u4 \<Gamma> \<Longrightarrow> (u \<longrightarrow> Reflexive \<rho>) \<Longrightarrow> (u4 \<longrightarrow> Transitive \<rho>) \<Longrightarrow> W w
     \<Longrightarrow> (\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>) \<Longrightarrow> False"
proof (induction arbitrary: w rule: Closed.induct)
  case (ax \<phi> \<Gamma>)
  then show ?case by (metis evalP.simps(2))
next
  case (negneg \<phi> \<Gamma>)
  then show ?case by (metis MemL.simps(2) evalP.simps(2))
next
  case (imp \<phi> \<psi> \<Gamma>)
  then show ?case by (metis MemL.simps(2) evalP.simps(2,3))
next
  case (negimp \<phi> \<psi> \<Gamma>)
  then show ?case by (metis MemL.simps(2) evalP.simps(2,3))
next
  case (box \<phi> \<Gamma>)
  have hnb: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)" using box.prems(4) box.hyps(1) by blast
  obtain v where v: "W v" "\<rho> w v" "\<not> \<langle>W,\<rho>,\<nu>\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>" using hnb by auto
  show ?case
    by (rule box.IH[OF box.prems(1,2) v(1)])
       (use v box.prems(4) in \<open>auto simp: mem_unbox\<close>)
next
  case (t \<phi> \<Gamma>)
  have hphi: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    using t.prems(3,4) t.hyps(2) ReflexiveD[OF t.prems(1)[rule_format, OF t.hyps(1)]]
    by auto
  show ?case
    by (rule t.IH[OF t.prems(1,2,3)]) (use hphi t.prems(4) in auto)
next
  case (four \<phi> \<Gamma>)
  \<comment> \<open>The 4 rule is the only one that needs a frame condition beyond the T rule: a boxed
      formula is boxed again at the same world exactly because the relation is transitive.\<close>
  have hbb: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
    using four.prems(4) four.hyps(2)
          TransitiveD[OF four.prems(2)[rule_format, OF four.hyps(1)]] by auto
  show ?case
    by (rule four.IH[OF four.prems(1,2,3)]) (use hbb four.prems(4) in auto)
qed

subsection\<open>Completeness, through the model-existence theorem\<close>

text\<open>Completeness for branches: a branch satisfied at no world of any model over the canonical
world type --- with the rule T: of any reflexive model; with the rule 4: of any transitive model
--- closes. Otherwise its members form a
tableau-consistent set, which \<open>model_existence0\<close> satisfies at an admitted world of the canonical
model of tableau consistency; reflexivity of that model, when the rule T is on, comes from
\<open>tab_boxT\<close> through \<open>canonRP_reflexive_of_boxT\<close>, and transitivity, when the rule 4 is on, from
\<open>tab_box4\<close> through \<open>canonRP_transitive_of_box4\<close>. This is the \<^emph>\<open>same\<close> model-existence theorem that
the Hilbert calculi use, applied to a different abstract consistency class.\<close>

theorem complete_list: fixes \<Gamma> :: "'a PMLP list" assumes h: "\<And>(W :: ('a Canon) Universe) \<rho> \<nu> w. (u \<longrightarrow>
    Reflexive \<rho>) \<Longrightarrow> (u4 \<longrightarrow> Transitive \<rho>) \<Longrightarrow> W w \<Longrightarrow> (\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>) \<Longrightarrow> False" shows
    "Closed u u4 \<Gamma>"
proof (rule ccontr)
  assume hn: "\<not> Closed u u4 \<Gamma>"
  have hcons: "TabConsistent u u4 (ofListP \<Gamma>)"
    by (rule TabConsistentI) (use hn Closed_mono in force)
  obtain H where H: "CanonWorld (TabConsistent u u4) H"
      "\<forall>\<psi>. ofListP \<Gamma> \<psi> \<longrightarrow> canonEval (TabConsistent u u4) H \<psi>"
    using IsACC0.model_existence0[OF tab_acc0 hcons] by blast
  have hrefl: "u \<longrightarrow> Reflexive (canonRP (TabConsistent u u4 :: 'a FormulaSetP \<Rightarrow> bool))"
    using canonRP_reflexive_of_boxT[OF tab_boxT] by auto
  have htr: "u4 \<longrightarrow> Transitive (canonRP (TabConsistent u u4 :: 'a FormulaSetP \<Rightarrow> bool))"
    using canonRP_transitive_of_box4[OF tab_box4] by auto
  show False
    by (rule h[where W = "CanonWorld (TabConsistent u u4)" and \<rho> = "canonRP (TabConsistent u u4)"
                 and \<nu> = canonVP and w = H, OF hrefl htr H(1)])
       (use H(2) in simp)
qed

text\<open>Completeness of the tableau calculus for K: the negation of a valid formula closes without
the rule T. The Lean hypothesis is validity at every world type; see the header.\<close>

theorem tab_complete_K: assumes h: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> (\<phi> :: 'a PMLP)" shows "Closed False False
    [\<not>\<^sup>d\<^sup>p \<phi>]"
by (metis MemL_cons_self ValidP_def complete_list evalP.simps(2) h)

text\<open>Completeness of the tableau calculus with the rule T for KT: the negation of a formula
valid on the reflexive frames closes with the rule T on.\<close>

theorem tab_complete_KT: assumes h: "ValidOnClass (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a
    PMLP)" shows "Closed True False [\<not>\<^sup>d\<^sup>p \<phi>]"
  by (metis MemL_cons_self ValidOnClass_def complete_list evalP.simps(2) h)

text\<open>The tableau calculus and the Hilbert calculus prove the same formulas of K. Left to right
is \<open>Closed_sound\<close> followed by \<open>K_complete\<close>, right to left is \<open>K_valid\<close> followed by
\<open>tab_complete_K\<close>.\<close>

theorem tab_iff_hilbert_K: "Closed False False [\<not>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP)] \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>)"
proof
  assume hc: "Closed False False [\<not>\<^sup>d\<^sup>p \<phi>]"
  have v: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> \<phi>"
    unfolding ValidP_def
  by (metis Closed_sound MemL.simps(1,2) evalP.simps(2) hc)
  show "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>" by (rule K_complete[OF v])
next
  assume h: "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  show "Closed False False [\<not>\<^sup>d\<^sup>p \<phi>]" by (rule tab_complete_K[OF K_valid[OF h]])
qed

text\<open>The tableau calculus with the rule T and the Hilbert calculus prove the same formulas of
KT, by the same two detours through the semantics, with \<open>KT_complete\<close> and \<open>KT_valid\<close>.\<close>

theorem tab_iff_hilbert_KT: "Closed True False [\<not>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP)] \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>)"
proof
  assume hc: "Closed True False [\<not>\<^sup>d\<^sup>p \<phi>]"
  have v: "ValidOnClass (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
    unfolding ValidOnClass_def
  using Closed_sound hc by fastforce
  show "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>" by (rule KT_complete[OF v])
next
  assume h: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
  show "Closed True False [\<not>\<^sup>d\<^sup>p \<phi>]" by (rule tab_complete_KT[OF KT_valid[OF h]])
qed

text\<open>Completeness of the tableau calculus for K4: the negation of a formula valid on the
transitive frames closes with the rule 4 and without the rule T.\<close>

theorem tab_complete_K4: assumes h: "ValidOnClass (Transitive :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> ::
    'a PMLP)" shows "Closed False True [\<not>\<^sup>d\<^sup>p \<phi>]"
by (metis MemL_cons_self ValidOnClass_def complete_list evalP.simps(2) h)

text\<open>And for S4, with both rules on.\<close>

theorem tab_complete_S4: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive
    \<rho>) (\<phi> :: 'a PMLP)" shows "Closed True True [\<not>\<^sup>d\<^sup>p \<phi>]"
proof -
  have key: "\<And>(W :: ('a Canon) Universe) \<rho> \<nu> w. (True \<longrightarrow> Reflexive \<rho>)
               \<Longrightarrow> (True \<longrightarrow> Transitive \<rho>) \<Longrightarrow> W w
               \<Longrightarrow> (\<forall>\<chi>. MemL \<chi> [\<not>\<^sup>d\<^sup>p \<phi>] \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>) \<Longrightarrow> False"
    using h unfolding ValidOnClass_def by fastforce
  show ?thesis by (rule complete_list[OF key])
qed

text\<open>The tableau calculus and the Hilbert calculus prove the same formulas of K4, and the same
of S4. The two directions are the same compositions as for K and KT, with the frame condition that
the rule 4 is sound for.\<close>

theorem tab_iff_hilbert_K4:
  "Closed False True [\<not>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP)] \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>)"
proof
  assume hc: "Closed False True [\<not>\<^sup>d\<^sup>p \<phi>]"
  have v: "ValidOnClass (Transitive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
    unfolding ValidOnClass_def
  using Closed_sound hc by fastforce
  show "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>" by (rule K4_complete[OF v])
next
  assume h: "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>"
  show "Closed False True [\<not>\<^sup>d\<^sup>p \<phi>]" by (rule tab_complete_K4[OF K4_valid[OF h]])
qed

theorem tab_iff_hilbert_S4:
  "Closed True True [\<not>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP)] \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>)"
proof
  assume hc: "Closed True True [\<not>\<^sup>d\<^sup>p \<phi>]"
  have v: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>) \<phi>"
    unfolding ValidOnClass_def
  using Closed_sound hc by fastforce
  show "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>" by (rule S4_complete[OF v])
next
  assume h: "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
  show "Closed True True [\<not>\<^sup>d\<^sup>p \<phi>]" by (rule tab_complete_S4[OF S4_valid[OF h]])
qed

text\<open>Admissibility of cut: if both the branch extended by \<open>\<phi>\<close> and the branch extended by \<open>\<not>\<phi>\<close>
close, then the branch itself closes, for the calculus with or without the rules T and 4. The argument is
semantic --- soundness of the two premises, a case distinction in the \<^emph>\<open>model\<close>, and completeness
--- and that is the point of the method: the calculus itself has no rule that could perform the
case distinction. The two corollaries below fix the flag.\<close>

theorem cut_admissible: fixes \<Gamma> :: "'a PMLP list" assumes h1: "Closed u u4 (\<phi> # \<Gamma>)" and h2: "Closed
    u u4 (\<not>\<^sup>d\<^sup>p \<phi> # \<Gamma>)" shows "Closed u u4 \<Gamma>"
proof -
  have key: "\<And>(W :: ('a Canon) Universe) \<rho> \<nu> w. (u \<longrightarrow> Reflexive \<rho>)
               \<Longrightarrow> (u4 \<longrightarrow> Transitive \<rho>) \<Longrightarrow> W w
               \<Longrightarrow> (\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>) \<Longrightarrow> False"
  proof -
    fix W :: "('a Canon) Universe" and \<rho> :: "('a Canon) Relation"
      and \<nu> :: "('a, 'a Canon) Valuation" and w :: "'a Canon"
    assume hr: "u \<longrightarrow> Reflexive \<rho>" and htr: "u4 \<longrightarrow> Transitive \<rho>" and hw: "W w"
      and hm: "\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>"
    show False
      using Closed_sound[where W = W and \<rho> = \<rho> and \<nu> = \<nu> and w = w, OF h1 hr htr hw]
            Closed_sound[where W = W and \<rho> = \<rho> and \<nu> = \<nu> and w = w, OF h2 hr htr hw] hm
      by auto
  qed
  show ?thesis by (rule complete_list[OF key])
qed

theorem cut_admissible_K: fixes \<Gamma> :: "'a PMLP list" assumes "Closed False False (\<phi> # \<Gamma>)" and "Closed
    False False (\<not>\<^sup>d\<^sup>p \<phi> # \<Gamma>)" shows "Closed False False \<Gamma>"
  by (rule cut_admissible[OF assms])

subsection\<open>Saturation, and the class with it\<close>

text\<open>The tableau-consistent sets form an abstract consistency class \<^emph>\<open>with\<close> saturation: the
identification of saturation with cut holds in both directions, and this is the direction that cut
admissibility buys. Suppose neither extension of \<open>S\<close> is tableau-consistent. Then some branch over
\<open>insertP S \<phi>\<close> and some branch over \<open>insertP S (\<not>\<phi>)\<close> close; \<open>closed_of_insert\<close> turns them into
\<open>Closed u u4 (\<phi> # \<Gamma>\<^sub>1)\<close> and \<open>Closed u u4 (\<not>\<phi> # \<Gamma>\<^sub>2)\<close> with \<open>\<Gamma>\<^sub>1\<close> and \<open>\<Gamma>\<^sub>2\<close> over \<open>S\<close>;
\<open>Closed_mono\<close> weakens
both to the common branch \<open>\<Gamma>\<^sub>1 @ \<Gamma>\<^sub>2\<close>; and \<open>cut_admissible\<close> closes that branch, contradicting
\<open>TabConsistent u u4 S\<close>. The dependency runs \<open>tab_acc\<close>, \<open>cut_admissible\<close>, \<open>complete_list\<close>,
\<open>model_existence0\<close>, \<open>tab_acc0\<close>, so \<open>IsACC0\<close> is not made redundant by this: the saturation-free
layer is what the completeness proof is built \<^emph>\<open>from\<close>, and saturation is what the finished proof
gives \<^emph>\<open>back\<close>.\<close>

theorem tab_acc:
  "IsACC SchemaNone (TabConsistent (u :: bool) (u4 :: bool) :: 'a FormulaSetP \<Rightarrow> bool)"
proof -
  have sat: "TabConsistent u u4 (insertP S \<phi>) \<or> TabConsistent u u4 (insertP S (\<not>\<^sup>d\<^sup>p \<phi>))"
    if hS: "TabConsistent u u4 S" for S :: "'a FormulaSetP" and \<phi> :: "'a PMLP"
  proof (rule ccontr)
    assume hboth: "\<not> (TabConsistent u u4 (insertP S \<phi>) \<or> TabConsistent u u4 (insertP S (\<not>\<^sup>d\<^sup>p \<phi>)))"
    obtain L\<^sub>1 where L\<^sub>1: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> insertP S \<phi> \<chi>" "Closed u u4 L\<^sub>1"
      using hboth unfolding TabConsistent_def by blast
    obtain L\<^sub>2 where L\<^sub>2: "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> insertP S (\<not>\<^sup>d\<^sup>p \<phi>) \<chi>" "Closed u u4 L\<^sub>2"
      using hboth unfolding TabConsistent_def by blast
    obtain \<Gamma>\<^sub>1 where \<Gamma>\<^sub>1: "\<forall>\<chi>. MemL \<chi> \<Gamma>\<^sub>1 \<longrightarrow> S \<chi>" "Closed u u4 (\<phi> # \<Gamma>\<^sub>1)"
      using closed_of_insert[OF L\<^sub>1] by blast
    obtain \<Gamma>\<^sub>2 where \<Gamma>\<^sub>2: "\<forall>\<chi>. MemL \<chi> \<Gamma>\<^sub>2 \<longrightarrow> S \<chi>" "Closed u u4 (\<not>\<^sup>d\<^sup>p \<phi> # \<Gamma>\<^sub>2)"
      using closed_of_insert[OF L\<^sub>2] by blast
    have h\<^sub>1: "Closed u u4 (\<phi> # (\<Gamma>\<^sub>1 @ \<Gamma>\<^sub>2))" by (rule Closed_mono[OF \<Gamma>\<^sub>1(2)]) auto
    have h\<^sub>2: "Closed u u4 (\<not>\<^sup>d\<^sup>p \<phi> # (\<Gamma>\<^sub>1 @ \<Gamma>\<^sub>2))" by (rule Closed_mono[OF \<Gamma>\<^sub>2(2)]) auto
    have hmem: "\<forall>\<chi>. MemL \<chi> (\<Gamma>\<^sub>1 @ \<Gamma>\<^sub>2) \<longrightarrow> S \<chi>" using \<Gamma>\<^sub>1(1) \<Gamma>\<^sub>2(1) by auto
    show False by (rule TabConsistentD[OF hS hmem cut_admissible[OF h\<^sub>1 h\<^sub>2]])
  qed
  show ?thesis by (rule IsACC.intro[OF tab_acc0]) (unfold_locales, rule sat)
qed

end
