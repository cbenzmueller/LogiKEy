(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Subformulas and finite lists\label{sec:poly_subformulas}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Subformulas.lean\<close>. The Lean module
develops the subformulas as a \<^emph>\<open>list\<close>, because the Lean development has no Mathlib and therefore
no finite sets at all; this theory follows it, and takes nothing from the set library.

Three things are developed here: the subformula list of a formula, closure of a list of formulas
under subformulas, and the list of all sublists of a list, which is how the filtration
construction of \<open>PML/Filtration.lean\<close> represents the finiteness of the filtrated model.

\<^bold>\<open>The subformula list is duplicate-free.\<close> \<open>subformulasP\<close> is built with the insert-if-absent step
\<open>insertNew\<close> and the duplicate-free union \<open>unionNew\<close>, and \<open>nodup_subformulas\<close> proves that the
result has no repetitions. This is what makes the bound of \<open>PML/Filtration.lean\<close> and
\<open>PML/FiniteModelProperty.lean\<close> a bound on the number of \<^emph>\<open>distinct\<close> subformulas, and hence a bound
on the cardinality of the set of subformulas. Lean has to declare
\<open>insertNew\<close>, \<open>unionNew\<close> and \<open>subformulas\<close> \<^theory_text>\<open>noncomputable\<close>, because over an arbitrary atom type
equality of formulas is not decidable and the insert-if-absent step therefore needs the law of
excluded middle; in Isabelle/HOL that distinction does not exist --- \<open>MemL a L\<close> is a Boolean term
and \<^theory_text>\<open>if\<close> is the classical conditional --- so the definitions are ordinary ones.

\<^bold>\<open>Duplicate-freeness is \<open>Nodup\<close>, a predicate defined here.\<close> The counterpart of Lean's
\<open>List.Nodup\<close> is defined by primitive recursion over \<open>MemL\<close> of \<open>PMLinHOL_poly_calculi\<close>. The
constant \<open>distinct\<close> of the Isabelle/HOL library is not usable here: it is defined by
\<open>distinct (x # xs) \<longleftrightarrow> x \<notin> set xs \<and> distinct xs\<close>, that is, through \<open>set\<close> and the set-membership
relation, and every lemma about it is stated in the vocabulary of the set library. The two
equations of \<open>Nodup\<close> are what Lean's proofs use of \<open>List.Nodup\<close>, namely \<open>List.nodup_nil\<close> and
\<open>List.nodup_cons\<close>.

\<^bold>\<open>Counting is done with \<open>length\<close> and \<open>nat\<close>, as in Lean.\<close> The Lean module states three results
about lengths of lists, \<open>length_powerList\<close>, \<open>length_filter_le_of_imp\<close> and \<open>length_filter_lt\<close>, and
the bound of \<open>finite_preds\<close> is \<open>2 ^ S.length\<close>; all four use Lean's \<open>Nat\<close>. The statements below are
those statements, letter for letter: \<open>length (powerList L) = 2 ^ length L\<close>,
\<open>length (filter Q\<^sub>1 L) \<le> length (filter Q\<^sub>2 L)\<close>, \<open>length (filter Q\<^sub>1 L) < length (filter Q\<^sub>2 L)\<close> and
\<open>length L \<le> 2 ^ length S\<close>, with \<open>List.length\<close> and the arithmetic of \<open>nat\<close> from the Isabelle/HOL
library. Lean's \<^verbatim>\<open>omega\<close> steps become \<^verbatim>\<open>auto\<close> and \<^verbatim>\<open>simp\<close> steps over \<open>nat\<close>, and
\<open>List.length_filter_le\<close> of the library is Lean's \<open>List.length_filter_le\<close>. The set library is not
used anywhere; it is the library of lists and of natural numbers that is.

\<open>finite_preds\<close> changes shape in one further respect. Lean enumerates the \<^emph>\<open>subtype\<close>
\<open>{T // P T}\<close> of predicates satisfying \<open>P\<close>; Isabelle/HOL has no subtypes other than those
introduced by a \<^theory_text>\<open>typedef\<close>, which cannot depend on the parameter \<open>P\<close> of a theorem. The
enumerating list is therefore a list of predicates together with the two conditions that it
contains every predicate satisfying \<open>P\<close> and that every one of its members satisfies \<open>P\<close>. The
second condition is precisely what Lean reads off the subtype, so the statement is the Lean one,
with the subtype spelt out.

The names are those of the Lean module, with the suffix \<open>P\<close> on five of them. Lean's namespace
\<open>Formula\<close> is flattened, as elsewhere in the new base layer. The five that carry the suffix:
\<open>subformulas\<close> becomes \<open>subformulasP\<close>,
\<open>SubClosed\<close> becomes \<open>SubClosedP\<close>, \<open>mem_subformulas_self\<close> becomes \<open>mem_subformulasP_self\<close> and
\<open>subformulas_trans\<close> becomes \<open>subformulasP_trans\<close>; \<open>subClosed_subformulas\<close> becomes
\<open>subClosed_subformulasP\<close>. Everything else --- \<open>insertNew\<close>, \<open>unionNew\<close>, \<open>Nodup\<close>, \<open>powerList\<close>,
\<open>neg_mem\<close>, \<open>box_mem\<close>, \<open>finite_preds\<close> and the \<open>mem_\<close>, \<open>nodup_\<close> and \<open>length_\<close> lemmas --- keeps
Lean's name. \<open>SubClosedP_intro\<close> and the four projections \<open>SubClosedP_neg\<close> to \<open>SubClosedP_box\<close> are
additions: they are the constructor and the field projections that Lean obtains from the structure
\<open>SubClosed\<close> for free. Of these, \<open>SubClosedP_intro\<close> is the single introduction rule of an
\<^theory_text>\<open>inductive\<close> declaration and therefore costs no proof; the four projections are not
provided by \<^theory_text>\<open>inductive\<close>, which gives the case rule \<open>SubClosedP.cases\<close> instead, and are
written out.

Lean's \<open>Subformulas.lean\<close> imports only \<open>PML.Deep\<close>, since list membership is part of its ambient
library. Here the counterpart \<open>MemL\<close> of \<open>List.Mem\<close> is introduced by \<open>PMLinHOL_poly_calculi\<close>, so
that theory is imported in place of \<open>PMLinHOL_poly_deep\<close>, which it extends; nothing else of it is
used. Nothing in this theory uses the set library, finiteness or cardinality.\<close>

theory PMLinHOL_poly_subformulas
  imports PMLinHOL_poly_calculi
begin

subsection\<open>Insertion and union without duplication\<close>

text\<open>\<^bold>\<open>Duplicate-freeness of a list.\<close> A list without repetitions; the counterpart of
\<open>List.Nodup\<close>, defined by primitive recursion over \<open>MemL\<close> because the constant \<open>distinct\<close> of
the Isabelle/HOL library is defined through \<open>set\<close>.\<close>

primrec Nodup :: "'b list \<Rightarrow> bool" where
    "Nodup [] = True"
  | "Nodup (x # L) = (\<not> MemL x L \<and> Nodup L)"

text\<open>\<open>insertNew a L\<close> is \<open>L\<close> with \<open>a\<close> in front unless \<open>a\<close> is a member already. Lean must declare
it \<^theory_text>\<open>noncomputable\<close>, equality on an arbitrary type not being decidable; in Isabelle/HOL the
conditional is classical and the definition is an ordinary one.\<close>

definition insertNew :: "'b \<Rightarrow> 'b list \<Rightarrow> 'b list"
  where "insertNew a L \<equiv> if MemL a L then L else a # L"

lemma insertNew_of_mem: "MemL a L \<Longrightarrow> insertNew a L = L"
  by (simp add: insertNew_def)

lemma insertNew_of_not_mem: "\<not> MemL a L \<Longrightarrow> insertNew a L = a # L"
  by (simp add: insertNew_def)

lemma mem_insertNew [simp]: "MemL b (insertNew a L) \<longleftrightarrow> (b = a \<or> MemL b L)"
  by (cases "MemL a L") (auto simp: insertNew_def)

lemma mem_insertNew_self: "MemL a (insertNew a L)"
  by simp

lemma nodup_insertNew: "Nodup L \<Longrightarrow> Nodup (insertNew a L)"
  by (cases "MemL a L") (simp_all add: insertNew_of_mem insertNew_of_not_mem)

text\<open>The union of two lists without duplication: the members of \<open>L\<^sub>2\<close>, preceded by those members of
\<open>L\<^sub>1\<close> that are not there already.\<close>

primrec unionNew :: "'b list \<Rightarrow> 'b list \<Rightarrow> 'b list" where
    "unionNew [] L\<^sub>2 = L\<^sub>2"
  | "unionNew (a # L\<^sub>1) L\<^sub>2 = insertNew a (unionNew L\<^sub>1 L\<^sub>2)"

lemma mem_unionNew [simp]: "MemL a (unionNew L\<^sub>1 L\<^sub>2) \<longleftrightarrow> (MemL a L\<^sub>1 \<or> MemL a L\<^sub>2)"
  by (induction L\<^sub>1) auto

lemma nodup_unionNew: "Nodup L\<^sub>2 \<Longrightarrow> Nodup (unionNew L\<^sub>1 L\<^sub>2)"
  by (induction L\<^sub>1) (simp_all add: nodup_insertNew)

subsection\<open>The subformulas of a formula\<close>

text\<open>The subformulas of a formula, the formula itself first and without repetitions; the
counterpart of \<open>Formula.subformulas\<close>.\<close>

primrec subformulasP :: "'a PMLP \<Rightarrow> 'a PMLP list" where
    "subformulasP (a\<^sup>d\<^sup>p) = [a\<^sup>d\<^sup>p]"
  | "subformulasP (\<not>\<^sup>d\<^sup>p \<phi>) = insertNew (\<not>\<^sup>d\<^sup>p \<phi>) (subformulasP \<phi>)"
  | "subformulasP (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) =
       insertNew (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) (unionNew (subformulasP \<phi>) (subformulasP \<psi>))"
  | "subformulasP (\<box>\<^sup>d\<^sup>p \<phi>) = insertNew (\<box>\<^sup>d\<^sup>p \<phi>) (subformulasP \<phi>)"

text\<open>Membership in the subformula list, one lemma per constructor.\<close>

lemma mem_subformulas_atom [simp]: "MemL \<chi> (subformulasP (a\<^sup>d\<^sup>p)) \<longleftrightarrow> \<chi> = a\<^sup>d\<^sup>p"
  by simp

lemma mem_subformulas_neg [simp]:
  "MemL \<chi> (subformulasP (\<not>\<^sup>d\<^sup>p \<phi>)) \<longleftrightarrow> (\<chi> = \<not>\<^sup>d\<^sup>p \<phi> \<or> MemL \<chi> (subformulasP \<phi>))"
  by simp

lemma mem_subformulas_imp [simp]:
  "MemL \<chi> (subformulasP (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<longleftrightarrow>
     (\<chi> = \<phi> \<supset>\<^sup>d\<^sup>p \<psi> \<or> MemL \<chi> (subformulasP \<phi>) \<or> MemL \<chi> (subformulasP \<psi>))"
  by simp

lemma mem_subformulas_box [simp]:
  "MemL \<chi> (subformulasP (\<box>\<^sup>d\<^sup>p \<phi>)) \<longleftrightarrow> (\<chi> = \<box>\<^sup>d\<^sup>p \<phi> \<or> MemL \<chi> (subformulasP \<phi>))"
  by simp

text\<open>A formula is a subformula of itself.\<close>
lemma mem_subformulasP_self: "MemL \<phi> (subformulasP \<phi>)"
  by (induction \<phi>) simp_all

text\<open>The subformula list has no duplicates, so the number of its members is the number of
\<^emph>\<open>distinct\<close> subformulas.\<close>
theorem nodup_subformulas: "Nodup (subformulasP \<phi>)"
  by (induction \<phi>) (simp_all add: nodup_insertNew nodup_unionNew)

text\<open>A subformula of a subformula is a subformula.\<close>
lemma subformulasP_trans: assumes "MemL \<chi> (subformulasP \<psi>)" and "MemL \<psi> (subformulasP \<phi>)" shows
    "MemL \<chi> (subformulasP \<phi>)"
  using assms by (induction \<phi>) auto

subsection\<open>Closure under subformulas\<close>

text\<open>A list of formulas closed under subformulas; the counterpart of the structure
\<open>Formula.SubClosed\<close>, whose four fields are the four premises of the single introduction rule.
The predicate is given by \<^theory_text>\<open>inductive\<close>, which is the Isabelle/HOL idiom for a predicate
axiomatised by closure conditions: the introduction rule \<open>SubClosedP_intro\<close> --- the counterpart of
Lean's structure instance notation --- and the case rule \<open>SubClosedP.cases\<close> come with the
declaration, and \<^theory_text>\<open>inductive_simps\<close> turns the conjunction of the four conditions into the
rewrite rule \<open>SubClosedP_iff\<close>, which is what the earlier \<^theory_text>\<open>definition\<close> provided as
\<open>SubClosedP_def\<close>.\<close>

inductive SubClosedP :: "'a PMLP list \<Rightarrow> bool" where
  SubClosedP_intro: "\<lbrakk>\<And>\<phi>. MemL (\<not>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S;
     \<And>\<phi> \<psi>. MemL (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) S \<Longrightarrow> MemL \<phi> S;
     \<And>\<phi> \<psi>. MemL (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) S \<Longrightarrow> MemL \<psi> S;
     \<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S\<rbrakk> \<Longrightarrow> SubClosedP S"

inductive_simps SubClosedP_iff: "SubClosedP S"

text\<open>The four field projections. \<^theory_text>\<open>inductive\<close> provides the case rule, but not the four
instantiated eliminations the proofs below chain forwards; those are still stated by hand, now off
\<open>SubClosedP_iff\<close> instead of off a defining equation.\<close>

lemma SubClosedP_neg: assumes "SubClosedP S" and "MemL (\<not>\<^sup>d\<^sup>p \<phi>) S" shows "MemL \<phi> S"
  using assms unfolding SubClosedP_iff by blast

lemma SubClosedP_imp_left: assumes "SubClosedP S" and "MemL (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) S" shows "MemL \<phi> S"
  using assms unfolding SubClosedP_iff by blast

lemma SubClosedP_imp_right: assumes "SubClosedP S" and "MemL (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) S" shows "MemL \<psi> S"
  using assms unfolding SubClosedP_iff by blast

lemma SubClosedP_box: assumes "SubClosedP S" and "MemL (\<box>\<^sup>d\<^sup>p \<phi>) S" shows "MemL \<phi> S"
  using assms unfolding SubClosedP_iff by blast

text\<open>The immediate subformulas of a member of a subformula list are members too.\<close>

lemma neg_mem: assumes "MemL (\<not>\<^sup>d\<^sup>p \<psi>) (subformulasP \<phi>)" shows "MemL \<psi> (subformulasP \<phi>)"
  by (rule subformulasP_trans[OF _ assms]) (simp add: mem_subformulasP_self)

lemma imp_mem_left: assumes "MemL (\<psi> \<supset>\<^sup>d\<^sup>p \<theta>) (subformulasP \<phi>)" shows "MemL \<psi> (subformulasP \<phi>)"
  by (rule subformulasP_trans[OF _ assms]) (simp add: mem_subformulasP_self)

lemma imp_mem_right: assumes "MemL (\<psi> \<supset>\<^sup>d\<^sup>p \<theta>) (subformulasP \<phi>)" shows "MemL \<theta> (subformulasP \<phi>)"
  by (rule subformulasP_trans[OF _ assms]) (simp add: mem_subformulasP_self)

lemma box_mem: assumes "MemL (\<box>\<^sup>d\<^sup>p \<psi>) (subformulasP \<phi>)" shows "MemL \<psi> (subformulasP \<phi>)"
  by (rule subformulasP_trans[OF _ assms]) (simp add: mem_subformulasP_self)

text\<open>The subformulas of a formula are closed under subformulas.\<close>
theorem subClosed_subformulasP: "SubClosedP (subformulasP \<phi>)"
  by (rule SubClosedP_intro) (blast intro: neg_mem imp_mem_left imp_mem_right box_mem)+

subsection\<open>Finite types and sublists\<close>

text\<open>A type is finite when some list contains all its elements. Since the type does not occur in
the type of the statement, it is supplied as a type argument, as in \<open>ValidP\<close> of
\<open>PMLinHOL_poly_deep\<close>.\<close>

text\<open>All sublists of a list, as a list.\<close>

primrec powerList :: "'b list \<Rightarrow> 'b list list" where
    "powerList [] = [[]]"
  | "powerList (a # L) = map ((#) a) (powerList L) @ powerList L"

text\<open>\<open>powerList L\<close> has \<open>2 ^ n\<close> members, where \<open>n\<close> is the length of \<open>L\<close>.\<close>

theorem length_powerList: "length (powerList L) = 2 ^ length L"
  by (induction L) simp_all

text\<open>Every filter of a list is one of its sublists.\<close>

theorem filter_mem_powerList: "MemL (filter Q L) (powerList L)"
  by (induction L) (auto simp: MemL_map)

text\<open>A filter by a weaker predicate is at least as long.\<close>

theorem length_filter_le_of_imp: assumes "\<forall>a. MemL a L \<longrightarrow> Q\<^sub>1 a \<longrightarrow> Q\<^sub>2 a" shows "length (filter Q\<^sub>1 L)
    \<le> length (filter Q\<^sub>2 L)"
  using assms by (induction L) auto

text\<open>A filter by a strictly weaker predicate is strictly longer.\<close>

theorem length_filter_lt: assumes "\<forall>a. MemL a L \<longrightarrow> Q\<^sub>1 a \<longrightarrow> Q\<^sub>2 a" and "\<exists>a. MemL a L \<and> Q\<^sub>2 a \<and> \<not> Q\<^sub>1
    a" shows "length (filter Q\<^sub>1 L) < length (filter Q\<^sub>2 L)"
  using assms by (induction L) (auto simp: le_imp_less_Suc length_filter_le_of_imp)

text\<open>A type of predicates that all hold only on members of a list \<open>S\<close> is enumerated by a list of
at most \<open>2 ^ n\<close> predicates, where \<open>n\<close> is the length of \<open>S\<close>: the sublists of \<open>S\<close> filtered by \<open>P\<close>.
Lean enumerates the subtype \<open>{T // P T}\<close>; here the list has the two conditions that spell it out.\<close>

theorem finite_preds: fixes S :: "'b list" and P :: "('b \<Rightarrow> bool) \<Rightarrow> bool" assumes "\<forall>T. P T \<longrightarrow> (\<forall>a. T a
    \<longrightarrow> MemL a S)" shows "\<exists>L. (\<forall>T. P T \<longrightarrow> MemL T L) \<and> (\<forall>T. MemL T L \<longrightarrow> P T) \<and> length L \<le> 2 ^ length S"
proof -
  define ofList :: "'b list \<Rightarrow> ('b \<Rightarrow> bool)" where "ofList = (\<lambda>M a. MemL a M)"
  define Good :: "'b list \<Rightarrow> bool" where "Good = (\<lambda>M. P (ofList M))"
  define L :: "('b \<Rightarrow> bool) list" where "L = map ofList (filter Good (powerList S))"
  have eq: "\<And>T. P T \<Longrightarrow> ofList (filter T S) = T"
    using assms unfolding ofList_def by auto
  have complete: "\<forall>T. P T \<longrightarrow> MemL T L"
  by (metis Good_def L_def MemL_filter MemL_map eq filter_mem_powerList)
  have sound: "\<forall>T. MemL T L \<longrightarrow> P T"
    unfolding L_def Good_def by (auto simp: MemL_map)
  have bound: "length L \<le> 2 ^ length S"
    unfolding L_def using length_filter_le[of Good "powerList S"] length_powerList[of S] by simp
  show ?thesis using complete sound bound by blast
qed


end
