(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Completeness of the deep Hilbert calculi\label{sec:poly_completeness}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Completeness.lean\<close>.

The consistent sets of the Hilbert calculus axiomatized by \<open>Ax\<close> form an abstract consistency class
for \<open>Ax\<close> (the analogue of Lemma 7.5 of Benzmüller, Brown and Kohlhase \<^cite>\<open>benzHOL\<close>). Model
existence then yields completeness: a formula valid on a frame class containing the canonical
relation is derivable. For each logic of the modal cube the canonical relation has the
corresponding frame property, so validity on that frame class implies derivability.

Four forms are proved, as in the Lean module: weak completeness for theorems, strong completeness
for global consequence (matching \<open>soundness\<close> of \<open>PMLinHOL_poly_soundness\<close>), strong completeness for
local consequence, and the proof-theoretic consequence that the two presentations of S5 have the
same theorems.

\<^bold>\<open>The encoding.\<close> Everything here inherits the encoding fixed by \<open>PMLinHOL_poly_calculi\<close>, whose
header states it and gives its reason. In particular the hypothesis lists of local consequence are
lists and the finite-character condition quantifies over them, and a class of formula sets is a
predicate on predicates, so the predicate \<open>ConsistentP Ax\<close> is handed to the abstract-consistency
machinery directly, as Lean hands \<open>Consistent Ax\<close> to it; what the proofs below use of it is the
symmetric pair \<open>ConsistentP_def\<close> and \<open>InconsistentP_def\<close>.

\<^bold>\<open>The accessibility relation and the valuation are parameters.\<close> The AFP entry fixes the constants
\<open>R :: \<R>\<close> and \<open>V :: \<V>\<close>. Here, as in Lean, the relation and the valuation are arguments of the
semantics, written \<open>\<rho>\<close> and \<open>\<nu>\<close> following \<open>PMLinHOL_poly_semantics\<close>; the statements below quantify
over them as ordinary bound variables, and no constant of that kind is declared.

\<^bold>\<open>Names.\<close> Those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> on
\<open>InconsistentP\<close> and \<open>ConsistentP\<close>. Lean's \<open>Canon Ax\<close> and \<open>CanonHyps Ax \<Gamma>\<close> are \<^emph>\<open>type\<close> abbreviations
for the subtype of maximal members; here the worlds are the formula predicates themselves and the
admitted ones are cut out by the universe predicate \<open>CanonWorld\<close> of \<open>PMLinHOL_poly_model_existence\<close>,
so both unfold to the single type synonym \<open>'a Canon\<close>, and the universe predicate that distinguishes
them, \<open>CanonWorld (ConsistentP Ax)\<close> or \<open>CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))\<close>, is written out where
it is used. The theorem names \<open>consistent_acc\<close>, \<open>neg_of_inconsistent_insert\<close>,
\<open>completeness_of_class\<close> and the rest are Lean's verbatim, as the fact names of
\<open>PMLinHOL_poly_soundness\<close> are. The single exception is \<open>extractP\<close>, whose Lean name \<open>extract\<close> is a
reserved outer-syntax keyword of Isabelle/HOL and therefore cannot name a fact at all.

\<^bold>\<open>Validity over an arbitrary world type.\<close> Isabelle/HOL cannot quantify over types inside a
formula, so the Lean statements \<open>K_iff\<close>, \<open>KT_iff\<close>, \<open>\<dots>\<close>, whose right-hand side is
\<open>\<forall> World : Type v, Valid World \<phi>\<close>, are stated here at the canonical world type \<open>'a Canon\<close>, which
is the instance that completeness needs; validity at every world type implies validity there, so
nothing is lost.

\<^bold>\<open>The atom type.\<close> The Lindenbaum lemma of \<open>PMLinHOL_poly_abstract_consistency\<close> is proved by an
internal Zorn argument and needs no countability assumption, so every theorem of this theory holds
over an arbitrary atom type. The Lean module is the same way, for the same reason.

The proofs below are left to the automation wherever it closes the goal: the fields of
\<open>consistent_acc\<close> are \<open>metis\<close> calls over the four inconsistency lemmas that precede it where a
witness list need not be built, and the completeness theorems are closed by automation over model
existence and \<open>canonEval_full_iff\<close>. What
cannot be left to a search is the \<^emph>\<open>instance\<close> argument: every locale fact is applied to
\<open>consistent_acc\<close> explicitly, as Lean passes \<open>consistent_acc\<close> explicitly: the class argument of
\<open>IsACC\<close> is a predicate, so resolving a locale fact against an unknown class is a higher-order
step, and the search either diverges or is rejected for having several unifiers.\<close>

theory PMLinHOL_poly_completeness
  imports PMLinHOL_poly_hilbert_lemmas PMLinHOL_poly_model_existence
begin

subsection\<open>Consistent sets\<close>

text\<open>A set is inconsistent when a finite list of its members locally derives some formula together
with its negation; the counterpart of \<open>PML.Deep.Completeness.Inconsistent\<close>.\<close>

definition InconsistentP :: "'a Schema \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool" where
  "InconsistentP Ax S \<equiv> \<exists>L \<phi>. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>)
                              \<and> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>) \<and> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<phi>))"

text\<open>Consistency; the counterpart of \<open>PML.Deep.Completeness.Consistent\<close>. This predicate is
precisely what the abstract-consistency machinery of \<open>PMLinHOL_poly_abstract_consistency\<close> takes as
its class \<open>\<C>\<close>, with nothing in between.\<close>

definition ConsistentP :: "'a Schema \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool" where
  "ConsistentP Ax S \<equiv> \<not> InconsistentP Ax S"

text\<open>Two lists of members witnessing a formula and its negation make the set inconsistent.\<close>

lemma inconsistent_of_lists: assumes h\<^sub>1: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> S \<chi>" and h\<^sub>2: "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> S \<chi>" and
    d\<^sub>1: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L\<^sub>1 \<phi>" and d\<^sub>2: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L\<^sub>2 (\<not>\<^sup>d\<^sup>p \<phi>)" shows "InconsistentP Ax
    S"
  unfolding InconsistentP_def 
proof (intro exI conjI)
  show "\<forall>\<chi>. MemL \<chi> (L\<^sub>1 @ L\<^sub>2) \<longrightarrow> S \<chi>" using h\<^sub>1 h\<^sub>2 by auto
  show "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (L\<^sub>1 @ L\<^sub>2) \<phi>" by (rule impListP_mono[OF _ d\<^sub>1]) simp
  show "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (L\<^sub>1 @ L\<^sub>2) (\<not>\<^sup>d\<^sup>p \<phi>)" by (rule impListP_mono[OF _ d\<^sub>2]) simp
qed

text\<open>The special case in which the negation of the locally derived formula already belongs to the
set. Lean has no separate lemma for it and inlines the pattern, with \<open>L\<^sub>2 := [neg \<phi>]\<close> and
\<open>impList_hyp\<close>, at each of its uses; here it is factored out as
\<open>inconsistent_of_mem_neg\<close>, which the four uses below share.\<close>

lemma inconsistent_of_mem_neg: assumes hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>" and d: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>" and n:
    "S (\<not>\<^sup>d\<^sup>p \<phi>)" shows "InconsistentP Ax S"
  by (smt (verit, del_insts) InconsistentP_def MemL.simps(2) d h1 hL impListP_apply impListP_cons
      impListP_hyp n)

text\<open>Discharging an adjoined hypothesis: a list of members of \<open>insertP S \<phi>\<close> can be replaced by a
list of members of \<open>S\<close>, at the price of an antecedent \<open>\<phi>\<close>. The counterpart of \<open>extract\<close>; the
replacement list is \<open>filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L\<close>, as in Lean.\<close>

lemma extractP: assumes hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>" and h: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<gamma>" shows "\<exists>L'.
    (\<forall>\<chi>. MemL \<chi> L' \<longrightarrow> S \<chi>) \<and> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L' (\<phi> \<supset>\<^sup>d\<^sup>p \<gamma>))"
proof (intro exI conjI)
  show "\<forall>\<chi>. MemL \<chi> (filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L) \<longrightarrow> S \<chi>" using hL by auto
  have "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (\<phi> # filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L) \<gamma>"
    by (rule impListP_mono[OF _ h]) auto
  then show "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L) (\<phi> \<supset>\<^sup>d\<^sup>p \<gamma>)" by simp
qed

text\<open>If adjoining \<open>\<phi>\<close> makes \<open>S\<close> inconsistent, then \<open>S\<close> locally derives \<open>\<not>\<phi>\<close>.\<close>

lemma neg_of_inconsistent_insert: assumes h: "InconsistentP Ax (insertP S \<phi>)" shows "\<exists>L. (\<forall>\<chi>. MemL \<chi>
    L \<longrightarrow> S \<chi>) \<and> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<phi>))"
proof -
  obtain L \<psi> where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>"
      "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<psi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<psi>)"
    using h unfolding InconsistentP_def by blast
  obtain L\<^sub>1 where L1: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L\<^sub>1 (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)"
    using extractP[OF L(1) L(2)] by blast
  obtain L\<^sub>2 where L2: "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L\<^sub>2 (\<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<psi>)"
    using extractP[OF L(1) L(3)] by blast
  have e\<^sub>1: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (L\<^sub>1 @ L\<^sub>2) (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)"
    by (rule impListP_mono[OF _ L1(2)]) simp
  have e\<^sub>2: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (L\<^sub>1 @ L\<^sub>2) (\<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<psi>)"
    by (rule impListP_mono[OF _ L2(2)]) simp
  have m: "\<forall>\<chi>. MemL \<chi> (L\<^sub>1 @ L\<^sub>2) \<longrightarrow> S \<chi>" using L1(1) L2(1) by auto
  show ?thesis using impListP_mp[OF impListP_apply[OF reductio e\<^sub>1] e\<^sub>2] m by blast
qed

text\<open>If adjoining \<open>\<not>\<phi>\<close> makes \<open>S\<close> inconsistent, then \<open>S\<close> locally derives \<open>\<phi>\<close>; the counterpart of
\<open>pos_of_inconsistent_insert_neg\<close>.\<close>

lemma pos_of_inconsistent_insert_neg: assumes h: "InconsistentP Ax (insertP S (\<not>\<^sup>d\<^sup>p \<phi>))" shows "\<exists>L.
    (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<and> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>)"
  using neg_of_inconsistent_insert[OF h] impListP_apply[OF dne] by blast

subsection\<open>Consistency is an abstract consistency class (BBK Lemma 7.5)\<close>

text\<open>The consistent sets of \<open>Ax\<close> form an abstract consistency class for \<open>Ax\<close>. Lean builds the
structure instance \<open>IsACC Ax (Consistent Ax)\<close> field by field; here the nine fields are the nine
goals left by \<^theory_text>\<open>unfold_locales\<close>, in the order
\<open>subset\<close>, \<open>compact\<close>, \<open>atom\<close>, \<open>negneg\<close>, \<open>imp\<close>, \<open>negimp\<close>, \<open>box\<close>, \<open>ax\<close>, \<open>sat\<close> of
\<open>PMLinHOL_poly_abstract_consistency\<close>.\<close>

theorem consistent_acc: "IsACC Ax (ConsistentP Ax)" 
proof (unfold_locales, goal_cases subset compact atom negneg imp negimp box ax sat)
  \<comment>\<open>\<open>subset\<close>: consistency is inherited by subsets.\<close>
  case (subset S T)
  then show ?case unfolding ConsistentP_def InconsistentP_def SubsetP_def by blast
next
  \<comment>\<open>\<open>compact\<close>: finite character, over lists of members.\<close>
  case (compact S)
  then show ?case unfolding ConsistentP_def InconsistentP_def by fastforce
next
  \<comment>\<open>\<open>atom\<close>: no consistent set contains an atom together with its negation; \<open>metis\<close> finds
  the one-element list through \<open>MemL_cons_self\<close> and \<open>MemL_filter\<close>.\<close>
  case (atom S a)
  show ?case
  by (metis ConsistentP_def MemL_cons_self MemL_filter atom impListP_hyp inconsistent_of_mem_neg)
next
  \<comment>\<open>\<open>negneg\<close>.\<close>
  case (negneg S \<phi>)
  then show ?case
    by (metis ConsistentP_def inconsistent_of_mem_neg neg_of_inconsistent_insert)
next
  \<comment>\<open>\<open>imp\<close>. The one field where the list that witnesses inconsistency has to be built by
  hand: it is \<open>(\<phi> \<supset> \<psi>) # L\<^sub>1\<close>, and no search invents it.\<close>
  case (imp S \<phi> \<psi>)
  show ?case
  proof (rule ccontr)
    assume "\<not> (ConsistentP Ax (insertP S (\<not>\<^sup>d\<^sup>p \<phi>)) \<or> ConsistentP Ax (insertP S \<psi>))"
    then obtain L\<^sub>1 L\<^sub>2 where L: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L\<^sub>1 \<phi>"
        "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L\<^sub>2 (\<not>\<^sup>d\<^sup>p \<psi>)"
      using pos_of_inconsistent_insert_neg neg_of_inconsistent_insert
      unfolding ConsistentP_def by blast
    have "InconsistentP Ax S"
    proof (rule inconsistent_of_lists[where L\<^sub>1 = "(\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # L\<^sub>1", OF _ L(3) _ L(4)])
      show "\<forall>\<chi>. MemL \<chi> ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # L\<^sub>1) \<longrightarrow> S \<chi>" using imp(2) L(1) by auto
      show "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) # L\<^sub>1) \<psi>"
        using impListP_apply[OF imp_app L(2)] by simp
    qed
    then show False using imp(1) unfolding ConsistentP_def by blast
  qed
next
  \<comment>\<open>\<open>negimp\<close>. Here the two lists come from \<open>neg_of_inconsistent_insert\<close> and \<open>extractP\<close>,
  but their existential statements turn \<open>metis\<close> into a search that does not come back.\<close>
  case (negimp S \<phi> \<psi>)
  show ?case
    unfolding ConsistentP_def
  proof (rule notI)
    assume "InconsistentP Ax (insertP (insertP S \<phi>) (\<not>\<^sup>d\<^sup>p \<psi>))"
    then obtain L where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertP S \<phi> \<chi>"
        "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>))"
      using neg_of_inconsistent_insert by blast
    obtain L' where L': "\<forall>\<chi>. MemL \<chi> L' \<longrightarrow> S \<chi>"
        "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L' (\<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>))"
      using extractP[OF L(1) L(2)] by blast
    have "InconsistentP Ax S"
      by (rule inconsistent_of_mem_neg[OF L'(1)
            impListP_imp_trans[OF L'(2) impListP_of_theorem[OF dne]]])
         (use negimp in simp)
    then show False using negimp unfolding ConsistentP_def by blast
  qed
next
  \<comment>\<open>\<open>box\<close>: Fitting's K condition. The witness list \<open>map BoxP L\<close> is written down for the
  same reason.\<close>
  case (box S \<phi>)
  show ?case
    unfolding ConsistentP_def
  proof (rule notI)
    assume "InconsistentP Ax (insertP (boxProjP S) (\<not>\<^sup>d\<^sup>p \<phi>))"
    then obtain L where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> boxProjP S \<chi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>"
      using pos_of_inconsistent_insert_neg by blast
    have "InconsistentP Ax S"
      by (rule inconsistent_of_mem_neg[where L = "map BoxP L", OF _ impListP_box[OF L(2)]])
         (use L(1) box in \<open>auto simp: MemL_map\<close>)
    then show False using box unfolding ConsistentP_def by blast
  qed
next
  \<comment>\<open>\<open>ax\<close>: the chosen schemata may be adjoined.\<close>
  case (ax S \<phi>)
  then show ?case
    by (metis ConsistentP_def DerivP.ax impListP_of_theorem inconsistent_of_lists
        neg_of_inconsistent_insert)
next
  \<comment>\<open>\<open>sat\<close>: saturation, which is the cut rule. \<open>metis\<close> does close this field, but takes
  three seconds over it, which is more than the whole theory costs otherwise.\<close>
  case (sat S \<phi>)
  show ?case
  by (metis ConsistentP_def inconsistent_of_lists neg_of_inconsistent_insert sat)
qed

text\<open>An underivable formula has a consistent negation.\<close>

lemma consistent_single_neg: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>)" shows "ConsistentP Ax (singleP (\<not>\<^sup>d\<^sup>p \<phi>))"
  unfolding ConsistentP_def
proof (rule notI)
  assume "InconsistentP Ax (singleP (\<not>\<^sup>d\<^sup>p \<phi>))"
  then obtain L \<psi> where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> singleP (\<not>\<^sup>d\<^sup>p \<phi>) \<chi>"
      "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<psi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<psi>)"
    unfolding InconsistentP_def by blast
  have sub: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> [\<not>\<^sup>d\<^sup>p \<phi>]" using L(1) by auto
  have e\<^sub>1: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<not>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<psi>" using impListP_mono[OF sub L(2)] by simp
  have e\<^sub>2: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<not>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<psi>" using impListP_mono[OF sub L(3)] by simp
  show False using h mp[OF mp[OF reductio e\<^sub>1] e\<^sub>2] mp[OF dne] by blast
qed

subsection\<open>Weak completeness\<close>

text\<open>The canonical world type of the logic \<open>Ax\<close>; the counterpart of \<open>Canon\<close>. In Lean this is the
subtype \<open>CanonWorld (Consistent Ax)\<close> of the maximal members and therefore depends on \<open>Ax\<close>; here the
worlds are the formula predicates themselves and the admitted ones are cut out by the universe
predicate \<open>CanonWorld (ConsistentP Ax)\<close>, so the type does not. Lean's \<open>CanonHyps Ax \<Gamma>\<close> is the same
type synonym, with the universe predicate \<open>CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))\<close>.\<close>

type_synonym 'a Canon = "'a FormulaSetP"

subsubsection\<open>The canonical relations of the logics\<close>

text\<open>Each lemma takes an inclusion of the schemata of a logic in \<open>Ax\<close>, so that it applies to the
logic itself and to its extension by global hypotheses. The frame-condition lemmas of
\<open>PMLinHOL_poly_model_existence\<close> are applied to \<open>consistent_acc\<close> explicitly, as Lean passes it as
the instance argument.\<close>

lemma canon_KT: assumes h: "\<forall>\<chi>. KTP \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax))"
  using h by (intro IsACC0.canonRP_reflexive[OF IsACC.axioms(1)[OF consistent_acc]])
    (simp add: KTP_def)

lemma canon_KB: assumes h: "\<forall>\<chi>. KBP \<chi> \<longrightarrow> Ax \<chi>" shows "Symmetric (canonRP (ConsistentP Ax))"
  using h by (intro IsACC.canonRP_symmetric[OF consistent_acc]) (simp add: KBP_def)

lemma canon_K4: assumes h: "\<forall>\<chi>. K4P \<chi> \<longrightarrow> Ax \<chi>" shows "Transitive (canonRP (ConsistentP Ax))"
  using h by (intro IsACC0.canonRP_transitive[OF IsACC.axioms(1)[OF consistent_acc]])
    (simp add: K4P_def)

lemma canon_KTB: assumes h: "\<forall>\<chi>. KTBP \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    Symmetric (canonRP (ConsistentP Ax))"
  using h canon_KT canon_KB by (auto simp: KTP_def KBP_def KTBP_def)

lemma canon_KB4: assumes h: "\<forall>\<chi>. KB4P \<chi> \<longrightarrow> Ax \<chi>" shows "Symmetric (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax))"
  using h canon_KB canon_K4 by (auto simp: KBP_def K4P_def KB4P_def)

lemma canon_S4: assumes h: "\<forall>\<chi>. S4P \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax))"
  using h canon_KT canon_K4 by (auto simp: KTP_def K4P_def S4P_def)

lemma canon_S5: assumes h: "\<forall>\<chi>. S5P \<chi> \<longrightarrow> Ax \<chi>" shows "EquivalenceFrame (canonRP (ConsistentP Ax))"
  using h by (intro IsACC.canonRP_equivalence[OF consistent_acc]) (auto simp: S5P_def)

lemma canon_KTB4: assumes h: "\<forall>\<chi>. KTB4P \<chi> \<longrightarrow> Ax \<chi>" shows "EquivalenceFrame (canonRP (ConsistentP
    Ax))"
  unfolding EquivalenceFrame_def
by (metis h canon_KT canon_KB canon_K4 canon_KTB K4_sub_KB4 KB4_sub_KTB4 KTB_sub_KTB4)

subsubsection\<open>Completeness on the canonical frame\<close>

text\<open>Completeness, full-universe form: a formula true at every world of every full-carrier model
over a frame class containing the canonical relation is derivable. The Lean statement is already a
full-universe one because its worlds are a subtype, and the passage to the bounded canonical
universe is \<open>canonEval_full_iff\<close>.\<close>

theorem completeness_full_of_class: fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" assumes hCls: "Cls
    (canonRP (ConsistentP Ax))" and hvalid: "\<And>\<rho> \<nu> w. Cls \<rho> \<Longrightarrow> \<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>" shows
    "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (metis CanonWorld_def IsACC.model_existence canonEval_full_iff consistent_acc
      consistent_single_neg evalP.simps(2) hCls hvalid singleP_apply)

text\<open>Completeness on the canonical frame: a formula valid on every model over a class of relations
containing the canonical relation is derivable.\<close>

theorem completeness_of_class: fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" assumes hCls: "Cls (canonRP
    (ConsistentP Ax))" and hvalid: "ValidOnClass Cls \<phi>" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (metis ValidOnClass_def completeness_full_of_class fullUniverse_apply hCls hvalid)

text\<open>Weak completeness of K against the full universe of the canonical world type; the counterpart
of \<open>K_complete_full\<close>.\<close>

theorem K_complete_full: assumes h: "\<Turnstile>\<^sup>d\<^sup>p\<^sup>f\<^bsub>TYPE('a Canon)\<^esub> (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  using h by (intro completeness_full_of_class[where Cls = "\<lambda>_. True"]) (simp_all add: ValidFullP_def)

theorem K_complete: assumes h: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  by (metis completeness_of_class h valid_iff_validOnClass_true)

text\<open>The semantic shortcut for Hilbert theorems: a formula valid at the canonical world type is
derivable in every logic, because it is derivable in K. Lean's hypothesis is validity at every
world type.\<close>

theorem thm_of_valid: assumes h: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (rule weaken_logic[OF K_complete[OF h] K_sub])

text\<open>Weak completeness of the eight logics above K.\<close>

theorem KT_complete: assumes h: "ValidOnClass (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a
    PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
by (metis h canon_KT completeness_of_class)

theorem KB_complete: assumes h: "ValidOnClass (Symmetric :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a
    PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<phi>"
  by (metis h canon_KB completeness_of_class)

theorem K4_complete: assumes h: "ValidOnClass (Transitive :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a
    PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>"
  using canon_K4 completeness_of_class h by auto


theorem KTB_complete: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Symmetric \<rho>)
    (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>"
  using h by (metis (lifting) canon_KTB completeness_of_class)


theorem KB4_complete: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>)
    (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>"
by (metis (lifting) canon_KB4 completeness_of_class h)

theorem S4_complete: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>)
    (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
by (metis (no_types, lifting) canon_S4 completeness_of_class h)

theorem S5_complete: assumes h: "ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> ::
    'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
  using canon_S5 completeness_of_class h by auto

theorem KTB4_complete: assumes h: "ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) (\<phi>
    :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi>"
by (metis h completeness_of_class canon_KTB4 canon_K4)

text\<open>Completeness for classes of bounded frames. The canonical model is evaluated on the full
universe here, so only the restriction of the class to the full universe matters.\<close>

theorem completeness_of_frames: fixes Cls :: "('a Canon) FrameClass" assumes hCls: "Cls fullUniverse
    (canonRP (ConsistentP Ax))" and hvalid: "ValidOnFrames Cls \<phi>" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (metis ValidOnFrames_def completeness_full_of_class fullUniverse_apply hCls hvalid)

subsection\<open>Soundness and completeness combined\<close>

text\<open>A formula is a theorem of K exactly when it is valid at the canonical world type, and
correspondingly for the eight logics above K. Lean's right-hand side quantifies over all world
types; see the header.\<close>

theorem K_iff: "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> \<phi>)"
  using K_valid K_complete by blast

theorem KT_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  using KT_valid KT_complete by blast

theorem KB_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (Symmetric :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  using KB_valid KB_complete by blast

theorem K4_iff:
  "(\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (Transitive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  using K4_valid K4_complete by blast

theorem KTB_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Symmetric \<rho>) \<phi>"
  using KTB_valid KTB_complete by blast

theorem KB4_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  using KB4_valid KB4_complete by blast

theorem S4_iff:
  "(\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>) \<phi>"
  using S4_valid S4_complete by blast

theorem S5_iff:
  "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  using S5_valid S5_complete by blast

theorem KTB4_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  using KTB4_valid KTB4_complete by blast

text\<open>The two presentations of S5 have the same theorems; obtained semantically, since both are
sound and complete for the equivalence frames.\<close>

theorem S5_iff_KTB4: "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi>)"
  using S5_iff KTB4_iff by blast

subsection\<open>Strong completeness for global consequence\<close>

text\<open>Global hypotheses behave exactly like additional axiom schemata.\<close>

theorem deriv_iff_deriv_union: "(\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>Ax \<squnion>\<^sup>p \<Gamma>\<^esub> \<phi>)"
proof
  assume "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  then show "\<turnstile>\<^sup>p\<^bsub>Ax \<squnion>\<^sup>p \<Gamma>\<^esub> \<phi>"
    by (induction rule: DerivP.induct) (auto intro: DerivP.intros)
next
  assume "\<turnstile>\<^sup>p\<^bsub>Ax \<squnion>\<^sup>p \<Gamma>\<^esub> \<phi>"
  then show "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
    by (induction rule: DerivP.induct) (auto intro: DerivP.intros)
qed

text\<open>In the canonical model of \<open>Ax \<squnion>\<^sup>p \<Gamma>\<close>, every hypothesis is globally true. Lean states
it for the full universe; here the universe is the predicate
\<open>CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))\<close>, which is what \<open>canonEval\<close> uses.\<close>

lemma hyps_globalTrue: assumes h\<gamma>: "\<Gamma> \<gamma>" shows "GlobalTrueP (CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>)))
    (canonRP (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))) canonVP \<gamma>"
  unfolding GlobalTrueP_def
by (metis consistent_acc CanonWorld_def h\<gamma> SchemaUnion_def IsACC.mem_iff_canonEval IsACC.Maximal_ax)

text\<open>Strong completeness for classes of bounded frames; the version for classes of relations below
is
its instance at the class that ignores the universe.\<close>

theorem strong_completeness_of_frames: fixes Cls :: "('a Canon) FrameClass" assumes hCls: "Cls
    (CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))) (canonRP (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>)))" and h: "\<And>W \<rho> \<nu>. Cls W
    \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> \<phi>" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
proof (subst deriv_iff_deriv_union, rule ccontr)
  assume hno: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax \<squnion>\<^sup>p \<Gamma>\<^esub> \<phi>)"
  obtain H where H: "CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>)) H"
      "\<forall>\<psi>. singleP (\<not>\<^sup>d\<^sup>p \<phi>) \<psi> \<longrightarrow> canonEval (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>)) H \<psi>"
    using IsACC.model_existence[OF consistent_acc consistent_single_neg[OF hno]] by blast
  have g: "GlobalTrueP (CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>)))
             (canonRP (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))) canonVP \<phi>"
    by (rule h[OF hCls]) (use hyps_globalTrue in blast)
  show False using H(1,2) g unfolding GlobalTrueP_def by simp
qed

text\<open>Strong completeness: if \<open>\<phi>\<close> is globally true in every model over a class of relations
containing the canonical relation in which all hypotheses are globally true, then \<open>\<phi>\<close> is derivable
from the hypotheses.\<close>

theorem strong_completeness_of_class: fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" assumes hCls: "Cls
    (canonRP (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>)))" and h: "\<And>W \<rho> \<nu>. Cls \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<phi>" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (rule strong_completeness_of_frames[where Cls = "\<lambda>W \<rho>. Cls \<rho>", OF hCls]) (rule h)

text\<open>Strong completeness of the nine logics. Each canonical frame condition is established for the
logic extended by \<open>\<Gamma>\<close>, which is why the \<open>canon_\<close>\<open>\<dots>\<close> lemmas above take an inclusion of
schemata.\<close>

theorem K_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu>
    \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  by (simp add: h strong_completeness_of_class)

theorem KT_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "Reflexive :: ('a Canon) Relation \<Rightarrow> bool"],
      (rule canon_KT, simp), rule h)

theorem KB_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Symmetric \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "Symmetric :: ('a Canon) Relation \<Rightarrow> bool"],
      (rule canon_KB, simp), rule h)

theorem K4_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Transitive \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "Transitive :: ('a Canon) Relation \<Rightarrow> bool"],
      (rule canon_K4, simp), rule h)

theorem KTB_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<and> Symmetric \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Symmetric \<rho>"],
      (rule canon_KTB, simp), rule h)

theorem KB4_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Symmetric \<rho> \<and> Transitive \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>"],
      (rule canon_KB4, simp), rule h)

theorem S4_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<and> Transitive \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>"],
      (rule canon_S4, simp), rule h)

theorem S5_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. EquivalenceFrame \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma>
    \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool"],
      (rule canon_S5, simp), rule h)

theorem KTB4_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. EquivalenceFrame \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma>
    \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi>"
  by (rule strong_completeness_of_class
        [where Cls = "EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool"],
      (rule canon_KTB4, simp), rule h)

subsection\<open>Strong completeness for local consequence\<close>

text\<open>If \<open>\<phi>\<close> holds at every world of every full-universe model over a class of relations containing
the canonical relation at which all members of \<open>\<Gamma>\<close> hold, then \<open>\<phi>\<close> follows from finitely many
members of \<open>\<Gamma>\<close> by local consequence. The finite list is necessary: local consequence in the Hilbert
calculus is \<open>\<turnstile> \<gamma>\<^sub>1 \<supset> \<dots> \<supset> \<gamma>\<^sub>n \<supset> \<phi>\<close>, not derivability from global hypotheses.\<close>

theorem local_strong_completeness_of_class: fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" and \<Gamma> :: "'a
    FormulaSetP" assumes hCls: "Cls (canonRP (ConsistentP Ax))" and h: "\<And>\<rho> \<nu> w. Cls \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    \<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<gamma>) \<Longrightarrow> \<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>" shows "\<exists>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<Gamma> \<chi>) \<and>
    (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>)"
proof (rule ccontr)
  assume no: "\<not> (\<exists>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<Gamma> \<chi>) \<and> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>))"
  have hcons: "ConsistentP Ax (insertP \<Gamma> (\<not>\<^sup>d\<^sup>p \<phi>))"
    unfolding ConsistentP_def using pos_of_inconsistent_insert_neg no by blast
  obtain H where H: "CanonWorld (ConsistentP Ax) H"
      "\<forall>\<psi>. insertP \<Gamma> (\<not>\<^sup>d\<^sup>p \<phi>) \<psi> \<longrightarrow> canonEval (ConsistentP Ax) H \<psi>"
    using IsACC.model_existence[OF consistent_acc hcons] by blast
  then have m: "Maximal (ConsistentP Ax) H" by (simp add: CanonWorld_def)
  note full = canonEval_full_iff[OF m]
  have h\<Gamma>: "\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> \<langle>fullUniverse,canonRP (ConsistentP Ax),canonVP\<rangle>,H \<Turnstile>\<^sup>d\<^sup>p \<gamma>"
    using H(2) full by simp
  show False using H(2) h[OF hCls h\<Gamma>] full by simp
qed

end
