(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Gödel--Löb logic GL\label{sec:poly_gl}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/GL.lean\<close>.

GL is K4 with Löb's schema \<open>\<box>(\<box>\<phi> \<supset> \<phi>) \<supset> \<box>\<phi>\<close>. It is sound and complete for the transitive,
conversely well-founded frames. Unlike every other logic of the development GL is \<^emph>\<open>not
canonical\<close>: its canonical relation is not conversely well-founded, so neither the generic
theorems of \<open>PMLinHOL_poly_completeness\<close> nor the locale \<open>CanonicalLogicP\<close> of
\<open>PMLinHOL_poly_logic\<close> applies, and this theory declares no interpretation of it. Completeness is
proved instead on a \<^emph>\<open>finite\<close> model over the subformulas of the formula, a second completeness
argument on the same embedding; the canonical machinery is used only to supply maximal consistent
sets.

The worlds of the finite model are the traces \<open>\<lambda>\<chi>. MemL \<chi> S \<and> H \<chi>\<close> of maximal GL-consistent
sets \<open>H\<close> on the subformula list \<open>S\<close>; a trace sees another when every boxed member of \<open>S\<close> passes on
together with its box --- which is Lemmon's filtration relation \<open>lemmonP S\<close> of
\<open>PMLinHOL_poly_filtration\<close> --- and some boxed member of \<open>S\<close> is gained. The relation is transitive,
by \<open>lemmon_transitive\<close> of that theory, and conversely well-founded because the number of boxed
members grows strictly along it. The valuation is the membership valuation \<open>fVP\<close> of the same
theory, under its Lean name \<open>glV\<close>. The truth
lemma for the box needs the consistency of \<open>{\<theta>, \<box>\<theta> | \<box>\<theta> \<in> H} \<squnion> {\<box>\<psi>, \<not>\<psi>}\<close> for \<open>\<box>\<psi> \<notin> H\<close>, which
is where Löb's schema enters. The model is finite, so weak completeness and the finite model
property come out of the same construction.

\<^bold>\<open>Counting.\<close> \<open>boxCount S T\<close> is the number of boxed members of \<open>S\<close> that \<open>T\<close> contains, a \<open>nat\<close>
as in Lean: the length of the filter of \<open>S\<close> by \<open>\<lambda>\<chi>. (\<exists>\<psi>. \<chi> = \<box>\<^sup>d\<^sup>p \<psi>) \<and> T \<chi>\<close>. \<open>boxCount_lt\<close>
says that it grows strictly along \<open>glR S\<close> and \<open>boxCount_le\<close> that it is bounded by \<open>length S\<close>, and
\<open>glR_converseWellFounded\<close> is Lean's argument unchanged: well-founded induction on the difference
\<open>length S - boxCount S T\<close>, which strictly decreases along \<open>glR S\<close> because \<open>boxCount\<close> strictly
grows and is bounded. Lean discharges that arithmetic with \<^verbatim>\<open>omega\<close>; here \<^verbatim>\<open>simp\<close> does it from
\<open>diff_less_mono2\<close> of the Isabelle/HOL library, and the well-founded induction on the difference is
\<^theory_text>\<open>rule: measure_induct_rule\<close> in place of Lean's \<open>Subrelation.wf\<close> over \<open>measure\<close>. Both
\<open>boxCount_lt\<close> and \<open>boxCount_le\<close> are therefore used by the proof, as in Lean. The conclusion
\<open>ConverseWellFounded (glR S)\<close> is Lean's statement, and it is proved for \<^emph>\<open>every\<close> element of the
world type, where Lean proves it on the subtype of traces, exactly as \<open>canonRP_confluent\<close> of
\<open>PMLinHOL_poly_extensions\<close> is proved for every formula predicate.

\<^bold>\<open>Löb's schema is sound by the induction alone.\<close> \<open>Loeb_sound\<close> is a well-founded
induction along the relation and nothing else: the converse well-foundedness of
\<open>PMLinHOL_poly_semantics\<close> \<^emph>\<open>is\<close> the induction principle, so the proof instantiates it, applies
transitivity, and leaves the rest to the automation; no Lindenbaum or Zorn argument occurs
in it. This is as
close as this development comes to what the Lean module records by proving \<open>Loeb_sound\<close> with no
axioms at all --- the base logic of Isabelle/HOL is classical and has Hilbert choice, so there is
nothing here to list and nothing to avoid. The completeness direction is a different matter and
uses what every other completeness proof of the development uses: a proof by contradiction, and
the Zorn argument inside the Lindenbaum lemma of \<open>PMLinHOL_poly_abstract_consistency\<close>.

\<^bold>\<open>The encoding.\<close> That of \<open>PMLinHOL_poly_calculi\<close> throughout: a collection of formulas is a
predicate on formulas, membership is application, inclusion is pointwise implication, the union of
two schemata is \<open>\<squnion>\<^sup>p\<close>, finite collections are lists with \<open>MemL\<close>. Lean's \<^emph>\<open>subtype\<close> \<open>GLWorld S\<close> of
traces becomes, like Lean's \<open>Canon\<close> before it, a \<^emph>\<open>universe predicate\<close> \<open>GLWorld S\<close> on the type
\<open>'a Canon\<close> of formula predicates, and Lean's \<open>fullUniverse (GLWorld S)\<close> is that predicate; the
truth lemma and the countermodel are therefore read in the bounded model
\<open>\<langle>GLWorld S, glR S, glV\<rangle>\<close>. This is also what makes the finite model property fall out:
\<open>FiniteCountermodelP\<close> of \<open>PMLinHOL_poly_finite_model_property\<close> is stated at the world type
\<open>'a FormulaSetP\<close>, which is where the traces already live. As elsewhere in the new base layer, the
Lean statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close> are stated at the canonical
world type \<open>'a Canon\<close>, which is the instance that completeness needs.

\<^bold>\<open>The atom type.\<close> The Lindenbaum lemma of \<open>PMLinHOL_poly_abstract_consistency\<close> carries no
countability assumption, so \<open>GL_complete_full\<close> below is schematic in the atom type and
\<open>GL_iff\<close>, \<open>GL_iff_maxValid\<close> and \<open>GL_iff_minValid\<close> are proved from it directly. The Lean module
does the same.

\<^bold>\<open>Names.\<close> Those of the Lean module. \<open>GL\<close>, \<open>Loeb_sound\<close>, \<open>GLWorld\<close>, \<open>glR\<close>, \<open>glV\<close>, \<open>glTrace\<close>,
\<open>boxCount\<close> and the theorems \<open>K4_sub_GL\<close> to \<open>GL_iff_minValid\<close> carry no suffix, because no name of
the AFP entry and no name of the \<open>PMLinHOL_deep_\<close>\<open>\<dots>\<close> chain claims them --- GL is the one logic of
the Lean development that the entry and the deep chain never reach, which is why the suffix \<open>P\<close> of
\<open>KP\<close> to \<open>KTB4P\<close>, \<open>S4_2P\<close> and \<open>KDAlt1P\<close> is not needed here. The member \<open>Schema.Loeb\<close> of the
flattened namespace \<open>Schema\<close> becomes \<open>SchemaLoeb\<close>, next to \<open>SchemaT\<close> and \<open>SchemaFour\<close>, and
\<open>Schema.Loeb.intro\<close> becomes \<open>SchemaLoeb_intro\<close>; \<open>Schema.Loeb_substClosed\<close> becomes
\<open>SchemaLoeb_substClosed\<close>, as \<open>Schema.Four_substClosed\<close> is \<open>SchemaFour_substClosed\<close> in
\<open>PMLinHOL_poly_substitution\<close>. The additions are of three kinds. \<open>glTrace_apply\<close>, \<open>glTrace_mem\<close>,
\<open>GLWorldI\<close>, \<open>GLWorldD\<close>,
\<open>glR_world2\<close>, \<open>glR_pass\<close> and \<open>glR_gain\<close> are what Lean reads off its subtype
and off the two components of its conjunction. \<open>glEval\<close> is the abbreviation that \<open>canonEval\<close> of
\<open>PMLinHOL_poly_model_existence\<close> is, \<open>glEval_full_iff\<close> the universe bridge that
\<open>canonEval_full_iff\<close> there is, and \<open>glR_frame\<close> the two frame conditions packed as the frame
class takes them.

\<^bold>\<open>The imports.\<close> Lean's \<open>GL.lean\<close> imports \<open>PML.Sahlqvist\<close> and \<open>PML.FiniteModelProperty\<close>, and
reaches \<open>maximal_mem_of_impList\<close> of \<open>PML.Extensions\<close> through \<open>PML.Sahlqvist\<close>, which imports
\<open>PML.Substitution\<close>, which imports \<open>PML.Extensions\<close>. In the Isabelle chain
\<open>PMLinHOL_poly_substitution\<close> imports \<open>PMLinHOL_poly_soundness\<close> and not
\<open>PMLinHOL_poly_extensions\<close>, so the third import below restores exactly the visibility that the
Lean module has. The theory imports nothing from the AFP entry; it uses no name of the set
library and no finiteness or cardinality vocabulary.\<close>

theory PMLinHOL_poly_gl
  imports PMLinHOL_poly_sahlqvist PMLinHOL_poly_finite_model_property PMLinHOL_poly_extensions
begin

subsection\<open>Löb's schema and the logic GL\<close>

text\<open>Löb's schema \<open>\<box>(\<box>\<phi> \<supset> \<phi>) \<supset> \<box>\<phi>\<close>; the counterpart of \<open>Schema.Loeb\<close>.\<close>

definition SchemaLoeb :: "'a Schema"
  where "SchemaLoeb \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"

lemma SchemaLoeb_intro: "SchemaLoeb (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>)"
  by (auto simp: SchemaLoeb_def)

text\<open>GL in the K4-plus-Löb presentation.\<close>

definition GL :: "'a Schema" where "GL \<equiv> SchemaFour \<squnion>\<^sup>p SchemaLoeb"

declare GL_def[DefLogicP]

text\<open>K4 is contained in GL.\<close>

lemma K4_sub_GL: "\<forall>\<chi>. K4P \<chi> \<longrightarrow> (GL :: 'a Schema) \<chi>"
  by (simp add: K4P_def GL_def)

text\<open>Löb's schema is closed under substitution; the counterpart of \<open>Schema.Loeb_substClosed\<close>.\<close>

lemma SchemaLoeb_substClosed: "SchemaSubstClosed (SchemaLoeb :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaLoeb_def)

subsection\<open>Soundness\<close>

text\<open>Löb's schema is sound for the transitive conversely well-founded frames. An instance holds at
\<^emph>\<open>every\<close> world of every such frame, admitted or not, so the instance carries no \<open>W w\<close> hypothesis.
The proof is the well-founded induction that converse well-foundedness provides, closed by
automation; the Lean module proves \<open>Loeb_sound\<close> with no axioms, one \<^verbatim>\<open>rintro\<close> away from the
schema.\<close>

lemma Loeb_sound:
  "SchemaSoundP (\<lambda>\<rho>::'w Relation. Transitive \<rho> \<and> ConverseWellFounded \<rho>)
     (SchemaLoeb :: 'a Schema)"
proof -
  have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
    if tr: "Transitive (\<rho> :: 'w Relation)" and wf: "ConverseWellFounded \<rho>"
    for W \<rho> and \<nu> :: "('a, 'w) Valuation" and w \<phi>
  proof (simp only: evalP.simps(3), rule impI)
    assume hpre: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>)"
    have key: "\<rho> w x \<longrightarrow> W x \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>" for x :: 'w
    proof (rule ConverseWellFounded_induct[OF wf,
             where P = "\<lambda>x. \<rho> w x \<longrightarrow> W x \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>" and x = x])
      fix u :: 'w
      assume ih: "\<And>v. \<rho> u v \<Longrightarrow> \<rho> w v \<longrightarrow> W v \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>"
      show "\<rho> w u \<longrightarrow> W u \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,u \<Turnstile>\<^sup>d\<^sup>p \<phi>"
        using TransitiveD hpre ih tr by force
    qed
    show "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
      by (metis evalP.simps(4) key)
  qed
  then show ?thesis unfolding SchemaSoundP_def ValidOnClass_def by (metis SchemaLoeb_def)
qed

text\<open>GL is sound for the transitive conversely well-founded frames.\<close>

lemma GL_sound:
  "SchemaSoundP (\<lambda>\<rho>::'w Relation. Transitive \<rho> \<and> ConverseWellFounded \<rho>) (GL :: 'a Schema)"
  unfolding GL_def
by (metis (mono_tags, lifting) Four_sound Loeb_sound SchemaSoundP_mono SchemaSoundP_union)

text\<open>Theorems of GL are valid on the transitive conversely well-founded frames.\<close>

theorem GL_valid: assumes h: "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> (\<phi> :: 'a PMLP)" shows "ValidOnClass (\<lambda>\<rho>::'w Relation.
    Transitive \<rho> \<and> ConverseWellFounded \<rho>) \<phi>"
  by (rule soundness_theorem[OF h GL_sound])

subsection\<open>The finite model of traces\<close>

text\<open>The worlds: the traces of maximal GL-consistent sets on the list \<open>S\<close>. A subtype in Lean,
here the universe predicate of the bounded semantics, exactly as \<open>CanonWorld\<close> of
\<open>PMLinHOL_poly_model_existence\<close> is.\<close>

definition GLWorld :: "'a PMLP list \<Rightarrow> ('a Canon) Universe"
  where "GLWorld S T \<equiv> \<exists>H. Maximal (ConsistentP GL) H \<and> (\<forall>\<chi>. T \<chi> \<longleftrightarrow> (MemL \<chi> S \<and> H \<chi>))"

text\<open>The trace of a maximal consistent set.\<close>

definition glTrace :: "'a PMLP list \<Rightarrow> 'a Canon \<Rightarrow> 'a Canon"
  where "glTrace S H \<equiv> \<lambda>\<chi>. MemL \<chi> S \<and> H \<chi>"

lemma glTrace_apply [simp]: "glTrace S H \<chi> \<longleftrightarrow> (MemL \<chi> S \<and> H \<chi>)"
  by (simp add: glTrace_def)

text\<open>A trace of a maximal consistent set is an admitted world; what Lean reads off the second
component of its subtype.\<close>

lemma glTrace_mem: assumes "Maximal (ConsistentP GL) H" shows "GLWorld S (glTrace S H)"
  unfolding GLWorld_def using assms by auto

text\<open>A world of the model is the trace of a maximal consistent set, and conversely.\<close>

lemma GLWorldD: assumes "GLWorld S T" shows "\<exists>H. Maximal (ConsistentP GL) H \<and> (\<forall>\<chi>. T \<chi> \<longleftrightarrow> (MemL \<chi> S \<and>
    H \<chi>))"
  by (rule assms[unfolded GLWorld_def])

lemma GLWorldI: assumes "Maximal (ConsistentP GL) H" and "\<forall>\<chi>. T \<chi> \<longleftrightarrow> (MemL \<chi> S \<and> H \<chi>)" shows "GLWorld
    S T"
  unfolding GLWorld_def using assms by blast

text\<open>The accessibility relation: between admitted worlds, a trace sees another when every boxed
member of \<open>S\<close> passes on together with its box and some boxed member of \<open>S\<close> is gained; a world that
is not a trace sees nothing. The first clause is Lemmon's filtration relation \<open>lemmonP S\<close> of
\<open>PMLinHOL_poly_filtration\<close>, written as such rather than restated; it gives transitivity and the
box case of the truth lemma. The second clause makes \<open>boxCount\<close> grow strictly and with it converse
well-foundedness. The clause for the worlds outside the model, which Lean's subtype domain does
not need, is \<^emph>\<open>no\<close> successors, where \<open>canonRP\<close> of \<open>PMLinHOL_poly_model_existence\<close> gives a
self-loop: converse well-foundedness forbids loops.\<close>

definition glR :: "'a PMLP list \<Rightarrow> ('a Canon) Relation"
  where "glR S T T' \<equiv> GLWorld S T \<and> GLWorld S T' \<and> lemmonP S T T'
                        \<and> (\<exists>\<chi>. MemL (\<box>\<^sup>d\<^sup>p \<chi>) S \<and> T' (\<box>\<^sup>d\<^sup>p \<chi>) \<and> \<not> T (\<box>\<^sup>d\<^sup>p \<chi>))"

text\<open>The valuation: membership of the atom, which is the valuation \<open>fVP\<close> of the filtered models of
\<open>PMLinHOL_poly_filtration\<close>; the name is Lean's, whose type mentions \<open>S\<close> because its world type
does.\<close>

abbreviation glV :: "('a, 'a Canon) Valuation" where "glV \<equiv> fVP"

text\<open>Kripke truth in the trace model. Lean's universe is \<open>fullUniverse (GLWorld S)\<close> because its
worlds are a subtype; here it is the predicate \<open>GLWorld S\<close> on the type of formula predicates, as
with \<open>canonEval\<close> of \<open>PMLinHOL_poly_model_existence\<close>.\<close>

abbreviation glEval :: "'a PMLP list \<Rightarrow> 'a Canon \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  where "glEval S T \<phi> \<equiv> \<langle>GLWorld S,glR S,glV\<rangle>,T \<Turnstile>\<^sup>d\<^sup>p \<phi>"


text\<open>The four projections of the relation, the counterparts of the uses of \<open>h.1\<close> and \<open>h.2\<close> in the
Lean proofs; the first two are what Lean reads off its subtype.\<close>

lemma glR_world2: "glR S T T' \<Longrightarrow> GLWorld S T'"
  by (simp add: glR_def)

lemma glR_pass: assumes "glR S T T'" and "MemL (\<box>\<^sup>d\<^sup>p \<chi>) S" and "T (\<box>\<^sup>d\<^sup>p \<chi>)" shows "T' \<chi> \<and> T'
    (\<box>\<^sup>d\<^sup>p \<chi>)"
  using assms unfolding glR_def lemmonP_def by blast

lemma glR_gain: assumes "glR S T T'" shows "\<exists>\<chi>. MemL (\<box>\<^sup>d\<^sup>p \<chi>) S \<and> T' (\<box>\<^sup>d\<^sup>p \<chi>) \<and> \<not> T (\<box>\<^sup>d\<^sup>p \<chi>)"
  using assms by (simp add: glR_def)

text\<open>The number of boxed members of \<open>S\<close> that a world contains, as in Lean the length of a
filter of \<open>S\<close>.\<close>

definition boxCount :: "'a PMLP list \<Rightarrow> 'a Canon \<Rightarrow> nat"
  where "boxCount S T \<equiv> length (filter (\<lambda>\<chi>. (\<exists>\<psi>. \<chi> = \<box>\<^sup>d\<^sup>p \<psi>) \<and> T \<chi>) S)"


text\<open>The relation is transitive: its first clause is by \<open>lemmon_transitive\<close>, and the gain of the
first step is passed on by the second.\<close>

theorem glR_transitive: "Transitive (glR (S :: 'a PMLP list))"
  unfolding Transitive_def
  by (metis (full_types) TransitiveD glR_def glR_pass lemmon_transitive)

text\<open>Along the relation the number of boxed members grows strictly.\<close>

theorem boxCount_lt: assumes r: "glR S T T'" shows "boxCount S T < boxCount S T'"
  unfolding boxCount_def
  by (smt (verit, best) glR_def glR_pass length_filter_lt r)

text\<open>The number of boxed members is bounded by the length of \<open>S\<close>, which the argument below
needs for the subtraction in the measure.\<close>

theorem boxCount_le: "boxCount S T \<le> length S"
  unfolding boxCount_def by (rule length_filter_le)

text\<open>The relation is conversely well-founded: the difference \<open>length S - boxCount S T\<close>
strictly decreases along it, by \<open>boxCount_lt\<close> and \<open>boxCount_le\<close>, so the well-founded induction
on \<open><\<close> for \<open>nat\<close> gives the induction principle that \<open>ConverseWellFounded\<close> is.\<close>

theorem glR_converseWellFounded: "ConverseWellFounded (glR (S :: 'a PMLP list))"
  unfolding ConverseWellFounded_def
proof (intro allI impI)
  fix P :: "'a Canon \<Rightarrow> bool" and T :: "'a Canon"
  assume ind: "\<forall>U. (\<forall>U'. glR S U U' \<longrightarrow> P U') \<longrightarrow> P U"
  show "P T"
  proof (induction T rule: measure_induct_rule[where f = "\<lambda>U. length S - boxCount S U"])
    case (less U)
    have "P U'" if r: "glR S U U'" for U'
    by (meson boxCount_le boxCount_lt diff_less_mono2 less linorder_not_less order_trans that)
    then show ?case using ind by blast
  qed
qed

text\<open>The frame of the trace model lies in the frame class of GL.\<close>

lemma glR_frame:
  "Transitive (glR (S :: 'a PMLP list)) \<and> ConverseWellFounded (glR S)"
  by (rule conjI[OF glR_transitive glR_converseWellFounded])

subsection\<open>The truth lemma\<close>

text\<open>For members of \<open>S\<close>, membership in a maximal consistent set is truth at its trace and
membership of the negation is falsity. The box case is where
Löb's schema enters: if \<open>\<box>\<psi>\<close> is not in \<open>H\<close> then the box projection of \<open>H\<close> together with its boxes,
with \<open>\<box>\<psi>\<close> and \<open>\<not>\<psi>\<close> adjoined, is consistent, for otherwise the calculus derives
\<open>\<box>(\<box>\<psi> \<supset> \<psi>)\<close> from the boxed hypotheses, and Löb's schema turns that into \<open>\<box>\<psi>\<close>.\<close>

theorem gl_truth_lemma: assumes hS: "SubClosedP S" shows "MemL \<chi> S \<Longrightarrow> Maximal (ConsistentP GL) H \<Longrightarrow>
    (\<forall>\<xi>. T \<xi> \<longleftrightarrow> (MemL \<xi> S \<and> H \<xi>)) \<Longrightarrow> (H \<chi> \<longrightarrow> glEval S T \<chi>) \<and> (H (\<not>\<^sup>d\<^sup>p \<chi>) \<longrightarrow> \<not> glEval S T \<chi>)"
proof (induction \<chi> arbitrary: T H)
  case (AtmP a)
  have hT: "\<forall>\<xi>. T \<xi> \<longleftrightarrow> (MemL \<xi> S \<and> H \<xi>)" by (rule AtmP.prems(3))
  show ?case
    by (metis AtmP.prems(1,2) IsACC.Maximal_not_both consistent_acc evalP.simps(1) fVP_def hT)
next
  case (NotP \<phi>)
  have h\<phi>S: "MemL \<phi> S" by (rule SubClosedP_neg[OF hS NotP.prems(1)])
  have ih: "(H \<phi> \<longrightarrow> glEval S T \<phi>) \<and> (H (\<not>\<^sup>d\<^sup>p \<phi>) \<longrightarrow> \<not> glEval S T \<phi>)"
    by (rule NotP.IH[OF h\<phi>S NotP.prems(2,3)])
  show ?case
  by (metis IsACC.Maximal_negneg NotP.prems(2) consistent_acc evalP.simps(2) ih)
next
  case (ImpP \<phi> \<psi>)
  have h\<phi>S: "MemL \<phi> S" by (rule SubClosedP_imp_left[OF hS ImpP.prems(1)])
  have h\<psi>S: "MemL \<psi> S" by (rule SubClosedP_imp_right[OF hS ImpP.prems(1)])
  have ih\<phi>: "(H \<phi> \<longrightarrow> glEval S T \<phi>) \<and> (H (\<not>\<^sup>d\<^sup>p \<phi>) \<longrightarrow> \<not> glEval S T \<phi>)"
    by (rule ImpP.IH(1)[OF h\<phi>S ImpP.prems(2,3)])
  have ih\<psi>: "(H \<psi> \<longrightarrow> glEval S T \<psi>) \<and> (H (\<not>\<^sup>d\<^sup>p \<psi>) \<longrightarrow> \<not> glEval S T \<psi>)"
    by (rule ImpP.IH(2)[OF h\<psi>S ImpP.prems(2,3)])
  show ?case
    by (metis ImpP.prems(2) IsACC.Maximal_imp_elim IsACC.Maximal_negimp consistent_acc
        evalP.simps(3) ih\<phi> ih\<psi>)
next
  case (BoxP \<psi>)
  have hbS: "MemL (\<box>\<^sup>d\<^sup>p \<psi>) S" by (rule BoxP.prems(1))
  have h\<psi>S: "MemL \<psi> S" by (rule SubClosedP_box[OF hS BoxP.prems(1)])
  have m: "Maximal (ConsistentP GL) H" by (rule BoxP.prems(2))
  have hT: "\<forall>\<xi>. T \<xi> \<longleftrightarrow> (MemL \<xi> S \<and> H \<xi>)" by (rule BoxP.prems(3))
  have ih: "\<And>T' H'. Maximal (ConsistentP GL) H' \<Longrightarrow> (\<forall>\<xi>. T' \<xi> \<longleftrightarrow> (MemL \<xi> S \<and> H' \<xi>)) \<Longrightarrow>
              (H' \<psi> \<longrightarrow> glEval S T' \<psi>) \<and> (H' (\<not>\<^sup>d\<^sup>p \<psi>) \<longrightarrow> \<not> glEval S T' \<psi>)"
    using BoxP.IH[OF h\<psi>S] by blast
  show ?case
  proof (intro conjI impI)
    assume hb: "H (\<box>\<^sup>d\<^sup>p \<psi>)"
    show "glEval S T (\<box>\<^sup>d\<^sup>p \<psi>)"
  by (smt (verit, ccfv_threshold) GLWorld_def evalP.simps(4) glR_pass hT hb hbS ih)
  next
    assume hn: "H (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi>))"
    show "\<not> glEval S T (\<box>\<^sup>d\<^sup>p \<psi>)"
    proof (rule notI)
      assume heval: "glEval S T (\<box>\<^sup>d\<^sup>p \<psi>)"
      have hnot: "\<not> H (\<box>\<^sup>d\<^sup>p \<psi>)"
        by (rule IsACC0.Maximal_not_mem_of_neg[OF IsACC.axioms(1)[OF consistent_acc] m hn])
      define S\<^sub>0 :: "'a FormulaSetP"
        where "S\<^sub>0 = (\<lambda>\<xi>. \<exists>\<theta>. H (\<box>\<^sup>d\<^sup>p \<theta>) \<and> (\<xi> = \<theta> \<or> \<xi> = \<box>\<^sup>d\<^sup>p \<theta>))"
      have hcons: "ConsistentP GL (insertP (insertP S\<^sub>0 (\<box>\<^sup>d\<^sup>p \<psi>)) (\<not>\<^sup>d\<^sup>p \<psi>))"
        unfolding ConsistentP_def
      proof (rule notI)
        assume hinc: "InconsistentP GL (insertP (insertP S\<^sub>0 (\<box>\<^sup>d\<^sup>p \<psi>)) (\<not>\<^sup>d\<^sup>p \<psi>))"
        obtain L where L: "\<forall>\<xi>. MemL \<xi> L \<longrightarrow> insertP S\<^sub>0 (\<box>\<^sup>d\<^sup>p \<psi>) \<xi>"
            "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> impListP L (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>))"
          using neg_of_inconsistent_insert[OF hinc] by blast
        have d: "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> impListP L \<psi>" by (rule impListP_apply[OF dne L(2)])
        obtain L\<^sub>1 where L\<^sub>1: "\<forall>\<xi>. MemL \<xi> L\<^sub>1 \<longrightarrow> S\<^sub>0 \<xi>"
            "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> impListP L\<^sub>1 (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<psi>)"
          using extractP[OF L(1) d] by blast
        have mb: "\<forall>\<xi>. MemL \<xi> (map BoxP L\<^sub>1) \<longrightarrow> H \<xi>"
        proof (intro allI impI)
          fix \<xi> :: "'a PMLP"
          assume hm: "MemL \<xi> (map BoxP L\<^sub>1)"
          obtain \<xi>' where hm': "MemL \<xi>' L\<^sub>1" and e: "\<xi> = \<box>\<^sup>d\<^sup>p \<xi>'"
            using hm[unfolded MemL_map] by blast
          obtain \<theta> where \<theta>: "H (\<box>\<^sup>d\<^sup>p \<theta>)" "\<xi>' = \<theta> \<or> \<xi>' = \<box>\<^sup>d\<^sup>p \<theta>"
            using L\<^sub>1(1) hm' unfolding S\<^sub>0_def by blast
          \<comment>\<open>\<open>\<xi>\<close> is \<open>\<box>\<theta>\<close>, a member of \<open>H\<close>, or \<open>\<box>\<box>\<theta>\<close>, a member by the schema 4 of GL.\<close>
          show "H \<xi>"
          proof (cases "\<xi>' = \<theta>")
            case True
            then show ?thesis using \<theta>(1) e by simp
          next
            case False
            then have e': "\<xi> = \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<theta>)" using \<theta>(2) e by simp
            have "H (\<box>\<^sup>d\<^sup>p \<theta> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<theta>))"
              by (rule IsACC.Maximal_ax[OF consistent_acc BoxP.prems(2)])
                 (simp add: GL_def SchemaFour_intro)
            then show ?thesis
              using IsACC.Maximal_mp[OF consistent_acc BoxP.prems(2) _ \<theta>(1)] e' by blast
          qed
        qed
        have hbb: "H (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<psi>))"
          by (rule maximal_mem_of_impList[OF m mb impListP_box[OF L\<^sub>1(2)]])
        have hloeb: "H (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<psi>)"
          by (rule IsACC.Maximal_ax[OF consistent_acc m]) (simp add: GL_def SchemaLoeb_intro)
        have "H (\<box>\<^sup>d\<^sup>p \<psi>)" by (rule IsACC.Maximal_mp[OF consistent_acc m hloeb hbb])
        then show False using hnot by blast
      qed
      obtain H' where H': "Maximal (ConsistentP GL) H'"
          "SubsetP (insertP (insertP S\<^sub>0 (\<box>\<^sup>d\<^sup>p \<psi>)) (\<not>\<^sup>d\<^sup>p \<psi>)) H'"
        using IsACC.lindenbaum[OF consistent_acc hcons] by blast
      have hn\<psi>: "H' (\<not>\<^sup>d\<^sup>p \<psi>)" using H'(2) by (auto simp: SubsetP_def)
      have hb\<psi>: "H' (\<box>\<^sup>d\<^sup>p \<psi>)" using H'(2) by (auto simp: SubsetP_def)
      have hS\<^sub>0: "\<And>\<xi>. S\<^sub>0 \<xi> \<Longrightarrow> H' \<xi>" using H'(2) by (auto simp: SubsetP_def)
      have pass: "\<forall>\<theta>. MemL (\<box>\<^sup>d\<^sup>p \<theta>) S \<longrightarrow> T (\<box>\<^sup>d\<^sup>p \<theta>)
                       \<longrightarrow> glTrace S H' \<theta> \<and> glTrace S H' (\<box>\<^sup>d\<^sup>p \<theta>)"
        using hS hT hS\<^sub>0 unfolding S\<^sub>0_def by (metis SubClosedP_box glTrace_apply)
      have gain: "\<exists>\<theta>. MemL (\<box>\<^sup>d\<^sup>p \<theta>) S \<and> glTrace S H' (\<box>\<^sup>d\<^sup>p \<theta>) \<and> \<not> T (\<box>\<^sup>d\<^sup>p \<theta>)"
      by (metis hT glTrace_apply hbS hb\<psi> hnot)
      have w: "GLWorld S T" by (rule GLWorldI[OF m hT])
      have w': "GLWorld S (glTrace S H')" by (rule glTrace_mem[OF H'(1)])
      have r: "glR S T (glTrace S H')"
        unfolding glR_def lemmonP_def using w w' pass gain by blast
      have "\<not> glEval S (glTrace S H') \<psi>"
        using ih[OF H'(1)] hn\<psi> by simp
      moreover have "glEval S (glTrace S H') \<psi>" using heval w' r by simp
      ultimately show False by blast
    qed
  qed
qed

text\<open>Truth in the trace model is the same whether the box ranges over the admitted worlds or over
the whole type of formula predicates, because a world that is not a trace has no successors at all
and is a successor of none. The lemma has no Lean counterpart, Lean's worlds being a subtype and
its evaluation therefore already a full-universe one; it is the price of replacing the subtype by
a universe predicate, and \<open>canonEval_full_iff\<close> of \<open>PMLinHOL_poly_model_existence\<close> pays it in the
same way --- with the difference that no admittedness hypothesis is needed here, since \<open>glR\<close>
carries the two admittedness conjuncts itself.\<close>

lemma glEval_full_iff:
  "\<langle>fullUniverse,glR S,glV\<rangle>,T \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> glEval S T \<phi>"
proof (induction \<phi> arbitrary: T)
  case (BoxP \<phi>)
  show ?case using BoxP.IH by (auto dest: glR_world2)
qed auto

subsection\<open>Completeness\<close>

text\<open>Weak completeness of GL, full-universe form: a formula that holds at every world of every
full-carrier transitive conversely well-founded model fails nowhere, so its negation generates no
maximal consistent set and it is a theorem. Neither side carries a countability assumption; there
is nothing to
remove here.\<close>

theorem GL_complete_full: fixes \<phi> :: "'a PMLP" assumes h: "\<And>(\<rho>::('a Canon) Relation) \<nu> w. Transitive
    \<rho> \<and> ConverseWellFounded \<rho> \<Longrightarrow> \<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>" shows "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<phi>"
proof (rule ccontr)
  assume hn: "\<not> (\<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<phi>)"
  obtain H where H: "Maximal (ConsistentP GL) H" "SubsetP (singleP (\<not>\<^sup>d\<^sup>p \<phi>)) H"
    using IsACC.lindenbaum[OF consistent_acc consistent_single_neg[OF hn]] by blast
  have hnp: "H (\<not>\<^sup>d\<^sup>p \<phi>)" using H(2) by (auto simp: SubsetP_def)
  have hT: "\<forall>\<xi>. glTrace (subformulasP \<phi>) H \<xi> \<longleftrightarrow> (MemL \<xi> (subformulasP \<phi>) \<and> H \<xi>)" by simp
  have t: "\<not> glEval (subformulasP \<phi>) (glTrace (subformulasP \<phi>) H) \<phi>"
    using gl_truth_lemma[OF subClosed_subformulasP mem_subformulasP_self H(1) hT] hnp by blast
  have "\<langle>fullUniverse,glR (subformulasP \<phi>),glV\<rangle>,(glTrace (subformulasP \<phi>) H) \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    by (rule h) (rule glR_frame)
  then show False using t glEval_full_iff by blast
qed

text\<open>Weak completeness of GL for the transitive conversely well-founded frames. Lean states no
separate theorem here; its \<open>GL_iff\<close> is built from \<open>GL_valid\<close> and \<open>GL_complete_full\<close> directly.\<close>

theorem GL_complete: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Transitive \<rho> \<and>
    ConverseWellFounded \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<phi>"
  by (rule GL_complete_full) (use h in \<open>auto simp: ValidOnClass_def\<close>)

text\<open>Soundness and completeness of GL; the Lean statement quantifies over all world types.\<close>

theorem GL_iff:
  "(\<turnstile>\<^sup>p\<^bsub>GL\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Transitive \<rho> \<and> ConverseWellFounded \<rho>) \<phi>"
  using GL_valid GL_complete by blast

subsection\<open>The finite model property\<close>

text\<open>A non-theorem of GL fails in a finite transitive conversely well-founded model with at most
\<open>2 ^ n\<close> worlds, \<open>n\<close> the number of its distinct subformulas: the trace model over its subformulas
already is such a model, and \<open>finite_preds\<close> of \<open>PMLinHOL_poly_subformulas\<close> enumerates its worlds.
Unlike the logics of the cube in \<open>PMLinHOL_poly_finite_model_property\<close>, GL needs no filtration: its
completeness proof produces a finite model to begin with.\<close>

theorem GL_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>GL\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>W (\<rho>::('a
    Canon) Relation). Transitive \<rho> \<and> ConverseWellFounded \<rho>) \<phi>"
proof -
  obtain H where H: "Maximal (ConsistentP GL) H" "SubsetP (singleP (\<not>\<^sup>d\<^sup>p \<phi>)) H"
    using IsACC.lindenbaum[OF consistent_acc consistent_single_neg[OF h]] by blast
  have hnp: "H (\<not>\<^sup>d\<^sup>p \<phi>)" using H(2) by (auto simp: SubsetP_def)
  have hT: "\<forall>\<xi>. glTrace (subformulasP \<phi>) H \<xi> \<longleftrightarrow> (MemL \<xi> (subformulasP \<phi>) \<and> H \<xi>)" by simp
  have t: "\<not> glEval (subformulasP \<phi>) (glTrace (subformulasP \<phi>) H) \<phi>"
    using gl_truth_lemma[OF subClosed_subformulasP mem_subformulasP_self H(1) hT] hnp by blast
  have sub: "\<forall>T. GLWorld (subformulasP \<phi>) T \<longrightarrow> (\<forall>\<xi>. T \<xi> \<longrightarrow> MemL \<xi> (subformulasP \<phi>))"
    using GLWorldD by blast
  obtain L where L: "\<forall>T. GLWorld (subformulasP \<phi>) T \<longrightarrow> MemL T L"
      "length L \<le> 2 ^ length (subformulasP \<phi>)"
    using finite_preds[OF sub] by blast
  have body: "(\<forall>x. GLWorld (subformulasP \<phi>) x \<longrightarrow> MemL x L)
       \<and> length L \<le> 2 ^ length (subformulasP \<phi>)
       \<and> (Transitive (glR (subformulasP \<phi>)) \<and> ConverseWellFounded (glR (subformulasP \<phi>)))
       \<and> GLWorld (subformulasP \<phi>) (glTrace (subformulasP \<phi>) H)
       \<and> \<not> glEval (subformulasP \<phi>) (glTrace (subformulasP \<phi>) H) \<phi>"
    using L(1) L(2) glR_frame glTrace_mem[OF H(1)] t by blast
  show ?thesis unfolding FiniteCountermodelP_def using body by blast
qed

subsection\<open>Soundness and completeness with respect to the shallow embeddings\<close>

text\<open>The maximal shallow embedding, which carries the universe, and the minimal one, which has the
full universe. Both are proved from \<open>GL_iff\<close> and \<open>GL_complete_full\<close> directly, where Lean
composes its \<open>GL_iff\<close> with the same two faithfulness results.\<close>

theorem GL_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>GL\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Transitive \<rho> \<and> ConverseWellFounded \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  unfolding GL_iff ValidOnClass_def by (simp add: deep_max_pointwise)

theorem GL_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>GL\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Transitive \<rho> \<and> ConverseWellFounded \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (metis (no_types, lifting) GL_complete_full GL_valid HoldsMin_def ValidMin_def ValidOnClass_def
      deep_min_pointwise fullUniverse_apply)

end
