(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Multimodal logic: syntax, semantics and the three embeddings\label{sec:poly_multi}\<close>

text\<open>This theory is the parallel of the two Lean 4 modules \<open>PML/Multi/Syntax.lean\<close> and
\<open>PML/Multi/Calculus.lean\<close>.

The language of \<open>PMLinHOL_poly_deep\<close> with one box \<open>\<box>\<^sub>i\<close> for every agent \<open>i\<close>. A model carries one
accessibility relation per agent, so the relation component of a model has the type
\<open>('i, 'w) Relations\<close> of \<open>'i \<Rightarrow> 'w Relation\<close>. Three embeddings are given, exactly as in the unimodal
case: the deep one, with formulas as data and the truth predicate \<open>\<Turnstile>\<^sup>n\<^sup>p\<close> whose boxes range over the
admitted worlds \<open>W\<close>; the maximal shallow one, whose formulas are functions of the universe, the
relation family, the valuation and the world; and the minimal shallow one, with the relation family
and the valuation fixed. The two translations are faithful (\<open>eval_iff_toMaxN\<close>,
\<open>eval_full_iff_toMinN\<close>).

The calculus is that of \<open>PMLinHOL_poly_calculi\<close> with one distribution axiom and one necessitation
rule per agent. The schemata are indexed by agents, \<open>SchemaTN i\<close> and its companions, and
\<open>SchemaAllN\<close> collects the instances for every agent; \<open>SchemaInclN i j\<close> is the interaction axiom
\<open>\<box>\<^sub>i\<phi> \<supset> \<box>\<^sub>j\<phi>\<close>. The logics are \<open>Kn\<close>, \<open>KTn\<close>, \<open>S4n\<close>, \<open>S5n\<close>, \<open>KD45n\<close> and \<open>KIncl i j\<close>. Soundness is
proved for classes of bounded frames with one relation per agent, and the local-consequence toolbox
of \<open>PMLinHOL_poly_hilbert_lemmas\<close> is reproduced for the indexed language.

\<^bold>\<open>Both parameters are type variables.\<close> The formula type is \<open>('a, 'i) FormulaN\<close>, polymorphic in the
atoms \<open>'a\<close> \<^emph>\<open>and\<close> in the agents \<open>'i\<close>, which is exactly Lean's \<open>Formula Atom Agent\<close>.
\<open>PMLinHOL_poly_multi_completeness\<close> relates \<open>('a, unit) FormulaN\<close> to the \<open>'a PMLP\<close> of
\<open>PMLinHOL_poly_deep\<close>.

\<^bold>\<open>The encoding of collections of formulas\<close> is the one fixed by \<open>PMLinHOL_poly_calculi\<close>, whose
header states it; this row's names for it are \<open>SchemaUnionN\<close>, written \<open>_ \<squnion>\<^sup>n\<^sup>p _\<close>, the empty
collections \<open>SchemaNoneN\<close> and \<open>HypsNoneN\<close>, and, for the finite collections, the membership
predicate \<open>MemL\<close> of that theory.

\<^bold>\<open>The suffix rule.\<close> Every name below is the Lean name of \<open>PML.Multi\<close>, with Lean's namespaces
flattened as the polymorphic layer already flattens them --- \<open>Schema.T\<close> becomes \<open>SchemaT\<close>,
\<open>MaxShallow.atom\<close> becomes \<open>atomMax\<close>, \<open>Maximal.mp\<close> becomes \<open>Maximal_mp\<close> and the theorems of the
namespace \<open>Deriv\<close> lose the namespace, as \<open>Deriv.imp_self\<close> becomes \<open>imp_self\<close> in
\<open>PMLinHOL_poly_calculi\<close>. A flattened name receives the suffix \<open>N\<close>, which is Lean's own subscript
of \<open>K\<^sub>n\<close>, in exactly four situations:

  \<^item> it \<^emph>\<open>clashes\<close> with a name reachable through the imports, that is with a name of \<open>Main\<close> or of
    the chain \<open>PMLinHOL_poly_semantics\<close>\<open>\<dots>\<close>\<open>PMLinHOL_poly_cube\<close>, or it is a reserved
    outer-syntax keyword of Isabelle, as \<open>extract\<close> is;
  \<^item> or another member of the same Lean namespace clashes, the namespace being taken as a unit so
    that the members of one family are named alike; the namespaces concerned are \<open>Formula\<close>
    (because of \<open>conj\<close> and \<open>disj\<close>), \<open>MaxShallow\<close> and \<open>MinShallow\<close> (because of \<open>atomMax\<close> and its
    companions), \<open>Schema\<close> (because of \<open>SchemaNone\<close>, \<open>SchemaT\<close>, \<open>SchemaB\<close>, \<open>SchemaFour\<close>,
    \<open>SchemaFive\<close> and \<open>SchemaD\<close>), \<open>Hyps\<close>, \<open>Deriv\<close> (because of \<open>imp_self\<close> and its companions),
    \<open>MSet\<close> (because of \<open>insert\<close>) and \<open>Maximal\<close>;
  \<^item> or it is built from a suffixed name, so that no fact is named after a constant that does not
    exist: \<open>eval_iff_toMaxN\<close> is about \<open>toMaxN\<close>, and \<open>T_soundN\<close> about \<open>SchemaTN\<close>;
  \<^item> or it names a rule of an \<^theory_text>\<open>inductive\<close> definition. Isabelle binds such a rule name both
    under the predicate and \<^emph>\<open>unqualified\<close>, and the unqualified bindings \<open>hyp\<close>, \<open>ax\<close>, \<open>h1\<close>,
    \<open>h2\<close>, \<open>h3\<close>, \<open>k\<close>, \<open>mp\<close> and \<open>nec\<close> of \<open>DerivP\<close> and \<open>reach_base\<close>, \<open>reach_step\<close> and
    \<open>reach_lim\<close> of \<open>ReachP\<close> are reachable through the imports. The eight rules of \<open>DerivN\<close> are
    therefore \<open>DerivN.hypN\<close>\<open>\<dots>\<close>\<open>DerivN.necN\<close>, of which \<open>DerivN.kN\<close> is Lean's \<open>Deriv.k\<close>, and
    the three of \<open>ReachN\<close> are \<open>reach_baseN\<close>, \<open>reach_stepN\<close> and \<open>reach_limN\<close>.

No other name carries a suffix. In particular \<open>Relations\<close>, \<open>eval\<close>, \<open>Valid\<close>, \<open>impList\<close> with
\<open>impList_nil\<close> and \<open>impList_cons\<close>, \<open>GlobalTrue\<close>, \<open>SchemaSoundOn\<close> with \<open>SchemaSoundOn_union\<close>,
\<open>SchemaSoundOn_mono\<close> and \<open>SchemaSoundOn_all\<close>, the six logics \<open>Kn\<close>, \<open>KTn\<close>, \<open>S4n\<close>, \<open>S5n\<close>,
\<open>KD45n\<close> and \<open>KIncl\<close>, their soundness theorems \<open>Kn_sound\<close>\<open>\<dots>\<close>\<open>KIncl_sound\<close>, and in
\<open>PMLinHOL_poly_multi_completeness\<close> the names \<open>canonR\<close>, \<open>canonV\<close>, \<open>Inconsistent\<close>,
\<open>Consistent\<close>, \<open>complete_full_of_frames\<close>, \<open>complete_of_frames\<close>, \<open>strong_complete_of_frames\<close>, the
\<open>canon_\<close>\<open>\<dots>\<close> family and the \<open>*_iff\<close> and \<open>*_strong_complete\<close> families are Lean's verbatim;
\<open>FrameClass\<close>, on the other hand, is a type synonym of \<open>PMLinHOL_poly_soundness\<close> and therefore
becomes \<open>FrameClassN\<close>. The
mixture \<open>canonR\<close>, \<open>canonV\<close>, \<open>canonEvalN\<close>, \<open>CanonWorldN\<close> is inherited from
\<open>PMLinHOL_poly_model_existence\<close>, which spells the first two \<open>canonRP\<close> and \<open>canonVP\<close> but leaves
\<open>canonEval\<close> and \<open>CanonWorld\<close> unsuffixed; and \<open>impList\<close> stands unsuffixed beside \<open>impList_mpN\<close>
because Lean declares the function at the top level of \<open>PML.Multi\<close> and the facts about it inside
its namespace \<open>Deriv\<close>. The point of the rule is that no name declared by this row shadows a name
reachable through its imports.

The notation of the row is the unimodal \<open>\<^sup>d\<^sup>p\<close> and \<open>\<^sup>p\<close> of \<open>PMLinHOL_poly_deep\<close> and
\<open>PMLinHOL_poly_calculi\<close> with \<open>\<^sup>n\<^sup>p\<close> in place of both, so that the unimodal and the multimodal
vocabulary can be in scope at once. The two shallow embeddings get no notation at all, since Lean
gives them none and writes \<open>MaxShallow.box i \<phi>\<close> in plain application.

The unimodal theories are not generalised over the agent type: they mirror \<open>PML/Deep.lean\<close> and
its companions. The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_multi
  imports PMLinHOL_poly_cube
begin

subsection\<open>Multimodal syntax\<close>

text\<open>The deeply embedded multimodal object language, polymorphic in the atoms \<open>'a\<close> and in the
agents \<open>'i\<close>; the counterpart of \<open>PML.Multi.Formula\<close>. There is one box \<open>\<box>\<^sup>n\<^sup>p i\<close> per agent.\<close>

datatype ('a, 'i) FormulaN =
    atomN 'a                                     ("_\<^sup>n\<^sup>p")
  | negN "('a, 'i) FormulaN"                     ("\<not>\<^sup>n\<^sup>p")
  | impN "('a, 'i) FormulaN" "('a, 'i) FormulaN" (infixr "\<supset>\<^sup>n\<^sup>p" 93)
  | boxN 'i "('a, 'i) FormulaN"                  ("\<box>\<^sup>n\<^sup>p")

text\<open>Disjunction, conjunction and the possibility of agent \<open>i\<close>; the counterparts of
\<open>Formula.disj\<close>, \<open>Formula.conj\<close> and \<open>Formula.diamond\<close>.\<close>

definition disjN :: "('a, 'i) FormulaN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> ('a, 'i) FormulaN"
    (infixr "\<or>\<^sup>n\<^sup>p" 92)
  where "\<phi> \<or>\<^sup>n\<^sup>p \<psi> \<equiv> \<not>\<^sup>n\<^sup>p \<phi> \<supset>\<^sup>n\<^sup>p \<psi>"
definition conjN :: "('a, 'i) FormulaN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> ('a, 'i) FormulaN"
    (infixr "\<and>\<^sup>n\<^sup>p" 95)
  where "\<phi> \<and>\<^sup>n\<^sup>p \<psi> \<equiv> \<not>\<^sup>n\<^sup>p (\<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<psi>)"
definition diamondN :: "'i \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> ('a, 'i) FormulaN" ("\<diamond>\<^sup>n\<^sup>p")
  where "\<diamond>\<^sup>n\<^sup>p i \<phi> \<equiv> \<not>\<^sup>n\<^sup>p (\<box>\<^sup>n\<^sup>p i (\<not>\<^sup>n\<^sup>p \<phi>))"

named_theorems DefNP
declare disjN_def[DefNP] conjN_def[DefNP] diamondN_def[DefNP]

subsection\<open>Bounded Kripke semantics\<close>

text\<open>One accessibility relation per agent; the counterpart of \<open>PML.Multi.Relations\<close>.\<close>

type_synonym ('i, 'w) Relations = "'i \<Rightarrow> 'w Relation"

text\<open>Truth of a multimodal formula relative to a model \<open>\<langle>W,\<rho>,\<nu>\<rangle>\<close> and a world \<open>w\<close>; the counterpart
of \<open>PML.Multi.eval\<close>. The box of agent \<open>i\<close> ranges over the \<open>\<rho> i\<close>-successors admitted by \<open>W\<close>.\<close>

primrec eval ::
    "'w Universe \<Rightarrow> ('i, 'w) Relations \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'w \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool"
    ("\<langle>_,_,_\<rangle>,_ \<Turnstile>\<^sup>n\<^sup>p _") where
    "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p a\<^sup>n\<^sup>p = (\<nu> a w)"
  | "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<phi> = (\<not> \<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p \<phi>)"
  | "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p \<phi> \<supset>\<^sup>n\<^sup>p \<psi> = (\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p \<phi> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p \<psi>)"
  | "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i \<phi> = (\<forall>v. W v \<longrightarrow> \<rho> i w v \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>, v \<Turnstile>\<^sup>n\<^sup>p \<phi>)"

text\<open>Truth conditions of the derived connectives.\<close>

text\<open>Validity in all models over one fixed world type; the counterpart of \<open>PML.Multi.Valid\<close>, whose
world type is an explicit argument and is supplied here as a type argument, in the style of
\<open>\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub>\<close> of \<open>PMLinHOL_poly_deep\<close>.\<close>

definition Valid :: "'w itself \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool" ("\<Turnstile>\<^sup>n\<^sup>p\<^bsub>_\<^esub> _" [0, 50] 50)
  where "\<Turnstile>\<^sup>n\<^sup>p\<^bsub>\<tau>\<^esub> \<phi> \<equiv> \<forall>(W::'w Universe) \<rho> \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi>"

subsection\<open>The maximal shallow embedding\<close>

text\<open>A maximally explicit shallow multimodal formula; the counterpart of
\<open>PML.Multi.MaxShallow.Formula\<close>.\<close>

text\<open>The counterpart of \<open>MaxShallow.Formula\<close>.\<close>
type_synonym ('a, 'i, 'w) FormulaMaxN =
  "'w Universe \<Rightarrow> ('i, 'w) Relations \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'w \<Rightarrow> bool"

definition atomMaxN :: "'a \<Rightarrow> ('a, 'i, 'w) FormulaMaxN"
  where "atomMaxN a \<equiv> \<lambda>W \<rho> \<nu> w. \<nu> a w"
text\<open>The counterpart of \<open>MaxShallow.neg\<close>.\<close>
definition negMaxN :: "('a, 'i, 'w) FormulaMaxN \<Rightarrow> ('a, 'i, 'w) FormulaMaxN"
  where "negMaxN \<phi> \<equiv> \<lambda>W \<rho> \<nu> w. \<not> \<phi> W \<rho> \<nu> w"
text\<open>The counterpart of \<open>MaxShallow.imp\<close>.\<close>
definition impMaxN ::
    "('a, 'i, 'w) FormulaMaxN \<Rightarrow> ('a, 'i, 'w) FormulaMaxN \<Rightarrow> ('a, 'i, 'w) FormulaMaxN"
  where "impMaxN \<phi> \<psi> \<equiv> \<lambda>W \<rho> \<nu> w. \<phi> W \<rho> \<nu> w \<longrightarrow> \<psi> W \<rho> \<nu> w"
text\<open>The counterpart of \<open>MaxShallow.box\<close>.\<close>
definition boxMaxN :: "'i \<Rightarrow> ('a, 'i, 'w) FormulaMaxN \<Rightarrow> ('a, 'i, 'w) FormulaMaxN"
  where "boxMaxN i \<phi> \<equiv> \<lambda>W \<rho> \<nu> w. \<forall>v. W v \<longrightarrow> \<rho> i w v \<longrightarrow> \<phi> W \<rho> \<nu> v"

text\<open>Validity in the maximal shallow embedding; the counterpart of
\<open>PML.Multi.MaxShallow.Valid\<close>.\<close>

definition ValidMaxN :: "('a, 'i, 'w) FormulaMaxN \<Rightarrow> bool"
  where "ValidMaxN \<phi> \<equiv> \<forall>W \<rho> \<nu> w. W w \<longrightarrow> \<phi> W \<rho> \<nu> w"

subsection\<open>The minimal shallow embedding\<close>

text\<open>A minimally explicit shallow formula is a predicate on worlds; the counterpart of
\<open>PML.Multi.MinShallow.Formula\<close>. The relation of the agent and the valuation are parameters of the
connectives that need them.\<close>

text\<open>The counterpart of \<open>MinShallow.Formula\<close>.\<close>
type_synonym 'w FormulaMinN = "'w \<Rightarrow> bool"

definition atomMinN :: "('a, 'w) Valuation \<Rightarrow> 'a \<Rightarrow> 'w FormulaMinN"
  where "atomMinN \<nu> a \<equiv> \<lambda>w. \<nu> a w"
text\<open>The counterpart of \<open>MinShallow.neg\<close>.\<close>
definition negMinN :: "'w FormulaMinN \<Rightarrow> 'w FormulaMinN"
  where "negMinN \<phi> \<equiv> \<lambda>w. \<not> \<phi> w"
text\<open>The counterpart of \<open>MinShallow.imp\<close>.\<close>
definition impMinN :: "'w FormulaMinN \<Rightarrow> 'w FormulaMinN \<Rightarrow> 'w FormulaMinN"
  where "impMinN \<phi> \<psi> \<equiv> \<lambda>w. \<phi> w \<longrightarrow> \<psi> w"
text\<open>The counterpart of \<open>MinShallow.box\<close>.\<close>
definition boxMinN :: "'w Relation \<Rightarrow> 'w FormulaMinN \<Rightarrow> 'w FormulaMinN"
  where "boxMinN \<rho> \<phi> \<equiv> \<lambda>w. \<forall>v. \<rho> w v \<longrightarrow> \<phi> v"

text\<open>Validity for the fixed relation family and valuation built into a formula; the counterpart of
\<open>PML.Multi.MinShallow.Valid\<close>.\<close>

definition ValidMinN :: "'w FormulaMinN \<Rightarrow> bool" where "ValidMinN \<phi> \<equiv> \<forall>w. \<phi> w"

named_theorems DefShallowN
declare atomMaxN_def[DefShallowN] negMaxN_def[DefShallowN] impMaxN_def[DefShallowN]
  boxMaxN_def[DefShallowN] ValidMaxN_def[DefShallowN] atomMinN_def[DefShallowN]
  negMinN_def[DefShallowN] impMinN_def[DefShallowN] boxMinN_def[DefShallowN]
  ValidMinN_def[DefShallowN]

subsection\<open>The two translations and their faithfulness\<close>

text\<open>The translations into the two shallow embeddings; the counterparts of \<open>PML.Multi.toMax\<close> and
\<open>PML.Multi.toMin\<close>.\<close>

primrec toMaxN :: "('a, 'i) FormulaN \<Rightarrow> ('a, 'i, 'w) FormulaMaxN" where
    "toMaxN (a\<^sup>n\<^sup>p) = atomMaxN a"
  | "toMaxN (\<not>\<^sup>n\<^sup>p \<phi>) = negMaxN (toMaxN \<phi>)"
  | "toMaxN (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) = impMaxN (toMaxN \<phi>) (toMaxN \<psi>)"
  | "toMaxN (\<box>\<^sup>n\<^sup>p i \<phi>) = boxMaxN i (toMaxN \<phi>)"

primrec toMinN :: "('i, 'w) Relations \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> 'w FormulaMinN"
  where
    "toMinN \<rho> \<nu> (a\<^sup>n\<^sup>p) = atomMinN \<nu> a"
  | "toMinN \<rho> \<nu> (\<not>\<^sup>n\<^sup>p \<phi>) = negMinN (toMinN \<rho> \<nu> \<phi>)"
  | "toMinN \<rho> \<nu> (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) = impMinN (toMinN \<rho> \<nu> \<phi>) (toMinN \<rho> \<nu> \<psi>)"
  | "toMinN \<rho> \<nu> (\<box>\<^sup>n\<^sup>p i \<phi>) = boxMinN (\<rho> i) (toMinN \<rho> \<nu> \<phi>)"

text\<open>Faithfulness of the maximal shallow embedding, pointwise; the counterpart of
\<open>eval_iff_toMax\<close>.\<close>
theorem eval_iff_toMaxN: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi> \<longleftrightarrow> toMaxN \<phi> W \<rho> \<nu> w"
  by (induction \<phi> arbitrary: w) (auto simp: DefShallowN)

text\<open>Faithfulness of the minimal shallow embedding, on the full universe; the counterpart of
\<open>eval_full_iff_toMin\<close>.\<close>
theorem eval_full_iff_toMinN: "\<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi> \<longleftrightarrow> toMinN \<rho> \<nu> \<phi> w"
  by (induction \<phi> arbitrary: w) (auto simp: DefShallowN)

text\<open>Validity is preserved and reflected by the maximal shallow embedding; the counterpart of
\<open>valid_iff_maxValid\<close>.\<close>
theorem valid_iff_maxValidN:
  "(\<Turnstile>\<^sup>n\<^sup>p\<^bsub>TYPE('w)\<^esub> \<phi>) \<longleftrightarrow> ValidMaxN (toMaxN \<phi> :: ('a, 'i, 'w) FormulaMaxN)"
  by (auto simp: Valid_def ValidMaxN_def eval_iff_toMaxN)

section\<open>Multimodal logic: Hilbert calculi and soundness\label{sec:poly_multi_calculi}\<close>

subsection\<open>Schemata and hypotheses\<close>

text\<open>An axiom schema and a set of global hypotheses for the multimodal language; the counterparts
of \<open>PML.Multi.Schema\<close> and \<open>PML.Multi.Hyps\<close>.\<close>

type_synonym ('a, 'i) SchemaN = "('a, 'i) FormulaN \<Rightarrow> bool"
type_synonym ('a, 'i) HypsN = "('a, 'i) FormulaN \<Rightarrow> bool"

text\<open>The union of two schemata; the counterpart of the Lean \<open>Union (Schema Atom Agent)\<close>
instance.\<close>

definition SchemaUnionN :: "('a, 'i) SchemaN \<Rightarrow> ('a, 'i) SchemaN \<Rightarrow> ('a, 'i) SchemaN"
    (infixl "\<squnion>\<^sup>n\<^sup>p" 65)
  where "S\<^sub>1 \<squnion>\<^sup>n\<^sup>p S\<^sub>2 \<equiv> \<lambda>\<chi>. S\<^sub>1 \<chi> \<or> S\<^sub>2 \<chi>"

lemma SchemaUnionN_apply [simp]: "(S\<^sub>1 \<squnion>\<^sup>n\<^sup>p S\<^sub>2) \<chi> \<longleftrightarrow> (S\<^sub>1 \<chi> \<or> S\<^sub>2 \<chi>)"
  by (simp add: SchemaUnionN_def)

text\<open>The empty schema and the schemata of the modal cube, one family per agent, together with the
interaction axiom \<open>\<box>\<^sub>i\<phi> \<supset> \<box>\<^sub>j\<phi>\<close>; the counterparts of \<open>Schema.none\<close>, \<open>Schema.T\<close>, \<open>Schema.B\<close>,
\<open>Schema.Four\<close>, \<open>Schema.Five\<close>, \<open>Schema.D\<close> and \<open>Schema.Incl\<close>.\<close>

definition SchemaNoneN :: "('a, 'i) SchemaN" where "SchemaNoneN \<equiv> \<lambda>_. False"
definition SchemaTN :: "'i \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaTN i \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<phi>"
definition SchemaBN :: "'i \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaBN i \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i (\<diamond>\<^sup>n\<^sup>p i \<phi>)"
definition SchemaFourN :: "'i \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaFourN i \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i (\<box>\<^sup>n\<^sup>p i \<phi>)"
definition SchemaFiveN :: "'i \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaFiveN i \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = (\<diamond>\<^sup>n\<^sup>p i \<phi>) \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i (\<diamond>\<^sup>n\<^sup>p i \<phi>)"
definition SchemaDN :: "'i \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaDN i \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<diamond>\<^sup>n\<^sup>p i \<phi>"
definition SchemaInclN :: "'i \<Rightarrow> 'i \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaInclN i j \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p j \<phi>"

text\<open>The instances of an indexed schema for every agent; the counterpart of \<open>Schema.all\<close>.\<close>

definition SchemaAllN :: "('i \<Rightarrow> ('a, 'i) SchemaN) \<Rightarrow> ('a, 'i) SchemaN"
  where "SchemaAllN S \<equiv> \<lambda>\<chi>. \<exists>i. S i \<chi>"

lemma SchemaNoneN_apply [simp]: "\<not> SchemaNoneN \<phi>" by (simp add: SchemaNoneN_def)
lemma SchemaAllN_apply [simp]: "SchemaAllN S \<chi> \<longleftrightarrow> (\<exists>i. S i \<chi>)" by (simp add: SchemaAllN_def)

text\<open>Introduction for \<open>SchemaAllN\<close>. This has no Lean counterpart: Lean writes the anonymous
constructor \<open>\<langle>i, h\<chi>\<rangle>\<close> at each use.\<close>

text\<open>The introduction rules; the counterparts of \<open>Schema.T.intro\<close>, \<open>Schema.B.intro\<close>,
\<open>Schema.Four.intro\<close>, \<open>Schema.Five.intro\<close>, \<open>Schema.D.intro\<close> and \<open>Schema.Incl.intro\<close>.\<close>

lemma SchemaTN_intro: "SchemaTN i (\<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<phi>)" by (auto simp: SchemaTN_def)
lemma SchemaBN_intro: "SchemaBN i (\<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i (\<diamond>\<^sup>n\<^sup>p i \<phi>))" by (auto simp: SchemaBN_def)
lemma SchemaFourN_intro: "SchemaFourN i (\<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i (\<box>\<^sup>n\<^sup>p i \<phi>))"
  by (auto simp: SchemaFourN_def)
lemma SchemaFiveN_intro: "SchemaFiveN i ((\<diamond>\<^sup>n\<^sup>p i \<phi>) \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i (\<diamond>\<^sup>n\<^sup>p i \<phi>))"
  by (auto simp: SchemaFiveN_def)
lemma SchemaDN_intro: "SchemaDN i (\<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<diamond>\<^sup>n\<^sup>p i \<phi>)" by (auto simp: SchemaDN_def)
lemma SchemaInclN_intro: "SchemaInclN i j (\<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p j \<phi>)"
  by (auto simp: SchemaInclN_def)

text\<open>No hypotheses; the counterpart of \<open>Hyps.none\<close>.\<close>
definition HypsNoneN :: "('a, 'i) HypsN" where "HypsNoneN \<equiv> \<lambda>_. False"

lemma HypsNoneN_apply [simp]: "\<not> HypsNoneN \<phi>" by (simp add: HypsNoneN_def)

subsection\<open>Derivability\<close>

text\<open>Hilbert-style multimodal derivability from the global hypotheses \<open>\<Gamma>\<close> in the logic axiomatized
by \<open>Ax\<close>; the counterpart of \<open>PML.Multi.Deriv\<close>, with the same argument order and, under the
suffix rule of the header, the same rule names. There is one distribution axiom and one
necessitation rule per agent.\<close>

inductive DerivN :: "('a, 'i) SchemaN \<Rightarrow> ('a, 'i) HypsN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool"
  for Ax :: "('a, 'i) SchemaN" and \<Gamma> :: "('a, 'i) HypsN" where
  hypN: "\<Gamma> \<phi> \<Longrightarrow> DerivN Ax \<Gamma> \<phi>"
| axN: "Ax \<phi> \<Longrightarrow> DerivN Ax \<Gamma> \<phi>"
| h1N: "DerivN Ax \<Gamma> (\<phi> \<supset>\<^sup>n\<^sup>p (\<psi> \<supset>\<^sup>n\<^sup>p \<phi>))"
| h2N: "DerivN Ax \<Gamma> ((\<phi> \<supset>\<^sup>n\<^sup>p (\<psi> \<supset>\<^sup>n\<^sup>p \<gamma>)) \<supset>\<^sup>n\<^sup>p ((\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p (\<phi> \<supset>\<^sup>n\<^sup>p \<gamma>)))"
| h3N: "DerivN Ax \<Gamma> ((\<not>\<^sup>n\<^sup>p \<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p (\<psi> \<supset>\<^sup>n\<^sup>p \<phi>))"
| kN: "DerivN Ax \<Gamma> (\<box>\<^sup>n\<^sup>p i (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p (\<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i \<psi>))"
| mpN: "DerivN Ax \<Gamma> (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> DerivN Ax \<Gamma> \<phi> \<Longrightarrow> DerivN Ax \<Gamma> \<psi>"
| necN: "DerivN Ax \<Gamma> \<phi> \<Longrightarrow> DerivN Ax \<Gamma> (\<box>\<^sup>n\<^sup>p i \<phi>)"

text\<open>\<open>\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>\<close>: Lean's \<open>\<Gamma> \<turnstile>\<^sub>m[Ax] \<phi>\<close>. As in \<open>PMLinHOL_poly_calculi\<close> the notation is
attached to
an abbreviation with the first two arguments exchanged, since an Isabelle mixfix template consumes
the arguments of its constant in order.\<close>
abbreviation DerivFromN :: "('a, 'i) HypsN \<Rightarrow> ('a, 'i) SchemaN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool"
    ("_ \<turnstile>\<^sup>n\<^sup>p\<^bsub>_\<^esub> _" [50, 0, 50] 50)
  where "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<equiv> DerivN Ax \<Gamma> \<phi>"

text\<open>\<open>\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>\<close>: Lean's \<open>\<turnstile>\<^sub>m[Ax] \<phi>\<close>.\<close>
abbreviation ThmN :: "('a, 'i) SchemaN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool" ("\<turnstile>\<^sup>n\<^sup>p\<^bsub>_\<^esub> _" [0, 50] 50)
  where "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<equiv> DerivN Ax HypsNoneN \<phi>"

subsection\<open>The logics\<close>

text\<open>\<open>K\<^sub>n\<close>, \<open>KT\<^sub>n\<close> and \<open>S4\<^sub>n\<close>: the empty schema, the T family for every agent, and T
together with 4 for every agent.\<close>

definition Kn :: "('a, 'i) SchemaN" where "Kn \<equiv> SchemaNoneN"
definition KTn :: "('a, 'i) SchemaN" where "KTn \<equiv> SchemaAllN SchemaTN"
definition S4n :: "('a, 'i) SchemaN"
  where "S4n \<equiv> SchemaAllN SchemaTN \<squnion>\<^sup>n\<^sup>p SchemaAllN SchemaFourN"
text\<open>\<open>S5\<^sub>n\<close>, the logic of knowledge of \<open>n\<close> agents.\<close>
definition S5n :: "('a, 'i) SchemaN"
  where "S5n \<equiv> SchemaAllN SchemaTN \<squnion>\<^sup>n\<^sup>p SchemaAllN SchemaFiveN"
text\<open>\<open>KD45\<^sub>n\<close>, the logic of belief of \<open>n\<close> agents.\<close>
definition KD45n :: "('a, 'i) SchemaN"
  where "KD45n \<equiv> SchemaAllN SchemaDN \<squnion>\<^sup>n\<^sup>p SchemaAllN SchemaFourN \<squnion>\<^sup>n\<^sup>p SchemaAllN SchemaFiveN"
text\<open>K with the interaction axiom \<open>\<box>\<^sub>i\<phi> \<supset> \<box>\<^sub>j\<phi>\<close>.\<close>
definition KIncl :: "'i \<Rightarrow> 'i \<Rightarrow> ('a, 'i) SchemaN" where "KIncl i j \<equiv> SchemaInclN i j"

named_theorems DefLogicN
declare Kn_def[DefLogicN] KTn_def[DefLogicN] S4n_def[DefLogicN] S5n_def[DefLogicN]
  KD45n_def[DefLogicN] KIncl_def[DefLogicN]

subsection\<open>Structural properties and derived rules\<close>

text\<open>Derivations are monotone in the schemata and in the hypotheses; the counterpart of
\<open>Deriv.mono\<close>.\<close>
lemma DerivN_mono: assumes "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "\<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi>" and "\<forall>\<chi>. \<Gamma> \<chi> \<longrightarrow> \<Gamma>' \<chi>" shows "\<Gamma>'
    \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax'\<^esub> \<phi>"
  using assms by (induction rule: DerivN.induct) (auto intro: DerivN.intros)

text\<open>Weakening of the logic; the counterpart of \<open>Deriv.weaken_logic\<close>.\<close>
lemma weaken_logicN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax'\<^esub> \<phi>"
  using DerivN_mono by blast

text\<open>Weakening of the hypotheses, and the special case of a theorem, which holds under any
hypotheses; the counterparts of \<open>Deriv.weaken_hyps\<close> and \<open>Deriv.of_theorem\<close>.\<close>
lemma weaken_hypsN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<forall>\<chi>. \<Gamma> \<chi> \<longrightarrow> \<Gamma>' \<chi> \<Longrightarrow> \<Gamma>' \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  using DerivN_mono by blast

lemma of_theoremN: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  using weaken_hypsN by fastforce

text\<open>The identity law and hypothetical syllogism; the counterparts of \<open>Deriv.imp_self\<close> and
\<open>Deriv.imp_trans\<close>.\<close>
lemma imp_selfN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p \<phi>"
  by (metis DerivN.h1N DerivN.h2N DerivN.mpN)

lemma imp_transN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p \<psi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<psi> \<supset>\<^sup>n\<^sup>p \<gamma> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p \<gamma>"
  by (metis DerivN.h1N DerivN.h2N DerivN.mpN)

text\<open>Weakening by an antecedent, composition and explosion; the counterparts of
\<open>Deriv.imp_weaken\<close>, \<open>Deriv.imp_comp\<close> and \<open>Deriv.explosion\<close>.\<close>
lemma imp_weakenN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<chi> \<supset>\<^sup>n\<^sup>p \<phi>"
  by (metis DerivN.h1N DerivN.mpN)

lemma imp_compN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> (\<psi> \<supset>\<^sup>n\<^sup>p \<gamma>) \<supset>\<^sup>n\<^sup>p ((\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p (\<phi> \<supset>\<^sup>n\<^sup>p \<gamma>))"
  by (metis DerivN.h1N DerivN.h2N imp_transN)

lemma explosionN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<not>\<^sup>n\<^sup>p \<phi> \<supset>\<^sup>n\<^sup>p (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>)"
  by (metis DerivN.h1N DerivN.h3N imp_transN)

text\<open>Regularity: every \<open>\<box>\<^sub>i\<close> is monotone with respect to derivable implications, and under a
boxed implication it distributes over modus ponens; the counterparts of \<open>Deriv.box_mono\<close> and
\<open>Deriv.box_mp\<close>.\<close>
lemma box_monoN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p \<psi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>n\<^sup>p i \<phi> \<supset>\<^sup>n\<^sup>p \<box>\<^sup>n\<^sup>p i \<psi>"
  by (metis DerivN.kN DerivN.mpN DerivN.necN)

lemma box_mpN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>n\<^sup>p i (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>n\<^sup>p i \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>n\<^sup>p i \<psi>"
  by (metis DerivN.kN DerivN.mpN)

subsection\<open>Local consequence\<close>

text\<open>Nested implication with the head hypothesis innermost; the counterpart of
\<open>PML.Multi.impList\<close>, with Lean's \<open>impList_nil\<close> and \<open>impList_cons\<close>.\<close>

primrec impList :: "('a, 'i) FormulaN list \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> ('a, 'i) FormulaN" where
    "impList [] \<phi> = \<phi>"
  | "impList (\<chi> # L) \<phi> = impList L (\<chi> \<supset>\<^sup>n\<^sup>p \<phi>)"

lemmas impList_nil = impList.simps(1)
lemmas impList_cons = impList.simps(2)

text\<open>The counterpart of \<open>Deriv.impList_of_theorem\<close>.\<close>
lemma impList_of_theoremN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi>"
  by (induction L arbitrary: \<phi>) (auto intro: imp_weakenN)

text\<open>The counterpart of \<open>Deriv.impList_mp\<close>.\<close>
lemma impList_mpN:
  "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<psi>"
proof (induction L arbitrary: \<phi> \<psi>)
  case Nil
  then show ?case by (simp add: DerivN.mpN)
next
  case (Cons \<chi> L)
  then show ?case
    by (metis impList_cons impList_of_theoremN DerivN.h2N)
qed

text\<open>The counterpart of \<open>Deriv.impList_hyp\<close>.\<close>
lemma impList_hypN: "MemL \<chi> L \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<chi>"
proof (induction L)
  case Nil
  then show ?case by simp
next
  case (Cons a L)
  then show ?case
    by (metis MemL.simps(2) impList_cons impList_mpN impList_of_theoremN
        imp_selfN DerivN.h1N)
qed

text\<open>The counterpart of \<open>Deriv.impList_mono\<close>.\<close>
lemma impList_monoN:
  "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> L' \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L' \<phi>"
proof (induction L arbitrary: \<phi>)
  case Nil
  then show ?case using impList_of_theoremN by simp
next
  case (Cons a L)
  then show ?case
    by (metis MemL.simps(2) impList_cons impList_hypN impList_mpN)
qed

text\<open>The counterparts of \<open>Deriv.impList_apply\<close> and \<open>Deriv.impList_imp_trans\<close>.\<close>
lemma impList_applyN:
  "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p \<psi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<psi>"
  using impList_mpN impList_of_theoremN by blast

lemma impList_imp_transN:
  "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<psi> \<supset>\<^sup>n\<^sup>p \<gamma>)
     \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<phi> \<supset>\<^sup>n\<^sup>p \<gamma>)"
  using impList_mpN[OF impList_applyN[OF imp_compN]] by blast

subsection\<open>Negation\<close>

text\<open>Double negation elimination and introduction; the counterparts of \<open>Deriv.dne\<close> and
\<open>Deriv.dni\<close>.\<close>

lemma dneN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>) \<supset>\<^sup>n\<^sup>p \<phi>"
  by (meson DerivN.mpN DerivN.h1N DerivN.h2N DerivN.h3N)

lemma dniN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>)"
  using DerivN.mpN[OF DerivN.h3N dneN] .

text\<open>Contraposition; the counterpart of \<open>Deriv.contrapos\<close>.\<close>
lemma contraposN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<psi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<phi>)"
proof -
  let ?L = "[\<phi> \<supset>\<^sup>n\<^sup>p \<psi>]"
  have hhyp: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList ?L (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>)"
    using impList_hypN[of "\<phi> \<supset>\<^sup>n\<^sup>p \<psi>" ?L] by simp
  have d1: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList ?L (\<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>) \<supset>\<^sup>n\<^sup>p \<psi>)"
    using impList_imp_transN[OF impList_of_theoremN[OF dneN] hhyp] .
  have d2: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList ?L (\<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>) \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<psi>))"
    using impList_imp_transN[OF d1 impList_of_theoremN[OF dniN]] .
  have "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList ?L (\<not>\<^sup>n\<^sup>p \<psi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<phi>)"
    using impList_applyN[OF DerivN.h3N d2] .
  then show ?thesis by simp
qed

text\<open>The counterpart of \<open>Deriv.neg_of_imp_neg\<close>.\<close>
lemma neg_of_imp_negN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<phi>) \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<phi>"
by (metis contraposN dniN explosionN h2N imp_transN mpN)

text\<open>Reductio; the counterpart of \<open>Deriv.reductio\<close>.\<close>
lemma reductioN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p ((\<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<phi>)"
by (metis contraposN impList_applyN impList_nil imp_compN neg_of_imp_negN)

text\<open>The counterpart of \<open>Deriv.imp_app\<close>.\<close>
lemma imp_appN: "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>n\<^sup>p ((\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<supset>\<^sup>n\<^sup>p \<psi>)"
  by (meson DerivN.mpN DerivN.h1N DerivN.h2N)

subsection\<open>Modal lifting\<close>

text\<open>Necessitation under hypotheses, for agent \<open>i\<close>; the counterpart of \<open>Deriv.impList_box\<close>.\<close>
lemma impList_boxN:
  "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (map (boxN i) L) (\<box>\<^sup>n\<^sup>p i \<phi>)"
proof (induction L arbitrary: \<phi>)
  case Nil
  then show ?case by (simp add: DerivN.necN)
next
  case (Cons \<chi> L)
  then show ?case by (metis impList_applyN[OF DerivN.kN] impList_cons list.simps(9))
qed

subsection\<open>Soundness on classes of bounded frames\<close>

text\<open>Global truth in one bounded multimodal model; the counterpart of \<open>PML.Multi.GlobalTrue\<close>.\<close>

definition GlobalTrue ::
    "'w Universe \<Rightarrow> ('i, 'w) Relations \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool"
  where "GlobalTrue W \<rho> \<nu> \<phi> \<equiv> \<forall>w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi>"

text\<open>A class of bounded frames with one relation per agent, and validity on it; the counterparts of
\<open>PML.Multi.FrameClass\<close> and \<open>PML.Multi.ValidOnFrames\<close>.\<close>

type_synonym ('i, 'w) FrameClassN = "'w Universe \<Rightarrow> ('i, 'w) Relations \<Rightarrow> bool"

definition ValidOnFramesN :: "('i, 'w) FrameClassN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool"
  where "ValidOnFramesN C \<phi> \<equiv> \<forall>W \<rho> \<nu> w. C W \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi>"

text\<open>A schema is sound for a class of bounded frames when each of its instances is valid on that
class; the counterpart of \<open>PML.Multi.SchemaSoundOn\<close>.\<close>

definition SchemaSoundOn :: "('i, 'w) FrameClassN \<Rightarrow> ('a, 'i) SchemaN \<Rightarrow> bool"
  where "SchemaSoundOn C Ax \<equiv> \<forall>\<chi>. Ax \<chi> \<longrightarrow> ValidOnFramesN C \<chi>"

text\<open>The counterparts of \<open>SchemaSoundOn.union\<close> and \<open>SchemaSoundOn.mono\<close>.\<close>

lemma SchemaSoundOn_union:
  "SchemaSoundOn C S\<^sub>1 \<Longrightarrow> SchemaSoundOn C S\<^sub>2 \<Longrightarrow> SchemaSoundOn C (S\<^sub>1 \<squnion>\<^sup>n\<^sup>p S\<^sub>2)"
  by (auto simp: SchemaSoundOn_def)

lemma SchemaSoundOn_mono: assumes "SchemaSoundOn C Ax" and "\<And>W \<rho>. C' W \<rho> \<Longrightarrow> C W \<rho>" shows
    "SchemaSoundOn C' Ax"
  using assms by (auto simp: SchemaSoundOn_def ValidOnFramesN_def)

text\<open>Soundness of the instances of an indexed schema for every agent; the counterpart of
\<open>SchemaSoundOn.all\<close>.\<close>

lemma SchemaSoundOn_all: fixes S :: "'i \<Rightarrow> ('a, 'i) SchemaN" and C :: "'i \<Rightarrow> ('i, 'w) FrameClassN"
    assumes "\<And>i. SchemaSoundOn (C i) (S i)" shows "SchemaSoundOn (\<lambda>W \<rho>. \<forall>i. C i W \<rho>) (SchemaAllN S)"
  using assms
  by (metis (mono_tags, lifting) SchemaAllN_apply SchemaSoundOn_def SchemaSoundOn_mono)

text\<open>Soundness for global consequence over a class of bounded frames; the counterpart of
\<open>PML.Multi.soundness_on\<close>.\<close>

theorem soundness_onN: assumes "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundOn C Ax" and "C W \<rho>" and "\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrue W \<rho> \<nu> \<gamma>" shows "GlobalTrue W \<rho> \<nu> \<phi>"
  using assms
proof (induction rule: DerivN.induct)
  case (axN \<phi>) then show ?case
    by (auto simp: SchemaSoundOn_def ValidOnFramesN_def GlobalTrue_def)
next
  case (necN \<phi> i) then show ?case by (auto simp: GlobalTrue_def)
qed (auto simp: GlobalTrue_def)

text\<open>Soundness for theorems; the counterpart of \<open>PML.Multi.soundness_theorem_on\<close>.\<close>

theorem soundness_theorem_onN: assumes "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundOn C Ax" shows "ValidOnFramesN
    C \<phi>"
  by (metis (mono_tags, opaque_lifting) GlobalTrue_def HypsNoneN_apply ValidOnFramesN_def assms(1,2)
      soundness_onN)

text\<open>Contrapositive form; the counterpart of \<open>PML.Multi.not_deriv_of_counterexample_on\<close>.\<close>

theorem not_deriv_of_counterexample_onN: assumes "SchemaSoundOn C Ax" and "C W \<rho>" and "W w" and "\<not>
    \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi>" shows "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>)"
  by (metis ValidOnFramesN_def assms soundness_theorem_onN)

subsubsection\<open>Soundness of the individual schemata, per agent\<close>

text\<open>Soundness of the individual schemata, per agent: T for agent \<open>i\<close> is valid on the frames whose
\<open>i\<close>-relation is reflexive, and 4, 5, D and the inclusion schema on those whose \<open>i\<close>-relation is
transitive, Euclidean, serial within the admitted worlds, or contains the \<open>j\<close>-relation. Each is one
lemma whose instance is discharged by automation with the frame condition instantiated explicitly,
in the style of \<open>PMLinHOL_poly_soundness\<close>; the counterparts of \<open>PML.Multi.T_sound\<close>,
\<open>Four_sound\<close>, \<open>Five_sound\<close>, \<open>D_sound\<close> and \<open>Incl_sound\<close>. Lean's \<open>B_sound\<close> has no counterpart
here: none of the logics of either side contains B.\<close>

lemma T_soundN: "SchemaSoundOn (\<lambda>W \<rho>. Reflexive (\<rho> i)) (SchemaTN i :: ('a, 'i) SchemaN)"
  by (smt (verit, ccfv_SIG) ReflexiveD SchemaSoundOn_def SchemaTN_def ValidOnFramesN_def
      eval.simps(3,4))

lemma Four_soundN: "SchemaSoundOn (\<lambda>W \<rho>. Transitive (\<rho> i)) (SchemaFourN i :: ('a, 'i) SchemaN)"
  by (smt (verit, del_insts) SchemaFourN_def SchemaSoundOn_def TransitiveD ValidOnFramesN_def
      eval.simps(3,4))

lemma Five_soundN: "SchemaSoundOn (\<lambda>W \<rho>. Euclidean (\<rho> i)) (SchemaFiveN i :: ('a, 'i) SchemaN)"
  by (smt (verit) Euclidean_def SchemaFiveN_def SchemaSoundOn_def ValidOnFramesN_def diamondN_def
      eval.simps(2,3,4))

lemma D_soundN: "SchemaSoundOn (\<lambda>W \<rho>. SerialOn W (\<rho> i)) (SchemaDN i :: ('a, 'i) SchemaN)"
  unfolding SchemaSoundOn_def ValidOnFramesN_def SchemaDN_def
  by (auto simp: diamondN_def dest: SerialOnD)

lemma Incl_soundN:
  "SchemaSoundOn (\<lambda>W \<rho>. \<forall>x y. \<rho> j x y \<longrightarrow> \<rho> i x y) (SchemaInclN i j :: ('a, 'i) SchemaN)"
  unfolding SchemaSoundOn_def ValidOnFramesN_def SchemaInclN_def by auto

subsubsection\<open>Soundness of the logics\<close>

text\<open>Soundness of \<open>K\<^sub>n\<close>, \<open>KT\<^sub>n\<close> and \<open>S4\<^sub>n\<close>: all bounded frames, the frames all of whose
relations are reflexive, and the frames all of whose relations are reflexive and transitive.\<close>

lemma Kn_sound: "SchemaSoundOn (\<lambda>W (\<rho> :: ('i, 'w) Relations). True) (Kn :: ('a, 'i) SchemaN)"
  by (simp add: SchemaSoundOn_def Kn_def)

lemma KTn_sound:
  "SchemaSoundOn (\<lambda>W (\<rho> :: ('i, 'w) Relations). \<forall>i. Reflexive (\<rho> i)) (KTn :: ('a, 'i) SchemaN)"
  unfolding KTn_def by (rule SchemaSoundOn_all) (rule T_soundN)

lemma S4n_sound:
  "SchemaSoundOn (\<lambda>W (\<rho> :: ('i, 'w) Relations). \<forall>i. Reflexive (\<rho> i) \<and> Transitive (\<rho> i))
     (S4n :: ('a, 'i) SchemaN)"
  unfolding S4n_def
  by (smt (verit, del_insts) Four_soundN KTn_def KTn_sound SchemaSoundOn_all SchemaSoundOn_mono
      SchemaSoundOn_union)

text\<open>\<open>S5\<^sub>n\<close> is sound for the frames all of whose relations are equivalences; the \<open>5\<close> instances are
reached through \<open>equivalenceFrame_iff_reflexive_euclidean\<close>.\<close>
lemma S5n_sound:
  "SchemaSoundOn (\<lambda>W (\<rho> :: ('i, 'w) Relations). \<forall>i. EquivalenceFrame (\<rho> i))
     (S5n :: ('a, 'i) SchemaN)"
  unfolding S5n_def
  by (smt (verit, del_insts) Five_soundN KTn_def KTn_sound SchemaSoundOn_all SchemaSoundOn_mono
      SchemaSoundOn_union equivalenceFrame_iff_reflexive_euclidean)

lemma KD45n_sound:
  "SchemaSoundOn
     (\<lambda>W (\<rho> :: ('i, 'w) Relations). \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i))
     (KD45n :: ('a, 'i) SchemaN)"
  unfolding KD45n_def
proof (rule SchemaSoundOn_union, rule SchemaSoundOn_union)
  show "SchemaSoundOn
          (\<lambda>W (\<rho> :: ('i, 'w) Relations).
             \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i))
          (SchemaAllN SchemaDN :: ('a, 'i) SchemaN)"
    by (rule SchemaSoundOn_mono[OF SchemaSoundOn_all[OF D_soundN]]) simp
  show "SchemaSoundOn
          (\<lambda>W (\<rho> :: ('i, 'w) Relations).
             \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i))
          (SchemaAllN SchemaFourN :: ('a, 'i) SchemaN)"
    by (rule SchemaSoundOn_mono[OF SchemaSoundOn_all[OF Four_soundN]]) simp
  show "SchemaSoundOn
          (\<lambda>W (\<rho> :: ('i, 'w) Relations).
             \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i))
          (SchemaAllN SchemaFiveN :: ('a, 'i) SchemaN)"
    by (rule SchemaSoundOn_mono[OF SchemaSoundOn_all[OF Five_soundN]]) simp
qed

lemma KIncl_sound:
  "SchemaSoundOn (\<lambda>W (\<rho> :: ('i, 'w) Relations). \<forall>x y. \<rho> j x y \<longrightarrow> \<rho> i x y)
     (KIncl i j :: ('a, 'i) SchemaN)"
  unfolding KIncl_def by (rule Incl_soundN)

end
