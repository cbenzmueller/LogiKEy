(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Public announcement logic: semantics, the maximal shallow embedding,
reduction\label{sec:poly_pal}\<close>

text\<open>This theory is the parallel of the two Lean 4 modules \<open>PML/PAL/Semantics.lean\<close> and
\<open>PML/PAL/Calculus.lean\<close>, polymorphic in the world type \<open>'w\<close> and the atom type \<open>'a\<close>. The two
sections below are the two modules.

A public announcement \<open>[\<psi>]\<phi>\<close> says that \<open>\<phi>\<close> holds after the truthful announcement of \<open>\<psi>\<close>. The deep
embedding of \<open>PMLinHOL_poly_deep\<close> evaluates a formula in a model \<open>\<langle>W,\<rho>,\<nu>\<rangle>\<close> whose universe \<open>W\<close> is
an explicit parameter, and this is exactly what an announcement needs: \<open>[\<psi>]\<phi>\<close> is true at \<open>w\<close> when,
if \<open>\<psi>\<close> is true at \<open>w\<close>, then \<open>\<phi>\<close> is true at \<open>w\<close> in the model whose universe has been cut down to the
\<open>\<psi>\<close>-worlds. No new model is built; only \<open>W\<close> changes, so the universe is the one argument of the
truth predicate that moves in the recursion, and it is therefore written after the formula, as in
Lean.

The maximal shallow embedding of \<open>PMLinHOL_poly_shallow\<close> carries the universe as an argument and
therefore expresses announcements directly (\<open>annS\<close>, \<open>toMaxAP\<close>, \<open>eval_iff_toMax\<close>). The minimal
shallow embedding has no universe to restrict and does not express them at all; this is the first
place in the development where the two shallow embeddings come apart.

Announcements are eliminated \<^emph>\<open>innermost first\<close>, without the complexity measure of the textbook
reduction and in particular without any numeric measure: \<open>annStatic \<psi> \<phi>\<close> is \<open>[\<psi>]\<phi>\<close> for
announcement-free \<open>\<psi>\<close> and \<open>\<phi>\<close>, defined by \<^emph>\<open>structural\<close> recursion on \<open>\<phi>\<close>, and \<open>reduce\<close> applies it
bottom-up, so that each of its recursive calls has already removed the announcements of its
argument. Truth is preserved (\<open>eval_reduce\<close>) and so is derivability (\<open>deriv_reduce\<close>), which yields
completeness by reduction to the static logic.

Soundness is stated for \<^bold>\<open>classes of relations only\<close>. An announcement restricts \<open>W\<close>, which preserves
every condition on \<open>\<rho>\<close> alone, but not the conditions relativised to the admitted worlds whose
witness must itself be admitted --- \<open>SerialOn\<close> of \<open>PMLinHOL_poly_cube\<close> is the example, and
\<open>PMLinHOL_poly_pal_tests\<close> proves that announcements do not preserve the validity of D on serial
bounded frames. There is therefore no sound KD version of this semantics, and public announcement
logic is given here for K, KT, S4 and S5.

\<^bold>\<open>The borrowing device of the calculus.\<close> \<open>PML/PAL/Calculus.lean\<close> does not derive the propositional
and modal facts it needs from H1--H3; it reads a unimodal formula over the
\<^emph>\<open>type of announcement formulas\<close> as atoms (\<open>interp\<close>), transfers K-derivations along that reading
(\<open>ofDeep\<close>), and proves each needed K-theorem semantically (\<open>ofValid\<close>). The device needs a formula
type whose atoms can be instantiated, and it is therefore unavailable over the fixed signature type
\<open>\<S>\<close> of the AFP entry; here the formula datatype \<open>'a PMLP\<close> is polymorphic in its atoms and can be
instantiated at \<open>'a PALP\<close>, so \<open>interp\<close>, \<open>ofDeep\<close> and \<open>ofValid\<close> below are the Lean definitions, and
the four facts are one \<open>ofValid\<close> call each. The only difference is that Lean's \<open>ofValid\<close> takes
validity over \<^emph>\<open>every\<close> world type, because its \<open>K_iff\<close> quantifies over world types inside the
statement, whereas \<open>K_iff\<close> of \<open>PMLinHOL_poly_completeness\<close> is stated at the canonical world type;
\<open>ofValid\<close> therefore asks for validity at \<open>('a PALP) Canon\<close>, which is weaker and still all the
tautologies provide.

\<^bold>\<open>Names.\<close> Those of the Lean modules, with the suffix \<open>AP\<close> --- the \<open>A\<close> for the announcement layer and
the \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> --- wherever the Lean name is already taken inside this theory's
imports. That is the case for the derived \<open>AndAP\<close> and \<open>DiaAP\<close>, for \<open>evalAP\<close>, \<open>toMaxAP\<close>, \<open>DerivAP\<close>
and its rules \<open>axAP\<close>, \<open>h1AP\<close>, \<open>h2AP\<close>, \<open>h3AP\<close>, \<open>kAP\<close>, \<open>mpAP\<close>, \<open>necAP\<close>, for \<open>imp_selfAP\<close>,
\<open>imp_transAP\<close>, and for \<open>soundnessAP\<close>, \<open>completeness_of_classAP\<close>, \<open>K_iffAP\<close>, \<open>KT_iffAP\<close>,
\<open>S4_iffAP\<close> and \<open>S5_iffAP\<close>; \<open>soundness_theoremAP\<close> and \<open>not_deriv_of_counterexampleAP\<close> are the
announcement forms of the static \<open>soundness_theorem\<close> and \<open>not_deriv_of_counterexample\<close>, which the
Lean module does not restate. Everything else keeps
Lean's name verbatim: \<open>embed\<close>, \<open>eval_embed\<close>, \<open>annS\<close>, \<open>eval_iff_toMax\<close>, \<open>annStatic\<close>, \<open>reduce\<close>,
\<open>eval_annStatic\<close>, \<open>eval_reduce\<close>, \<open>interp\<close>, \<open>ofDeep\<close>, \<open>ofValid\<close>, \<open>neg_congr\<close>, \<open>imp_congr\<close>,
\<open>box_congr\<close>, the eight reduction axioms \<open>red_atom\<^sub>1\<close> to \<open>red_box\<^sub>2\<close>, the two announcement rules
\<open>ann_mono\<close> and \<open>ann_congr\<close>, \<open>deriv_annStatic\<close>, \<open>deriv_reduce\<close> and \<open>deriv_of_static\<close>. The datatype
itself and its constructors follow \<open>PMLinHOL_poly_deep\<close> rather than Lean, whose \<open>PAL.Formula\<close> and
\<open>PAL.Formula.atom\<close> live in a namespace that Isabelle has no counterpart for: they are \<open>PALP\<close>,
\<open>AtmAP\<close>, \<open>NotAP\<close>, \<open>ImpAP\<close>, \<open>BoxAP\<close> and \<open>AnnAP\<close>, as \<open>PMLinHOL_poly_deep\<close> has \<open>PMLP\<close>, \<open>AtmP\<close>, \<open>NotP\<close>,
\<open>ImpP\<close> and \<open>BoxP\<close> for \<open>Deep.Formula\<close>. The notation marks the announcement layer with an \<open>\<^sup>a\<close> and the
chain with a \<open>\<^sup>p\<close>, following \<open>PMLinHOL_poly_calculi\<close>.

Six Lean names of the announcement calculus are unavailable here. The names
\<open>soundness\<close>, \<open>completeness_of_class\<close>, \<open>K_iff\<close>, \<open>KT_iff\<close>, \<open>S4_iff\<close> and \<open>S5_iff\<close> are already
those of the \<^emph>\<open>static\<close> results of \<open>PMLinHOL_poly_soundness\<close> and
\<open>PMLinHOL_poly_completeness\<close>, which this theory imports and uses in the very proofs of their
announcement counterparts; re-binding them would hide the static facts behind
their announcement namesakes in everything downstream. The suffixed names are therefore the only
ones given.

Two Lean declarations have no counterpart. The local abbreviation \<open>PAL.Deriv.A\<close>, which wraps an
announcement formula as a unimodal atom, is written out as \<open>_\<^sup>d\<^sup>p\<close> at each use. And Lean states
soundness and completeness with the quantifier over models spelled out at each occurrence, where
this theory introduces \<open>ValidOnClassAP\<close>, the announcement counterpart of \<open>ValidOnClass\<close> of
\<open>PMLinHOL_poly_soundness\<close>.

As in \<open>PMLinHOL_poly_shallow\<close> the imports are the two Lean ones, \<open>PML/Deep.lean\<close> with the
completeness chain above it and \<open>PML/MaximalShallow.lean\<close>; \<open>PMLinHOL_poly_translations\<close> is not
among them, which is why the maximal shallow translation of announcements can be told apart from
its \<open>toMax\<close> by name alone.\<close>

theory PMLinHOL_poly_pal
  imports PMLinHOL_poly_completeness PMLinHOL_poly_shallow
begin

subsection\<open>Formulas with public announcements\<close>

text\<open>\<open>[\<psi>]\<^sup>a\<^sup>p\<phi>\<close> is the announcement of \<open>\<psi>\<close> followed by \<open>\<phi>\<close>; the counterpart of
\<open>PML.PAL.Formula\<close>, polymorphic in the atoms exactly as it is.\<close>

datatype 'a PALP =
    AtmAP 'a                 ("_\<^sup>a\<^sup>p")
  | NotAP "'a PALP"          ("\<not>\<^sup>a\<^sup>p")
  | ImpAP "'a PALP" "'a PALP" (infixr "\<supset>\<^sup>a\<^sup>p" 93)
  | BoxAP "'a PALP"          ("\<box>\<^sup>a\<^sup>p")
  | AnnAP "'a PALP" "'a PALP" ("[_]\<^sup>a\<^sup>p_" [0, 1000] 1000)

text\<open>The two derived connectives of \<open>PML.PAL.Formula\<close>, \<open>conj\<close> and \<open>diamond\<close>.\<close>

definition AndAP :: "'a PALP \<Rightarrow> 'a PALP \<Rightarrow> 'a PALP" (infixr "\<and>\<^sup>a\<^sup>p" 95)
  where "\<phi> \<and>\<^sup>a\<^sup>p \<psi> \<equiv> \<not>\<^sup>a\<^sup>p (\<phi> \<supset>\<^sup>a\<^sup>p \<not>\<^sup>a\<^sup>p \<psi>)"
definition DiaAP :: "'a PALP \<Rightarrow> 'a PALP" ("\<diamond>\<^sup>a\<^sup>p")
  where "\<diamond>\<^sup>a\<^sup>p \<phi> \<equiv> \<not>\<^sup>a\<^sup>p (\<box>\<^sup>a\<^sup>p (\<not>\<^sup>a\<^sup>p \<phi>))"

subsection\<open>Truth, with the universe as the argument that announcements change\<close>

text\<open>The counterpart of \<open>PML.PAL.eval\<close>: the universe comes after the formula, because it is the
argument that the recursion changes.\<close>

primrec evalAP :: "'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PALP \<Rightarrow> 'w Universe \<Rightarrow> 'w \<Rightarrow> bool"
  where
    "evalAP \<rho> \<nu> (a\<^sup>a\<^sup>p) = (\<lambda>W w. \<nu> a w)"
  | "evalAP \<rho> \<nu> (\<not>\<^sup>a\<^sup>p \<phi>) = (\<lambda>W w. \<not> evalAP \<rho> \<nu> \<phi> W w)"
  | "evalAP \<rho> \<nu> (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) = (\<lambda>W w. evalAP \<rho> \<nu> \<phi> W w \<longrightarrow> evalAP \<rho> \<nu> \<psi> W w)"
  | "evalAP \<rho> \<nu> (\<box>\<^sup>a\<^sup>p \<phi>) = (\<lambda>W w. \<forall>v. W v \<longrightarrow> \<rho> w v \<longrightarrow> evalAP \<rho> \<nu> \<phi> W v)"
  | "evalAP \<rho> \<nu> ([\<psi>]\<^sup>a\<^sup>p \<phi>) =
       (\<lambda>W w. evalAP \<rho> \<nu> \<psi> W w \<longrightarrow> evalAP \<rho> \<nu> \<phi> (\<lambda>x. W x \<and> evalAP \<rho> \<nu> \<psi> W x) w)"

text\<open>Relative truth in the notation of \<open>PMLinHOL_poly_deep\<close>. As with \<open>DerivFromP\<close> of
\<open>PMLinHOL_poly_calculi\<close>, the notation is attached to an abbreviation that reorders the arguments,
because an Isabelle mixfix template consumes the arguments of its constant in order.\<close>

abbreviation RelativeTruthAP ::
    "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'w \<Rightarrow> 'a PALP \<Rightarrow> bool"
    ("\<langle>_,_,_\<rangle>,_ \<Turnstile>\<^sup>a\<^sup>p _")
  where "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p \<phi> \<equiv> evalAP \<rho> \<nu> \<phi> W w"

text\<open>Validity on every model whose accessibility relation lies in the class \<open>C\<close>, as
\<open>ValidOnClass\<close> of \<open>PMLinHOL_poly_soundness\<close> for the static fragment. Lean spells this quantifier
out at each occurrence.\<close>

definition ValidOnClassAP :: "('w Relation \<Rightarrow> bool) \<Rightarrow> 'a PALP \<Rightarrow> bool"
  where "ValidOnClassAP C \<phi> \<equiv> \<forall>W \<rho> \<nu> w. C \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p \<phi>"

named_theorems DefAP
declare AndAP_def[DefAP,simp] DiaAP_def[DefAP,simp]

subsection\<open>The static, announcement-free fragment\<close>

text\<open>The counterpart of \<open>PML.PAL.embed\<close>.\<close>

primrec embed :: "'a PMLP \<Rightarrow> 'a PALP" where
    "embed (a\<^sup>d\<^sup>p) = a\<^sup>a\<^sup>p"
  | "embed (\<not>\<^sup>d\<^sup>p \<phi>) = \<not>\<^sup>a\<^sup>p (embed \<phi>)"
  | "embed (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) = embed \<phi> \<supset>\<^sup>a\<^sup>p embed \<psi>"
  | "embed (\<box>\<^sup>d\<^sup>p \<phi>) = \<box>\<^sup>a\<^sup>p (embed \<phi>)"

text\<open>The embedding of a static formula has the truth of the static formula, in every universe; the
counterpart of \<open>PML.PAL.eval_embed\<close>.\<close>

theorem eval_embed: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p embed \<chi> \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>"
  by (induction \<chi> arbitrary: w) auto

subsection\<open>The maximal shallow embedding\<close>

text\<open>The shallow announcement: it restricts the universe argument of its second component. The
counterpart of \<open>PML.PAL.annS\<close>.\<close>

definition annS :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x"
  where "annS \<psi> \<phi> \<equiv> \<lambda>W \<rho> \<nu> w. \<psi> W \<rho> \<nu> w \<longrightarrow> \<phi> (\<lambda>x. W x \<and> \<psi> W \<rho> \<nu> x) \<rho> \<nu> w"

declare annS_def[DefAP,simp]

text\<open>The translation into the maximal shallow embedding; the counterpart of \<open>PML.PAL.toMax\<close>.\<close>

primrec toMaxAP :: "'a PALP \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" where
    "toMaxAP (a\<^sup>a\<^sup>p) = a\<^sup>s\<^sup>p"
  | "toMaxAP (\<not>\<^sup>a\<^sup>p \<phi>) = \<not>\<^sup>s\<^sup>p (toMaxAP \<phi>)"
  | "toMaxAP (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) = toMaxAP \<phi> \<supset>\<^sup>s\<^sup>p toMaxAP \<psi>"
  | "toMaxAP (\<box>\<^sup>a\<^sup>p \<phi>) = \<box>\<^sup>s\<^sup>p (toMaxAP \<phi>)"
  | "toMaxAP ([\<psi>]\<^sup>a\<^sup>p \<phi>) = annS (toMaxAP \<psi>) (toMaxAP \<phi>)"

text\<open>Faithfulness of the maximal shallow embedding of announcements, with the universe generalised;
the counterpart of \<open>PML.PAL.eval_iff_toMax\<close>.\<close>

theorem eval_iff_toMax: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p \<phi> \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p toMaxAP \<phi>"
  by (induction \<phi> arbitrary: W w) (auto simp: DefSP)

subsection\<open>Reduction to the static fragment\<close>

text\<open>\<open>annStatic \<psi> \<phi>\<close> is \<open>[\<psi>]\<phi>\<close> for static \<open>\<psi>\<close> and \<open>\<phi>\<close>, by structural recursion on \<open>\<phi>\<close>; the
counterpart of \<open>PML.PAL.annStatic\<close>.\<close>

primrec annStatic :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP" where
    "annStatic \<psi> (a\<^sup>d\<^sup>p) = \<psi> \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)"
  | "annStatic \<psi> (\<not>\<^sup>d\<^sup>p \<phi>) = \<psi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (annStatic \<psi> \<phi>)"
  | "annStatic \<psi> (\<phi> \<supset>\<^sup>d\<^sup>p \<chi>) = annStatic \<psi> \<phi> \<supset>\<^sup>d\<^sup>p annStatic \<psi> \<chi>"
  | "annStatic \<psi> (\<box>\<^sup>d\<^sup>p \<phi>) = \<psi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (annStatic \<psi> \<phi>)"

text\<open>Elimination of announcements, innermost first and by structural recursion only; the
counterpart of \<open>PML.PAL.reduce\<close>.\<close>

primrec reduce :: "'a PALP \<Rightarrow> 'a PMLP" where
    "reduce (a\<^sup>a\<^sup>p) = a\<^sup>d\<^sup>p"
  | "reduce (\<not>\<^sup>a\<^sup>p \<phi>) = \<not>\<^sup>d\<^sup>p (reduce \<phi>)"
  | "reduce (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) = reduce \<phi> \<supset>\<^sup>d\<^sup>p reduce \<psi>"
  | "reduce (\<box>\<^sup>a\<^sup>p \<phi>) = \<box>\<^sup>d\<^sup>p (reduce \<phi>)"
  | "reduce ([\<psi>]\<^sup>a\<^sup>p \<phi>) = annStatic (reduce \<psi>) (reduce \<phi>)"

text\<open>The semantics of \<open>annStatic\<close>: it restricts the universe, exactly as an announcement does. The
counterpart of \<open>PML.PAL.eval_annStatic\<close>.\<close>

theorem eval_annStatic:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p annStatic \<psi> \<phi>
     \<longleftrightarrow> (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<psi> \<longrightarrow> evalP (\<lambda>x. W x \<and> \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<psi>) \<rho> \<nu> w \<phi>)"
  by (induction \<phi> arbitrary: w) auto

text\<open>The reduction preserves truth; the counterpart of \<open>PML.PAL.eval_reduce\<close>.\<close>

theorem eval_reduce: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p \<phi> \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p reduce \<phi>"
  by (induction \<phi> arbitrary: W w) (auto simp: eval_annStatic)

section\<open>Public announcement logic: calculus, soundness and
completeness\label{sec:poly_pal_calculus}\<close>

text\<open>The calculus has the propositional and modal rules of \<open>PMLinHOL_poly_calculi\<close> on formulas
with announcements, the instances of a static schema set \<open>Ax\<close>, the four reduction axioms for atoms,
negation, implication and the box, each split into two implications, and two rules for
announcements: monotonicity in the formula under the announcement and replacement of the
announcement by a provably equivalent one. Hypotheses are not needed and are omitted, as in the
Lean module.

Every formula is provably equivalent to its reduction (\<open>deriv_reduce\<close>), and completeness follows
from the static completeness theorem. Soundness is stated for classes of relations only, for the
reason given in the header above.\<close>

subsection\<open>The Hilbert calculus of public announcement logic\<close>

text\<open>The counterpart of \<open>PML.PAL.Deriv\<close>, over the static schemata \<open>Ax\<close>.\<close>

inductive DerivAP :: "'a Schema \<Rightarrow> 'a PALP \<Rightarrow> bool" ("\<turnstile>\<^sup>a\<^sup>p\<^bsub>_\<^esub> _" [0, 50] 50)
  for Ax :: "'a Schema" where
  axAP: "Ax \<chi> \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> embed \<chi>"
| h1AP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p (\<psi> \<supset>\<^sup>a\<^sup>p \<phi>)"
| h2AP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>a\<^sup>p (\<psi> \<supset>\<^sup>a\<^sup>p \<gamma>)) \<supset>\<^sup>a\<^sup>p ((\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) \<supset>\<^sup>a\<^sup>p (\<phi> \<supset>\<^sup>a\<^sup>p \<gamma>))"
| h3AP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<not>\<^sup>a\<^sup>p \<phi> \<supset>\<^sup>a\<^sup>p \<not>\<^sup>a\<^sup>p \<psi>) \<supset>\<^sup>a\<^sup>p (\<psi> \<supset>\<^sup>a\<^sup>p \<phi>)"
| kAP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>a\<^sup>p (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) \<supset>\<^sup>a\<^sup>p (\<box>\<^sup>a\<^sup>p \<phi> \<supset>\<^sup>a\<^sup>p \<box>\<^sup>a\<^sup>p \<psi>)"
| mpAP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<psi> \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
| necAP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>a\<^sup>p \<phi>"
| red_atom\<^sub>1: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p(a\<^sup>a\<^sup>p)) \<supset>\<^sup>a\<^sup>p (\<psi> \<supset>\<^sup>a\<^sup>p (a\<^sup>a\<^sup>p))"
| red_atom\<^sub>2: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<psi> \<supset>\<^sup>a\<^sup>p (a\<^sup>a\<^sup>p)) \<supset>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p(a\<^sup>a\<^sup>p)"
| red_neg\<^sub>1: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p(\<not>\<^sup>a\<^sup>p \<phi>)) \<supset>\<^sup>a\<^sup>p (\<psi> \<supset>\<^sup>a\<^sup>p \<not>\<^sup>a\<^sup>p([\<psi>]\<^sup>a\<^sup>p\<phi>))"
| red_neg\<^sub>2: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<psi> \<supset>\<^sup>a\<^sup>p \<not>\<^sup>a\<^sup>p([\<psi>]\<^sup>a\<^sup>p\<phi>)) \<supset>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p(\<not>\<^sup>a\<^sup>p \<phi>)"
| red_imp\<^sub>1: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p(\<phi> \<supset>\<^sup>a\<^sup>p \<chi>)) \<supset>\<^sup>a\<^sup>p (([\<psi>]\<^sup>a\<^sup>p\<phi>) \<supset>\<^sup>a\<^sup>p ([\<psi>]\<^sup>a\<^sup>p\<chi>))"
| red_imp\<^sub>2: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (([\<psi>]\<^sup>a\<^sup>p\<phi>) \<supset>\<^sup>a\<^sup>p ([\<psi>]\<^sup>a\<^sup>p\<chi>)) \<supset>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p(\<phi> \<supset>\<^sup>a\<^sup>p \<chi>)"
| red_box\<^sub>1: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p(\<box>\<^sup>a\<^sup>p \<phi>)) \<supset>\<^sup>a\<^sup>p (\<psi> \<supset>\<^sup>a\<^sup>p \<box>\<^sup>a\<^sup>p([\<psi>]\<^sup>a\<^sup>p\<phi>))"
| red_box\<^sub>2: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<psi> \<supset>\<^sup>a\<^sup>p \<box>\<^sup>a\<^sup>p([\<psi>]\<^sup>a\<^sup>p\<phi>)) \<supset>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p(\<box>\<^sup>a\<^sup>p \<phi>)"
| ann_mono: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<phi>' \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p\<phi>) \<supset>\<^sup>a\<^sup>p ([\<psi>]\<^sup>a\<^sup>p\<phi>')"
| ann_congr: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<psi> \<supset>\<^sup>a\<^sup>p \<psi>' \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<psi>' \<supset>\<^sup>a\<^sup>p \<psi>
               \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p\<phi>) \<supset>\<^sup>a\<^sup>p ([\<psi>']\<^sup>a\<^sup>p\<phi>)"

subsection\<open>Borrowing the unimodal toolbox\<close>

text\<open>Here the polymorphic atom type does the work: a K-theorem needs no Hilbert derivation at
all, since the completeness theorem of \<open>PMLinHOL_poly_completeness\<close> provides one from validity.
Over the datatype \<open>PML\<close> of the AFP entry the device could not be stated at all, its atom type
\<open>\<S>\<close> being fixed and not instantiable at its own announcement formulas.\<close>

text\<open>A unimodal formula \<^emph>\<open>whose atoms are announcement formulas\<close> is a term of type
\<^typ>\<open>('a PALP) PMLP\<close>, and \<open>interp\<close> reads it back as an announcement formula; the counterpart of
\<open>PML.PAL.interp\<close>.\<close>

primrec interp :: "('a PALP) PMLP \<Rightarrow> 'a PALP" where
    "interp (\<phi>\<^sup>d\<^sup>p) = \<phi>"
  | "interp (\<not>\<^sup>d\<^sup>p \<chi>) = \<not>\<^sup>a\<^sup>p (interp \<chi>)"
  | "interp (\<chi> \<supset>\<^sup>d\<^sup>p \<theta>) = interp \<chi> \<supset>\<^sup>a\<^sup>p interp \<theta>"
  | "interp (\<box>\<^sup>d\<^sup>p \<chi>) = \<box>\<^sup>a\<^sup>p (interp \<chi>)"

text\<open>K-derivations transfer through \<open>interp\<close>; the counterpart of \<open>PML.PAL.ofDeep\<close>.\<close>

theorem ofDeep: assumes "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<chi> :: ('a PALP) PMLP)" shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> interp \<chi>"
  using assms
proof (induction rule: DerivP.induct)
  case (mp \<phi> \<psi>) then show ?case by (metis interp.simps(3) mpAP)
next
  case (nec \<phi>) then show ?case by (metis interp.simps(4) necAP)
qed (auto simp: KP_def h1AP h2AP h3AP kAP)

text\<open>A unimodal formula over announcement atoms that is valid at the canonical world type is an
announcement theorem of every logic; the counterpart of \<open>PML.PAL.ofValid\<close>.\<close>

theorem ofValid: assumes "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(('a PALP) Canon)\<^esub> (\<chi> :: ('a PALP) PMLP)" shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub>
    interp \<chi>"
  by (rule ofDeep[OF iffD2[OF K_iff assms]])

text\<open>The four propositional facts of \<open>PML.PAL.Deriv\<close>. In Lean each is one instance of
\<open>ofValid\<close>, whose semantic side condition is an ordinary propositional tautology. Here only
\<open>neg_congr\<close> is; the other three are found from the rules \<open>h1AP\<close>, \<open>h2AP\<close> and \<open>mpAP\<close> directly.
Lean's local abbreviation \<open>A\<close> for the unimodal atom is written out as \<open>_\<^sup>d\<^sup>p\<close>.\<close>

lemma imp_selfAP: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<phi>"
  by (meson h1AP h2AP mpAP)

lemma imp_transAP: assumes "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<psi>" and "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<psi> \<supset>\<^sup>a\<^sup>p \<gamma>"
  shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<gamma>"
  by (meson assms(1,2) h1AP h2AP mpAP)

lemma neg_congr: assumes "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<psi>" shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<not>\<^sup>a\<^sup>p \<psi> \<supset>\<^sup>a\<^sup>p \<not>\<^sup>a\<^sup>p \<phi>"
proof -
  have "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> interp (((\<phi>\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (\<psi>\<^sup>d\<^sup>p)) \<supset>\<^sup>d\<^sup>p ((\<not>\<^sup>d\<^sup>p (\<psi>\<^sup>d\<^sup>p)) \<supset>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (\<phi>\<^sup>d\<^sup>p))))"
    by (rule ofValid) (auto simp: ValidP_def)
  then have h: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) \<supset>\<^sup>a\<^sup>p (\<not>\<^sup>a\<^sup>p \<psi> \<supset>\<^sup>a\<^sup>p \<not>\<^sup>a\<^sup>p \<phi>)" by simp
  show ?thesis by (rule mpAP[OF h assms])
qed

lemma imp_congr: assumes "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi>' \<supset>\<^sup>a\<^sup>p \<phi>" and "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<psi> \<supset>\<^sup>a\<^sup>p \<psi>'"
  shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) \<supset>\<^sup>a\<^sup>p (\<phi>' \<supset>\<^sup>a\<^sup>p \<psi>')"
  by (metis assms(1,2) h1AP h2AP mpAP)

text\<open>Regularity of the box is the one fact that Lean derives from the rules rather than borrowing;
the counterpart of \<open>PML.PAL.Deriv.box_congr\<close>.\<close>

lemma box_congr: assumes "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p \<psi>" shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>a\<^sup>p \<phi> \<supset>\<^sup>a\<^sup>p \<box>\<^sup>a\<^sup>p \<psi>"
  using mpAP[OF kAP necAP[OF assms]] .

subsection\<open>Provable reduction\<close>

text\<open>For static formulas, \<open>[\<psi>]\<phi>\<close> is provably equivalent to \<open>annStatic \<psi> \<phi>\<close>. The two directions
are proved simultaneously, because the induction steps for negation and for the box use the
converse direction of the induction hypothesis. The counterpart of \<open>PML.PAL.deriv_annStatic\<close>.\<close>

theorem deriv_annStatic:
  "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([embed \<psi>]\<^sup>a\<^sup>p(embed \<phi>)) \<supset>\<^sup>a\<^sup>p embed (annStatic \<psi> \<phi>))
   \<and> (\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (embed (annStatic \<psi> \<phi>)) \<supset>\<^sup>a\<^sup>p [embed \<psi>]\<^sup>a\<^sup>p(embed \<phi>))"
proof (induction \<phi>)
  case (AtmP a)
  show ?case by (simp add: red_atom\<^sub>1 red_atom\<^sub>2)
next
  case (NotP \<phi>)
  show ?case
    using imp_transAP[OF red_neg\<^sub>1
            imp_congr[OF imp_selfAP neg_congr[OF conjunct2[OF NotP]]]]
          imp_transAP[OF imp_congr[OF imp_selfAP neg_congr[OF conjunct1[OF NotP]]]
            red_neg\<^sub>2]
    by simp
next
  case (ImpP \<phi> \<chi>)
  show ?case
    using imp_transAP[OF red_imp\<^sub>1
            imp_congr[OF conjunct2[OF ImpP(1)] conjunct1[OF ImpP(2)]]]
          imp_transAP[OF imp_congr[OF conjunct1[OF ImpP(1)] conjunct2[OF ImpP(2)]]
            red_imp\<^sub>2]
    by simp
next
  case (BoxP \<phi>)
  show ?case
    using imp_transAP[OF red_box\<^sub>1
            imp_congr[OF imp_selfAP box_congr[OF conjunct1[OF BoxP]]]]
          imp_transAP[OF imp_congr[OF imp_selfAP box_congr[OF conjunct2[OF BoxP]]]
            red_box\<^sub>2]
    by simp
qed

text\<open>Every formula is provably equivalent to its reduction; the counterpart of
\<open>PML.PAL.deriv_reduce\<close>.\<close>

theorem deriv_reduce:
  "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>a\<^sup>p embed (reduce \<phi>)) \<and> (\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (embed (reduce \<phi>)) \<supset>\<^sup>a\<^sup>p \<phi>)"
proof (induction \<phi>)
  case (AtmAP a)
  show ?case by (metis embed.simps(1) imp_selfAP reduce.simps(1))
next
  case (NotAP \<phi>)
  show ?case using NotAP by (metis embed.simps(2) neg_congr reduce.simps(2))
next
  case (ImpAP \<phi> \<chi>)
  show ?case
    using imp_congr[OF conjunct2[OF ImpAP.IH(1)] conjunct1[OF ImpAP.IH(2)]]
          imp_congr[OF conjunct1[OF ImpAP.IH(1)] conjunct2[OF ImpAP.IH(2)]]
    by simp
next
  case (BoxAP \<phi>)
  show ?case using BoxAP by (metis box_congr embed.simps(4) reduce.simps(4))
next
  case (AnnAP \<psi> \<phi>)
  have hs: "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([embed (reduce \<psi>)]\<^sup>a\<^sup>p(embed (reduce \<phi>)))
               \<supset>\<^sup>a\<^sup>p embed (annStatic (reduce \<psi>) (reduce \<phi>)))
            \<and> (\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (embed (annStatic (reduce \<psi>) (reduce \<phi>)))
               \<supset>\<^sup>a\<^sup>p [embed (reduce \<psi>)]\<^sup>a\<^sup>p(embed (reduce \<phi>)))"
    by (rule deriv_annStatic)
  show ?case
    using imp_transAP[OF ann_mono[OF conjunct1[OF AnnAP(2)]]
            imp_transAP[OF ann_congr[OF conjunct1[OF AnnAP(1)] conjunct2[OF AnnAP(1)]]
              conjunct1[OF hs]]]
          imp_transAP[OF conjunct2[OF hs]
            imp_transAP[OF ann_congr[OF conjunct2[OF AnnAP(1)] conjunct1[OF AnnAP(1)]]
              ann_mono[OF conjunct2[OF AnnAP(2)]]]]
    by simp
qed

text\<open>Static derivations are announcement derivations; the counterpart of
\<open>PML.PAL.deriv_of_static\<close>.\<close>

theorem deriv_of_static: assumes "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>" shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> embed \<chi>"
  using assms
proof (induction rule: DerivP.induct)
  case (mp \<phi> \<psi>) then show ?case by (metis embed.simps(3) mpAP)
next
  case (nec \<phi>) then show ?case by (metis embed.simps(4) necAP)
qed (auto simp: axAP h1AP h2AP h3AP kAP)

subsection\<open>Soundness\<close>

text\<open>Soundness for a class of relations and a static schema set sound for it: announcements
restrict the universe, and a class of relations ignores the universe. The counterpart of
\<open>PML.PAL.soundness\<close>.\<close>

theorem soundnessAP: assumes sound: "SchemaSoundP (C :: 'w Relation \<Rightarrow> bool) Ax" and cls: "C \<rho>" shows
    "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> W w \<Longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p \<phi>"
proof (induction arbitrary: W w rule: DerivAP.induct)
  case (axAP \<chi> W w)
  then have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>"
    using sound[unfolded SchemaSoundP_def ValidOnClass_def] cls by blast
  then show ?case by (simp add: eval_embed)
next
  case (mpAP \<phi> \<psi> W w)
  then show ?case by (metis evalAP.simps(3))
next
  case (ann_mono \<phi> \<phi>' \<psi> W w)
  then show ?case
    using ann_mono.IH[of "\<lambda>x. W x \<and> evalAP \<rho> \<nu> \<psi> W x" w] by simp
next
  case (ann_congr \<psi> \<psi>' \<phi> W w)
  have eq: "(\<lambda>x. W x \<and> evalAP \<rho> \<nu> \<psi> W x) = (\<lambda>x. W x \<and> evalAP \<rho> \<nu> \<psi>' W x)"
    using ann_congr.IH(1) ann_congr.IH(2) by (auto intro!: ext)
  show ?case using eq ann_congr.IH(2)[of W w] ann_congr.prems by simp
qed auto

text\<open>Soundness for validity on a class of relations.\<close>

theorem soundness_theoremAP: assumes "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundP (C :: 'w Relation \<Rightarrow> bool) Ax"
    shows "ValidOnClassAP C \<phi>"
  using assms by (metis ValidOnClassAP_def soundnessAP)

text\<open>Contrapositive form: a formula that fails somewhere on the frame class is not derivable.\<close>

theorem not_deriv_of_counterexampleAP: assumes "SchemaSoundP (C :: 'w Relation \<Rightarrow> bool) Ax" and "C \<rho>"
    and "W w" and "\<not> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p \<phi>" shows "\<not> (\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi>)"
  using assms by (metis soundnessAP)

subsection\<open>Completeness, by reduction\<close>

text\<open>Completeness over a static logic complete for a class of relations: a valid formula has a
valid reduction, which is a static theorem, which is provably equivalent to the formula; the
counterpart of \<open>PML.PAL.completeness_of_class\<close>.\<close>

theorem completeness_of_classAP: assumes hcomp: "\<And>\<chi>. ValidOnClass (Cls :: ('a Canon) Relation \<Rightarrow>
    bool) \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>" and hval: "ValidOnClassAP Cls (\<phi> :: 'a PALP)" shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (metis ValidOnClassAP_def ValidOnClass_def deriv_of_static deriv_reduce eval_reduce hcomp hval
      mpAP)

text\<open>Public announcement logic over K; the counterpart of \<open>PML.PAL.K_iff\<close>.\<close>

theorem K_iffAP:
  "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PALP))
     \<longleftrightarrow> ValidOnClassAP (\<lambda>\<rho>::('a Canon) Relation. True) \<phi>"
  by (metis (no_types, lifting) ext K_complete K_sound ValidOnClassAP_def completeness_of_classAP
      soundnessAP valid_iff_validOnClass_true)

text\<open>Public announcement logic over KT; the counterpart of \<open>PML.PAL.KT_iff\<close>.\<close>

theorem KT_iffAP:
  "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PALP))
     \<longleftrightarrow> ValidOnClassAP (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  by (metis KTP_def KT_complete T_sound completeness_of_classAP soundness_theoremAP)

text\<open>Public announcement logic over S4; the counterpart of \<open>PML.PAL.S4_iff\<close>.\<close>

theorem S4_iffAP:
  "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PALP))
     \<longleftrightarrow> ValidOnClassAP (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>) \<phi>"
  using S4_complete S4_sound completeness_of_classAP soundness_theoremAP by blast

text\<open>Public announcement logic over S5, the logic of public announcements in epistemic logic; the
counterpart of \<open>PML.PAL.S5_iff\<close>.\<close>

theorem S5_iffAP:
  "(\<turnstile>\<^sup>a\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PALP))
     \<longleftrightarrow> ValidOnClassAP (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  using S5_complete S5_sound completeness_of_classAP soundness_theoremAP by blast

subsection\<open>Announcement necessitation and the composition axiom, derived\<close>

text\<open>The usual axiomatisations of public announcement logic have two further principles:
announcement necessitation, from \<open>\<phi>\<close> infer \<open>[\<psi>]\<phi>\<close>, as a rule, and the composition schema
\<open>[\<psi>][\<chi>]\<phi> \<leftrightarrow> [\<psi> \<and> [\<psi>]\<chi>]\<phi>\<close>, as an axiom or as a derived schema. Neither is among the rules of
\<open>DerivAP\<close>. Announcement necessitation is derived from the rules: \<open>ann_mono\<close> and the reduction
axiom for implication suffice, so the proof of \<open>ann_nec\<close> below does not use its hypotheses \<open>hs\<close>
and \<open>hcomp\<close>, which are kept so that the statement is that of Lean, where the proof goes through
completeness (a derivable \<open>\<phi>\<close> is valid, hence so is \<open>[\<psi>]\<phi>\<close>, since the restricted universe is a
universe). The composition schema is derived from completeness: its two sides have the same truth
value in every model
(\<open>eval_ann_comp\<close>), because announcing \<open>\<psi>\<close> and then \<open>\<chi>\<close> restricts the universe to the same worlds
as announcing \<open>\<psi> \<and> [\<psi>]\<chi>\<close>. Both are stated for any static logic complete for a class of relations
and then instantiated to K, KT, S4 and S5. The counterparts of \<open>PML.PAL.eval_ann_comp\<close>,
\<open>PML.PAL.ann_nec\<close>, \<open>PML.PAL.ann_comp\<^sub>1\<close>, \<open>PML.PAL.ann_comp\<^sub>2\<close> and \<open>PML.PAL.K_ann_nec\<close> to
\<open>PML.PAL.S5_ann_comp\<^sub>2\<close>.\<close>

lemma eval_ann_comp:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p([\<chi>]\<^sup>a\<^sup>p\<phi>) \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>a\<^sup>p [\<psi> \<and>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p\<chi>]\<^sup>a\<^sup>p\<phi>"
proof -
  let ?W' = "\<lambda>x. W x \<and> evalAP \<rho> \<nu> \<psi> W x"
  have e: "(\<lambda>x. W x \<and> \<not> (evalAP \<rho> \<nu> \<psi> W x \<longrightarrow> \<not> (evalAP \<rho> \<nu> \<psi> W x \<longrightarrow> evalAP \<rho> \<nu> \<chi> ?W' x)))
           = (\<lambda>x. ?W' x \<and> evalAP \<rho> \<nu> \<chi> ?W' x)"
    by (rule ext) auto
  show ?thesis unfolding AndAP_def evalAP.simps e by auto
qed

theorem ann_nec:
  assumes hs: "SchemaSoundP (C :: ('a Canon) Relation \<Rightarrow> bool) Ax"
    and hcomp: "\<And>\<chi>. ValidOnClass C (\<chi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
    and h: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> (\<phi> :: 'a PALP)"
  shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> [\<psi>]\<^sup>a\<^sup>p\<phi>"
  by (meson ann_mono h h1AP mpAP red_imp\<^sub>2)

theorem ann_comp1:
  assumes hcomp: "\<And>\<chi>. ValidOnClass (C :: ('a Canon) Relation \<Rightarrow> bool) (\<chi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
  shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi>]\<^sup>a\<^sup>p([\<chi>]\<^sup>a\<^sup>p\<phi>)) \<supset>\<^sup>a\<^sup>p [\<psi> \<and>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p\<chi>]\<^sup>a\<^sup>p(\<phi> :: 'a PALP)"
  by (rule completeness_of_classAP[where Cls = C])
     (fact hcomp, unfold ValidOnClassAP_def evalAP.simps(3), intro allI impI,
      erule iffD1[OF eval_ann_comp])

theorem ann_comp2:
  assumes hcomp: "\<And>\<chi>. ValidOnClass (C :: ('a Canon) Relation \<Rightarrow> bool) (\<chi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
  shows "\<turnstile>\<^sup>a\<^sup>p\<^bsub>Ax\<^esub> ([\<psi> \<and>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p\<chi>]\<^sup>a\<^sup>p(\<phi> :: 'a PALP)) \<supset>\<^sup>a\<^sup>p [\<psi>]\<^sup>a\<^sup>p([\<chi>]\<^sup>a\<^sup>p\<phi>)"
  by (rule completeness_of_classAP[where Cls = C])
     (fact hcomp, unfold ValidOnClassAP_def evalAP.simps(3), intro allI impI,
      erule iffD2[OF eval_ann_comp])

text\<open>The instances. The completeness hypothesis is the static completeness theorem of each
logic; for K it is \<open>K_complete\<close>, read through \<open>valid_iff_validOnClass_true\<close>.\<close>

lemma K_hcomp: "ValidOnClass (\<lambda>\<rho> :: ('a Canon) Relation. True) (\<chi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<chi>"
  by (metis K_complete valid_iff_validOnClass_true)

theorem K_ann_nec: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PALP) \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>KP\<^esub> [\<psi>]\<^sup>a\<^sup>p\<phi>"
  by (rule ann_nec[OF K_sound K_hcomp])
theorem KT_ann_nec: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PALP) \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>KTP\<^esub> [\<psi>]\<^sup>a\<^sup>p\<phi>"
  by (rule ann_nec[OF KT_sound KT_complete])
theorem S4_ann_nec: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PALP) \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>S4P\<^esub> [\<psi>]\<^sup>a\<^sup>p\<phi>"
  by (rule ann_nec[OF S4_sound S4_complete])
theorem S5_ann_nec: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PALP) \<Longrightarrow> \<turnstile>\<^sup>a\<^sup>p\<^bsub>S5P\<^esub> [\<psi>]\<^sup>a\<^sup>p\<phi>"
  by (rule ann_nec[OF S5_sound S5_complete])

lemmas K_ann_comp1 = ann_comp1[OF K_hcomp]
lemmas K_ann_comp2 = ann_comp2[OF K_hcomp]
lemmas KT_ann_comp1 = ann_comp1[OF KT_complete]
lemmas KT_ann_comp2 = ann_comp2[OF KT_complete]
lemmas S4_ann_comp1 = ann_comp1[OF S4_complete]
lemmas S4_ann_comp2 = ann_comp2[OF S4_complete]
lemmas S5_ann_comp1 = ann_comp1[OF S5_complete]
lemmas S5_ann_comp2 = ann_comp2[OF S5_complete]

end
