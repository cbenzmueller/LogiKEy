(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Shallow embeddings of PML in HOL, polymorphic in worlds and atoms\label{sec:poly_shallow}\<close>

text\<open>This theory is the parallel of the two Lean 4 modules \<open>PML/MaximalShallow.lean\<close> and
\<open>PML/MinimalShallow.lean\<close>.

In the maximal shallow embedding a formula denotes a predicate that still carries the universe,
the accessibility relation, the valuation and the current world as arguments; in the minimal one
it denotes a plain predicate on worlds, and the accessibility relation and the valuation enter the
connectives that need them. The AFP entry achieves the latter by declaring \<open>R\<close> and \<open>V\<close> as HOL
constants in \<open>PMLinHOL_shallow_minimal\<close>; here, as in the Lean module, they are explicit
parameters of the connectives that need them, which keeps the embedding usable at several
relations and valuations at once.

Names follow the Lean modules, with the suffix \<open>Max\<close> for \<open>PML.MaximalShallow\<close> and \<open>Min\<close> for
\<open>PML.MinimalShallow\<close>: \<open>atomMax\<close>, \<open>negMax\<close>, \<open>impMax\<close>, \<open>boxMax\<close>, \<open>disjMax\<close>, \<open>conjMax\<close>,
\<open>diamondMax\<close>, \<open>topMax\<close>, \<open>bottomMax\<close>, \<open>HoldsMax\<close>, \<open>ValidMax\<close> and likewise for \<open>Min\<close>. The notation
follows the entry's \<open>\<^sup>s\<close> and \<open>\<^sup>m\<close> but adds a \<open>\<^sup>p\<close>, so that the entry's and the new vocabulary can be
in scope at once. The connectives of the minimal embedding that take a parameter,
\<open>atomMin\<close>, \<open>boxMin\<close>,
\<open>diamondMin\<close>, \<open>topMin\<close> and \<open>bottomMin\<close>, are written in plain application; Lean gives \<open>boxMin\<close> and
\<open>diamondMin\<close> the notations \<open>\<box>[R]\<close> and \<open>\<diamond>[R]\<close>.

The theory imports nothing from the AFP entry, and, for the reason explained in
\<open>PMLinHOL_poly_semantics\<close>, it writes the accessibility relation \<open>\<rho>\<close> and the valuation \<open>\<nu>\<close>; in
particular the parameters of \<open>atomMin\<close> and \<open>boxMin\<close> are genuinely free, and the world type of the
minimal embedding therefore stays polymorphic.\<close>

theory PMLinHOL_poly_shallow
  imports PMLinHOL_poly_semantics
begin

subsection\<open>The maximal shallow embedding\<close>

text\<open>A maximally explicit shallow formula; the counterpart of \<open>PML.MaximalShallow.Formula\<close>.\<close>

type_synonym ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x =
  "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'w \<Rightarrow> bool"

definition atomMax :: "'a \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("_\<^sup>s\<^sup>p")
  where "a\<^sup>s\<^sup>p \<equiv> \<lambda>W \<rho> \<nu> w. \<nu> a w"
definition negMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("\<not>\<^sup>s\<^sup>p")
  where "\<not>\<^sup>s\<^sup>p \<phi> \<equiv> \<lambda>W \<rho> \<nu> w. \<not> \<phi> W \<rho> \<nu> w"
definition impMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" (infixr "\<supset>\<^sup>s\<^sup>p" 93)
  where "\<phi> \<supset>\<^sup>s\<^sup>p \<psi> \<equiv> \<lambda>W \<rho> \<nu> w. \<phi> W \<rho> \<nu> w \<longrightarrow> \<psi> W \<rho> \<nu> w"
definition boxMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("\<box>\<^sup>s\<^sup>p")
  where "\<box>\<^sup>s\<^sup>p \<phi> \<equiv> \<lambda>W \<rho> \<nu> w. \<forall>v. W v \<longrightarrow> \<rho> w v \<longrightarrow> \<phi> W \<rho> \<nu> v"

text\<open>The derived connectives, defined exactly as in the deep embedding.\<close>

definition disjMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" (infixr "\<or>\<^sup>s\<^sup>p" 92)
  where "\<phi> \<or>\<^sup>s\<^sup>p \<psi> \<equiv> \<not>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<psi>"
definition conjMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" (infixr "\<and>\<^sup>s\<^sup>p" 95)
  where "\<phi> \<and>\<^sup>s\<^sup>p \<psi> \<equiv> \<not>\<^sup>s\<^sup>p (\<phi> \<supset>\<^sup>s\<^sup>p \<not>\<^sup>s\<^sup>p \<psi>)"
definition diamondMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("\<diamond>\<^sup>s\<^sup>p")
  where "\<diamond>\<^sup>s\<^sup>p \<phi> \<equiv> \<not>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p (\<not>\<^sup>s\<^sup>p \<phi>))"
definition topMax :: "'a \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("\<top>\<^sup>s\<^sup>p")
  where "\<top>\<^sup>s\<^sup>p a \<equiv> a\<^sup>s\<^sup>p \<supset>\<^sup>s\<^sup>p a\<^sup>s\<^sup>p"
definition bottomMax :: "'a \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("\<bottom>\<^sup>s\<^sup>p")
  where "\<bottom>\<^sup>s\<^sup>p a \<equiv> \<not>\<^sup>s\<^sup>p (\<top>\<^sup>s\<^sup>p a)"

text\<open>Relative truth is application of the shallow denotation, and validity quantifies over all
models over the world type; the counterparts of \<open>PML.MaximalShallow.Holds\<close> and
\<open>PML.MaximalShallow.Valid\<close>.\<close>

definition HoldsMax ::
    "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'w \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> bool"
  ("\<langle>_,_,_\<rangle>,_ \<Turnstile>\<^sup>s\<^sup>p _") where "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p \<phi> \<equiv> \<phi> W \<rho> \<nu> w"

definition ValidMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> bool" ("\<Turnstile>\<^sup>s\<^sup>p _" [50] 50)
  where "\<Turnstile>\<^sup>s\<^sup>p \<phi> \<equiv> \<forall>W \<rho> \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p \<phi>"

named_theorems DefSP
declare atomMax_def[DefSP] negMax_def[DefSP] impMax_def[DefSP] boxMax_def[DefSP]
  disjMax_def[DefSP] conjMax_def[DefSP] diamondMax_def[DefSP] topMax_def[DefSP]
  bottomMax_def[DefSP] HoldsMax_def[DefSP] ValidMax_def[DefSP]

subsection\<open>The minimal shallow embedding\<close>

text\<open>A minimally explicit shallow formula is a predicate on worlds; the counterpart of
\<open>PML.MinimalShallow.Formula\<close>. The accessibility relation and the valuation are parameters of the
connectives that need them.\<close>

type_synonym 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n = "'w \<Rightarrow> bool"

definition atomMin :: "('a, 'w) Valuation \<Rightarrow> 'a \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n"
  where "atomMin \<nu> a \<equiv> \<lambda>w. \<nu> a w"
definition negMin :: "'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n" ("\<not>\<^sup>m\<^sup>p")
  where "\<not>\<^sup>m\<^sup>p \<phi> \<equiv> \<lambda>w. \<not> \<phi> w"
definition impMin :: "'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n" (infixr "\<supset>\<^sup>m\<^sup>p" 93)
  where "\<phi> \<supset>\<^sup>m\<^sup>p \<psi> \<equiv> \<lambda>w. \<phi> w \<longrightarrow> \<psi> w"
definition boxMin :: "'w Relation \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n"
  where "boxMin \<rho> \<phi> \<equiv> \<lambda>w. \<forall>v. \<rho> w v \<longrightarrow> \<phi> v"

text\<open>The derived connectives; possibility, truth and falsity carry the parameter of the connective
they are built from.\<close>

definition disjMin :: "'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n" (infixr "\<or>\<^sup>m\<^sup>p" 92)
  where "\<phi> \<or>\<^sup>m\<^sup>p \<psi> \<equiv> \<not>\<^sup>m\<^sup>p \<phi> \<supset>\<^sup>m\<^sup>p \<psi>"
definition conjMin :: "'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n" (infixr "\<and>\<^sup>m\<^sup>p" 95)
  where "\<phi> \<and>\<^sup>m\<^sup>p \<psi> \<equiv> \<not>\<^sup>m\<^sup>p (\<phi> \<supset>\<^sup>m\<^sup>p \<not>\<^sup>m\<^sup>p \<psi>)"
definition diamondMin :: "'w Relation \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n"
  where "diamondMin \<rho> \<phi> \<equiv> \<not>\<^sup>m\<^sup>p (boxMin \<rho> (\<not>\<^sup>m\<^sup>p \<phi>))"
definition topMin :: "('a, 'w) Valuation \<Rightarrow> 'a \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n"
  where "topMin \<nu> a \<equiv> atomMin \<nu> a \<supset>\<^sup>m\<^sup>p atomMin \<nu> a"
definition bottomMin :: "('a, 'w) Valuation \<Rightarrow> 'a \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n"
  where "bottomMin \<nu> a \<equiv> \<not>\<^sup>m\<^sup>p (topMin \<nu> a)"

text\<open>Relative truth is application at a world, and validity quantifies over the worlds only, since
the relation and the valuation are already built into the formula; the counterparts of
\<open>PML.MinimalShallow.Holds\<close> and \<open>PML.MinimalShallow.Valid\<close>.\<close>

definition HoldsMin :: "'w \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> bool" ("_ \<Turnstile>\<^sup>m\<^sup>p _" [50, 50] 50)
  where "w \<Turnstile>\<^sup>m\<^sup>p \<phi> \<equiv> \<phi> w"
definition ValidMin :: "'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> bool" ("\<Turnstile>\<^sup>m\<^sup>p _" [50] 50)
  where "\<Turnstile>\<^sup>m\<^sup>p \<phi> \<equiv> \<forall>w. w \<Turnstile>\<^sup>m\<^sup>p \<phi>"

named_theorems DefMP
declare atomMin_def[DefMP] negMin_def[DefMP] impMin_def[DefMP] boxMin_def[DefMP]
  disjMin_def[DefMP] conjMin_def[DefMP] diamondMin_def[DefMP] topMin_def[DefMP]
  bottomMin_def[DefMP] HoldsMin_def[DefMP] ValidMin_def[DefMP]

end
