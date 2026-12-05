(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Deep embedding of PML in HOL, polymorphic in the atoms\label{sec:poly_deep}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Deep.lean\<close>.

The object language is the datatype \<open>'a PMLP\<close>, polymorphic in the type \<open>'a\<close> of propositional
atoms, which is the exact counterpart of the Lean inductive type \<open>PML.Deep.Formula Atom\<close>. The AFP
entry \<open>PMLinHOL_deep\<close> instead declares the single atom type \<open>\<S>\<close> and defines the datatype \<open>PML\<close>
over it; \<open>PMLinHOL_poly_bridge\<close> shows that \<open>\<S> PMLP\<close> and \<open>PML\<close> are isomorphic and that all
notions defined here agree with their counterparts in the entry.

Two consequences of the polymorphic design are worth noting. First, truth is relative to a
universe \<open>W\<close>, an accessibility relation \<open>\<rho>\<close> and a valuation \<open>\<nu>\<close> over an arbitrary world type, and
the box quantifies over the worlds admitted by \<open>W\<close>, exactly as in the entry. Second, since Lean's
\<open>top\<close> and \<open>bottom\<close> cannot refer to a declared constant of the atom type, they take the atom as a
parameter; the same is done here, whereas \<open>\<top>\<^sup>d\<close> and \<open>\<bottom>\<^sup>d\<close> of the entry use the declared constant
\<open>p::\<S>\<close>.

Validity comes in the two forms of \<open>PML/Deep.lean\<close>: validity in all models over one fixed world
type, and validity when every element of the world type is admitted. Since the world type does not
occur in the type of a formula, both are indexed by a type argument \<open>'w itself\<close>, written
\<open>\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> \<phi>\<close>; this makes the explicit \<open>World\<close> argument of the Lean definitions visible in
Isabelle too.

The notation follows the entry but adds a \<open>\<^sup>p\<close>, so that both vocabularies can be in scope at
once. The theory imports nothing from the AFP entry, and, for the reason explained in
\<open>PMLinHOL_poly_semantics\<close>, it writes the accessibility relation \<open>\<rho>\<close> and the valuation \<open>\<nu>\<close>.\<close>

theory PMLinHOL_poly_deep
  imports PMLinHOL_poly_semantics
begin

subsection\<open>The object language\<close>

text\<open>The deeply embedded object language of propositional modal logic, polymorphic in the atoms.\<close>

datatype 'a PMLP =
    AtmP 'a            ("_\<^sup>d\<^sup>p")
  | NotP "'a PMLP"     ("\<not>\<^sup>d\<^sup>p")
  | ImpP "'a PMLP" "'a PMLP" (infixr "\<supset>\<^sup>d\<^sup>p" 93)
  | BoxP "'a PMLP"     ("\<box>\<^sup>d\<^sup>p")

subsection\<open>Derived connectives\<close>

text\<open>Disjunction, conjunction and possibility are defined from negation, implication and the box,
as in Lean. Truth and falsity take the atom they are built from as a parameter.\<close>

definition OrP :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP" (infixr "\<or>\<^sup>d\<^sup>p" 92)
  where "\<phi> \<or>\<^sup>d\<^sup>p \<psi> \<equiv> \<not>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi>"
definition AndP :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP" (infixr "\<and>\<^sup>d\<^sup>p" 95)
  where "\<phi> \<and>\<^sup>d\<^sup>p \<psi> \<equiv> \<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<psi>)"
definition DiaP :: "'a PMLP \<Rightarrow> 'a PMLP" ("\<diamond>\<^sup>d\<^sup>p")
  where "\<diamond>\<^sup>d\<^sup>p \<phi> \<equiv> \<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>))"
definition TopP :: "'a \<Rightarrow> 'a PMLP" ("\<top>\<^sup>d\<^sup>p")
  where "\<top>\<^sup>d\<^sup>p a \<equiv> a\<^sup>d\<^sup>p \<supset>\<^sup>d\<^sup>p a\<^sup>d\<^sup>p"
definition BotP :: "'a \<Rightarrow> 'a PMLP" ("\<bottom>\<^sup>d\<^sup>p")
  where "\<bottom>\<^sup>d\<^sup>p a \<equiv> \<not>\<^sup>d\<^sup>p (\<top>\<^sup>d\<^sup>p a)"

subsection\<open>Kripke truth\<close>

text\<open>Truth of a deeply embedded formula relative to a model \<open>\<langle>W,\<rho>,\<nu>\<rangle>\<close> and a possible world \<open>w\<close>;
the counterpart of \<open>PML.Deep.eval\<close>. The universe \<open>W\<close> bounds the worlds quantified over by the
box.\<close>

primrec evalP :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'w \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  ("\<langle>_,_,_\<rangle>,_ \<Turnstile>\<^sup>d\<^sup>p _") where
    "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p a\<^sup>d\<^sup>p = (\<nu> a w)"
  | "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<phi> = (\<not> \<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<phi>)"
  | "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi> = (\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<psi>)"
  | "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi> = (\<forall>v. W v \<longrightarrow> \<rho> w v \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>, v \<Turnstile>\<^sup>d\<^sup>p \<phi>)"

text\<open>Truth conditions of the derived connectives.\<close>
lemma evalP_OrP: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<or>\<^sup>d\<^sup>p \<psi> \<longleftrightarrow> (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<or> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<psi>)"
  by (auto simp: OrP_def)
lemma evalP_AndP: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<and>\<^sup>d\<^sup>p \<psi> \<longleftrightarrow> (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<and> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<psi>)"
  by (auto simp: AndP_def)
lemma evalP_DiaP: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> (\<exists>v. W v \<and> \<rho> w v \<and> \<langle>W,\<rho>,\<nu>\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>)"
  by (auto simp: DiaP_def)
lemma evalP_TopP: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<top>\<^sup>d\<^sup>p a" by (simp add: TopP_def)
lemma evalP_BotP: "\<not> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<bottom>\<^sup>d\<^sup>p a" by (simp add: BotP_def TopP_def)

subsection\<open>Validity\<close>

text\<open>Validity in all models over one fixed world type, the counterpart of \<open>PML.Deep.Valid\<close>, and
validity when every element of the world type is admitted, the counterpart of
\<open>PML.Deep.ValidFull\<close>. The world type is supplied as a type argument.\<close>

definition ValidP :: "'w itself \<Rightarrow> 'a PMLP \<Rightarrow> bool" ("\<Turnstile>\<^sup>d\<^sup>p\<^bsub>_\<^esub> _" [0, 50] 50) where
  "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>\<tau>\<^esub> \<phi> \<equiv> \<forall>(W::'w Universe) \<rho> \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

definition ValidFullP :: "'w itself \<Rightarrow> 'a PMLP \<Rightarrow> bool" ("\<Turnstile>\<^sup>d\<^sup>p\<^sup>f\<^bsub>_\<^esub> _" [0, 50] 50) where
  "\<Turnstile>\<^sup>d\<^sup>p\<^sup>f\<^bsub>\<tau>\<^esub> \<phi> \<equiv> \<forall>(\<rho>::'w Relation) \<nu> w. \<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

text\<open>Validity over a fixed world type implies full-universe validity over the same type.\<close>
lemma ValidFullP_of_ValidP: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> \<phi> \<Longrightarrow> \<Turnstile>\<^sup>d\<^sup>p\<^sup>f\<^bsub>TYPE('w)\<^esub> \<phi>"
  by (simp add: ValidP_def ValidFullP_def)

subsection\<open>The universe as the set of worlds\<close>

text\<open>The universe is the set of worlds of a model. If the image of \<open>rep\<close> is exactly the universe
\<open>W\<close>, then truth at an admitted world \<open>rep x\<close> is truth at \<open>x\<close> in the model over the domain of
\<open>rep\<close> in which every world is admitted and the relation and the valuation are pulled back along
\<open>rep\<close>; \<open>rep\<close> need not be injective. The counterpart of \<open>PML.Deep.eval_rep\<close>.\<close>

lemma evalP_rep:
  assumes "\<And>w. W w \<longleftrightarrow> (\<exists>x. rep x = w)"
  shows "\<langle>W,\<rho>,\<nu>\<rangle>, rep x \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow>
         \<langle>fullUniverse, \<lambda>x y. \<rho> (rep x) (rep y), \<lambda>a x. \<nu> a (rep x)\<rangle>, x \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  using assms by (induct \<phi> arbitrary: x) (auto simp: fullUniverse_def)

text\<open>In HOL a type cannot depend on the term \<open>W\<close>, so the model whose worlds are the admitted ones
is given by a type \<open>'v\<close> that is a copy of \<open>{w. W w}\<close>, as introduced by \<^theory_text>\<open>typedef\<close>. Truth at an
admitted world is then the usual Kripke truth in that model, with the relation and the valuation
restricted to the admitted worlds: the remark ``The universe'' of the paper. The counterpart of
\<open>PML.Deep.eval_restrict\<close>, which uses the subtype \<open>{v // W v}\<close>.\<close>

lemma evalP_restrict:
  assumes "type_definition Rep Abs {w. W w}" and "W w"
  shows "\<langle>W,\<rho>,\<nu>\<rangle>, w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow>
         \<langle>fullUniverse, \<lambda>x y. \<rho> (Rep x) (Rep y), \<lambda>a x. \<nu> a (Rep x)\<rangle>, Abs w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
proof -
  interpret td: type_definition Rep Abs "{w. W w}" by (fact assms(1))
  have "\<And>w. W w \<longleftrightarrow> (\<exists>x. Rep x = w)"
    using td.Rep td.Abs_inverse by (metis mem_Collect_eq)
  then show ?thesis
    using evalP_rep[of W Rep \<rho> \<nu> "Abs w" \<phi>] td.Abs_inverse[of w] assms(2) by simp
qed

named_theorems DefDP
declare OrP_def[DefDP] AndP_def[DefDP] DiaP_def[DefDP] TopP_def[DefDP] BotP_def[DefDP]
  ValidP_def[DefDP] ValidFullP_def[DefDP]

end
