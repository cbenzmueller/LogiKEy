(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Bisimulation invariance and the Hennessy--Milner theorem\label{sec:poly_bisimulation}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Bisimulation.lean\<close>, polymorphic
in the two world types \<open>'w1\<close> and \<open>'w2\<close> and the atom type \<open>'a\<close>.

Bisimulations are the fundamental notion of model equivalence for modal logic. The theory proves,
for the bounded Kripke semantics of \<open>PMLinHOL_poly_deep\<close>: bisimilar worlds satisfy the same
formulas; through the faithfulness theorems of \<open>PMLinHOL_poly_faithfulness\<close>, the same for the
translated formulas of both shallow embeddings; and the Hennessy--Milner theorem, that on
image-finite models modal equivalence is itself a bisimulation, so that two worlds of such models
are modally equivalent exactly when they are bisimilar.

The invariance theorem is a statement \<^emph>\<open>about\<close> formulas, by induction on the datatype \<open>'a PMLP\<close>,
and is therefore specific to the deep embedding. Bisimulations relate two bounded models over two
independent world types; the admissibility predicates \<open>W\<^sub>1\<close> and \<open>W\<^sub>2\<close> enter the forth and back
conditions, exactly as \<open>\<box>\<close> only quantifies over admitted worlds.

\<^bold>\<open>Image-finiteness is the existence of a list, not finiteness of a set.\<close> The condition is

  \<^item> \<open>ImageFinite W \<rho> \<equiv> \<forall>w. \<exists>L. \<forall>v. (W v \<and> \<rho> w v) \<longleftrightarrow> MemL v L\<close>,

with \<open>MemL\<close> of \<open>PMLinHOL_poly_calculi\<close> for list membership; it is Lean's \<open>ImageFinite W R\<close>. In
HOL it is interderivable with \<open>\<forall>w. finite {v. W v \<and> \<rho> w v}\<close>, by \<open>finite_list\<close> in one direction
and \<open>finite_set\<close> in the other, so neither \<open>hennessy_milner\<close> nor \<open>modEquiv_iff_bisim\<close> is made
weaker or stronger by the choice. What the list formulation buys is a \<^emph>\<open>constructive\<close> witness: the
user of \<open>ImageFinite\<close> is handed an actual enumeration of the admitted successors, which is what
the construction of the separating formula consumes. That formula is accordingly built by
\<^theory_text>\<open>induction\<close> over the \<^emph>\<open>list\<close>, as a nested conjunction rather than a fold over a finite set. For
the same reason
\<open>imageFinite_of_list\<close> derives image-finiteness from a list that exhausts the world type, the
successor list being obtained from it by \<open>filter\<close>.

Lean's \<open>exists_separating_list\<close>, \<open>modEquiv_forth\<close>, \<open>hennessy_milner\<close> and \<open>modEquiv_iff_bisim\<close>
carry a \<open>[Nonempty Atom]\<close> constraint, needed to build the base formula \<open>top a\<close> of the empty
conjunction for some atom \<open>a\<close>. The constraint is not an artefact: over an empty atom type there is
no formula at all, so any two worlds are modally equivalent while not every pair of them is
bisimilar, and the theorem fails. \<open>Nonempty\<close> suffices, since the atom is needed inside a proof only.
In Isabelle/HOL every type is non-empty, so the logic supplies the same hypothesis: the atom is
declared by a \<^theory_text>\<open>fixes\<close> in \<open>exists_separating_list\<close>, where the base formula is built, it does not
occur in the statement, and it is therefore absent from the exported theorem and from everything
downstream.

Lean's \<open>Bisim\<close> is a structure with the three fields \<open>atoms\<close>, \<open>forth\<close> and \<open>back\<close>; here it is an
\<^theory_text>\<open>inductive\<close> predicate with one introduction rule whose three premises are those fields,
with the three field projections as the destruction rules \<open>Bisim_atoms\<close>, \<open>Bisim_forth\<close> and
\<open>Bisim_back\<close>. Where a proof of a bisimulation fact is a search, the three rules are handed to it
instantiated, and \<open>Bisim_iff\<close> itself is never a premise of one: an
unoriented \<open>Bisim_iff\<close> among the premises sends \<open>auto\<close> and \<open>blast\<close> looking for witnesses of the
existential forth and back conditions and they do not come back. The same discipline is followed
in \<open>PMLinHOL_poly_semantics\<close> for the frame conditions.

The names are those of the Lean module: \<open>Bisim\<close>, \<open>ModEquiv\<close> and
\<open>ImageFinite\<close> keep Lean's names. Members of Lean's structure namespace \<open>Bisim\<close>
become prefixed names, \<open>Bisim.refl\<close> and \<open>Bisim.symm\<close> becoming \<open>Bisim_refl\<close> and \<open>Bisim_symm\<close>;
\<open>Bisimulation.invariance\<close> keeps its namespace as the prefix \<open>bisim_\<close>, since \<open>invariance\<close> on its
own would say nothing.\<close>

theory PMLinHOL_poly_bisimulation
  imports PMLinHOL_poly_faithfulness PMLinHOL_poly_calculi
begin

subsection\<open>Bisimulations\<close>

text\<open>A bisimulation between two bounded models; the counterpart of
\<open>PML.Deep.Bisimulation.Bisim\<close>, whose three structure fields are the three premises of the single
introduction rule. As with \<open>SubClosedP\<close> of \<open>PMLinHOL_poly_subformulas\<close> the predicate is given by
\<^theory_text>\<open>inductive\<close>: the introduction rule \<open>Bisim_intro\<close> --- the counterpart of Lean's structure
instance notation --- and the case rule \<open>Bisim.cases\<close> come with the declaration, and
\<^theory_text>\<open>inductive_simps\<close> provides the rewrite rule \<open>Bisim_iff\<close> in place of a defining
equation.\<close>

inductive Bisim ::
  "'w1 Universe \<Rightarrow> 'w1 Relation \<Rightarrow> ('a, 'w1) Valuation \<Rightarrow>
   'w2 Universe \<Rightarrow> 'w2 Relation \<Rightarrow> ('a, 'w2) Valuation \<Rightarrow> ('w1 \<Rightarrow> 'w2 \<Rightarrow> bool) \<Rightarrow> bool"
  where
  Bisim_intro:
    "\<lbrakk>\<And>w v a. Z w v \<Longrightarrow> \<nu>\<^sub>1 a w \<longleftrightarrow> \<nu>\<^sub>2 a v;
      \<And>w v w'. \<lbrakk>Z w v; W\<^sub>1 w'; \<rho>\<^sub>1 w w'\<rbrakk> \<Longrightarrow> \<exists>v'. W\<^sub>2 v' \<and> \<rho>\<^sub>2 v v' \<and> Z w' v';
      \<And>w v v'. \<lbrakk>Z w v; W\<^sub>2 v'; \<rho>\<^sub>2 v v'\<rbrakk> \<Longrightarrow> \<exists>w'. W\<^sub>1 w' \<and> \<rho>\<^sub>1 w w' \<and> Z w' v'\<rbrakk>
     \<Longrightarrow> Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z"

inductive_simps Bisim_iff: "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z"

text\<open>The three field projections, which \<^theory_text>\<open>inductive\<close> does not provide: it gives the case
rule, and these are the three instantiated eliminations the proofs below chain forwards.\<close>

lemma Bisim_atoms: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w v" shows "\<nu>\<^sub>1 a w \<longleftrightarrow> \<nu>\<^sub>2 a v"
  using assms unfolding Bisim_iff by blast

lemma Bisim_forth: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w v" and "W\<^sub>1 w'" and "\<rho>\<^sub>1 w w'"
    shows "\<exists>v'. W\<^sub>2 v' \<and> \<rho>\<^sub>2 v v' \<and> Z w' v'"
  using assms unfolding Bisim_iff by blast

lemma Bisim_back: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w v" and "W\<^sub>2 v'" and "\<rho>\<^sub>2 v v'"
    shows "\<exists>w'. W\<^sub>1 w' \<and> \<rho>\<^sub>1 w w' \<and> Z w' v'"
  using assms unfolding Bisim_iff by blast

text\<open>Modal equivalence: two worlds satisfy the same deep formulas; the counterpart of
\<open>PML.Deep.Bisimulation.ModEquiv\<close>.\<close>

definition ModEquiv ::
  "'w1 Universe \<Rightarrow> 'w1 Relation \<Rightarrow> ('a, 'w1) Valuation \<Rightarrow>
   'w2 Universe \<Rightarrow> 'w2 Relation \<Rightarrow> ('a, 'w2) Valuation \<Rightarrow> 'w1 \<Rightarrow> 'w2 \<Rightarrow> bool"
  where "ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v \<equiv>
    \<forall>\<phi>. \<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>"

lemma ModEquivD: assumes "ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v" shows "\<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow>
    \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  using assms unfolding ModEquiv_def by blast

lemma ModEquivI: assumes "\<And>\<phi>. \<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>" shows "ModEquiv W\<^sub>1
    \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v"
  by (simp add: ModEquiv_def assms)

text\<open>Modal equivalence is symmetric; the counterpart of \<open>ModEquiv.symm\<close>.\<close>
lemma ModEquiv_symm: assumes "ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v" shows "ModEquiv W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 W\<^sub>1
    \<rho>\<^sub>1 \<nu>\<^sub>1 v w"
  using assms by (auto simp: ModEquiv_def)

subsection\<open>Bisimulation invariance\<close>

text\<open>Bisimilar worlds satisfy the same formulas; the counterpart of
\<open>PML.Deep.Bisimulation.invariance\<close>.\<close>

theorem bisim_invariance: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w v" shows
    "\<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  using assms(2)
proof (induction \<phi> arbitrary: w v)
  case (BoxP \<phi> w v)
  then show ?case
    using BoxP.IH Bisim_forth[OF assms(1) BoxP.prems] Bisim_back[OF assms(1) BoxP.prems]
    by (simp only: evalP.simps) blast
qed (simp_all add: Bisim_atoms[OF assms(1)])

text\<open>Bisimilar worlds are modally equivalent.\<close>
theorem modEquiv_of_bisim: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w v" shows "ModEquiv W\<^sub>1
    \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v"
  by (rule ModEquivI) (rule bisim_invariance[OF assms])

text\<open>Invariance for the maximal shallow embedding, through faithfulness; the counterpart of
\<open>invariance_max\<close>.\<close>
theorem bisim_invariance_max: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w v" shows "\<lparr>\<phi>\<rparr>\<^sup>p W\<^sub>1
    \<rho>\<^sub>1 \<nu>\<^sub>1 w \<longleftrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 v"
  using bisim_invariance[OF assms] by (simp only: deep_max_pointwise)

text\<open>Invariance for the minimal shallow embedding, through faithfulness: the minimal embedding has
the full universe, so the bisimulation is one between the full models; the counterpart of
\<open>invariance_min\<close>.\<close>
theorem bisim_invariance_min: assumes "Bisim fullUniverse \<rho>\<^sub>1 \<nu>\<^sub>1 fullUniverse \<rho>\<^sub>2 \<nu>\<^sub>2 Z" and "Z w
    v" shows "toMin \<rho>\<^sub>1 \<nu>\<^sub>1 \<phi> w \<longleftrightarrow> toMin \<rho>\<^sub>2 \<nu>\<^sub>2 \<phi> v"
  using bisim_invariance[OF assms] by (simp only: deep_min_pointwise)

subsection\<open>Elementary bisimulations\<close>

text\<open>Equality is a bisimulation of a model with itself; the counterpart of \<open>Bisim.refl\<close>.\<close>
lemma Bisim_refl: "Bisim W \<rho> \<nu> W \<rho> \<nu> (=)"
  by (rule Bisim_intro) auto

text\<open>The converse of a bisimulation is a bisimulation; the counterpart of \<open>Bisim.symm\<close>.\<close>
lemma Bisim_symm: assumes "Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z" shows "Bisim W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 (\<lambda>v
    w. Z w v)"
  using assms unfolding Bisim_iff by blast

subsection\<open>Image-finiteness\<close>

text\<open>A bounded model is image-finite when the admitted successors of every world are given by a
list; the counterpart of \<open>PML.Deep.Bisimulation.ImageFinite\<close>. Stated this way the condition hands
its user an enumeration of the successors, which is what the proofs below need.\<close>

definition ImageFinite :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "ImageFinite W \<rho> \<equiv> \<forall>w. \<exists>L. \<forall>v. (W v \<and> \<rho> w v) \<longleftrightarrow> MemL v L"

lemma ImageFiniteD: assumes "ImageFinite W \<rho>" shows "\<exists>L. \<forall>v. (W v \<and> \<rho> w v) \<longleftrightarrow> MemL v L"
  by (rule assms[unfolded ImageFinite_def, rule_format])

text\<open>A model whose world type is exhausted by a list is image-finite; the successor list is
obtained by filtering.\<close>

lemma imageFinite_of_list: fixes L :: "'w list" and W :: "'w Universe" and \<rho> :: "'w Relation"
    assumes "\<forall>w. MemL w L" shows "ImageFinite W \<rho>"
  unfolding ImageFinite_def using assms by (metis MemL_filter)

subsection\<open>The Hennessy--Milner theorem\<close>

text\<open>Two worlds that are not modally equivalent are separated by a formula true at the first and
false at the second.\<close>

lemma exists_separating: assumes "\<not> ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v" shows "\<exists>\<psi>. \<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w
    \<Turnstile>\<^sup>d\<^sup>p \<psi> \<and> \<not> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<psi>"
  using assms unfolding ModEquiv_def by (metis evalP.simps(2))

text\<open>A world that is modally inequivalent to each member of a list of worlds is separated from all
of them by a single formula, the conjunction of the separating formulas. The atom \<open>a\<close>, which
does not occur in the statement, builds the base formula \<open>\<top>\<^sup>d\<^sup>p a\<close> of the
empty conjunction; it is what Lean's \<open>[Nonempty Atom]\<close> instance provides there, and it
disappears from the exported theorem, every HOL type being non-empty.\<close>

lemma exists_separating_list: fixes a :: 'a and W\<^sub>1 :: "'w1 Universe" and \<rho>\<^sub>1 :: "'w1 Relation" and
    \<nu>\<^sub>1 :: "('a, 'w1) Valuation" and W\<^sub>2 :: "'w2 Universe" and \<rho>\<^sub>2 :: "'w2 Relation" and \<nu>\<^sub>2 ::
    "('a, 'w2) Valuation" and L :: "'w2 list" assumes "\<forall>v. MemL v L \<longrightarrow> \<not> ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2
    \<nu>\<^sub>2 w v" shows "\<exists>\<chi>. \<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi> \<and> (\<forall>v. MemL v L \<longrightarrow> \<not> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<chi>)"
  using assms
proof (induction L)
  case Nil
  show ?case by (rule exI[of _ "\<top>\<^sup>d\<^sup>p a"]) (simp add: evalP_TopP)
next
  case (Cons u L)
  obtain \<psi> where \<psi>: "\<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<psi>" "\<not> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,u \<Turnstile>\<^sup>d\<^sup>p \<psi>"
    using exists_separating[of W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w u] Cons.prems by auto
  obtain \<chi> where \<chi>: "\<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>"
      "\<forall>v. MemL v L \<longrightarrow> \<not> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,v \<Turnstile>\<^sup>d\<^sup>p \<chi>"
    using Cons.IH Cons.prems by auto
  show ?case
    by (rule exI[of _ "\<psi> \<and>\<^sup>d\<^sup>p \<chi>"]) (use \<psi> \<chi> in \<open>auto simp: evalP_AndP\<close>)
qed

text\<open>The forth condition for modal equivalence on an image-finite target.\<close>

lemma modEquiv_forth: assumes "ImageFinite W\<^sub>2 \<rho>\<^sub>2" and "ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v" and
    "W\<^sub>1 w'" and "\<rho>\<^sub>1 w w'" shows "\<exists>v'. W\<^sub>2 v' \<and> \<rho>\<^sub>2 v v' \<and> ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w' v'"
proof (rule ccontr)
  assume no: "\<not> (\<exists>v'. W\<^sub>2 v' \<and> \<rho>\<^sub>2 v v' \<and> ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w' v')"
  obtain L where L: "\<forall>u. (W\<^sub>2 u \<and> \<rho>\<^sub>2 v u) \<longleftrightarrow> MemL u L"
    using ImageFiniteD[OF assms(1), of v] by blast
  have sep: "\<forall>u. MemL u L \<longrightarrow> \<not> ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w' u" using no L by blast
  obtain \<chi> where \<chi>: "\<langle>W\<^sub>1,\<rho>\<^sub>1,\<nu>\<^sub>1\<rangle>,w' \<Turnstile>\<^sup>d\<^sup>p \<chi>"
      "\<forall>u. MemL u L \<longrightarrow> \<not> \<langle>W\<^sub>2,\<rho>\<^sub>2,\<nu>\<^sub>2\<rangle>,u \<Turnstile>\<^sup>d\<^sup>p \<chi>"
    using exists_separating_list[OF sep] by blast
  show False
    using \<chi> L assms(3,4) ModEquivD[OF assms(2), of "\<diamond>\<^sup>d\<^sup>p \<chi>"]
    unfolding evalP_DiaP by blast
qed

text\<open>The Hennessy--Milner theorem: on image-finite models, modal equivalence is a
bisimulation.\<close>

theorem hennessy_milner: assumes "ImageFinite W\<^sub>1 \<rho>\<^sub>1" and "ImageFinite W\<^sub>2 \<rho>\<^sub>2" shows "Bisim W\<^sub>1
    \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 (ModEquiv W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2)"
  by (rule Bisim_intro)
     (metis ModEquivD evalP.simps(1), metis modEquiv_forth[OF assms(2)],
      metis ModEquiv_symm modEquiv_forth[OF assms(1)])

text\<open>On image-finite models, two worlds are modally equivalent exactly when some bisimulation
relates them.\<close>

theorem modEquiv_iff_bisim: assumes "ImageFinite W\<^sub>1 \<rho>\<^sub>1" and "ImageFinite W\<^sub>2 \<rho>\<^sub>2" shows "ModEquiv
    W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 w v \<longleftrightarrow> (\<exists>Z. Bisim W\<^sub>1 \<rho>\<^sub>1 \<nu>\<^sub>1 W\<^sub>2 \<rho>\<^sub>2 \<nu>\<^sub>2 Z \<and> Z w v)"
  by (meson assms(1,2) hennessy_milner modEquiv_of_bisim)

end
