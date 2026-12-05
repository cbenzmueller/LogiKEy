(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Kripke semantics, polymorphic in the world type\label{sec:poly_semantics}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Semantics.lean\<close>, and the base layer
of the \<open>PMLinHOL_poly_\<close>\<open>\<dots>\<close> chain.

The AFP entry \<open>FaithfulPMLinHOL\<close> fixes the type \<open>\<w>\<close> of possible worlds and the type \<open>\<S>\<close> of
propositional constant symbols by type declarations, and its frame abbreviations are therefore
tied to the single relation type \<open>\<R>\<close>. The metatheory of the calculi needs the semantic vocabulary
at an arbitrary world type --- the canonical model of the completeness proof has formula
predicates as its worlds --- and at an arbitrary atom type, so this theory restates that
vocabulary --- universes, accessibility relations, valuations, the full universe and the standard
frame conditions --- polymorphically in both. The Lean 4 modules are polymorphic in both as well.

As in \<open>PMLinHOL_preliminaries\<close>, universes, accessibility relations and valuations are predicates,
not sets: \<open>'w Universe\<close> is \<open>'w \<Rightarrow> bool\<close>, \<open>'w Relation\<close> is \<open>'w \<Rightarrow> 'w \<Rightarrow> bool\<close> and
\<open>('a, 'w) Valuation\<close> is \<open>'a \<Rightarrow> 'w \<Rightarrow> bool\<close>. Nothing in this theory uses the set library;
converse well-foundedness is therefore spelt out as the induction principle it provides, exactly
as the abbreviation \<open>wellfounded\<close> of the entry does.

The names are those of \<open>PML/Semantics.lean\<close>: \<open>Universe\<close>, \<open>Relation\<close>, \<open>Valuation\<close>,
\<open>fullUniverse\<close>, \<open>Reflexive\<close>, \<open>Symmetric\<close>, \<open>Transitive\<close>, \<open>Irreflexive\<close>, \<open>Euclidean\<close> and
\<open>ConverseWellFounded\<close>. They are capitalised exactly as in Lean, which also keeps them apart from
the lower-case abbreviations \<open>reflexive\<close>, \<open>symmetric\<close>, \<open>transitive\<close>, \<open>irreflexive\<close>,
\<open>euclidean\<close> and \<open>conversewf\<close> of \<open>PMLinHOL_preliminaries\<close>; \<open>PMLinHOL_poly_bridge\<close> proves that the
two vocabularies agree at the type \<open>\<w>\<close>.

The accessibility relation is written \<open>\<rho>\<close> and the valuation \<open>\<nu>\<close> throughout the polymorphic layer:
the names \<open>R\<close> and \<open>V\<close> are declared constants of the fixed types \<open>\<R>\<close> and \<open>\<V>\<close> in
\<open>PMLinHOL_shallow_minimal\<close>, and using them would silently collapse the world type to \<open>\<w>\<close> wherever
the entry is also in scope.

The theory deliberately imports only \<open>Main\<close>: like its Lean counterpart it depends on nothing but
the ambient logic.\<close>

theory PMLinHOL_poly_semantics
  imports Main
begin

subsection\<open>Universes, relations and valuations\<close>

text\<open>A set of admissible possible worlds, a Kripke accessibility relation, and a valuation of
propositional atoms at possible worlds; all three are predicates, and all three are polymorphic.\<close>

type_synonym 'w Universe = "'w \<Rightarrow> bool"
type_synonym 'w Relation = "'w \<Rightarrow> 'w \<Rightarrow> bool"
type_synonym ('a, 'w) Valuation = "'a \<Rightarrow> 'w \<Rightarrow> bool"

text\<open>The universe containing every possible world.\<close>
definition fullUniverse :: "'w Universe" where "fullUniverse \<equiv> \<lambda>_. True"

lemma fullUniverse_apply [simp]: "fullUniverse w" by (simp add: fullUniverse_def)

subsection\<open>Frame conditions\<close>

text\<open>The standard frame conditions, in the formulation of \<open>PML/Semantics.lean\<close>.\<close>

definition Reflexive :: "'w Relation \<Rightarrow> bool" where
  "Reflexive \<rho> \<equiv> \<forall>x. \<rho> x x"

definition Symmetric :: "'w Relation \<Rightarrow> bool" where
  "Symmetric \<rho> \<equiv> \<forall>x y. \<rho> x y \<longrightarrow> \<rho> y x"

definition Transitive :: "'w Relation \<Rightarrow> bool" where
  "Transitive \<rho> \<equiv> \<forall>x y z. \<rho> x y \<longrightarrow> \<rho> y z \<longrightarrow> \<rho> x z"

definition Irreflexive :: "'w Relation \<Rightarrow> bool" where
  "Irreflexive \<rho> \<equiv> \<forall>x. \<not> \<rho> x x"

definition Euclidean :: "'w Relation \<Rightarrow> bool" where
  "Euclidean \<rho> \<equiv> \<forall>x y z. \<rho> x y \<longrightarrow> \<rho> x z \<longrightarrow> \<rho> y z"

text\<open>Well-foundedness of the converse relation: there is no infinite ascending \<open>\<rho>\<close>-chain. The
orientation is chosen so that induction hypotheses are available at all \<open>\<rho>\<close>-successors; this is
the orientation of the Lean definition \<open>ConverseWellFounded\<close> and of the abbreviation
\<open>conversewf\<close> of \<open>PMLinHOL_preliminaries\<close>. The condition is stated as the induction principle
itself, which keeps the base layer free of the set library.\<close>

definition ConverseWellFounded :: "'w Relation \<Rightarrow> bool" where
  "ConverseWellFounded \<rho> \<equiv> \<forall>P. (\<forall>x. (\<forall>y. \<rho> x y \<longrightarrow> P y) \<longrightarrow> P x) \<longrightarrow> (\<forall>x. P x)"

named_theorems DefSem
declare fullUniverse_def[DefSem] Reflexive_def[DefSem] Symmetric_def[DefSem]
  Transitive_def[DefSem] Irreflexive_def[DefSem] Euclidean_def[DefSem]
  ConverseWellFounded_def[DefSem]

subsection\<open>Elementary properties\<close>

text\<open>Destruction rules for the frame conditions, and the induction principle that converse
well-foundedness is. The implications between the conditions are not here: they are proved where
their Lean counterparts are, the three of the modal cube in \<open>PMLinHOL_poly_soundness\<close>
(\<open>PML/Soundness.lean\<close>) and irreflexivity of a converse well-founded relation in
\<open>PMLinHOL_poly_calculi_tests\<close> (\<open>PML/Tests/Loeb.lean\<close>).\<close>

text\<open>The frame conditions are unfolded before the search, so that the automatic tools see them as
oriented clauses rather than as rewrite rules; with that one precaution \<open>blast\<close>, or \<open>simp\<close> for the
one-premise rules, discharges each of them directly.\<close>

lemma ReflexiveD: assumes "Reflexive \<rho>" shows "\<rho> x x"
  using assms by (simp add: Reflexive_def)

lemma SymmetricD: assumes "Symmetric \<rho>" and "\<rho> x y" shows "\<rho> y x"
  using assms unfolding Symmetric_def by blast

lemma TransitiveD: assumes "Transitive \<rho>" and "\<rho> x y" and "\<rho> y z" shows "\<rho> x z"
  using assms unfolding Transitive_def by blast

lemma EuclideanD: assumes "Euclidean \<rho>" and "\<rho> x y" and "\<rho> x z" shows "\<rho> y z"
  using assms unfolding Euclidean_def by blast

text\<open>The induction principle provided by converse well-foundedness.\<close>
lemma ConverseWellFounded_induct: assumes wf: "ConverseWellFounded \<rho>" and step: "\<And>x. (\<And>y. \<rho> x y \<Longrightarrow> P
    y) \<Longrightarrow> P x" shows "P x"
  using assms unfolding ConverseWellFounded_def by blast

subsection\<open>Extension of a relation by the identity\<close>

text\<open>\<open>extIdP U \<rho>\<close> agrees with \<open>\<rho>\<close> on the universe \<open>U\<close> and is the identity outside it. The frame
conditions relativised to \<open>U\<close> become the global ones of this theory. The construction has no Lean
counterpart: Lean's frame conditions speak about a whole type, and over a subtype that is the same
thing as speaking about the admitted worlds, where here a relation on a bounded universe says
nothing outside it. Its one user is \<open>PMLinHOL_poly_filtration\<close>, where a filtration relation has to
satisfy a global frame condition; the header of that theory says which logics need the device.\<close>

definition extIdP :: "'b Universe \<Rightarrow> 'b Relation \<Rightarrow> 'b Relation" where
  "extIdP U \<rho> x y \<equiv> (if U x \<and> U y then \<rho> x y else x = y)"

lemma extIdP_agree: "U x \<Longrightarrow> U y \<Longrightarrow> extIdP U \<rho> x y \<longleftrightarrow> \<rho> x y"
  by (simp add: extIdP_def)

lemma Reflexive_extIdP: fixes U :: "'b Universe" and \<rho> :: "'b Relation" assumes h: "\<And>x. U x \<Longrightarrow> \<rho> x x"
    shows "Reflexive (extIdP U \<rho>)"
  unfolding Reflexive_def extIdP_def using h by simp

lemma Symmetric_extIdP: fixes U :: "'b Universe" and \<rho> :: "'b Relation" assumes h: "\<And>x y. U x \<Longrightarrow> U y
    \<Longrightarrow> \<rho> x y \<Longrightarrow> \<rho> y x" shows "Symmetric (extIdP U \<rho>)"
  unfolding Symmetric_def extIdP_def using h by (auto split: if_split_asm)

lemma Transitive_extIdP: fixes U :: "'b Universe" and \<rho> :: "'b Relation" assumes h: "\<And>x y z. U x \<Longrightarrow> U
    y \<Longrightarrow> U z \<Longrightarrow> \<rho> x y \<Longrightarrow> \<rho> y z \<Longrightarrow> \<rho> x z" shows "Transitive (extIdP U \<rho>)"
  unfolding Transitive_def extIdP_def using h by (auto split: if_split_asm)

end
