(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Further Sahlqvist logics: S4.3, density and Tr\label{sec:poly_sahlqvist}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Sahlqvist.lean\<close>.

Three further Sahlqvist schemata are added on the existing apparatus, each with its frame
condition, soundness, canonical frame condition, completeness, strong completeness, shallow
transfer and closure under substitution:

  \<^item> the Lemmon schema \<open>.3\<close>, \<open>\<box>(\<box>\<phi> \<supset> \<psi>) \<or> \<box>(\<box>\<psi> \<supset> \<phi>)\<close>, for weak connectedness (any two
    successors of a world are comparable); with T and 4 it gives S4.3;
  \<^item> density, \<open>\<box>\<box>\<phi> \<supset> \<box>\<phi>\<close>, for dense frames (every edge factors through a world); alone it
    gives KDe;
  \<^item> Tr, \<open>\<phi> \<supset> \<box>\<phi>\<close>, for trivial frames (a world sees at most itself); with T it gives Triv, the
    logic in which every world sees exactly itself.

\<^bold>\<open>The bounded universe once more.\<close> Weak connectedness and triviality are \<^emph>\<open>universal\<close>
conditions, density is \<^emph>\<open>existential\<close>: the intermediate world that it provides must itself be
admitted, so \<open>DenseOn\<close> joins the \<open>SerialOn\<close> of \<open>PMLinHOL_poly_cube\<close> and the \<open>ConfluentOn\<close> of
\<open>PMLinHOL_poly_extensions\<close> as the third relativised existential condition of the development. The
two universal conditions are relativised in the same way, as \<open>WeaklyConnectedOn\<close> and \<open>TrivialOn\<close>,
because only the admitted successors are visible to the box; Lean relativises all three in the
same way, and on the full universe all three collapse to the plain conditions, which is what
\<open>weaklyConnectedOn_full_iff\<close>, \<open>denseOn_full_iff\<close> and \<open>trivialOn_full_iff\<close> say and what the minimal
shallow embedding, having no universe, sees. All three frame classes therefore mention the universe
argument, so the three interpretations below discharge the \<^emph>\<open>second\<close> canonicity assumption of
\<open>CanonicalLogicP\<close> as well, exactly as the two of \<open>PMLinHOL_poly_extensions\<close> and the five logics of
\<open>PMLinHOL_poly_cube\<close> containing D do.

\<^bold>\<open>Why \<open>.3\<close> takes no \<open>y = z\<close> disjunct.\<close> The textbooks state weak connectedness with a third
disjunct, \<open>\<rho> y z \<or> y = z \<or> \<rho> z y\<close>. The development omits it, and \<open>Dot3_correspondence\<close> is why:
the form without it is the exact correspondent of \<open>.3\<close>, so adding the disjunct would weaken the
condition past what the schema demands. It would also cost soundness, which
\<open>Dot3_not_sound_weaklyConnectedTextbookOn\<close> of \<open>PMLinHOL_poly_sahlqvist_tests\<close> shows on one edge
\<open>0 \<rightarrow> 1\<close>: the two successors of \<open>0\<close>
coincide, so the textbook form holds by the new disjunct, while \<open>1\<close> sees nothing, so \<open>\<box>\<phi>\<close> holds
and \<open>\<phi>\<close> fails there and the instance fails at \<open>0\<close>. The two forms agree exactly on reflexive
frames, by \<open>weaklyConnectedTextbookOn_of_weaklyConnectedOn\<close> and
\<open>weaklyConnectedOn_of_weaklyConnectedTextbookOn\<close>, which is what a textbook carrying T throughout
may rely on and this development, which states \<open>.3\<close> over K, may not.

\<^bold>\<open>The two kinds of canonical-model argument.\<close> Weak connectedness and triviality of the canonical
relation follow from the closure properties of maximal members alone, so \<open>canonRP_weaklyConnected\<close>
and \<open>canonRP_trivial\<close> live in the locale \<open>IsACC\<close> of \<open>PMLinHOL_poly_abstract_consistency\<close> and hold
of the canonical relation of \<^emph>\<open>every\<close> abstract consistency class admitting the schema concerned.
Density does not: it needs the box projection of a world together with the \<^emph>\<open>diamonds\<close> of the
members of a successor to be consistent, and that is proved for the consistent sets of the calculus
with the local-consequence toolbox of \<open>PMLinHOL_poly_extensions\<close> --- \<open>maximal_mem_of_impList\<close> and
\<open>impListP_append\<close> --- together with the semantic shortcut \<open>thm_of_valid\<close> of
\<open>PMLinHOL_poly_completeness\<close> for the two list lemmas it uses. So \<open>canonRP_denseOn\<close> is stated for
\<open>ConsistentP Ax\<close> and lives outside \<open>IsACC\<close>, exactly as its Lean counterpart lives in
\<open>PML.Deep.Completeness\<close> rather than in \<open>PML.Deep.ModelExistence\<close>. This is the same split that
confluence forces in \<open>PMLinHOL_poly_extensions\<close>; what the argument needs beyond the abstract class
is the \<^emph>\<open>calculus\<close>, through \<open>impListP\<close>, which no abstract consistency class mentions.

\<^bold>\<open>Closure under substitution for the lower logics.\<close> This theory imports
\<open>PMLinHOL_poly_substitution\<close> and \<open>PMLinHOL_poly_extensions\<close> together, so \<open>SchemaSubstClosed\<close> and
the schemata D, G and Alt1 are in scope at once, which they are not where substitution is
introduced. The thirteen closure theorems they support are therefore proved below, as
\<open>PMLinHOL_poly_gl\<close> proves the one for Löb's schema.

\<^bold>\<open>World types.\<close> Every theorem below is schematic in the atom type \<open>'a\<close> on both sides, and
\<open>S4_3_iff\<close>, \<open>S4_3_iff_maxValid\<close>, \<open>S4_3_iff_minValid\<close>, \<open>S4_3_of_S4_2\<close>, \<open>S5_of_S4_3\<close> and their KDe and
Triv companions use the plain bundle theorems on both sides. As elsewhere in the new base
layer,As elsewhere in the new base
layer, the Lean statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close> are stated at the
canonical world type \<open>'a Canon\<close>, which is the instance that completeness needs.

\<^bold>\<open>Names.\<close> Those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>: only the three
logics \<open>S4_3\<close>, \<open>KDe\<close> and \<open>Triv\<close> are affected and become \<open>S4_3P\<close>, \<open>KDeP\<close> and \<open>TrivP\<close>, while
\<open>WeaklyConnected\<close>, \<open>WeaklyConnectedOn\<close>, \<open>Dense\<close>, \<open>DenseOn\<close>, \<open>Trivial\<close> and \<open>TrivialOn\<close> keep Lean's
capitalised names, as \<open>SerialOn\<close> and \<open>Functional\<close> do. The members \<open>Schema.Dot3\<close>, \<open>Schema.Dense\<close> and
\<open>Schema.Tr\<close> of the flattened namespace \<open>Schema\<close> become \<open>SchemaDot3\<close>, \<open>SchemaDense\<close> and \<open>SchemaTr\<close>,
next to \<open>SchemaT\<close>, \<open>SchemaD\<close> and \<open>SchemaG\<close>, and \<open>Schema.Dot3.intro\<close>, \<open>Schema.Dense.intro\<close> and
\<open>Schema.Tr.intro\<close> become \<open>SchemaDot3_intro\<close>, \<open>SchemaDense_intro\<close> and \<open>SchemaTr_intro\<close>; the three
closure facts \<open>Schema.Dot3_substClosed\<close>, \<open>Schema.Dense_substClosed\<close> and \<open>Schema.Tr_substClosed\<close>
follow them as \<open>SchemaDot3_substClosed\<close>, \<open>SchemaDense_substClosed\<close> and \<open>SchemaTr_substClosed\<close>, and
so do \<open>SchemaD_substClosed\<close>, \<open>SchemaG_substClosed\<close> and \<open>SchemaAlt1_substClosed\<close>.
Everything else is Lean's name verbatim: \<open>weaklyConnectedOn_full_iff\<close>, \<open>denseOn_full_iff\<close>,
\<open>trivialOn_full_iff\<close>, \<open>confluentOn_of_weaklyConnectedOn\<close>, \<open>weaklyConnectedOn_of_equivalence\<close>,
\<open>S4_sub_S4_3\<close>, \<open>KT_sub_Triv\<close>, \<open>weaklyConnectedOn_of_symmetric_transitive\<close>,
\<open>S4_3_substClosed\<close>, \<open>KDe_substClosed\<close>, \<open>Triv_substClosed\<close>, the ten from \<open>KD_substClosed\<close> to
\<open>KDAlt1_substClosed\<close>,
\<open>KT_of_KDe\<close>, \<open>Triv_of_S5\<close>, \<open>Dot3_sound\<close>, \<open>Dense_sound\<close>, \<open>Tr_sound\<close>, \<open>S4_3_sound\<close>, \<open>KDe_sound\<close>,
\<open>Triv_sound\<close>, \<open>S4_3_valid\<close>, \<open>KDe_valid\<close>, \<open>Triv_valid\<close>, \<open>undia\<close>, \<open>undia_diamond\<close>,
\<open>map_diamond_undia\<close>, \<open>valid_impList_diamond\<close>, \<open>valid_impList_conjList\<close>, \<open>canon_S4_3\<close>, \<open>canon_KDe\<close>,
\<open>canon_Triv\<close>, \<open>S4_3_complete\<close>, \<open>KDe_complete\<close>, \<open>Triv_complete\<close>, \<open>S4_3_iff\<close>, \<open>KDe_iff\<close>, \<open>Triv_iff\<close>,
\<open>S4_3_of_S4_2\<close>, \<open>S5_of_S4_3\<close>, the three \<open>_strong_complete\<close> theorems and the six from
\<open>S4_3_iff_maxValid\<close> to \<open>Triv_iff_minValid\<close>. The three bundles \<open>Logic.S4_3\<close>, \<open>Logic.KDe\<close> and
\<open>Logic.Triv\<close> become the three interpretations, whose qualifiers are the schema names \<open>S4_3P\<close>, \<open>KDeP\<close>
and \<open>TrivP\<close>, so that Lean's \<open>Logic.S4_3.complete\<close> is \<open>S4_3P.complete\<close>. Lean's
\<open>canonR_weaklyConnected\<close>, \<open>canonR_trivial\<close> and \<open>canonR_dense\<close> appear as the three pairs
\<open>canonRP_weaklyConnected\<close>, \<open>canonRP_weaklyConnectedOn\<close>, then \<open>canonRP_trivial\<close>, \<open>canonRP_trivialOn\<close>,
then \<open>canonRP_denseOn\<close>, \<open>canonRP_dense\<close>, and each of \<open>canon_S4_3\<close>, \<open>canon_KDe\<close> and \<open>canon_Triv\<close> is
accompanied by a companion with the suffix \<open>_on\<close>, for the same reason that \<open>PMLinHOL_poly_cube\<close>
doubles \<open>canon_KD\<close> and \<open>PMLinHOL_poly_extensions\<close> doubles \<open>canon_S4_2\<close>: Lean's canonical worlds are
a subtype whose full universe already \<^emph>\<open>is\<close> the universe of admitted worlds, so each Lean statement
splits in two here. The two monotonicity lemmas \<open>weaklyConnectedOn_of_weaklyConnected\<close> and
\<open>trivialOn_of_trivial\<close> have no Lean counterpart either, where the relativised conditions are reached
through the \<open>_full_iff\<close> equivalences on the subtype.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_sahlqvist
  imports PMLinHOL_poly_substitution PMLinHOL_poly_compactness
    PMLinHOL_poly_bisimulation PMLinHOL_poly_extensions
begin

subsection\<open>Weak connectedness, density and triviality\<close>

text\<open>Weak connectedness: two successors of a world are comparable; the counterpart of
\<open>PML.WeaklyConnected\<close>.\<close>

definition WeaklyConnected :: "'w Relation \<Rightarrow> bool" where
  "WeaklyConnected \<rho> \<equiv> \<forall>x y z. \<rho> x y \<longrightarrow> \<rho> x z \<longrightarrow> \<rho> y z \<or> \<rho> z y"

text\<open>Weak connectedness on the admitted worlds. It includes the case \<open>y = z\<close>, which is the exact
correspondent of \<open>.3\<close> and harmless on reflexive frames. The counterpart of
\<open>PML.WeaklyConnectedOn\<close>.\<close>

definition WeaklyConnectedOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "WeaklyConnectedOn W \<rho> \<equiv> \<forall>x y z. W x \<longrightarrow> W y \<longrightarrow> W z \<longrightarrow> \<rho> x y \<longrightarrow> \<rho> x z
                              \<longrightarrow> \<rho> y z \<or> \<rho> z y"

text\<open>Density: every edge factors through a world; the counterpart of \<open>PML.Dense\<close>.\<close>

definition Dense :: "'w Relation \<Rightarrow> bool" where
  "Dense \<rho> \<equiv> \<forall>x z. \<rho> x z \<longrightarrow> (\<exists>y. \<rho> x y \<and> \<rho> y z)"

text\<open>Density within a universe: the intermediate world must be admitted. This is the frame
condition of the density schema under the bounded quantification of the embeddings. The
counterpart of \<open>PML.DenseOn\<close>.\<close>

definition DenseOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "DenseOn W \<rho> \<equiv> \<forall>x z. W x \<longrightarrow> W z \<longrightarrow> \<rho> x z \<longrightarrow> (\<exists>y. W y \<and> \<rho> x y \<and> \<rho> y z)"

text\<open>Triviality: a world sees at most itself; the counterpart of \<open>PML.Trivial\<close>.\<close>

definition Trivial :: "'w Relation \<Rightarrow> bool" where
  "Trivial \<rho> \<equiv> \<forall>x y. \<rho> x y \<longrightarrow> x = y"

text\<open>Triviality on the admitted worlds; the counterpart of \<open>PML.TrivialOn\<close>.\<close>

definition TrivialOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "TrivialOn W \<rho> \<equiv> \<forall>x y. W x \<longrightarrow> W y \<longrightarrow> \<rho> x y \<longrightarrow> x = y"

declare WeaklyConnected_def[DefSem] WeaklyConnectedOn_def[DefSem]
  Dense_def[DefSem] DenseOn_def[DefSem] Trivial_def[DefSem] TrivialOn_def[DefSem]

text\<open>Elimination rules, so that no automatic tool ever has an unoriented frame condition among its
premises; the style of \<open>PMLinHOL_poly_semantics\<close> and of the \<open>ConfluentOnD\<close> of
\<open>PMLinHOL_poly_extensions\<close>. They have no Lean counterpart, where the definitions unfold by
\<^theory_text>\<open>intro\<close> and \<^theory_text>\<open>obtain\<close>.\<close>

lemma WeaklyConnectedOnD: assumes "WeaklyConnectedOn W \<rho>" and "W x" and "W y" and "W z" and "\<rho> x y"
    and "\<rho> x z" shows "\<rho> y z \<or> \<rho> z y"
  using assms unfolding WeaklyConnectedOn_def by blast

lemma DenseOnD: assumes "DenseOn W \<rho>" and "W x" and "W z" and "\<rho> x z" shows "\<exists>y. W y \<and> \<rho> x y \<and> \<rho> y
    z"
  using assms unfolding DenseOn_def by blast

lemma TrivialOnD: assumes "TrivialOn W \<rho>" and "W x" and "W y" and "\<rho> x y" shows "x = y"
  using assms unfolding TrivialOn_def by blast

text\<open>On the full universe the three relative conditions are the plain ones.\<close>

lemma weaklyConnectedOn_full_iff: "WeaklyConnectedOn fullUniverse \<rho> \<longleftrightarrow> WeaklyConnected \<rho>"
  by (simp add: WeaklyConnectedOn_def WeaklyConnected_def)

lemma denseOn_full_iff: "DenseOn fullUniverse \<rho> \<longleftrightarrow> Dense \<rho>"
  by (simp add: DenseOn_def Dense_def)

lemma trivialOn_full_iff: "TrivialOn fullUniverse \<rho> \<longleftrightarrow> Trivial \<rho>"
  by (simp add: TrivialOn_def Trivial_def)

text\<open>The two universal conditions descend from the whole type to every universe. These lemmas have
no Lean counterpart, where the relativised conditions are reached through the \<open>_full_iff\<close>
equivalences, the canonical worlds being a subtype.\<close>

lemma weaklyConnectedOn_of_weaklyConnected: "WeaklyConnected \<rho> \<Longrightarrow> WeaklyConnectedOn W \<rho>"
  by (simp add: WeaklyConnectedOn_def WeaklyConnected_def)

lemma trivialOn_of_trivial: "Trivial \<rho> \<Longrightarrow> TrivialOn W \<rho>"
  by (simp add: TrivialOn_def Trivial_def)

text\<open>The textbook form of weak connectedness carries a third disjunct \<open>y = z\<close>. It is implied by
the form above and it is not equivalent to it: a frame in which \<open>x\<close> sees \<open>y\<close> and \<open>y\<close> sees nothing
satisfies the textbook form by that disjunct and refutes \<open>.3\<close>, which is
\<open>Dot3_not_sound_weaklyConnectedTextbookOn\<close> of \<open>PMLinHOL_poly_sahlqvist_tests\<close>. Over reflexive
frames the two coincide, the
disjunct \<open>y = z\<close> giving \<open>\<rho> y z\<close>, which is why a textbook that assumes reflexivity throughout may
carry it. The counterpart of \<open>PML.WeaklyConnectedTextbookOn\<close>.\<close>

definition WeaklyConnectedTextbookOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "WeaklyConnectedTextbookOn W \<rho> \<equiv> \<forall>x y z. W x \<longrightarrow> W y \<longrightarrow> W z \<longrightarrow> \<rho> x y \<longrightarrow> \<rho> x z
                                      \<longrightarrow> \<rho> y z \<or> y = z \<or> \<rho> z y"

declare WeaklyConnectedTextbookOn_def[DefSem]

text\<open>The weaker form follows from the stronger one, and on reflexive frames it gives the stronger
one back.\<close>

lemma weaklyConnectedTextbookOn_of_weaklyConnectedOn:
  "WeaklyConnectedOn W \<rho> \<Longrightarrow> WeaklyConnectedTextbookOn W \<rho>"
  unfolding WeaklyConnectedOn_def WeaklyConnectedTextbookOn_def by blast

lemma weaklyConnectedOn_of_weaklyConnectedTextbookOn: assumes r: "Reflexive (\<rho> :: 'w Relation)" and
    h: "WeaklyConnectedTextbookOn W \<rho>" shows "WeaklyConnectedOn W \<rho>"
  unfolding WeaklyConnectedOn_def
  using ReflexiveD[OF r] h[unfolded WeaklyConnectedTextbookOn_def] by metis

text\<open>On reflexive frames weak connectedness implies confluence, on every universe: of two
comparable successors, the later one is the common successor.\<close>

lemma confluentOn_of_weaklyConnectedOn: assumes r: "Reflexive (\<rho> :: 'w Relation)" and h:
    "WeaklyConnectedOn W \<rho>" shows "ConfluentOn W \<rho>"
  unfolding ConfluentOn_def using ReflexiveD[OF r] WeaklyConnectedOnD[OF h] by blast

text\<open>Symmetry and transitivity alone make a relation weakly connected on every universe: of two
successors \<open>y\<close> and \<open>z\<close> of \<open>x\<close>, the first sees the second by symmetry and transitivity.
Reflexivity is not used, and the same is true of confluence: \<open>\<rho> y y\<close> follows from
\<open>\<rho> x y\<close> by symmetry and transitivity as well, so
\<open>confluentOn_of_symmetric_transitive\<close> of \<open>PMLinHOL_poly_extensions\<close> is stated from the same
two conditions. The relativised \<open>confluentOn_of_weaklyConnectedOn\<close> above is the one that really
needs reflexivity, since its witness is produced by the weak-connectedness disjunction and not
by the two successors.\<close>

lemma weaklyConnectedOn_of_symmetric_transitive: assumes s: "Symmetric (\<rho> :: 'w Relation)" and t:
    "Transitive \<rho>" shows "WeaklyConnectedOn W \<rho>"
  unfolding WeaklyConnectedOn_def
by (metis s t ConfluentOn_def SymmetricD Transitive_def)

text\<open>Equivalence relations are weakly connected on every universe, the corollary in the shape the
S5 call site asks for.\<close>

lemma weaklyConnectedOn_of_equivalence: assumes h: "EquivalenceFrame (\<rho> :: 'w Relation)" shows
    "WeaklyConnectedOn W \<rho>"
by (metis h weaklyConnectedOn_of_symmetric_transitive EquivalenceFrame_def)

subsection\<open>The schemata and the logics\<close>

text\<open>The Lemmon schema \<open>.3\<close>, the density schema and the schema Tr; the counterparts of
\<open>Schema.Dot3\<close>, \<open>Schema.Dense\<close> and \<open>Schema.Tr\<close>.\<close>

definition SchemaDot3 :: "'a Schema"
  where "SchemaDot3 \<equiv> \<lambda>\<chi>. \<exists>\<phi> \<psi>. \<chi> = (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<phi>))"

definition SchemaDense :: "'a Schema"
  where "SchemaDense \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"

definition SchemaTr :: "'a Schema"
  where "SchemaTr \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"

lemma SchemaDot3_intro:
  "SchemaDot3 ((\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<phi>)))"
  by (auto simp: SchemaDot3_def)

lemma SchemaDense_intro: "SchemaDense (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>)"
  by (auto simp: SchemaDense_def)

lemma SchemaTr_intro: "SchemaTr (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>)"
  by (auto simp: SchemaTr_def)

text\<open>S4.3, the logic of the reflexive transitive weakly connected frames; KDe, the logic of the
dense frames; and Triv, the logic of the frames in which every world sees exactly itself. The
counterparts of \<open>S4_3\<close>, \<open>KDe\<close> and \<open>Triv\<close>.\<close>

definition S4_3P :: "'a Schema"
  where "S4_3P \<equiv> SchemaT \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaDot3"
definition KDeP :: "'a Schema"
  where "KDeP \<equiv> SchemaDense"
definition TrivP :: "'a Schema"
  where "TrivP \<equiv> SchemaT \<squnion>\<^sup>p SchemaTr"

declare S4_3P_def[DefLogicP] KDeP_def[DefLogicP] TrivP_def[DefLogicP]

lemma S4_sub_S4_3: "\<forall>\<chi>. S4P \<chi> \<longrightarrow> S4_3P \<chi>" by (auto simp: S4P_def S4_3P_def)
lemma KT_sub_Triv: "\<forall>\<chi>. KTP \<chi> \<longrightarrow> TrivP \<chi>" by (simp add: KTP_def TrivP_def)

text\<open>Each of the three schemata and each of the three logics is closed under uniform
substitution; the counterparts of \<open>Schema.Dot3_substClosed\<close>, \<open>Schema.Dense_substClosed\<close> and
\<open>Schema.Tr_substClosed\<close>.\<close>

lemma SchemaDot3_substClosed: "SchemaSubstClosed (SchemaDot3 :: 'a Schema)"
  unfolding SchemaSubstClosed_def
by (metis SchemaDot3_def substP.simps(3,4) substP_disj)

lemma SchemaDense_substClosed: "SchemaSubstClosed (SchemaDense :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaDense_def)

lemma SchemaTr_substClosed: "SchemaSubstClosed (SchemaTr :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaTr_def)

lemma S4_3_substClosed: "SchemaSubstClosed (S4_3P :: 'a Schema)"
  unfolding S4_3P_def
  by (rule SchemaSubstClosed_union[OF SchemaSubstClosed_union[OF SchemaT_substClosed
        SchemaFour_substClosed] SchemaDot3_substClosed])

lemma KDe_substClosed: "SchemaSubstClosed (KDeP :: 'a Schema)"
  unfolding KDeP_def by (rule SchemaDense_substClosed)

lemma Triv_substClosed: "SchemaSubstClosed (TrivP :: 'a Schema)"
  unfolding TrivP_def
  by (rule SchemaSubstClosed_union[OF SchemaT_substClosed SchemaTr_substClosed])

text\<open>The schemata D, G and Alt1 and the ten logics of \<open>PMLinHOL_poly_cube\<close> and
\<open>PMLinHOL_poly_extensions\<close> are closed under substitution too; the counterparts of
\<open>Schema.D_substClosed\<close>, \<open>Schema.G_substClosed\<close>, \<open>Schema.Alt1_substClosed\<close> and of
\<open>KD_substClosed\<close> to \<open>KDAlt1_substClosed\<close>.\<close>

lemma SchemaD_substClosed: "SchemaSubstClosed (SchemaD :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaD_def substP_diamond)

lemma SchemaG_substClosed: "SchemaSubstClosed (SchemaG :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaG_def substP_diamond)

lemma SchemaAlt1_substClosed: "SchemaSubstClosed (SchemaAlt1 :: 'a Schema)"
  by (auto simp: SchemaSubstClosed_def SchemaAlt1_def substP_diamond)

lemma KD_substClosed: "SchemaSubstClosed (KDP :: 'a Schema)"
  unfolding KDP_def by (rule SchemaD_substClosed)

lemma KDB_substClosed: "SchemaSubstClosed (KDBP :: 'a Schema)"
  unfolding KDBP_def
  by (rule SchemaSubstClosed_union[OF SchemaD_substClosed SchemaB_substClosed])

lemma KD4_substClosed: "SchemaSubstClosed (KD4P :: 'a Schema)"
  unfolding KD4P_def
  by (rule SchemaSubstClosed_union[OF SchemaD_substClosed SchemaFour_substClosed])

lemma KD5_substClosed: "SchemaSubstClosed (KD5P :: 'a Schema)"
  unfolding KD5P_def
  by (rule SchemaSubstClosed_union[OF SchemaD_substClosed SchemaFive_substClosed])

lemma KD45_substClosed: "SchemaSubstClosed (KD45P :: 'a Schema)"
  unfolding KD45P_def
  by (rule SchemaSubstClosed_union[OF SchemaSubstClosed_union[OF SchemaD_substClosed
        SchemaFour_substClosed] SchemaFive_substClosed])

lemma K5_substClosed: "SchemaSubstClosed (K5P :: 'a Schema)"
  unfolding K5P_def by (rule SchemaFive_substClosed)

lemma K45_substClosed: "SchemaSubstClosed (K45P :: 'a Schema)"
  unfolding K45P_def
  by (rule SchemaSubstClosed_union[OF SchemaFour_substClosed SchemaFive_substClosed])

lemma KB5_substClosed: "SchemaSubstClosed (KB5P :: 'a Schema)"
  unfolding KB5P_def
  by (rule SchemaSubstClosed_union[OF SchemaB_substClosed SchemaFive_substClosed])

lemma S4_2_substClosed: "SchemaSubstClosed (S4_2P :: 'a Schema)"
  unfolding S4_2P_def
  by (rule SchemaSubstClosed_union[OF SchemaSubstClosed_union[OF SchemaT_substClosed
        SchemaFour_substClosed] SchemaG_substClosed])

lemma KDAlt1_substClosed: "SchemaSubstClosed (KDAlt1P :: 'a Schema)"
  unfolding KDAlt1P_def
  by (rule SchemaSubstClosed_union[OF SchemaD_substClosed SchemaAlt1_substClosed])

subsection\<open>Syntactic inclusions\<close>

text\<open>Every theorem of KDe is a theorem of KT: a density instance \<open>\<box>\<box>\<phi> \<supset> \<box>\<phi>\<close> is the T instance
for \<open>\<box>\<phi>\<close>.\<close>

theorem KT_of_KDe: assumes h: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
by (metis KDeP_def KTP_def SchemaDense_def SchemaT_intro ax h weaken_axioms)

text\<open>Every theorem of S5 is a theorem of Triv: a T instance is an axiom of Triv, and the 5
instance \<open>\<diamond>\<phi> \<supset> \<box>\<diamond>\<phi>\<close> is the Tr instance for \<open>\<diamond>\<phi>\<close>.\<close>

theorem Triv_of_S5: assumes h: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>TrivP\<^esub> \<phi>"
by (metis S5P_def SchemaFive_def SchemaTr_def SchemaUnion_def TrivP_def h weaken_logic)

subsection\<open>Soundness\<close>

text\<open>\<open>.3\<close> is valid on the frames weakly connected within the admitted worlds. If the first
disjunct of an instance fails at an admitted world, some admitted successor \<open>z\<close> boxes \<open>\<phi>\<close> without
satisfying \<open>\<psi>\<close>; for an arbitrary admitted successor \<open>y\<close> that boxes \<open>\<psi>\<close>, weak connectedness makes
\<open>y\<close> and \<open>z\<close> comparable, and either order yields \<open>\<phi>\<close> at \<open>y\<close>.\<close>

lemma Dot3_sound: "SchemaSoundOnP (WeaklyConnectedOn :: 'w FrameClass) (SchemaDot3 :: 'a Schema)"
proof -
  have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<phi>))"
    if hwc: "WeaklyConnectedOn (W :: 'w Universe) \<rho>" and hw: "W w" for W \<rho> \<nu> w \<phi> \<psi>
  by (smt (verit) WeaklyConnectedOnD evalP.simps(3,4) evalP_OrP hw hwc)
  then show ?thesis by (metis SchemaDot3_def SchemaSoundOnP_def ValidOnFrames_def)
qed

text\<open>Density is valid on the frames dense within the admitted worlds: the admitted intermediate
world carries the inner box to the successor.\<close>

lemma Dense_sound: "SchemaSoundOnP (DenseOn :: 'w FrameClass) (SchemaDense :: 'a Schema)"
proof -
  have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
    if hd: "DenseOn (W :: 'w Universe) \<rho>" and hw: "W w" for W \<rho> \<nu> w \<phi>
    using DenseOnD[OF hd hw] by auto
  then show ?thesis by (metis SchemaDense_def SchemaSoundOnP_def ValidOnFrames_def)
qed

text\<open>Tr is valid on the frames trivial within the admitted worlds: an admitted successor is the
world itself.\<close>

lemma Tr_sound: "SchemaSoundOnP (TrivialOn :: 'w FrameClass) (SchemaTr :: 'a Schema)"
proof -
  have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
    if htr: "TrivialOn (W :: 'w Universe) \<rho>" and hw: "W w" for W \<rho> \<nu> w \<phi>
    using TrivialOnD[OF htr hw] by auto
  then show ?thesis by (metis SchemaTr_def SchemaSoundOnP_def ValidOnFrames_def)
qed

text\<open>S4.3 is sound for the reflexive transitive frames weakly connected within the admitted
worlds, KDe for those dense within them and Triv for the reflexive frames trivial within them.\<close>

lemma S4_3_sound:
  "SchemaSoundOnP (\<lambda>W \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>)
     (S4_3P :: 'a Schema)"
  unfolding S4_3P_def
proof (rule SchemaSoundOnP_union, rule SchemaSoundOnP_union)
  show "SchemaSoundOnP (\<lambda>W \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>)
          (SchemaT :: 'a Schema)"
    by (rule SchemaSoundOnP_mono[OF SchemaSoundP_toFrames[OF T_sound]]) simp
  show "SchemaSoundOnP (\<lambda>W \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>)
          (SchemaFour :: 'a Schema)"
    by (rule SchemaSoundOnP_mono[OF SchemaSoundP_toFrames[OF Four_sound]]) simp
  show "SchemaSoundOnP (\<lambda>W \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>)
          (SchemaDot3 :: 'a Schema)"
    by (rule SchemaSoundOnP_mono[OF Dot3_sound]) simp
qed

lemma KDe_sound: "SchemaSoundOnP DenseOn (KDeP :: 'a Schema)"
  unfolding KDeP_def by (rule Dense_sound)

lemma Triv_sound:
  "SchemaSoundOnP (\<lambda>W \<rho>. Reflexive \<rho> \<and> TrivialOn W \<rho>) (TrivP :: 'a Schema)"
  unfolding TrivP_def
  by (smt (verit) SchemaSoundOnP_def SchemaUnion_apply T_sound Tr_sound ValidOnFrames_def ax
      not_deriv_of_counterexample)

text\<open>Theorems of each logic are valid on the frames of its class.\<close>

subsection\<open>Frame correspondence for .3, density and Tr\<close>

text\<open>\<open>WeaklyConnectedOn\<close> is the exact correspondent of \<open>.3\<close>, in the sense of \<open>ValidOnFrame\<close> of
\<open>PMLinHOL_poly_cube\<close>, as soon as two atoms are available. Let \<open>y\<close> and \<open>z\<close> be admitted successors
of an admitted \<open>x\<close> that are incomparable, let \<open>a\<close> hold exactly at the admitted successors of \<open>z\<close>
and \<open>b\<close> exactly at those of \<open>y\<close>. Then \<open>\<box>a\<close> holds at \<open>z\<close> and \<open>b\<close> fails there, so the first disjunct
fails at \<open>x\<close>; and \<open>\<box>b\<close> holds at \<open>y\<close> and \<open>a\<close> fails there, so the second fails too. Two atoms are
needed, not one: \<open>y\<close> and \<open>z\<close> may share an admitted successor, where the two minimal valuations
overlap and a single atom cannot carry both. The counterpart of
\<open>PML.Deep.Soundness.Dot3_correspondence\<close>.\<close>

theorem Dot3_correspondence: assumes hab: "(a :: 'a) \<noteq> b" shows "ValidOnFrame W \<rho> (SchemaDot3 :: 'a
    Schema) \<longleftrightarrow> WeaklyConnectedOn W \<rho>"
proof
  assume h: "ValidOnFrame W \<rho> (SchemaDot3 :: 'a Schema)"
  show "WeaklyConnectedOn W \<rho>"
    unfolding WeaklyConnectedOn_def
  proof (intro allI impI)
    fix x y z
    assume hx: "W x" and hy: "W y" and hz: "W z" and hxy: "\<rho> x y" and hxz: "\<rho> x z"
    let ?\<nu> = "\<lambda>c v. (c = a \<and> W v \<and> \<rho> z v) \<or> (c = b \<and> W v \<and> \<rho> y v)"
    have g: "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (b\<^sup>d\<^sup>p)))
                                 \<or>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (b\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)))"
      using h hx unfolding ValidOnFrame_def by (blast intro: SchemaDot3_intro)
    from g have "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (b\<^sup>d\<^sup>p))
               \<or> \<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (b\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
      by (simp add: evalP_OrP)
    then show "\<rho> y z \<or> \<rho> z y"
  using hab hxy hxz hy hz by auto
  qed
next
  assume "WeaklyConnectedOn W \<rho>"
  then show "ValidOnFrame W \<rho> (SchemaDot3 :: 'a Schema)"
    by (rule validOnFrame_of_schemaSoundOnP[OF Dot3_sound])
qed

text\<open>\<open>DenseOn\<close> is the exact correspondent of the density schema. Let \<open>\<rho> x z\<close> hold between admitted
worlds with no admitted intermediate world, and let the atom fail at \<open>z\<close> alone. Then \<open>\<box>\<phi>\<close> fails at
\<open>x\<close>, while \<open>\<box>\<box>\<phi>\<close> holds there, since an admitted successor of an admitted successor of \<open>x\<close> that
were \<open>z\<close> would be the missing intermediate world. The counterpart of
\<open>PML.Deep.Soundness.Dense_correspondence\<close>.\<close>

theorem Dense_correspondence:
  "ValidOnFrame W \<rho> (SchemaDense :: 'a Schema) \<longleftrightarrow> DenseOn W \<rho>"
proof
  assume h: "ValidOnFrame W \<rho> (SchemaDense :: 'a Schema)"
  obtain a :: 'a where "a = a" by blast
  show "DenseOn W \<rho>"
    unfolding DenseOn_def
  proof (intro allI impI)
    fix x z assume hx: "W x" and hz: "W z" and hxz: "\<rho> x z"
    let ?\<nu> = "\<lambda>_ v. v \<noteq> z"
    have g: "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)"
      using h hx unfolding ValidOnFrame_def by (blast intro: SchemaDense_intro)
    show "\<exists>y. W y \<and> \<rho> x y \<and> \<rho> y z" using g hz hxz by auto
  qed
next
  assume "DenseOn W \<rho>"
  then show "ValidOnFrame W \<rho> (SchemaDense :: 'a Schema)"
    by (rule validOnFrame_of_schemaSoundOnP[OF Dense_sound])
qed

text\<open>\<open>TrivialOn\<close> is the exact correspondent of Tr. Let \<open>x\<close> see an admitted \<open>y\<close> other than itself,
and let the atom hold at \<open>x\<close> alone. Then \<open>\<phi>\<close> holds at \<open>x\<close>, so Tr gives \<open>\<box>\<phi>\<close> there, and reading that
at \<open>y\<close> gives \<open>y = x\<close>. The counterpart of \<open>PML.Deep.Soundness.Tr_correspondence\<close>.\<close>

theorem Tr_correspondence:
  "ValidOnFrame W \<rho> (SchemaTr :: 'a Schema) \<longleftrightarrow> TrivialOn W \<rho>"
proof
  assume h: "ValidOnFrame W \<rho> (SchemaTr :: 'a Schema)"
  obtain a :: 'a where "a = a" by blast
  show "TrivialOn W \<rho>"
    unfolding TrivialOn_def
  proof (intro allI impI)
    fix x y assume hx: "W x" and hy: "W y" and hxy: "\<rho> x y"
    let ?\<nu> = "\<lambda>_ v. v = x"
    have g: "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)"
      using h hx unfolding ValidOnFrame_def by (blast intro: SchemaTr_intro)
    show "x = y" using g hy hxy by auto
  qed
next
  assume "TrivialOn W \<rho>"
  then show "ValidOnFrame W \<rho> (SchemaTr :: 'a Schema)"
    by (rule validOnFrame_of_schemaSoundOnP[OF Tr_sound])
qed

subsection\<open>Weak connectedness and triviality of the canonical model\<close>

context IsACC
begin

text\<open>The canonical relation is weakly connected when the class admits \<open>.3\<close>. If two admitted
successors \<open>H\<^sub>1\<close>, \<open>H\<^sub>2\<close> of \<open>H\<close> were incomparable, there would be \<open>\<box>\<phi>\<close> in \<open>H\<^sub>1\<close> with \<open>\<phi>\<close> not in
\<open>H\<^sub>2\<close> and \<open>\<box>\<psi>\<close> in \<open>H\<^sub>2\<close> with \<open>\<psi>\<close> not in \<open>H\<^sub>1\<close>; the \<open>.3\<close> instance for \<open>\<phi>, \<psi>\<close> in \<open>H\<close> puts
\<open>\<box>\<phi> \<supset> \<psi>\<close> into \<open>H\<^sub>1\<close> or \<open>\<box>\<psi> \<supset> \<phi>\<close> into \<open>H\<^sub>2\<close>, and either contradicts the choice. The counterpart
of \<open>canonR_weaklyConnected\<close>, whose Lean statement is plain weak connectedness because its
canonical worlds are a subtype.\<close>

lemma canonRP_weaklyConnected: assumes h3: "\<forall>\<chi>. SchemaDot3 \<chi> \<longrightarrow> Ax \<chi>" shows "WeaklyConnected (canonRP
    \<C>)"
  unfolding WeaklyConnected_def
proof (intro allI impI)
  fix H H\<^sub>1 H\<^sub>2 :: "'a FormulaSetP"
  assume r\<^sub>1: "canonRP \<C> H H\<^sub>1" and r\<^sub>2: "canonRP \<C> H H\<^sub>2"
  show "canonRP \<C> H\<^sub>1 H\<^sub>2 \<or> canonRP \<C> H\<^sub>2 H\<^sub>1"
  proof (cases "Maximal \<C> H")
    case True
    have m\<^sub>1: "Maximal \<C> H\<^sub>1" by (rule canonRP_maxD[OF r\<^sub>1 True])
    have m\<^sub>2: "Maximal \<C> H\<^sub>2" by (rule canonRP_maxD[OF r\<^sub>2 True])
    have key: "SubsetP (boxProjP H\<^sub>1) H\<^sub>2 \<or> SubsetP (boxProjP H\<^sub>2) H\<^sub>1"
    proof (rule ccontr)
      assume n: "\<not> (SubsetP (boxProjP H\<^sub>1) H\<^sub>2 \<or> SubsetP (boxProjP H\<^sub>2) H\<^sub>1)"
      obtain \<phi> \<psi> :: "'a PMLP"
        where \<phi>: "H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<phi>)" "\<not> H\<^sub>2 \<phi>" and \<psi>: "H\<^sub>2 (\<box>\<^sup>d\<^sup>p \<psi>)" "\<not> H\<^sub>1 \<psi>"
        using n by (auto simp: SubsetP_def)
      have himp: "H (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<phi>))"
        using Maximal_ax[OF True h3[rule_format, OF SchemaDot3_intro]]
        by (simp add: OrP_def)
      show False
        using Maximal_imp_elim[OF True himp] Maximal_negneg[OF True]
          canonRP_max[OF True m\<^sub>1] canonRP_max[OF True m\<^sub>2] r\<^sub>1 r\<^sub>2
          Maximal_mp[OF m\<^sub>1 _ \<phi>(1)] Maximal_mp[OF m\<^sub>2 _ \<psi>(1)] \<phi>(2) \<psi>(2)
        by (auto simp: SubsetP_def)
    qed
    show ?thesis using key canonRP_max[OF m\<^sub>1 m\<^sub>2] canonRP_max[OF m\<^sub>2 m\<^sub>1] by blast
  next
    case False
    then show ?thesis using r\<^sub>1 r\<^sub>2 by (auto simp: canonRP_def)
  qed
qed

text\<open>The same conclusion relative to any universe. The lemma has no Lean counterpart, for the
reason that the \<open>_on\<close> companions of \<open>PMLinHOL_poly_cube\<close> have none.\<close>

lemma canonRP_weaklyConnectedOn: assumes h3: "\<forall>\<chi>. SchemaDot3 \<chi> \<longrightarrow> Ax \<chi>" shows "WeaklyConnectedOn W
    (canonRP \<C>)"
  by (rule weaklyConnectedOn_of_weaklyConnected[OF canonRP_weaklyConnected[OF h3]])

text\<open>The canonical relation is trivial when the class admits Tr: an admitted successor contains
the predecessor by Tr, and is contained in it by maximality. The counterpart of
\<open>canonR_trivial\<close>.\<close>

lemma canonRP_trivial: assumes hTr: "\<forall>\<chi>. SchemaTr \<chi> \<longrightarrow> Ax \<chi>" shows "Trivial (canonRP \<C>)"
  unfolding Trivial_def
proof (intro allI impI)
  fix H H' :: "'a FormulaSetP"
  assume r: "canonRP \<C> H H'"
  show "H = H'"
  by (smt (verit, ccfv_threshold) Maximal_ax0 Maximal_complete Maximal_mp0 Maximal_not_both0
      SchemaTr_intro SubsetP_antisym SubsetP_def boxProjP_apply canonRP_def hTr r)
qed

text\<open>The same conclusion relative to any universe; no Lean counterpart, as above.\<close>

lemma canonRP_trivialOn: assumes hTr: "\<forall>\<chi>. SchemaTr \<chi> \<longrightarrow> Ax \<chi>" shows "TrivialOn W (canonRP \<C>)"
  by (rule trivialOn_of_trivial[OF canonRP_trivial[OF hTr]])

end

subsection\<open>Removing an outer diamond\<close>

text\<open>The inverse of the diamond on the formulas that are diamonds. Since \<open>\<diamond>\<close> is the derived
connective \<open>\<not>\<box>\<not>\<close>, the pattern is spelt out in terms of the constructors.\<close>

fun undia :: "'a PMLP \<Rightarrow> 'a PMLP" where
    "undia (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<theta>))) = \<theta>"
  | "undia \<chi> = \<chi>"

text\<open>\<open>undia\<close> undoes the diamond.\<close>
lemma undia_diamond: "undia (\<diamond>\<^sup>d\<^sup>p \<theta>) = \<theta>" by (simp add: DiaP_def)

text\<open>A list all of whose members are diamonds is the list of the diamonds of the list of their
bodies.\<close>

lemma map_diamond_undia: assumes "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> (\<exists>\<theta>. \<chi> = \<diamond>\<^sup>d\<^sup>p \<theta>)" shows "map DiaP (map undia L) =
    L"
  using assms
proof (induction L)
  case (Cons \<chi> L)
  obtain \<theta> where e: "\<chi> = \<diamond>\<^sup>d\<^sup>p \<theta>"
    using Cons.prems[rule_format, OF MemL_cons_self] by blast
  show ?case using e Cons by (simp add: undia_diamond)
qed simp

subsection\<open>Two list lemmas, proved semantically\<close>

text\<open>If the diamonds of \<open>\<Theta>\<close> jointly imply falsity, then \<open>\<box>\<not>\<And>\<Theta>\<close>: every admitted successor
refutes one member of \<open>\<Theta>\<close>, because the diamond of that member fails.\<close>

lemma valid_impList_diamond:
  "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> ((impListP (map DiaP \<Theta>) (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>)))
                 \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (conjListP (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<Theta>)))"
  unfolding ValidP_def
proof (intro allI impI)
  fix W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w) Valuation" and w :: 'w
  assume "W w"
  show "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p ((impListP (map DiaP \<Theta>) (\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>)))
                         \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (conjListP (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<Theta>)))"
    by (auto simp: eval_impList evalP_conjList evalP_DiaP MemL_map)
qed

text\<open>The members of \<open>\<Theta>\<close> imply their conjunction.\<close>

lemma valid_impList_conjList:
  "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> impListP \<Theta> (conjListP (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<Theta>)"
  unfolding ValidP_def
by (metis eval_impList evalP_conjList evalP.simps(3))

subsection\<open>Density of the canonical model\<close>

text\<open>The canonical relation of the consistent sets is dense within the admitted worlds when the
logic contains the density schema. For \<open>H R H'\<close>, the formula predicate recognizing the box
projection of \<open>H\<close> together with the diamonds of the members of \<open>H'\<close> is consistent: an
inconsistency gives \<open>\<turnstile> impListP L\<^sub>1 (\<box>\<not>\<And>\<Theta>)\<close> with every \<open>\<box>\<chi>\<close>, \<open>\<chi>\<close> in \<open>L\<^sub>1\<close>, in \<open>H\<close> and every
member of \<open>\<Theta>\<close> in \<open>H'\<close>, so \<open>\<box>\<box>\<not>\<And>\<Theta>\<close> is in \<open>H\<close>, by density \<open>\<box>\<not>\<And>\<Theta>\<close> is in \<open>H\<close>, hence \<open>\<not>\<And>\<Theta>\<close> is
in \<open>H'\<close>, against \<open>\<And>\<Theta>\<close> in \<open>H'\<close>. A maximal extension is the intermediate world. The counterpart of
\<open>canonR_dense\<close>, whose Lean statement is plain density because its canonical worlds are a
subtype.\<close>

lemma canonRP_denseOn: assumes hDe: "\<forall>\<chi>. SchemaDense \<chi> \<longrightarrow> Ax \<chi>" shows "DenseOn (CanonWorld
    (ConsistentP Ax)) (canonRP (ConsistentP Ax))"
  unfolding DenseOn_def
proof (intro allI impI)
  fix H H' :: "'a FormulaSetP"
  assume w: "CanonWorld (ConsistentP Ax) H" and w': "CanonWorld (ConsistentP Ax) H'"
    and r: "canonRP (ConsistentP Ax) H H'"
  have m: "Maximal (ConsistentP Ax) H" and m': "Maximal (ConsistentP Ax) H'"
    using w w' by (simp_all add: CanonWorld_def)
  have hcons: "ConsistentP Ax (\<lambda>\<chi>. H (\<box>\<^sup>d\<^sup>p \<chi>) \<or> (\<exists>\<theta>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<theta>) \<and> H' \<theta>))"
    unfolding ConsistentP_def
  proof (rule notI)
    assume "InconsistentP Ax (\<lambda>\<chi>. H (\<box>\<^sup>d\<^sup>p \<chi>) \<or> (\<exists>\<theta>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<theta>) \<and> H' \<theta>))"
    then obtain L \<phi>
      where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> H (\<box>\<^sup>d\<^sup>p \<chi>) \<or> (\<exists>\<theta>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<theta>) \<and> H' \<theta>)"
        "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<phi>)"
      unfolding InconsistentP_def by blast
    let ?L\<^sub>1 = "filter (\<lambda>\<chi>. H (\<box>\<^sup>d\<^sup>p \<chi>)) L"
    let ?L\<^sub>2 = "filter (\<lambda>\<chi>. \<not> H (\<box>\<^sup>d\<^sup>p \<chi>)) L"
    let ?\<psi> = "\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>)"
    have hL\<^sub>1: "\<forall>\<chi>. MemL \<chi> ?L\<^sub>1 \<longrightarrow> H (\<box>\<^sup>d\<^sup>p \<chi>)" by simp
    have hL\<^sub>2: "\<forall>\<chi>. MemL \<chi> ?L\<^sub>2 \<longrightarrow> (\<exists>\<theta>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<theta>) \<and> H' \<theta>)" using L(1) by auto
    have sub: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (?L\<^sub>2 @ ?L\<^sub>1)" by auto
    have d: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP ?L\<^sub>1 (impListP ?L\<^sub>2 ?\<psi>)"
      using impListP_mp[OF impListP_apply[OF explosion impListP_mono[OF sub L(3)]]
                           impListP_mono[OF sub L(2)]]
      by (simp only: impListP_append)
    have hdia: "\<forall>\<chi>. MemL \<chi> ?L\<^sub>2 \<longrightarrow> (\<exists>\<theta>. \<chi> = \<diamond>\<^sup>d\<^sup>p \<theta>)" using hL\<^sub>2 by blast
    have ex\<Theta>: "\<exists>\<Theta>. ?L\<^sub>2 = map DiaP \<Theta> \<and> (\<forall>\<theta>. MemL \<theta> \<Theta> \<longrightarrow> H' \<theta>)"
  by (smt (verit, best) MemL_map hL\<^sub>2 map_diamond_undia undia_diamond)
    obtain \<Theta> where \<Theta>: "?L\<^sub>2 = map DiaP \<Theta>" and h\<Theta>mem: "\<forall>\<theta>. MemL \<theta> \<Theta> \<longrightarrow> H' \<theta>"
      using ex\<Theta> by blast
    let ?\<theta>s = "conjListP (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<Theta>"
    have hX: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (impListP ?L\<^sub>2 ?\<psi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<theta>s)"
      unfolding \<Theta> by (rule thm_of_valid[OF valid_impList_diamond])
    have mb: "\<forall>\<chi>. MemL \<chi> (map BoxP ?L\<^sub>1) \<longrightarrow> H \<chi>" using hL\<^sub>1 by (auto simp: MemL_map)
    have hbb: "H (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<theta>s)))"
      by (rule maximal_mem_of_impList[OF m mb impListP_box[OF impListP_apply[OF hX d]]])
    have hax: "H (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<theta>s)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<theta>s))"
      by (rule IsACC.Maximal_ax[OF consistent_acc m])
         (rule hDe[rule_format, OF SchemaDense_intro])
    have hb: "H (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<theta>s))" by (rule IsACC.Maximal_mp[OF consistent_acc m hax hbb])
    have hn: "H' (\<not>\<^sup>d\<^sup>p ?\<theta>s)" using canonRP_max[OF m m'] r hb by (auto simp: SubsetP_def)
    have hp: "H' ?\<theta>s"
      by (rule maximal_mem_of_impList[OF m' h\<Theta>mem thm_of_valid[OF valid_impList_conjList]])
    show False by (rule IsACC.Maximal_not_both[OF consistent_acc m' hp hn])
  qed
  obtain Y where Y: "Maximal (ConsistentP Ax) Y"
      "SubsetP (\<lambda>\<chi>. H (\<box>\<^sup>d\<^sup>p \<chi>) \<or> (\<exists>\<theta>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<theta>) \<and> H' \<theta>)) Y"
    using IsACC.lindenbaum[OF consistent_acc hcons] by blast
  have r\<^sub>1: "canonRP (ConsistentP Ax) H Y"
    using canonRP_max[OF m Y(1)] Y(2) by (auto simp: SubsetP_def)
  have r\<^sub>2: "canonRP (ConsistentP Ax) Y H'"
    using canonRP_max[OF Y(1) m'] Y(2)
      IsACC.Maximal_neg_of_not_mem[OF consistent_acc m']
      IsACC0.not_box_and_diamond_neg[OF IsACC.axioms(1)[OF consistent_acc] Y(1)]
    by (auto simp: SubsetP_def)
  show "\<exists>Y. CanonWorld (ConsistentP Ax) Y \<and> canonRP (ConsistentP Ax) H Y
              \<and> canonRP (ConsistentP Ax) Y H'"
    using Y(1) r\<^sub>1 r\<^sub>2 by (auto simp: CanonWorld_def)
qed

text\<open>On the whole type of formula predicates the canonical relation is dense as well, because a
non-admitted predicate sees exactly itself. The lemma has no Lean counterpart, for the reason that
\<open>canonRP_serial\<close> of \<open>PMLinHOL_poly_cube\<close> has none.\<close>

lemma canonRP_dense: assumes hDe: "\<forall>\<chi>. SchemaDense \<chi> \<longrightarrow> Ax \<chi>" shows "Dense (canonRP (ConsistentP
    Ax))"
  unfolding Dense_def
by (metis CanonWorld_def DenseOn_def canonRP_def canonRP_denseOn hDe)

subsection\<open>The canonical relations of S4.3, KDe and Triv\<close>

text\<open>Each lemma takes an inclusion of the schemata of the logic in \<open>Ax\<close>, so that it applies to the
logic itself and to its extension by global hypotheses. The three companions with the suffix
\<open>_on\<close>, at the universe of admitted worlds, have no Lean counterpart, for the reason given in the
header; each pair is proved at once by a lemma with the suffix \<open>_any\<close> at an arbitrary universe,
which for density has to contain the canonical worlds, the intermediate world being one of them.\<close>

lemma canon_S4_3_any: assumes h: "\<forall>\<chi>. S4_3P \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax))
    \<and> Transitive (canonRP (ConsistentP Ax)) \<and> WeaklyConnectedOn W (canonRP (ConsistentP Ax))"
  by (metis IsACC.canonRP_weaklyConnected S4P_def S4_3P_def SchemaUnion_apply canon_S4
      consistent_acc h weaklyConnectedOn_of_weaklyConnected)

lemma canon_S4_3: assumes h: "\<forall>\<chi>. S4_3P \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax)) \<and> WeaklyConnectedOn fullUniverse (canonRP (ConsistentP
    Ax))"
  by (rule canon_S4_3_any[OF h])

lemma canon_S4_3_on: assumes h: "\<forall>\<chi>. S4_3P \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax)) \<and> WeaklyConnectedOn (CanonWorld (ConsistentP Ax)) (canonRP
    (ConsistentP Ax))"
  by (rule canon_S4_3_any[OF h])

lemma canon_KDe_any: assumes h: "\<forall>\<chi>. KDeP \<chi> \<longrightarrow> Ax \<chi>"
    and hW: "\<And>H. CanonWorld (ConsistentP Ax) H \<Longrightarrow> W H"
  shows "DenseOn W (canonRP (ConsistentP Ax))"
  by (metis CanonWorld_def DenseOn_def KDeP_def canonRP_def canonRP_denseOn h hW)

lemma canon_KDe: assumes h: "\<forall>\<chi>. KDeP \<chi> \<longrightarrow> Ax \<chi>" shows "DenseOn fullUniverse (canonRP (ConsistentP
    Ax))"
  by (rule canon_KDe_any[OF h]) simp

lemma canon_KDe_on: assumes h: "\<forall>\<chi>. KDeP \<chi> \<longrightarrow> Ax \<chi>" shows "DenseOn (CanonWorld (ConsistentP Ax))
    (canonRP (ConsistentP Ax))"
  by (rule canon_KDe_any[OF h])

lemma canon_Triv_any: assumes h: "\<forall>\<chi>. TrivP \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    TrivialOn W (canonRP (ConsistentP Ax))"
  by (metis IsACC.canonRP_trivial KTP_def SchemaUnion_apply TrivP_def canon_KT consistent_acc h
      trivialOn_of_trivial)

lemma canon_Triv: assumes h: "\<forall>\<chi>. TrivP \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    TrivialOn fullUniverse (canonRP (ConsistentP Ax))"
  by (rule canon_Triv_any[OF h])

lemma canon_Triv_on: assumes h: "\<forall>\<chi>. TrivP \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    TrivialOn (CanonWorld (ConsistentP Ax)) (canonRP (ConsistentP Ax))"
  by (rule canon_Triv_any[OF h])

subsection\<open>The three logics as bundles\<close>

text\<open>One interpretation per logic; the counterparts of the Lean values \<open>Logic.S4_3\<close>, \<open>Logic.KDe\<close>
and \<open>Logic.Triv\<close> together with their \<open>Logic.Canonical\<close> instances. Each discharges exactly the
soundness field and the two canonicity facts of \<open>CanonicalLogicP\<close>; everything else is inherited.
All three frame classes constrain the universe, so all three use the second canonicity assumption
\<open>canon_on\<close>, as the two logics of \<open>PMLinHOL_poly_extensions\<close> and the five of
\<open>PMLinHOL_poly_cube\<close> containing D do.\<close>

text\<open>S4.3: reflexive transitive frames weakly connected within the admitted worlds.\<close>
interpretation S4_3P: CanonicalLogicP
  "S4_3P :: 'a Schema"
  "\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>"
  by unfold_locales (rule S4_3_sound canon_S4_3 canon_S4_3_on | assumption | rule TrueI)+

text\<open>KDe: frames dense within the admitted worlds.\<close>
interpretation KDeP: CanonicalLogicP
  "KDeP :: 'a Schema" "\<lambda>(W :: ('a Canon) Universe) \<rho>. DenseOn W \<rho>"
  by unfold_locales (rule KDe_sound canon_KDe canon_KDe_on | assumption | rule TrueI)+

text\<open>Triv: reflexive frames trivial within the admitted worlds, that is, frames in which every
admitted world sees exactly itself.\<close>
interpretation TrivP: CanonicalLogicP
  "TrivP :: 'a Schema" "\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and> TrivialOn W \<rho>"
  by unfold_locales (rule Triv_sound canon_Triv canon_Triv_on | assumption | rule TrueI)+

subsection\<open>Weak completeness\<close>

text\<open>Weak completeness of the three logics, each one application of \<open>complete\<close> to the bundle of
the logic concerned.\<close>

theorem S4_3_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and>
    Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> \<phi>"
  by (rule S4_3P.complete[OF h])

theorem KDe_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. DenseOn W \<rho>) (\<phi> ::
    'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> \<phi>"
  by (rule KDeP.complete[OF h])

theorem Triv_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and>
    TrivialOn W \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>TrivP\<^esub> \<phi>"
  by (rule TrivP.complete[OF h])

subsection\<open>Soundness and completeness combined\<close>

text\<open>Each logic proves \<open>\<phi>\<close> exactly when \<open>\<phi>\<close> is valid on its frame class; the Lean right-hand
sides quantify over all world types.\<close>

theorem S4_3_iff:
  "(\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames
           (\<lambda>(W :: ('a Canon) Universe) \<rho>.
              Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho>) \<phi>"
  by (rule S4_3P.iff)

theorem KDe_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. DenseOn W \<rho>) \<phi>"
  by (rule KDeP.iff)

theorem Triv_iff:
  "(\<turnstile>\<^sup>p\<^bsub>TrivP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and> TrivialOn W \<rho>) \<phi>"
  by (rule TrivP.iff)

text\<open>Every theorem of S4.2 is a theorem of S4.3, obtained semantically: a reflexive weakly
connected frame is confluent.\<close>

theorem S4_3_of_S4_2: assumes h: "\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> \<phi>"
  using S4_2P.LogicP_axioms S4_3P.le_of_frames confluentOn_of_weaklyConnectedOn h by blast

text\<open>Every theorem of S4.3 is a theorem of S5, obtained semantically: an equivalence frame is
reflexive, transitive and weakly connected on every universe.\<close>

theorem S5_of_S4_3: assumes h: "\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
  by (metis EquivalenceFrame_def S4_3P.iff_maxValid S5_iff_maxValid h
      weaklyConnectedOn_of_symmetric_transitive)

subsection\<open>Strong completeness for global consequence\<close>

text\<open>Strong completeness for global consequence, one application of \<open>strong_complete\<close> to the
bundle of each logic.\<close>

theorem S4_3_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<and> Transitive \<rho>
    \<and> WeaklyConnectedOn W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)"
    shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> \<phi>"
  by (rule S4_3P.strong_complete) (rule h)

theorem KDe_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. DenseOn W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> \<phi>"
  by (rule KDeP.strong_complete) (rule h)

theorem Triv_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<and> TrivialOn W \<rho>
    \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>TrivP\<^esub> \<phi>"
  by (rule TrivP.strong_complete) (rule h)

subsection\<open>Soundness and completeness with respect to the shallow embeddings\<close>

text\<open>The maximal shallow embedding, which carries the universe, is characterized by the class of
bounded frames; the minimal shallow embedding, which has the full universe, by the plain weakly
connected, dense and trivial relations.\<close>

theorem S4_3_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnectedOn W \<rho> \<longrightarrow> W w
              \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule S4_3P.iff_maxValid)

theorem S4_3_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>S4_3P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Reflexive \<rho> \<and> Transitive \<rho> \<and> WeaklyConnected \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule S4_3P.iff_minValid_of_full) (simp add: weaklyConnectedOn_full_iff)

theorem KDe_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. DenseOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KDeP.iff_maxValid)

theorem KDe_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDeP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>. Dense \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KDeP.iff_minValid_of_full) (simp add: denseOn_full_iff)

theorem Triv_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>TrivP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Reflexive \<rho> \<and> TrivialOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule TrivP.iff_maxValid)

theorem Triv_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>TrivP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Reflexive \<rho> \<and> Trivial \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule TrivP.iff_minValid_of_full) (simp add: trivialOn_full_iff)

end
