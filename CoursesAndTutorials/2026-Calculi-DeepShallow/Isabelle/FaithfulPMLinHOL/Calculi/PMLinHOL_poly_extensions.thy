(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Beyond the modal cube: the schemata G and Alt1\label{sec:poly_extensions}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Extensions.lean\<close>.

The Geach schema G (also called .2), \<open>\<diamond>\<box>\<phi> \<supset> \<box>\<diamond>\<phi>\<close>, corresponds to confluence, and the schema
Alt1, \<open>\<diamond>\<phi> \<supset> \<box>\<phi>\<close>, to functionality (at most one successor). This theory adds the two logics
beyond the cube that they generate, S4.2 \<open>=\<close> S4 \<open>\<squnion>\<^sup>p\<close> G over the reflexive transitive confluent
frames and KD! \<open>=\<close> KD \<open>\<squnion>\<^sup>p\<close> Alt1 over the total functional frames, with their soundness,
completeness and transfer results.

\<^bold>\<open>The bounded universe again.\<close> Confluence is, like seriality, an \<^emph>\<open>existential\<close> condition, so
under the bounded quantification of \<open>PMLinHOL_poly_deep\<close> it is relativised to the admitted worlds,
as \<open>ConfluentOn\<close>: the common successor that G needs must itself be admitted, exactly as the
successor that D needs. Functionality is universal, but it is relativised in the same way, as
\<open>FunctionalOn\<close>, because only the admitted successors are visible to the box. Lean relativises
both in the same way, and on the full universe they collapse to the plain conditions, which is what
\<open>confluentOn_full_iff\<close> and \<open>functionalOn_full_iff\<close> say and what the minimal shallow embedding,
having no universe, sees. Both frame classes therefore constrain the universe, which is why the two
interpretations below discharge the \<^emph>\<open>second\<close> canonicity assumption of \<open>CanonicalLogicP\<close> as
well: \<open>canon\<close> places the canonical relation in the class at the full universe, \<open>canon_on\<close> at the
universe \<open>CanonWorld (ConsistentP Ax')\<close> of admitted worlds, and the second is what strong
completeness needs. This is the same split that \<open>PMLinHOL_poly_logic\<close> records for all fifteen
logics of the modal cube and that \<open>PMLinHOL_poly_cube\<close> exercises for the five containing D;
no locale of its own is needed here.

\<^bold>\<open>The two canonical-model arguments.\<close> The canonical relation is functional by the closure
properties of maximal members alone, so \<open>canonRP_functionalOn\<close> lives in the locale \<open>IsACC\<close> of
\<open>PMLinHOL_poly_abstract_consistency\<close> and holds for every abstract consistency class admitting
Alt1. Confluence is the one case that does not: it needs, in addition, that the union of the box
projections of two successors of \<open>H\<close> is consistent, and that is proved for the consistent sets of
the calculus with the local-consequence toolbox of \<open>PMLinHOL_poly_hilbert_lemmas\<close> --- an
inconsistency would box a formula into one successor, G would carry its diamond into the other,
where it contradicts the boxed hypotheses. So \<open>canonRP_confluentOn\<close> is stated for
\<open>ConsistentP Ax\<close> and lives outside \<open>IsACC\<close>, exactly as its Lean counterpart lives in
\<open>PML.Deep.Completeness\<close> rather than in \<open>PML.Deep.ModelExistence\<close>. Nothing in it needs more of
maximal members than the abstract class already gives; what it needs in addition is the
\<^emph>\<open>calculus\<close>, through \<open>impListP\<close>, which no abstract consistency class mentions.

\<^bold>\<open>World types.\<close> Every theorem below is schematic in the atom type \<open>'a\<close> on both sides, and
\<open>S4_2_iff\<close>, \<open>S4_2_iff_maxValid\<close>, \<open>S4_2_iff_minValid\<close>, \<open>S5_of_S4_2\<close> and their KD! companions use the
plain bundle theorems, as the \<open>CanonicalLogicP\<close> interpretations do here. As elsewhere in the
polymorphic layer, the Lean statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close> are
stated at the canonical world type \<open>'a Canon\<close>, which is the instance that completeness needs.

\<^bold>\<open>Names.\<close> Those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>: only the two
logics \<open>S4_2\<close> and \<open>KDAlt1\<close> are affected and become \<open>S4_2P\<close> and \<open>KDAlt1P\<close>, while \<open>Confluent\<close>,
\<open>ConfluentOn\<close>, \<open>Functional\<close> and \<open>FunctionalOn\<close> keep Lean's capitalised names and stand beside the
lower-case frame vocabulary of \<open>PMLinHOL_preliminaries\<close> as \<open>Reflexive\<close> stands beside \<open>reflexive\<close>
there. The members \<open>Schema.G\<close> and \<open>Schema.Alt1\<close> of the flattened namespace \<open>Schema\<close> become \<open>SchemaG\<close>
and \<open>SchemaAlt1\<close>, next to \<open>SchemaT\<close> and \<open>SchemaD\<close>, and \<open>Schema.G.intro\<close> and \<open>Schema.Alt1.intro\<close>
become \<open>SchemaG_intro\<close> and \<open>SchemaAlt1_intro\<close>. Everything else is Lean's name verbatim:
\<open>confluentOn_full_iff\<close>, \<open>functionalOn_full_iff\<close>, \<open>confluentOn_of_equivalence\<close>, \<open>S4_sub_S4_2\<close>,
\<open>KD_sub_KDAlt1\<close>, \<open>G_sound\<close>, \<open>Alt1_sound\<close>, \<open>S4_2_sound\<close>, \<open>KDAlt1_sound\<close>,
\<open>impListP_append\<close> for \<open>impList_append\<close>, \<open>maximal_mem_of_theorem\<close>,
\<open>maximal_mem_of_impList\<close>, \<open>box_dia_mp\<close>, \<open>maximal_dia_of_dia_impList\<close>, \<open>dia_box_of_succ\<close>,
\<open>canon_S4_2\<close>, \<open>canon_KDAlt1\<close>, \<open>S4_2_complete\<close>, \<open>KDAlt1_complete\<close>, \<open>S4_2_iff\<close>, \<open>KDAlt1_iff\<close>,
\<open>S5_of_S4_2\<close>, \<open>S4_2_strong_complete\<close>, \<open>KDAlt1_strong_complete\<close> and \<open>S4_2_iff_maxValid\<close> to
\<open>KDAlt1_iff_minValid\<close>. The two bundles \<open>Logic.S4_2\<close> and \<open>Logic.KDAlt1\<close> become the two
interpretations, whose qualifiers are the schema names \<open>S4_2P\<close> and \<open>KDAlt1P\<close>, so that Lean's
\<open>Logic.S4_2.complete\<close> is \<open>S4_2P.complete\<close>. Lean's \<open>canonR_functional\<close> and \<open>canonR_confluent\<close> appear
as the two pairs \<open>canonRP_functionalOn\<close>, \<open>canonRP_functional\<close> and \<open>canonRP_confluentOn\<close>,
\<open>canonRP_confluent\<close>, and \<open>canon_S4_2\<close> and \<open>canon_KDAlt1\<close> are accompanied by \<open>canon_S4_2_on\<close> and
\<open>canon_KDAlt1_on\<close>, for the same reason that \<open>PMLinHOL_poly_cube\<close> doubles \<open>canonR_serial\<close> and
\<open>canon_KD\<close>: Lean's canonical worlds are a subtype whose full universe already \<^emph>\<open>is\<close> the universe of
admitted worlds, so each Lean statement splits in two here.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_extensions
  imports PMLinHOL_poly_cube
begin

subsection\<open>Confluence and functionality\<close>

text\<open>Confluence, the Church--Rosser property: two successors of a world have a common successor;
the counterpart of \<open>PML.Confluent\<close>.\<close>

definition Confluent :: "'w Relation \<Rightarrow> bool" where
  "Confluent \<rho> \<equiv> \<forall>x y z. \<rho> x y \<longrightarrow> \<rho> x z \<longrightarrow> (\<exists>u. \<rho> y u \<and> \<rho> z u)"

text\<open>Confluence relative to a universe: the common successor must be admitted. This is the frame
condition of G under the bounded quantification of the embeddings. The counterpart of
\<open>PML.ConfluentOn\<close>.\<close>

definition ConfluentOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "ConfluentOn W \<rho> \<equiv> \<forall>x y z. W x \<longrightarrow> W y \<longrightarrow> W z \<longrightarrow> \<rho> x y \<longrightarrow> \<rho> x z
                        \<longrightarrow> (\<exists>u. W u \<and> \<rho> y u \<and> \<rho> z u)"

text\<open>Functionality: a world has at most one successor; the counterpart of \<open>PML.Functional\<close>.\<close>

definition Functional :: "'w Relation \<Rightarrow> bool" where
  "Functional \<rho> \<equiv> \<forall>x y z. \<rho> x y \<longrightarrow> \<rho> x z \<longrightarrow> y = z"

text\<open>Functionality relative to a universe: at most one admitted successor; the counterpart of
\<open>PML.FunctionalOn\<close>.\<close>

definition FunctionalOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "FunctionalOn W \<rho> \<equiv> \<forall>x y z. W x \<longrightarrow> W y \<longrightarrow> W z \<longrightarrow> \<rho> x y \<longrightarrow> \<rho> x z \<longrightarrow> y = z"

declare Confluent_def[DefSem] ConfluentOn_def[DefSem]
  Functional_def[DefSem] FunctionalOn_def[DefSem]

text\<open>Elimination rules, so that no automatic tool ever has an unoriented frame condition among its
premises; the style of \<open>PMLinHOL_poly_semantics\<close> and of the \<open>SerialOnD\<close> of \<open>PMLinHOL_poly_cube\<close>.
They have no Lean counterpart, where the definitions unfold by \<^theory_text>\<open>intro\<close> and \<^theory_text>\<open>obtain\<close>.\<close>

lemma ConfluentOnD: assumes "ConfluentOn W \<rho>" and "W x" and "W y" and "W z" and "\<rho> x y" and "\<rho> x z"
    shows "\<exists>u. W u \<and> \<rho> y u \<and> \<rho> z u"
  using assms unfolding ConfluentOn_def by blast

lemma FunctionalOnD: assumes "FunctionalOn W \<rho>" and "W x" and "W y" and "W z" and "\<rho> x y" and "\<rho> x
    z" shows "y = z"
  using assms unfolding FunctionalOn_def by blast

text\<open>On the full universe the two relative conditions are the plain ones.\<close>

lemma confluentOn_full_iff: "ConfluentOn fullUniverse \<rho> \<longleftrightarrow> Confluent \<rho>"
  by (simp add: ConfluentOn_def Confluent_def)

lemma functionalOn_full_iff: "FunctionalOn fullUniverse \<rho> \<longleftrightarrow> Functional \<rho>"
  by (simp add: FunctionalOn_def Functional_def)

text\<open>Symmetry and transitivity alone make a relation confluent on every universe: of two
successors \<open>y\<close> and \<open>z\<close> of \<open>x\<close>, symmetry and transitivity give \<open>\<rho> y z\<close> and
\<open>\<rho> z z\<close>, so \<open>z\<close> is a common successor of the two. Reflexivity is not needed; the same two
conditions suffice for weak connectedness
(\<open>weaklyConnectedOn_of_symmetric_transitive\<close> of \<open>PMLinHOL_poly_sahlqvist\<close>).\<close>

lemma confluentOn_of_symmetric_transitive: assumes s: "Symmetric (\<rho> :: 'w Relation)" and t:
    "Transitive \<rho>" shows "ConfluentOn W \<rho>"
  by (metis ConfluentOn_def SymmetricD TransitiveD s t)

text\<open>The equivalence-frame form, which is how the \<^bold>\<open>S4.2\<close> and \<^bold>\<open>S5\<close> bundles use
it; the counterpart of \<open>confluentOn_of_equivalence\<close>.\<close>

lemma confluentOn_of_equivalence: assumes h: "EquivalenceFrame (\<rho> :: 'w Relation)" shows
    "ConfluentOn W \<rho>"
  by (metis EquivalenceFrame_def confluentOn_of_symmetric_transitive h)

subsection\<open>The schemata G and Alt1 and the logics S4.2 and KD!\<close>

text\<open>The Geach schema G, also called .2, and the schema Alt1; the counterparts of \<open>Schema.G\<close> and
\<open>Schema.Alt1\<close>.\<close>

definition SchemaG :: "'a Schema"
  where "SchemaG \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"

definition SchemaAlt1 :: "'a Schema"
  where "SchemaAlt1 \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"

lemma SchemaG_intro: "SchemaG ((\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))"
  by (auto simp: SchemaG_def)

lemma SchemaAlt1_intro: "SchemaAlt1 ((\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>)"
  by (auto simp: SchemaAlt1_def)

text\<open>S4.2, the logic of the reflexive transitive confluent frames, and KD!, the logic of the total
functional frames; the counterparts of \<open>S4_2\<close> and \<open>KDAlt1\<close>.\<close>

definition S4_2P :: "'a Schema"
  where "S4_2P \<equiv> SchemaT \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaG"
definition KDAlt1P :: "'a Schema"
  where "KDAlt1P \<equiv> SchemaD \<squnion>\<^sup>p SchemaAlt1"

declare S4_2P_def[DefLogicP] KDAlt1P_def[DefLogicP]

lemma S4_sub_S4_2: "\<forall>\<chi>. S4P \<chi> \<longrightarrow> S4_2P \<chi>" by (auto simp: S4P_def S4_2P_def)
lemma KD_sub_KDAlt1: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> KDAlt1P \<chi>" by (simp add: KDP_def KDAlt1P_def)

subsection\<open>Soundness of G and Alt1 and of the logics S4.2 and KD!\<close>

text\<open>G is valid on the frames that are confluent within the admitted worlds: at an admitted world
the common successor supplied by \<open>ConfluentOn\<close> witnesses the inner diamond.\<close>

lemma G_sound: "SchemaSoundOnP (ConfluentOn :: 'w FrameClass) (SchemaG :: 'a Schema)"
proof -
  have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
    if hconf: "ConfluentOn (W :: 'w Universe) \<rho>" and hw: "W w" for W \<rho> \<nu> w \<phi>
    using ConfluentOnD[OF hconf hw] by (fastforce simp: evalP_DiaP)
  then show ?thesis by (metis SchemaG_def SchemaSoundOnP_def ValidOnFrames_def)
qed

text\<open>Alt1 is valid on the frames that are functional within the admitted worlds: the admitted
successor witnessing the diamond is the only one there is.\<close>

lemma Alt1_sound: "SchemaSoundOnP (FunctionalOn :: 'w FrameClass) (SchemaAlt1 :: 'a Schema)"
proof -
  have "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
    if hfun: "FunctionalOn (W :: 'w Universe) \<rho>" and hw: "W w" for W \<rho> \<nu> w \<phi>
    using FunctionalOnD[OF hfun hw] by (auto simp: evalP_DiaP)
  then show ?thesis by (metis SchemaAlt1_def SchemaSoundOnP_def ValidOnFrames_def)
qed

text\<open>S4.2 is sound for the reflexive transitive frames that are confluent within the admitted
worlds, KD! for the frames serial and functional within them.\<close>

lemma S4_2_sound:
  "SchemaSoundOnP (\<lambda>W \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> ConfluentOn W \<rho>) (S4_2P :: 'a Schema)"
  unfolding S4_2P_def
  by (metis (mono_tags, lifting) Four_sound G_sound SchemaSoundOnP_def SchemaSoundOnP_mono
      SchemaSoundOnP_union SchemaSoundP_def T_sound validOnClass_iff_validOnFrames)

lemma KDAlt1_sound:
  "SchemaSoundOnP (\<lambda>W \<rho>. SerialOn W \<rho> \<and> FunctionalOn W \<rho>) (KDAlt1P :: 'a Schema)"
  unfolding KDAlt1P_def
  by (metis (mono_tags, lifting) Alt1_sound D_sound SchemaSoundOnP_mono SchemaSoundOnP_union)

text\<open>Theorems of each logic are valid on the frames of its class.\<close>

subsection\<open>Frame correspondence for G and Alt1\<close>

text\<open>\<open>ConfluentOn\<close> is the exact correspondent of G, in the sense of \<open>ValidOnFrame\<close> of
\<open>PMLinHOL_poly_cube\<close>. Soundness is one half. For the other, let \<open>x\<close>, \<open>y\<close> and \<open>z\<close> be admitted with
\<open>\<rho> x y\<close> and \<open>\<rho> x z\<close> and no admitted common successor, and let the atom hold exactly at the
admitted successors of \<open>y\<close>. Then \<open>\<box>\<phi>\<close> holds at \<open>y\<close>, so \<open>\<diamond>\<box>\<phi>\<close> holds at \<open>x\<close>, while \<open>\<diamond>\<phi>\<close> fails at
\<open>z\<close> for want of such a successor, so \<open>\<box>\<diamond>\<phi>\<close> fails at \<open>x\<close>. The counterpart of
\<open>PML.Deep.Soundness.G_correspondence\<close>.\<close>

theorem G_correspondence:
  "ValidOnFrame W \<rho> (SchemaG :: 'a Schema) \<longleftrightarrow> ConfluentOn W \<rho>"
proof
  assume h: "ValidOnFrame W \<rho> (SchemaG :: 'a Schema)"
  obtain a :: 'a where "a = a" by blast
  show "ConfluentOn W \<rho>"
    unfolding ConfluentOn_def
  proof (intro allI impI)
    fix x y z
    assume hx: "W x" and hy: "W y" and hz: "W z" and hxy: "\<rho> x y" and hxz: "\<rho> x z"
    let ?\<nu> = "\<lambda>_ v. W v \<and> \<rho> y v"
    have g: "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
      using h hx unfolding ValidOnFrame_def by (blast intro: SchemaG_intro)
    have "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))"
      using hy hxy by (auto simp: evalP_DiaP)
    with g have "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p))" by simp
    then show "\<exists>u. W u \<and> \<rho> y u \<and> \<rho> z u"
      using hz hxz by (auto simp: evalP_DiaP)
  qed
next
  assume "ConfluentOn W \<rho>"
  then show "ValidOnFrame W \<rho> (SchemaG :: 'a Schema)"
    by (rule validOnFrame_of_schemaSoundOnP[OF G_sound])
qed

text\<open>\<open>FunctionalOn\<close> is the exact correspondent of Alt1. For the converse half, let \<open>y\<close> and \<open>z\<close> be
two admitted successors of an admitted \<open>x\<close>, and let the atom hold at \<open>y\<close> alone. Then \<open>\<diamond>\<phi>\<close> holds at
\<open>x\<close>, so Alt1 gives \<open>\<box>\<phi>\<close> there, and reading that at \<open>z\<close> gives \<open>z = y\<close>. The counterpart of
\<open>PML.Deep.Soundness.Alt1_correspondence\<close>.\<close>

theorem Alt1_correspondence:
  "ValidOnFrame W \<rho> (SchemaAlt1 :: 'a Schema) \<longleftrightarrow> FunctionalOn W \<rho>"
proof
  assume h: "ValidOnFrame W \<rho> (SchemaAlt1 :: 'a Schema)"
  obtain a :: 'a where "a = a" by blast
  show "FunctionalOn W \<rho>"
    unfolding FunctionalOn_def
  proof (intro allI impI)
    fix x y z
    assume hx: "W x" and hy: "W y" and hz: "W z" and hxy: "\<rho> x y" and hxz: "\<rho> x z"
    let ?\<nu> = "\<lambda>_ v. v = y"
    have g: "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)"
      using h hx unfolding ValidOnFrame_def by (blast intro: SchemaAlt1_intro)
    have "\<langle>W,\<rho>,?\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)" using hy hxy by (auto simp: evalP_DiaP)
    with g show "y = z" using hz hxz by auto
  qed
next
  assume "FunctionalOn W \<rho>"
  then show "ValidOnFrame W \<rho> (SchemaAlt1 :: 'a Schema)"
    by (rule validOnFrame_of_schemaSoundOnP[OF Alt1_sound])
qed

subsection\<open>Functionality of the canonical model\<close>

context IsACC
begin

text\<open>Two admitted successors of a maximal member contain the same formulas when the class admits
Alt1: \<open>\<phi>\<close> in one of them gives \<open>\<diamond>\<phi>\<close>, hence by Alt1 \<open>\<box>\<phi>\<close>, in the predecessor, hence \<open>\<phi>\<close> in the
other. The counterpart of \<open>canonR_functional\<close>, whose Lean statement is plain functionality
because its canonical worlds are a subtype.\<close>

lemma canonRP_functionalOn: assumes hA: "\<forall>\<chi>. SchemaAlt1 \<chi> \<longrightarrow> Ax \<chi>" shows "FunctionalOn (CanonWorld \<C>)
    (canonRP \<C>)"
  unfolding FunctionalOn_def
proof (intro allI impI)
  fix H H\<^sub>1 H\<^sub>2 :: "'a FormulaSetP"
  assume w: "CanonWorld \<C> H" and w\<^sub>1: "CanonWorld \<C> H\<^sub>1" and w\<^sub>2: "CanonWorld \<C> H\<^sub>2"
    and r\<^sub>1: "canonRP \<C> H H\<^sub>1" and r\<^sub>2: "canonRP \<C> H H\<^sub>2"
  have m: "Maximal \<C> H" and m\<^sub>1: "Maximal \<C> H\<^sub>1" and m\<^sub>2: "Maximal \<C> H\<^sub>2"
    using w w\<^sub>1 w\<^sub>2 by (simp_all add: CanonWorld_def)
  \<comment>\<open>\<open>H\<close> cannot box \<open>\<not>\<chi>\<close>, since \<open>H'\<close> contains \<open>\<chi>\<close>; so it contains \<open>\<diamond>\<chi>\<close>, by Alt1 \<open>\<box>\<chi>\<close>, and
  \<open>H''\<close> contains \<open>\<chi>\<close>.\<close>
  have key: "H'' \<chi>"
    if m': "Maximal \<C> H'" and m'': "Maximal \<C> H''" and r': "canonRP \<C> H H'"
      and r'': "canonRP \<C> H H''" and h\<chi>: "H' \<chi>"
    for H' H'' :: "'a FormulaSetP" and \<chi> :: "'a PMLP"
  proof -
    have "\<not> H (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<chi>))"
      using canonRP_max[OF m m'] r' h\<chi> not_both[OF Maximal_mem[OF m']] by (auto simp: SubsetP_def)
    then have "H (\<diamond>\<^sup>d\<^sup>p \<chi>)" using Maximal_complete[OF m] unfolding DiaP_def by blast
    then have "H (\<box>\<^sup>d\<^sup>p \<chi>)"
      by (rule Maximal_mp0[OF m Maximal_ax0[OF m hA[rule_format, OF SchemaAlt1_intro]]])
    then show "H'' \<chi>" using canonRP_max[OF m m''] r'' by (auto simp: SubsetP_def)
  qed
  show "H\<^sub>1 = H\<^sub>2"
    by (rule ext) (use key[OF m\<^sub>1 m\<^sub>2 r\<^sub>1 r\<^sub>2] key[OF m\<^sub>2 m\<^sub>1 r\<^sub>2 r\<^sub>1] in blast)
qed

text\<open>On the whole type of formula predicates the canonical relation is functional as well, because
a non-admitted predicate sees exactly itself. The lemma has no Lean counterpart, for the reason
that \<open>canonRP_serial\<close> of \<open>PMLinHOL_poly_cube\<close> has none.\<close>

lemma canonRP_functional: assumes hA: "\<forall>\<chi>. SchemaAlt1 \<chi> \<longrightarrow> Ax \<chi>" shows "Functional (canonRP \<C>)"
  unfolding Functional_def
  by (metis CanonWorld_def FunctionalOn_def canonRP_def canonRP_maxD
      canonRP_functionalOn[OF hA])

end


subsection\<open>Local consequences in maximal consistent sets\<close>

text\<open>Appending hypothesis lists nests the two implications; the counterpart of
\<open>impList_append\<close>.\<close>

lemma impListP_append: "impListP (L\<^sub>1 @ L\<^sub>2) \<phi> = impListP L\<^sub>2 (impListP L\<^sub>1 \<phi>)"
  by (induction L\<^sub>1 arbitrary: \<phi>) simp_all

text\<open>A theorem of the calculus belongs to every maximal consistent set.\<close>

lemma maximal_mem_of_theorem: assumes hH: "Maximal (ConsistentP Ax) H" and h: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" shows "H
    \<phi>"
  by (metis ConsistentP_def Maximal_mem IsACC.Maximal_neg_of_not_mem MemL.simps(1)
      consistent_acc h hH impListP_nil inconsistent_of_mem_neg)

text\<open>Local consequences of members of a maximal consistent set belong to it.\<close>

lemma maximal_mem_of_impList: assumes hH: "Maximal (ConsistentP Ax) H" and hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> H \<chi>"
    and h: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>" shows "H \<phi>"
  using hL h
  by (metis ConsistentP_def IsACC.Maximal_neg_of_not_mem Maximal_mem consistent_acc hH
      inconsistent_of_mem_neg)

text\<open>\<open>\<box>\<chi> \<supset> (\<diamond>(\<chi> \<supset> \<psi>) \<supset> \<diamond>\<psi>)\<close> is a theorem of every logic.\<close>

lemma box_dia_mp: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p \<chi> \<supset>\<^sup>d\<^sup>p ((\<diamond>\<^sup>d\<^sup>p (\<chi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<psi>)"
by (metis DiaP_def box_mono contrapos imp_app imp_trans k)

text\<open>Under boxed hypotheses \<open>\<box>\<chi>\<close>, \<open>\<chi>\<close> a member of \<open>L\<close>, a maximal consistent set containing
\<open>\<diamond>(impListP L \<psi>)\<close> contains \<open>\<diamond>\<psi>\<close>.\<close>

lemma maximal_dia_of_dia_impList: assumes hH: "Maximal (ConsistentP Ax) H" and hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> H
    (\<box>\<^sup>d\<^sup>p \<chi>)" and h: "H (\<diamond>\<^sup>d\<^sup>p (impListP L \<psi>))" shows "H (\<diamond>\<^sup>d\<^sup>p \<psi>)"
  using hL h
proof (induction L arbitrary: \<psi>)
  case Nil
  then show ?case by (simp only: impListP_nil)
next
  case (Cons \<gamma> L)
  then show ?case
    by (metis IsACC.Maximal_mp MemL.simps(2) box_dia_mp consistent_acc hH impListP_cons
        maximal_mem_of_theorem)
qed

text\<open>A successor containing \<open>\<box>\<theta>\<close> witnesses \<open>\<diamond>\<box>\<theta>\<close> in its predecessor.\<close>

lemma dia_box_of_succ: assumes hH: "Maximal (ConsistentP Ax) H" and hH': "Maximal (ConsistentP Ax)
    H'" and hR: "canonRP (ConsistentP Ax) H H'" and hb: "H' (\<box>\<^sup>d\<^sup>p \<theta>)" shows "H (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<theta>))"
  by (metis DiaP_def IsACC.Maximal_neg_of_not_mem IsACC.Maximal_negneg
      IsACC.Maximal_not_both SubsetP_def boxProjP_apply canonRP_max consistent_acc
      hH hH' hR hb)

subsection\<open>Confluence of the canonical model\<close>

text\<open>The canonical relation of the consistent sets is confluent within the admitted worlds when
the logic contains G. Two admitted successors \<open>H\<^sub>1\<close> and \<open>H\<^sub>2\<close> of \<open>H\<close> have a common admitted
successor because the union of their box projections is consistent: an inconsistency would box
into \<open>H\<^sub>1\<close> a formula \<open>\<box>\<theta>\<close>, so \<open>\<diamond>\<box>\<theta>\<close> and by G \<open>\<box>\<diamond>\<theta>\<close> are in \<open>H\<close>, so \<open>\<diamond>\<theta>\<close> is in \<open>H\<^sub>2\<close>, where the
boxed hypotheses of \<open>\<theta>\<close> turn it into \<open>\<diamond>\<bottom>\<close>. The counterpart of \<open>canonR_confluent\<close>, whose Lean
statement is plain confluence because its canonical worlds are a subtype.\<close>

lemma canonRP_confluentOn: assumes hG: "\<forall>\<chi>. SchemaG \<chi> \<longrightarrow> Ax \<chi>" shows "ConfluentOn (CanonWorld
    (ConsistentP Ax)) (canonRP (ConsistentP Ax))"
  unfolding ConfluentOn_def
proof (intro allI impI)
  fix H H\<^sub>1 H\<^sub>2 :: "'a FormulaSetP"
  assume w: "CanonWorld (ConsistentP Ax) H" and w\<^sub>1: "CanonWorld (ConsistentP Ax) H\<^sub>1"
    and w\<^sub>2: "CanonWorld (ConsistentP Ax) H\<^sub>2"
    and r\<^sub>1: "canonRP (ConsistentP Ax) H H\<^sub>1" and r\<^sub>2: "canonRP (ConsistentP Ax) H H\<^sub>2"
  have m: "Maximal (ConsistentP Ax) H" and m\<^sub>1: "Maximal (ConsistentP Ax) H\<^sub>1"
    and m\<^sub>2: "Maximal (ConsistentP Ax) H\<^sub>2"
    using w w\<^sub>1 w\<^sub>2 by (simp_all add: CanonWorld_def)
  have hcons: "ConsistentP Ax (\<lambda>\<chi>. H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>) \<or> H\<^sub>2 (\<box>\<^sup>d\<^sup>p \<chi>))"
    unfolding ConsistentP_def
  proof (rule notI)
    assume "InconsistentP Ax (\<lambda>\<chi>. H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>) \<or> H\<^sub>2 (\<box>\<^sup>d\<^sup>p \<chi>))"
    then obtain L \<phi> where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>) \<or> H\<^sub>2 (\<box>\<^sup>d\<^sup>p \<chi>)"
        "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<phi>)"
      unfolding InconsistentP_def by blast
    let ?L\<^sub>1 = "filter (\<lambda>\<chi>. H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>)) L"
    let ?L\<^sub>2 = "filter (\<lambda>\<chi>. \<not> H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>)) L"
    let ?\<psi> = "\<not>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>)"
    have hL\<^sub>1: "\<forall>\<chi>. MemL \<chi> ?L\<^sub>1 \<longrightarrow> H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>)" by simp
    have hL\<^sub>2: "\<forall>\<chi>. MemL \<chi> ?L\<^sub>2 \<longrightarrow> H\<^sub>2 (\<box>\<^sup>d\<^sup>p \<chi>)" using L(1) by auto
    have sub: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> (?L\<^sub>2 @ ?L\<^sub>1)" by auto
    have d\<^sub>0: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (?L\<^sub>2 @ ?L\<^sub>1) ?\<psi>"
      using impListP_mp[OF impListP_apply[OF explosion impListP_mono[OF sub L(3)]]
                           impListP_mono[OF sub L(2)]] .
    have d: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP ?L\<^sub>1 (impListP ?L\<^sub>2 ?\<psi>)"
      using d\<^sub>0 by (simp only: impListP_append)
    have mb: "\<forall>\<chi>. MemL \<chi> (map BoxP ?L\<^sub>1) \<longrightarrow> H\<^sub>1 \<chi>"
    by (metis MemL_map hL\<^sub>1)
    have b\<^sub>1: "H\<^sub>1 (\<box>\<^sup>d\<^sup>p (impListP ?L\<^sub>2 ?\<psi>))"
      by (rule maximal_mem_of_impList[OF m\<^sub>1 mb impListP_box[OF d]])
    have hdb: "H (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (impListP ?L\<^sub>2 ?\<psi>)))"
      by (rule dia_box_of_succ[OF m m\<^sub>1 r\<^sub>1 b\<^sub>1])
    have hax: "H ((\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (impListP ?L\<^sub>2 ?\<psi>)))
                   \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (impListP ?L\<^sub>2 ?\<psi>)))"
      by (rule IsACC.Maximal_ax[OF consistent_acc m]) (rule hG[rule_format, OF SchemaG_intro])
    have hbd: "H (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (impListP ?L\<^sub>2 ?\<psi>)))"
      by (rule IsACC.Maximal_mp[OF consistent_acc m hax hdb])
    have hd\<^sub>2: "H\<^sub>2 (\<diamond>\<^sup>d\<^sup>p (impListP ?L\<^sub>2 ?\<psi>))"
      using canonRP_max[OF m m\<^sub>2] r\<^sub>2 hbd by (auto simp: SubsetP_def)
    have hd\<psi>: "H\<^sub>2 (\<diamond>\<^sup>d\<^sup>p ?\<psi>)" by (rule maximal_dia_of_dia_impList[OF m\<^sub>2 hL\<^sub>2 hd\<^sub>2])
    have hthm: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<psi>)" by (rule nec[OF mp[OF dni imp_self]])
    have hnot: "H\<^sub>2 (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<psi>))" by (rule maximal_mem_of_theorem[OF m\<^sub>2 hthm])
    have hdn: "H\<^sub>2 (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p ?\<psi>)))" using hd\<psi> by (simp add: DiaP_def)
    show False by (rule IsACC.Maximal_not_both[OF consistent_acc m\<^sub>2 hnot hdn])
  qed
  obtain K where K: "Maximal (ConsistentP Ax) K"
      "SubsetP (\<lambda>\<chi>. H\<^sub>1 (\<box>\<^sup>d\<^sup>p \<chi>) \<or> H\<^sub>2 (\<box>\<^sup>d\<^sup>p \<chi>)) K"
    using IsACC.lindenbaum[OF consistent_acc hcons] by blast
  have s\<^sub>1: "SubsetP (boxProjP H\<^sub>1) K" using K(2) by (auto simp: SubsetP_def)
  have s\<^sub>2: "SubsetP (boxProjP H\<^sub>2) K" using K(2) by (auto simp: SubsetP_def)
  show "\<exists>K. CanonWorld (ConsistentP Ax) K \<and> canonRP (ConsistentP Ax) H\<^sub>1 K
              \<and> canonRP (ConsistentP Ax) H\<^sub>2 K"
    using K(1) canonRP_max[OF m\<^sub>1 K(1)] canonRP_max[OF m\<^sub>2 K(1)] s\<^sub>1 s\<^sub>2
    by (auto simp: CanonWorld_def)
qed

text\<open>On the whole type of formula predicates the canonical relation is confluent as well, because
a non-admitted predicate sees exactly itself. The lemma has no Lean counterpart, for the reason
that \<open>canonRP_serial\<close> of \<open>PMLinHOL_poly_cube\<close> has none.\<close>

lemma canonRP_confluent: assumes hG: "\<forall>\<chi>. SchemaG \<chi> \<longrightarrow> Ax \<chi>" shows "Confluent (canonRP (ConsistentP
    Ax))"
  unfolding Confluent_def
  by (smt (verit, del_insts) CanonWorld_def ConfluentOn_def canonRP_confluentOn canonRP_def hG)

subsection\<open>The canonical relations of S4.2 and KD!\<close>

text\<open>Each lemma takes an inclusion of the schemata of the logic in \<open>Ax\<close>, so that it applies to the
logic itself and to its extension by global hypotheses. The two companions with the suffix
\<open>_on\<close>, at the universe of admitted worlds, have no Lean counterpart, for the reason given in the
header.\<close>

lemma canon_S4_2: assumes h: "\<forall>\<chi>. S4_2P \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax)) \<and> ConfluentOn fullUniverse (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KT canon_K4 iffD2[OF confluentOn_full_iff] canonRP_confluent)
     (use h in \<open>auto simp: KTP_def K4P_def S4_2P_def\<close>)

lemma canon_S4_2_on: assumes h: "\<forall>\<chi>. S4_2P \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax)) \<and> ConfluentOn (CanonWorld (ConsistentP Ax)) (canonRP
    (ConsistentP Ax))"
  by (intro conjI canon_KT canon_K4 canonRP_confluentOn)
     (use h in \<open>auto simp: KTP_def K4P_def S4_2P_def\<close>)

lemma canon_KDAlt1: assumes h: "\<forall>\<chi>. KDAlt1P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn fullUniverse (canonRP
    (ConsistentP Ax)) \<and> FunctionalOn fullUniverse (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD iffD2[OF functionalOn_full_iff]
        IsACC.canonRP_functional[OF consistent_acc])
     (use h in \<open>auto simp: KDP_def KDAlt1P_def\<close>)

lemma canon_KDAlt1_on: assumes h: "\<forall>\<chi>. KDAlt1P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld (ConsistentP
    Ax)) (canonRP (ConsistentP Ax)) \<and> FunctionalOn (CanonWorld (ConsistentP Ax)) (canonRP
    (ConsistentP Ax))"
  by (intro conjI canon_KD_on IsACC.canonRP_functionalOn[OF consistent_acc])
     (use h in \<open>auto simp: KDP_def KDAlt1P_def\<close>)

subsection\<open>The two logics as bundles\<close>

text\<open>One interpretation per logic; the counterparts of the Lean values \<open>Logic.S4_2\<close> and
\<open>Logic.KDAlt1\<close> together with their \<open>Logic.Canonical\<close> instances. Each discharges exactly the
soundness field and the two canonicity facts of \<open>CanonicalLogicP\<close>; everything else is inherited.
Both frame classes constrain the universe, so both interpretations use the second canonicity
assumption \<open>canon_on\<close>, exactly as the five logics containing D do.\<close>

text\<open>S4.2: reflexive transitive frames confluent within the admitted worlds.\<close>
interpretation S4_2P: CanonicalLogicP
  "S4_2P :: 'a Schema"
  "\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> ConfluentOn W \<rho>"
  by unfold_locales (rule S4_2_sound canon_S4_2 canon_S4_2_on | assumption | rule TrueI)+

text\<open>KD!: frames serial and functional within the admitted worlds.\<close>
interpretation KDAlt1P: CanonicalLogicP
  "KDAlt1P :: 'a Schema"
  "\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> FunctionalOn W \<rho>"
  by unfold_locales (rule KDAlt1_sound canon_KDAlt1 canon_KDAlt1_on | assumption | rule TrueI)+

subsection\<open>Weak completeness\<close>

text\<open>Weak completeness of the two logics, each one application of \<open>complete\<close> to the bundle of
the logic concerned.\<close>

theorem S4_2_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and>
    Transitive \<rho> \<and> ConfluentOn W \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> \<phi>"
  by (rule S4_2P.complete[OF h])

theorem KDAlt1_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
    FunctionalOn W \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> \<phi>"
  by (rule KDAlt1P.complete[OF h])

subsection\<open>Soundness and completeness combined\<close>

text\<open>Each logic proves \<open>\<phi>\<close> exactly when \<open>\<phi>\<close> is valid on its frame class; the Lean right-hand
sides quantify over all world types.\<close>

theorem S4_2_iff:
  "(\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames
           (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho> \<and> ConfluentOn W \<rho>) \<phi>"
  by (rule S4_2P.iff)

theorem KDAlt1_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames
           (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> FunctionalOn W \<rho>) \<phi>"
  by (rule KDAlt1P.iff)

text\<open>Every theorem of S4.2 is a theorem of S5, obtained semantically: an equivalence frame is
reflexive and transitive, and confluent on every universe.\<close>

theorem S5_of_S4_2: assumes h: "\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
by (metis EquivalenceFrame_def S4_2P.iff_maxValid S5_iff_maxValid confluentOn_of_equivalence h)

subsection\<open>Strong completeness for global consequence\<close>

text\<open>Strong completeness for global consequence, one application of \<open>strong_complete\<close> to the
bundle of each logic.\<close>

theorem S4_2_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<and> Transitive \<rho>
    \<and> ConfluentOn W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma>
    \<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> \<phi>"
  by (rule S4_2P.strong_complete) (rule h)

theorem KDAlt1_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. SerialOn W \<rho> \<and>
    FunctionalOn W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma>
    \<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> \<phi>"
  by (rule KDAlt1P.strong_complete) (rule h)

subsection\<open>Soundness and completeness with respect to the shallow embeddings\<close>

text\<open>The maximal shallow embedding, which carries the universe, is characterized by the class of
bounded frames; the minimal shallow embedding, which has the full universe, by the plain
confluent and functional relations.\<close>

theorem S4_2_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Reflexive \<rho> \<and> Transitive \<rho> \<and> ConfluentOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule S4_2P.iff_maxValid)

theorem S4_2_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>S4_2P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Reflexive \<rho> \<and> Transitive \<rho> \<and> Confluent \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule S4_2P.iff_minValid_of_full) (simp add: confluentOn_full_iff)

theorem KDAlt1_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            SerialOn W \<rho> \<and> FunctionalOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KDAlt1P.iff_maxValid)

theorem KDAlt1_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDAlt1P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Serial \<rho> \<and> Functional \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KDAlt1P.iff_minValid_of_full) (simp add: serialOn_full_iff functionalOn_full_iff)

end
