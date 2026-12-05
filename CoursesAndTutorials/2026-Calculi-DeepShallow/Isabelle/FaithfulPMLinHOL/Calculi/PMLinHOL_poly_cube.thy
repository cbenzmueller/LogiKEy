(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>The full modal cube: the schema D\label{sec:poly_cube}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Cube.lean\<close>.

The schema D, \<open>\<box>\<phi> \<supset> \<diamond>\<phi>\<close>, completes the modal cube: together with T, B, 4 and 5 it generates
fifteen distinct normal modal logics, of which \<open>PMLinHOL_poly_calculi\<close> covers eight (nine with the
second presentation of S5). This theory adds the logics KD, K5, K45, KD4, KD5, KD45, KDB and KB5
with their soundness, completeness and transfer results.

\<^bold>\<open>The bounded universe.\<close> D is the one schema of the cube whose frame condition is
\<^emph>\<open>existential\<close>, and that is why the bounded universe of the embeddings is visible here. Under the
bounded quantification of \<open>PMLinHOL_poly_deep\<close>, where \<open>\<box>\<close> ranges only over the worlds admitted by
\<open>W\<close>, seriality of the relation is not enough: a world may have \<open>\<rho>\<close>-successors none of which is
admitted, and then \<open>\<box>\<phi> \<supset> \<diamond>\<phi>\<close> fails on a serial relation. The frame condition of D is therefore
\<^emph>\<open>relativised\<close> to the admitted worlds, as \<open>SerialOn\<close>, and the soundness and completeness theorems
for the five logics containing D are stated for classes of \<^emph>\<open>bounded\<close> frames \<open>(W, \<rho>)\<close>, that is for
the type \<open>'w FrameClass\<close> of \<open>PMLinHOL_poly_soundness\<close> rather than for a class of relations. On the
full universe relative seriality is ordinary seriality, which is what \<open>serialOn_full_iff\<close> says and
what the minimal shallow embedding, having no universe, sees; Lean relativises it in the same way,
and nothing is universalised anywhere else.

\<^bold>\<open>One interpretation per logic, in one locale.\<close> Lean gives each of the eight logics as a value
of the structure \<open>Logic\<close> together with an instance of \<open>Logic.Canonical\<close>, and the completeness,
strong completeness and transfer theorems then follow from the generic theorems of
\<open>PML/Logic.lean\<close>. Here each logic is accordingly \<^emph>\<open>one\<close> \<^theory_text>\<open>interpretation\<close> of \<open>CanonicalLogicP\<close> of
\<open>PMLinHOL_poly_logic\<close>, discharging the soundness field and the canonicity fact, and every
per-logic theorem below is one application of a generic theorem of that locale. With the eight
here and the nine there, all fifteen logics of the modal cube are interpretations of the same
locale.

This is what the two canonicity assumptions of \<open>CanonicalLogicP\<close> buy, and the schema D is the
reason they are stated as they are. Had the locale instead assumed
\<open>\<And>Ax' W. \<dots> \<Longrightarrow> C W (canonRP (ConsistentP Ax'))\<close>, with the universe \<^emph>\<open>universally quantified\<close>, the
five logics containing D could not interpret it: a class that constrains the universe cannot
satisfy that, since \<open>SerialOn W (canonRP \<C>)\<close> is false for the universe \<open>\<lambda>H. H = H\<^sub>0\<close> of a single
maximal \<open>H\<^sub>0\<close> that does not see itself. The two universes the generic theorems actually use are
\<open>fullUniverse\<close>, for weak completeness and both transfer theorems, and
\<open>CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))\<close>, for strong completeness; both hold for the canonical
relation of every logic containing D, and they are the assumptions \<open>canon\<close> and \<open>canon_on\<close>. For the
nine logics of \<open>PML/Logic.lean\<close> and for K5, K45 and KB5 here the universe argument is ignored, so
the two are the same goal and one \<open>canon_\<close>\<open>\<dots>\<close> lemma closes both; for the five containing D they
are the two genuinely different lemmas \<open>canon_KD\<close> and \<open>canon_KD_on\<close> and their companions. The
split is the one between \<open>completeness_of_frames\<close> and \<open>strong_completeness_of_frames\<close> in
\<open>PMLinHOL_poly_completeness\<close>, and the header of \<open>PMLinHOL_poly_logic\<close> records it
against Lean, whose canonical worlds are a subtype whose full universe already \<^emph>\<open>is\<close> the universe
of admitted worlds, so that Lean's single assumption splits in two here.

\<^bold>\<open>World types.\<close> Every theorem below is schematic in the atom type \<open>'a\<close> on both sides.
What remains is a difference of world types: as in
\<open>PMLinHOL_poly_completeness\<close>, \<open>PMLinHOL_poly_logic\<close> and \<open>PMLinHOL_poly_transfer\<close>, the Lean
statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close> are stated here at the canonical
world type \<open>'a Canon\<close>, which is the instance that completeness needs.

\<^bold>\<open>Correspondence, not only soundness.\<close> A soundness theorem says that a schema holds on every
frame of a class. The converse --- that the class is \<^emph>\<open>exactly\<close> what validating the schema
requires --- is \<open>D_correspondence\<close> here, and its five companions are in
\<open>PMLinHOL_poly_extensions\<close> and \<open>PMLinHOL_poly_sahlqvist\<close>. All six are stated with
\<open>ValidOnFrame\<close>, validity of a schema on one bounded frame, which is soundness for the class whose
only member is that frame. The six relativised conditions are exact; the four unrelativised ones
are not. \<open>Reflexive\<close>, \<open>Symmetric\<close>, \<open>Transitive\<close> and \<open>Euclidean\<close> are strictly stronger than what
T, B, 4 and 5 ask of a \<^emph>\<open>given\<close> bounded frame, as the universe \<open>\<lambda>x. x = w\<close> over a relation that
loops at \<open>w\<close> and misbehaves away from it shows; this is why soundness survives for them where
exactness does not, and why the reverse direction of \<open>cM_reverse\<close> in the Lean test module has to
choose the full universe.

\<^bold>\<open>Names.\<close> Those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>: the eight logics
\<open>KD\<close>, \<open>K5\<close>, \<open>K45\<close>, \<open>KD4\<close>, \<open>KD5\<close>, \<open>KD45\<close>, \<open>KDB\<close> and \<open>KB5\<close> become \<open>KDP\<close> to \<open>KB5P\<close>, while \<open>Serial\<close>,
\<open>SerialOn\<close> and the member \<open>Schema.D\<close> of the flattened namespace \<open>Schema\<close>, which becomes \<open>SchemaD\<close>,
do not; the capitalised \<open>SerialOn\<close> stands beside the lower-case frame vocabulary of
\<open>PMLinHOL_preliminaries\<close> exactly as \<open>Reflexive\<close> stands beside \<open>reflexive\<close> there. Everything else is
Lean's name verbatim: \<open>serialOn_full_iff\<close>, \<open>serialOn_of_reflexive\<close>, \<open>SchemaD_intro\<close> for
\<open>Schema.D.intro\<close>, the twelve inclusions \<open>KD_sub_KD4\<close> to \<open>K45_sub_KD45\<close>, the five theorems of the
Lean namespace \<open>Examples\<close>, \<open>D_sound\<close>, \<open>transitive_of_symmetric_euclidean\<close>, \<open>K5_sound\<close> to
\<open>KDB_sound\<close>, \<open>KD_valid\<close>, \<open>KD45_valid\<close>, \<open>canon_K5\<close> to \<open>canon_KDB\<close>, \<open>serialOn_full_and_iff\<close>,
\<open>K5_complete\<close> to \<open>KDB_complete\<close>, \<open>K5_iff\<close> to \<open>KDB_iff\<close>, \<open>KB5_iff_KB4\<close>, \<open>K5_strong_complete\<close> to
\<open>KDB_strong_complete\<close> and \<open>K5_iff_maxValid\<close> to \<open>KDB_iff_minValid\<close>. The eight bundles \<open>Logic.K5\<close> to
\<open>Logic.KDB\<close> become the eight interpretations, whose qualifiers are the schema names \<open>K5P\<close> to \<open>KDBP\<close>,
so that Lean's \<open>Logic.KD45.complete\<close> is \<open>KD45P.complete\<close>. Lean's \<open>canonR_serial\<close> appears as the
two lemmas \<open>canonRP_serialOn\<close> and \<open>canonRP_serial\<close>, for the same reason that \<open>canon_on\<close>
accompanies \<open>canon\<close>.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_cube
  imports PMLinHOL_poly_transfer
begin

subsection\<open>Seriality\<close>

text\<open>Seriality: every world has an \<open>\<rho>\<close>-successor; the counterpart of \<open>PML.Serial\<close>.\<close>

definition Serial :: "'w Relation \<Rightarrow> bool" where
  "Serial \<rho> \<equiv> \<forall>x. \<exists>y. \<rho> x y"

text\<open>Seriality relative to a universe: every admitted world has an admitted \<open>\<rho>\<close>-successor. This is
the frame condition that the schema D needs under the bounded quantification of the embeddings,
where \<open>\<box>\<close> ranges only over the admitted worlds. The counterpart of \<open>PML.SerialOn\<close>.\<close>

definition SerialOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool" where
  "SerialOn W \<rho> \<equiv> \<forall>x. W x \<longrightarrow> (\<exists>y. W y \<and> \<rho> x y)"

declare Serial_def[DefSem] SerialOn_def[DefSem]

text\<open>Elimination rules, so that no automatic tool ever has an unoriented frame condition among its
premises; the style of \<open>PMLinHOL_poly_semantics\<close>.\<close>

lemma SerialOnD: assumes "SerialOn W \<rho>" and "W x" shows "\<exists>y. W y \<and> \<rho> x y"
  using assms unfolding SerialOn_def by blast

text\<open>On the full universe, relative seriality is seriality.\<close>

lemma serialOn_full_iff: "SerialOn fullUniverse \<rho> \<longleftrightarrow> Serial \<rho>"
  by (simp add: SerialOn_def Serial_def)

text\<open>Reflexive relations are serial on every universe.\<close>

lemma serialOn_of_reflexive: assumes h: "Reflexive \<rho>" shows "SerialOn W \<rho>"
  by (metis ReflexiveD SerialOn_def h)

subsection\<open>The schema D and the remaining logics\<close>

text\<open>The D schema \<open>\<box>\<phi> \<supset> \<diamond>\<phi>\<close> of deontic logic; the counterpart of \<open>Schema.D\<close>.\<close>

definition SchemaD :: "'a Schema"
  where "SchemaD \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>"

lemma SchemaD_intro: "SchemaD (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>)" by (auto simp: SchemaD_def)

subsubsection\<open>The remaining logics of the modal cube\<close>

text\<open>Together with the eight logics, in nine presentations, of \<open>PMLinHOL_poly_calculi\<close>,
the following complete the fifteen
distinct normal modal logics generated by the schemata D, T, B, 4 and 5, which form the modal cube
of Garson's survey. The counterparts of \<open>KD\<close>, \<open>K5\<close>, \<open>K45\<close>, \<open>KD4\<close>, \<open>KD5\<close>, \<open>KD45\<close>, \<open>KDB\<close> and
\<open>KB5\<close>.\<close>

text\<open>KD, the minimal deontic logic: K with the D schema.\<close>
definition KDP   :: "'a Schema" where "KDP \<equiv> SchemaD"
text\<open>K5: K with the 5 schema.\<close>
definition K5P   :: "'a Schema" where "K5P \<equiv> SchemaFive"
text\<open>K45: K with the 4 and 5 schemata.\<close>
definition K45P  :: "'a Schema" where "K45P \<equiv> SchemaFour \<squnion>\<^sup>p SchemaFive"
text\<open>KD4: K with the D and 4 schemata.\<close>
definition KD4P  :: "'a Schema" where "KD4P \<equiv> SchemaD \<squnion>\<^sup>p SchemaFour"
text\<open>KD5: K with the D and 5 schemata.\<close>
definition KD5P  :: "'a Schema" where "KD5P \<equiv> SchemaD \<squnion>\<^sup>p SchemaFive"
text\<open>KD45, the logic of belief: K with the D, 4 and 5 schemata.\<close>
definition KD45P :: "'a Schema" where "KD45P \<equiv> SchemaD \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive"
text\<open>KDB: K with the D and B schemata.\<close>
definition KDBP  :: "'a Schema" where "KDBP \<equiv> SchemaD \<squnion>\<^sup>p SchemaB"
text\<open>KB5: K with the B and 5 schemata. It has the same theorems as KB4; see \<open>KB5_iff_KB4\<close>.\<close>
definition KB5P  :: "'a Schema" where "KB5P \<equiv> SchemaB \<squnion>\<^sup>p SchemaFive"

declare KDP_def[DefLogicP] K5P_def[DefLogicP] K45P_def[DefLogicP] KD4P_def[DefLogicP]
  KD5P_def[DefLogicP] KD45P_def[DefLogicP] KDBP_def[DefLogicP] KB5P_def[DefLogicP]

subsubsection\<open>Inclusions between the logics\<close>

lemma KD_sub_KD4: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> KD4P \<chi>" by (simp add: KDP_def KD4P_def)
lemma KD_sub_KD5: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> KD5P \<chi>" by (simp add: KDP_def KD5P_def)
lemma KD_sub_KDB: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> KDBP \<chi>" by (simp add: KDP_def KDBP_def)
lemma KD_sub_KD45: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> KD45P \<chi>" by (simp add: KDP_def KD45P_def)
lemma K4_sub_KD4: "\<forall>\<chi>. K4P \<chi> \<longrightarrow> KD4P \<chi>" by (simp add: K4P_def KD4P_def)
lemma K4_sub_K45: "\<forall>\<chi>. K4P \<chi> \<longrightarrow> K45P \<chi>" by (simp add: K4P_def K45P_def)
lemma K5_sub_K45: "\<forall>\<chi>. K5P \<chi> \<longrightarrow> K45P \<chi>" by (simp add: K5P_def K45P_def)
lemma K5_sub_KD5: "\<forall>\<chi>. K5P \<chi> \<longrightarrow> KD5P \<chi>" by (simp add: K5P_def KD5P_def)
lemma KB_sub_KDB: "\<forall>\<chi>. KBP \<chi> \<longrightarrow> KDBP \<chi>" by (simp add: KBP_def KDBP_def)
lemma KD4_sub_KD45: "\<forall>\<chi>. KD4P \<chi> \<longrightarrow> KD45P \<chi>" by (auto simp: KD4P_def KD45P_def)
lemma KD5_sub_KD45: "\<forall>\<chi>. KD5P \<chi> \<longrightarrow> KD45P \<chi>" by (auto simp: KD5P_def KD45P_def)
lemma K45_sub_KD45: "\<forall>\<chi>. K45P \<chi> \<longrightarrow> KD45P \<chi>" by (auto simp: K45P_def KD45P_def)

subsection\<open>The schema D in KT\<close>

text\<open>The D schema \<open>\<box>\<phi> \<supset> \<diamond>\<phi>\<close> is a theorem of every logic containing T: from the T instance
\<open>\<box>\<not>\<phi> \<supset> \<not>\<phi>\<close> one obtains \<open>\<phi> \<supset> \<diamond>\<phi>\<close> by contraposition, and \<open>\<box>\<phi> \<supset> \<phi>\<close> is T itself. Hence KD is
contained in KT at the level of theorems, although the schema set \<open>KDP\<close> is not contained in the
schema set \<open>KTP\<close>. The counterparts of the Lean namespace \<open>Calculus.Examples\<close>.\<close>

text\<open>\<open>\<phi> \<supset> \<diamond>\<phi>\<close> is a theorem of KT; the counterpart of \<open>Examples.KT_imp_diamond\<close>.\<close>

lemma KT_imp_diamond: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>" 
  unfolding DiaP_def 
  by (metis (no_types, opaque_lifting) DerivP.mp KTP_def SchemaT_intro ax dne h3 imp_trans)

text\<open>The D schema is a theorem of KT; the counterpart of \<open>Examples.KT_D\<close>.\<close>

lemma KT_D: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>" 
  by (metis KTP_def KT_imp_diamond SchemaT_intro ax imp_trans)

text\<open>Every theorem of KD is a theorem of KT, by \<open>weaken_axioms\<close> with \<open>KT_D\<close>; the counterpart of
\<open>Examples.KT_of_KD\<close>.\<close>

lemma KT_of_KD: assumes h: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<phi>" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
  by (metis KDP_def KT_D SchemaD_def h weaken_axioms)

text\<open>Every theorem of KDB is a theorem of KTB: the D instances are theorems of KT, the B instances
are axioms of KTB. The counterpart of \<open>Examples.KTB_of_KDB\<close>.\<close>

lemma KTB_of_KDB: assumes h: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> \<phi>" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>" 
proof (rule weaken_axioms[OF h]) 
  fix \<chi> :: "'a PMLP" assume "KDBP \<chi>"
  then show "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<chi>"
    by (metis DerivP.ax KDBP_def KTBP_def KT_D KT_sub_KTB SchemaD_def SchemaUnion_apply
        weaken_logic )
qed

text\<open>The union \<open>SchemaT \<squnion>\<^sup>p SchemaD\<close> is one of the combinations of the five schemata
that is not among the fifteen logics of the cube, and it collapses to KT: the T instances are the
axioms of KT and the D instances are theorems of it by \<open>KT_D\<close>, so neither direction needs the
semantics. This is the example the paper gives for a combination that defines the theorems of one
of the fifteen; the collapses \<open>S5_iff_KTB4\<close> and \<open>KB5_iff_KB4\<close> are the two that need
completeness. The counterpart of \<open>Examples.KT_iff_KT_union_KD\<close>.\<close>

theorem KT_iff_KT_union_KD: "(\<Gamma> \<turnstile>\<^sup>p\<^bsub>SchemaT \<squnion>\<^sup>p SchemaD\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) KDP_def KTP_def KT_of_KD SchemaUnion_apply ax weaken_axioms)

subsection\<open>Soundness of D and of the remaining logics\<close>

text\<open>A D instance holds at every admitted world of every frame that is serial within the admitted
worlds: the successor supplied by \<open>SerialOn\<close> witnesses \<open>\<diamond>\<phi>\<close>.\<close>

lemma D_instance_sound: assumes hser: "SerialOn W \<rho>" and hw: "W w" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p
    \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>"
  using SerialOnD[OF hser hw] by (auto simp: evalP_DiaP)

text\<open>D is valid on the frames that are serial within the admitted worlds.\<close>

lemma D_sound: "SchemaSoundOnP SerialOn (SchemaD :: 'a Schema)"
  by (metis D_instance_sound SchemaD_def SchemaSoundOnP_def ValidOnFrames_def)

text\<open>On the full universe, D is valid on the serial frames.\<close>

text\<open>Symmetric Euclidean frames are transitive.\<close>

lemma transitive_of_symmetric_euclidean: assumes hs: "Symmetric \<rho>" and he: "Euclidean \<rho>" shows
    "Transitive \<rho>"
  unfolding Transitive_def using SymmetricD[OF hs] EuclideanD[OF he] by blast

text\<open>The symmetric transitive frames are exactly the symmetric Euclidean frames.\<close>

text\<open>The logics containing D are sound for classes of bounded frames, the others for classes of
relations as before.\<close>

lemma K5_sound: "SchemaSoundP Euclidean (K5P :: 'a Schema)"
  unfolding K5P_def by (rule Five_sound)

lemma K45_sound: "SchemaSoundP (\<lambda>\<rho>. Transitive \<rho> \<and> Euclidean \<rho>) (K45P :: 'a Schema)"
  unfolding K45P_def
  by (metis (mono_tags, lifting) Five_sound Four_sound SchemaSoundP_mono SchemaSoundP_union)

text\<open>KB5 is sound for the symmetric transitive frames, the class of KB4.\<close>

lemma KB5_sound: "SchemaSoundP (\<lambda>\<rho>. Symmetric \<rho> \<and> Transitive \<rho>) (KB5P :: 'a Schema)"
  unfolding KB5P_def
  by (smt (verit, del_insts) B_sound Five_sound SchemaSoundP_def SchemaSoundP_mono SchemaUnion_apply
      euclidean_of_symmetric_transitive)

lemma KD_sound: "SchemaSoundOnP SerialOn (KDP :: 'a Schema)"
  unfolding KDP_def by (rule D_sound)

lemma KD4_sound: "SchemaSoundOnP (\<lambda>W \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>) (KD4P :: 'a Schema)"
  unfolding KD4P_def
  by (smt (verit) D_sound Four_sound SchemaSoundOnP_def SchemaUnion_apply ValidOnFrames_def ax
      not_deriv_of_counterexample)

lemma KD5_sound: "SchemaSoundOnP (\<lambda>W \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>) (KD5P :: 'a Schema)"
  unfolding KD5P_def
  by (smt (verit) D_sound Five_sound SchemaSoundOnP_def SchemaUnion_apply ValidOnFrames_def ax
      not_deriv_of_counterexample)

lemma KD45_sound:
  "SchemaSoundOnP (\<lambda>W \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>) (KD45P :: 'a Schema)"
  unfolding KD45P_def
  by (smt (verit) D_sound Five_sound Four_sound SchemaSoundOnP_def SchemaUnion_apply
      ValidOnFrames_def ax not_deriv_of_counterexample)

lemma KDB_sound: "SchemaSoundOnP (\<lambda>W \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>) (KDBP :: 'a Schema)"
  unfolding KDBP_def
  by (smt (verit, ccfv_threshold) B_sound D_sound SchemaSoundOnP_def SchemaSoundP_def
      SchemaUnion_apply ValidOnClass_def ValidOnFrames_def)

subsubsection\<open>Theorem-level corollaries\<close>

text\<open>Every theorem of each logic is valid on the frames of its class.\<close>

lemma KD_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<phi>" shows "ValidOnFrames (SerialOn :: 'w FrameClass) \<phi>"
  by (rule soundness_theorem_on[OF assms KD_sound])

lemma KD45_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> \<phi>" shows "ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and>
    Transitive \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule soundness_theorem_on[OF assms KD45_sound])

subsection\<open>Frame correspondence for D\<close>

text\<open>Soundness says that a schema holds on every frame meeting its condition. Correspondence says
more: that the condition is \<^emph>\<open>exactly\<close> what validating the schema demands. Stating it needs a name
for validity on a \<^emph>\<open>single\<close> bounded frame, which is soundness for the class whose one member is
that frame; the counterpart of \<open>PML.Deep.Soundness.ValidOnFrame\<close>.\<close>

definition ValidOnFrame :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> 'a Schema \<Rightarrow> bool"
  where "ValidOnFrame W \<rho> Ax \<equiv> \<forall>\<chi>. Ax \<chi> \<longrightarrow> (\<forall>\<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>)"

text\<open>Frame validity is soundness for the singleton class, and soundness for a class yields frame
validity at each frame of it. The second is the half of every correspondence below that the
soundness theorems already give.\<close>

lemma validOnFrame_of_schemaSoundOnP: assumes "SchemaSoundOnP C Ax" and "C W \<rho>" shows "ValidOnFrame
    W \<rho> Ax"
  using assms by (auto simp: ValidOnFrame_def SchemaSoundOnP_def ValidOnFrames_def)

text\<open>\<open>SerialOn\<close> is the exact correspondent of D: a bounded frame validates D if and only if it is
serial within its admitted worlds. Soundness is one half. For the other, let \<open>x\<close> be admitted with
no admitted successor; then \<open>\<box>\<phi>\<close> holds vacuously at \<open>x\<close> while \<open>\<diamond>\<phi>\<close> fails there, whatever \<open>\<phi>\<close> and
\<open>\<nu>\<close> are, so no D instance holds at \<open>x\<close>. One formula is all the refutation needs, and a HOL type is
never empty, so \<open>'a\<close> supplies an atom where the Lean counterpart
\<open>PML.Deep.Soundness.D_correspondence\<close> must assume \<open>Nonempty Atom\<close>. The unrelativised \<open>Reflexive\<close>,
\<open>Symmetric\<close>, \<open>Transitive\<close> and \<open>Euclidean\<close> admit no such converse: each is strictly stronger than
what T, B, 4 and 5 ask of a bounded frame, which is why soundness survives for them where
exactness does not.\<close>

theorem D_correspondence:
  "ValidOnFrame W \<rho> (SchemaD :: 'a Schema) \<longleftrightarrow> SerialOn W \<rho>"
proof
  assume h: "ValidOnFrame W \<rho> (SchemaD :: 'a Schema)"
  show "SerialOn W \<rho>"
    unfolding SerialOn_def
    by (metis (mono_tags, opaque_lifting) DiaP_def SchemaD_intro ValidOnFrame_def evalP.simps(2,3,4)
        h)
next
  assume "SerialOn W \<rho>"
  then show "ValidOnFrame W \<rho> (SchemaD :: 'a Schema)"
    by (rule validOnFrame_of_schemaSoundOnP[OF D_sound])
qed

subsection\<open>Seriality of the canonical model\<close>

context IsACC
begin

text\<open>Every admitted world of the canonical model has an admitted successor when the class admits
the D schema. For any formula \<open>\<phi>\<close>, a maximal member contains \<open>\<not>\<box>\<phi>\<close> or, via D, \<open>\<not>\<box>\<not>\<phi>\<close>; in either
case the box condition extends the box projection to a member of the class, and the Lindenbaum
lemma extends that to a maximal member, which is the required successor. Here every type of HOL is
non-empty, so an arbitrary atom supplies the formula; Lean splits on the atom type being empty,
since a formula needs an atom and a Lean type may have none, and over an empty one there is no
formula and each world sees itself. The counterpart of \<open>canonR_serial\<close>, whose Lean statement is
plain seriality because its canonical worlds are a subtype.\<close>

lemma canonRP_serialOn: assumes hD: "\<forall>\<chi>. SchemaD \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld \<C>) (canonRP
    \<C>)"
  unfolding SerialOn_def
proof (intro allI impI)
  fix H :: "'a FormulaSetP" and a :: 'a
  assume "CanonWorld \<C> H"
  then have m: "Maximal \<C> H" by (simp add: CanonWorld_def)
  \<comment>\<open>Some boxed formula is not in \<open>H\<close>: if \<open>\<box>a\<close> is, D puts \<open>\<diamond>a\<close>, that is \<open>\<not>\<box>\<not>a\<close>, in.\<close>
  have "\<exists>\<psi>. H (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi>))"
  by (metis DiaP_def IsACC0.Maximal_imp_elim0 IsACC_axioms IsACC_def Maximal_ax0 SchemaD_intro hD m)
  then obtain \<psi> where "H (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi>))" by blast
  then have "\<C> (insertP (boxProjP H) (\<not>\<^sup>d\<^sup>p \<psi>))" by (rule box[OF Maximal_mem[OF m]])
  then obtain H' where H': "Maximal \<C> H'" "SubsetP (insertP (boxProjP H) (\<not>\<^sup>d\<^sup>p \<psi>)) H'"
    using lindenbaum0 by blast
  have "canonRP \<C> H H'"
    using m H' SubsetP_trans[OF SubsetP_insertP] by (auto simp: canonRP_def)
  then show "\<exists>H'. CanonWorld \<C> H' \<and> canonRP \<C> H H'" using H'(1) by (auto simp: CanonWorld_def)
qed

text\<open>On the whole type of formula predicates the canonical relation is serial as well, because a
non-admitted predicate sees itself. Lean's \<open>canonR_serial\<close> is this statement, at its subtype of
admitted worlds.\<close>

lemma canonRP_serial: assumes hD: "\<forall>\<chi>. SchemaD \<chi> \<longrightarrow> Ax \<chi>" shows "Serial (canonRP \<C>)"
  unfolding Serial_def
  by (metis CanonWorld_def canonRP_def canonRP_serialOn[OF hD, unfolded SerialOn_def])

end

subsection\<open>The canonical relations of the remaining logics\<close>

text\<open>Each lemma takes an inclusion of the schemata of a logic in \<open>Ax\<close>, so that it applies to the
logic itself and to its extension by global hypotheses. For each of the five logics containing D
there is a second lemma, with the suffix \<open>_on\<close>, at the universe of admitted worlds; it has no
Lean counterpart, for the reason given in the header.\<close>

lemma canon_K5: assumes h: "\<forall>\<chi>. K5P \<chi> \<longrightarrow> Ax \<chi>" shows "Euclidean (canonRP (ConsistentP Ax))"
  using h by (simp add: K5P_def IsACC.canonRP_euclidean[OF consistent_acc])

lemma canon_K45: assumes h: "\<forall>\<chi>. K45P \<chi> \<longrightarrow> Ax \<chi>" shows "Transitive (canonRP (ConsistentP Ax)) \<and>
    Euclidean (canonRP (ConsistentP Ax))"
  by (intro conjI canon_K4 canon_K5) (use h in \<open>auto simp: K4P_def K5P_def K45P_def\<close>)

text\<open>The canonical relation of KB5 is symmetric and Euclidean, hence transitive.\<close>

lemma canon_KB5: assumes h: "\<forall>\<chi>. KB5P \<chi> \<longrightarrow> Ax \<chi>" shows "Symmetric (canonRP (ConsistentP Ax)) \<and>
    Transitive (canonRP (ConsistentP Ax))"
  by (metis canon_KB canon_K5 h KBP_def K5P_def KB5P_def SchemaUnion_apply
      transitive_of_symmetric_euclidean)

lemma canon_KD: assumes h: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn fullUniverse (canonRP (ConsistentP
    Ax))"
  using h by (simp add: KDP_def serialOn_full_iff IsACC.canonRP_serial[OF consistent_acc])

lemma canon_KD_on: assumes h: "\<forall>\<chi>. KDP \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld (ConsistentP Ax))
    (canonRP (ConsistentP Ax))"
  using h by (simp add: KDP_def IsACC.canonRP_serialOn[OF consistent_acc])

lemma canon_KD4: assumes h: "\<forall>\<chi>. KD4P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn fullUniverse (canonRP (ConsistentP
    Ax)) \<and> Transitive (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD canon_K4) (use h in \<open>auto simp: KDP_def K4P_def KD4P_def\<close>)

lemma canon_KD4_on: assumes h: "\<forall>\<chi>. KD4P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld (ConsistentP Ax))
    (canonRP (ConsistentP Ax)) \<and> Transitive (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD_on canon_K4) (use h in \<open>auto simp: KDP_def K4P_def KD4P_def\<close>)

lemma canon_KD5: assumes h: "\<forall>\<chi>. KD5P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn fullUniverse (canonRP (ConsistentP
    Ax)) \<and> Euclidean (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD canon_K5) (use h in \<open>auto simp: KDP_def K5P_def KD5P_def\<close>)

lemma canon_KD5_on: assumes h: "\<forall>\<chi>. KD5P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld (ConsistentP Ax))
    (canonRP (ConsistentP Ax)) \<and> Euclidean (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD_on canon_K5) (use h in \<open>auto simp: KDP_def K5P_def KD5P_def\<close>)

lemma canon_KD45: assumes h: "\<forall>\<chi>. KD45P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn fullUniverse (canonRP (ConsistentP
    Ax)) \<and> Transitive (canonRP (ConsistentP Ax)) \<and> Euclidean (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD canon_K4 canon_K5)
     (use h in \<open>auto simp: KDP_def K4P_def K5P_def KD45P_def\<close>)

lemma canon_KD45_on: assumes h: "\<forall>\<chi>. KD45P \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld (ConsistentP Ax))
    (canonRP (ConsistentP Ax)) \<and> Transitive (canonRP (ConsistentP Ax)) \<and> Euclidean (canonRP
    (ConsistentP Ax))"
  by (intro conjI canon_KD_on canon_K4 canon_K5)
     (use h in \<open>auto simp: KDP_def K4P_def K5P_def KD45P_def\<close>)

lemma canon_KDB: assumes h: "\<forall>\<chi>. KDBP \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn fullUniverse (canonRP (ConsistentP
    Ax)) \<and> Symmetric (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD canon_KB) (use h in \<open>auto simp: KDP_def KBP_def KDBP_def\<close>)

lemma canon_KDB_on: assumes h: "\<forall>\<chi>. KDBP \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorld (ConsistentP Ax))
    (canonRP (ConsistentP Ax)) \<and> Symmetric (canonRP (ConsistentP Ax))"
  by (intro conjI canon_KD_on canon_KB) (use h in \<open>auto simp: KDP_def KBP_def KDBP_def\<close>)


subsection\<open>The remaining logics as bundles\<close>

text\<open>One interpretation per logic; the counterparts of the Lean values \<open>Logic.K5\<close>, \<open>Logic.K45\<close>,
\<open>Logic.KB5\<close>, \<open>Logic.KD\<close>, \<open>Logic.KD4\<close>, \<open>Logic.KD5\<close>, \<open>Logic.KD45\<close> and \<open>Logic.KDB\<close> together with their
\<open>Logic.Canonical\<close> instances. All eight are interpretations of \<open>CanonicalLogicP\<close> of
\<open>PMLinHOL_poly_logic\<close>, the five containing D included; each discharges the soundness field and the
two canonicity instances \<open>canon\<close> and \<open>canon_on\<close>, and everything else is inherited. For K5, K45 and
KB5, whose frame classes ignore the universe argument, the two instances are the same goal and one
\<open>canon_\<close>\<open>\<dots>\<close> lemma closes both; for the five containing D they are the two genuinely different
lemmas \<open>canon_KD\<close> and \<open>canon_KD_on\<close> and their companions.\<close>

text\<open>K5: Euclidean frames.\<close>
interpretation K5P: CanonicalLogicP
  "K5P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Euclidean \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF K5_sound] canon_K5 | assumption | rule TrueI)+

text\<open>K45: transitive Euclidean frames.\<close>
interpretation K45P: CanonicalLogicP
  "K45P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Transitive \<rho> \<and> Euclidean \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF K45_sound] canon_K45 | assumption | rule TrueI)+

text\<open>KB5: symmetric transitive frames, the class of KB4.\<close>
interpretation KB5P: CanonicalLogicP
  "KB5P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Symmetric \<rho> \<and> Transitive \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF KB5_sound] canon_KB5 | assumption | rule TrueI)+

text\<open>KD: frames serial within the admitted worlds.\<close>
interpretation KDP: CanonicalLogicP
  "KDP :: 'a Schema" "\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho>"
  by unfold_locales (rule KD_sound canon_KD canon_KD_on | assumption | rule TrueI)+

text\<open>KD4: transitive frames serial within the admitted worlds.\<close>
interpretation KD4P: CanonicalLogicP
  "KD4P :: 'a Schema" "\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>"
  by unfold_locales (rule KD4_sound canon_KD4 canon_KD4_on | assumption | rule TrueI)+

text\<open>KD5: Euclidean frames serial within the admitted worlds.\<close>
interpretation KD5P: CanonicalLogicP
  "KD5P :: 'a Schema" "\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>"
  by unfold_locales (rule KD5_sound canon_KD5 canon_KD5_on | assumption | rule TrueI)+

text\<open>KD45, the logic of belief: transitive Euclidean frames serial within the admitted worlds.\<close>
interpretation KD45P: CanonicalLogicP
  "KD45P :: 'a Schema"
  "\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>"
  by unfold_locales (rule KD45_sound canon_KD45 canon_KD45_on | assumption | rule TrueI)+

text\<open>KDB: symmetric frames serial within the admitted worlds.\<close>
interpretation KDBP: CanonicalLogicP
  "KDBP :: 'a Schema" "\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>"
  by unfold_locales (rule KDB_sound canon_KDB canon_KDB_on | assumption | rule TrueI)+

text\<open>Relative seriality on the full universe, next to a further condition.\<close>

lemma serialOn_full_and_iff: "(SerialOn fullUniverse \<rho> \<and> P) \<longleftrightarrow> (Serial \<rho> \<and> P)"
  by (simp add: serialOn_full_iff)

subsection\<open>Weak completeness\<close>

text\<open>Weak completeness of the eight logics, each one application of \<open>complete\<close> to the bundle of
the logic concerned.\<close>

theorem K5_complete: assumes h: "ValidOnClass (Euclidean :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a
    PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> \<phi>"
  by (rule K5P.complete) (rule iffD1[OF validOnClass_iff_validOnFrames h])

theorem K45_complete: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Transitive \<rho> \<and> Euclidean \<rho>)
    (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> \<phi>"
  by (rule K45P.complete) (rule iffD1[OF validOnClass_iff_validOnFrames h])

text\<open>KB5 is complete for the symmetric transitive frames: the canonical relation is symmetric and
Euclidean, hence transitive.\<close>

theorem KB5_complete: assumes h: "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>)
    (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> \<phi>"
  by (rule KB5P.complete) (rule iffD1[OF validOnClass_iff_validOnFrames h])

theorem KD_complete: assumes h: "ValidOnFrames (SerialOn :: ('a Canon) FrameClass) (\<phi> :: 'a PMLP)"
    shows "\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<phi>"
  by (rule KDP.complete[OF h])

theorem KD4_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
    Transitive \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> \<phi>"
  by (rule KD4P.complete[OF h])

theorem KD5_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
    Euclidean \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> \<phi>"
  by (rule KD5P.complete[OF h])

theorem KD45_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
    Transitive \<rho> \<and> Euclidean \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> \<phi>"
  by (rule KD45P.complete[OF h])

theorem KDB_complete: assumes h: "ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
    Symmetric \<rho>) (\<phi> :: 'a PMLP)" shows "\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> \<phi>"
  by (rule KDBP.complete[OF h])

subsection\<open>Soundness and completeness combined\<close>

text\<open>Each logic proves \<open>\<phi>\<close> exactly when \<open>\<phi>\<close> is valid on its frame class; the Lean right-hand
sides quantify over all world types.\<close>

theorem K5_iff:
  "(\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (Euclidean :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  unfolding K5P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

theorem K45_iff:
  "(\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Transitive \<rho> \<and> Euclidean \<rho>) \<phi>"
  unfolding K45P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

theorem KB5_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  unfolding KB5P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

theorem KD_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (SerialOn :: ('a Canon) FrameClass) \<phi>"
  by (rule KDP.iff)

theorem KD4_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule KD4P.iff)

theorem KD5_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule KD5P.iff)

theorem KD45_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames
           (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule KD45P.iff)

theorem KDB_iff:
  "(\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> ValidOnFrames (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>) \<phi>"
  by (rule KDBP.iff)

text\<open>KB5 and KB4 have the same theorems: both are sound and complete for the symmetric transitive
frames.\<close>

theorem KB5_iff_KB4: "(\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>)"
  by (rule iff_of_frames[OF KB5P.CanonicalLogicP_axioms KB4P.CanonicalLogicP_axioms]) simp

subsection\<open>The thirty-two unions of the five schemata\<close>

text\<open>The 32 unions of the five schema sets define the fifteen logics of the cube. Seventeen unions
are the presentations named above, and \<open>KT_iff_KT_union_KD\<close> shows that \<open>SchemaT \<squnion>\<^sup>p SchemaD\<close>
presents KT.
The remaining fourteen unions are shown here to present one of the fifteen, each by
\<open>iff_of_axioms\<close>: every axiom of either presentation is a theorem of the other. The schema-level
facts this needs are that D is a theorem wherever T is (\<open>D_thm\<close>, from \<open>KT_D\<close>), that B and 4 are
theorems wherever T and 5 are (\<open>B_thm_T5\<close>, \<open>Four_thm_T5\<close>, from \<open>S5_iff_KTB4\<close>), that 5 is a theorem
wherever B and 4 are and 4 wherever B and 5 are (\<open>Five_thm_B4\<close>, \<open>Four_thm_B5\<close>, from
\<open>KB5_iff_KB4\<close>), and that T is a theorem wherever D, B and 4 are (\<open>T_thm_DB4\<close>), by a Hilbert
derivation: \<open>\<phi> \<supset> \<box>\<diamond>\<phi>\<close> by B, \<open>\<box>\<diamond>\<phi> \<supset> \<diamond>\<diamond>\<phi>\<close> by D and \<open>\<diamond>\<diamond>\<phi> \<supset> \<diamond>\<phi>\<close> by 4 give \<open>\<phi> \<supset> \<diamond>\<phi>\<close>, and
T is its contrapositive at \<open>\<not>\<phi>\<close>. The premises of these lemmas are theorem-level, so that they
chain: in KDB5 the 4 instances are theorems by \<open>Four_thm_B5\<close> and T then follows by \<open>T_thm_DB4\<close>. The
counterparts of the theorems of the same names in \<open>PML.Cube\<close>.\<close>

lemma iff_of_axioms:
  assumes h1: "\<And>\<chi>. Ax \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax'\<^esub> \<chi>" and h2: "\<And>\<chi>. Ax' \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
  shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>Ax'\<^esub> \<phi>)"
  using weaken_axioms[OF _ h1] weaken_axioms[OF _ h2] by blast

lemma thm_of_sub: "\<forall>\<chi>. S \<chi> \<longrightarrow> Ax \<chi> \<Longrightarrow> \<forall>\<chi>. S \<chi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>" by (simp add: ax)

lemma D_thm: assumes "SchemaD \<chi>" and hT: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
  by (metis KDP_def KTP_def KT_of_KD assms(1) ax hT weaken_axioms)

lemma B_thm_T5:
  assumes "SchemaB \<chi>" and hT: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
    and h5: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
  shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
proof -
  have "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<chi>" by (rule ax) (simp add: KTB4P_def assms(1))
  then have "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>" using S5_iff_KTB4 by blast
  then show ?thesis by (rule weaken_axioms) (auto simp: S5P_def hT h5)
qed

lemma Four_thm_T5:
  assumes "SchemaFour \<chi>" and hT: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
    and h5: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
  shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
proof -
  have "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<chi>" by (rule ax) (simp add: KTB4P_def assms(1))
  then have "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>" using S5_iff_KTB4 by blast
  then show ?thesis by (rule weaken_axioms) (auto simp: S5P_def hT h5)
qed

lemma Five_thm_B4:
  assumes "SchemaFive \<chi>" and hB: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
    and h4: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
  shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
proof -
  have "\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> \<chi>" by (rule ax) (simp add: KB5P_def assms(1))
  then have "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<chi>" using KB5_iff_KB4 by blast
  then show ?thesis by (rule weaken_axioms) (auto simp: KB4P_def hB h4)
qed

lemma Four_thm_B5:
  assumes "SchemaFour \<chi>" and hB: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
    and h5: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
  shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
proof -
  have "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<chi>" by (rule ax) (simp add: KB4P_def assms(1))
  then have "\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> \<chi>" using KB5_iff_KB4 by blast
  then show ?thesis by (rule weaken_axioms) (auto simp: KB5P_def hB h5)
qed

lemma T_thm_DB4:
  assumes "SchemaT \<chi>" and hD: "\<forall>\<psi>. SchemaD \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
    and hB: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>" and h4: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi>"
  shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi>"
proof -
  have dia: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi> \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<psi>" for \<psi> :: "'a PMLP"
  proof -
    have four: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>))))"
      using h4 SchemaFour_intro by (meson imp_trans box_mono dni)
    then have dd: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<diamond>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<psi>"
      unfolding DiaP_def by (meson DerivP.mp contrapos)
    show ?thesis using hB hD SchemaB_intro SchemaD_intro dd by (meson imp_trans)
  qed
  obtain \<phi> where e: "\<chi> = \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>" using assms(1) unfolding SchemaT_def by blast
  have "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)))) \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)"
    using dia[of "\<not>\<^sup>d\<^sup>p \<phi>", unfolded DiaP_def] by (meson DerivP.mp contrapos)
  then show ?thesis unfolding e by (meson imp_trans box_mono dni dne)
qed

theorem KDTB_iff_KTB: "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>)"
  by (smt (verit, del_insts) D_thm KTBP_def SchemaUnion_apply ax iff_of_axioms)

theorem KDT4_iff_S4: "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaFour\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) D_thm S4P_def SchemaUnion_apply ax iff_of_axioms)

theorem KDT5_iff_S5: "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) D_thm S5P_def SchemaUnion_apply ax iff_of_axioms)

theorem KDB4_iff_S5: "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) B_thm_T5 D_thm Five_thm_B4 Four_thm_T5 S5P_def SchemaUnion_apply
      T_thm_DB4 ax iff_of_axioms)

theorem KDB5_iff_S5: "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, del_insts) B_thm_T5 D_thm Four_thm_B5 S5P_def SchemaUnion_apply T_thm_DB4 ax
      iff_of_axioms)

theorem KTB5_iff_S5: "(\<turnstile>\<^sup>p\<^bsub>SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) KTB4P_def S5P_def S5_iff_KTB4 SchemaUnion_apply ax weaken_axioms)

theorem KT45_iff_S5: "(\<turnstile>\<^sup>p\<^bsub>SchemaT \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) Four_thm_T5 S5P_def SchemaUnion_apply ax iff_of_axioms)

theorem KB45_iff_KB4: "(\<turnstile>\<^sup>p\<^bsub>SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>)"
proof (rule iff_of_axioms)
  fix \<chi> :: "'a PMLP"
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: KB4P_def)
  have Four: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: KB4P_def)
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<psi>"
    using Five_thm_B4[OF _ B Four] by blast
  show "(SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive) \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<chi>"
    by (auto intro: B[rule_format] Four[rule_format] Five[rule_format])
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have Four: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  show "KB4P \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<chi>"
    by (auto simp: KB4P_def intro: B[rule_format] Four[rule_format])
qed

theorem KDTB4_iff_S5:
  "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
proof (rule iff_of_axioms)
  fix \<chi> :: "'a PMLP"
  have T: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: S5P_def)
  have D: "\<forall>\<psi>. SchemaD \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using D_thm[OF _ T] by blast
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: S5P_def)
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using B_thm_T5[OF _ T Five] by blast
  have Four: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using Four_thm_T5[OF _ T Five] by blast
  show "(SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour) \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>"
    by (auto intro: D[rule_format] T[rule_format] B[rule_format] Four[rule_format])
  have T: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have Four: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> \<psi>"
    using Five_thm_B4[OF _ B Four] by blast
  show "S5P \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour\<^esub> \<chi>"
    by (auto simp: S5P_def intro: T[rule_format] Five[rule_format])
qed

theorem KDTB5_iff_S5:
  "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
proof (rule iff_of_axioms)
  fix \<chi> :: "'a PMLP"
  have T: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: S5P_def)
  have D: "\<forall>\<psi>. SchemaD \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using D_thm[OF _ T] by blast
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: S5P_def)
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using B_thm_T5[OF _ T Five] by blast
  show "(SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive) \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>"
    by (auto intro: D[rule_format] T[rule_format] B[rule_format] Five[rule_format])
  have T: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  show "S5P \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFive\<^esub> \<chi>"
    by (auto simp: S5P_def intro: T[rule_format] Five[rule_format])
qed

theorem KDT45_iff_S5:
  "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) Four_thm_T5 KDT5_iff_S5 SchemaUnion_apply ax iff_of_axioms)

theorem KDB45_iff_S5:
  "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
proof (rule iff_of_axioms)
  fix \<chi> :: "'a PMLP"
  have T: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: S5P_def)
  have D: "\<forall>\<psi>. SchemaD \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using D_thm[OF _ T] by blast
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    by (intro thm_of_sub; simp add: S5P_def)
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using B_thm_T5[OF _ T Five] by blast
  have Four: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<psi>"
    using Four_thm_T5[OF _ T Five] by blast
  show "(SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive) \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<chi>"
    by (auto intro: D[rule_format] B[rule_format] Four[rule_format] Five[rule_format])
  have D: "\<forall>\<psi>. SchemaD \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have B: "\<forall>\<psi>. SchemaB \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have Four: "\<forall>\<psi>. SchemaFour \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  have T: "\<forall>\<psi>. SchemaT \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    using T_thm_DB4[OF _ D B Four] by blast
  have Five: "\<forall>\<psi>. SchemaFive \<psi> \<longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<psi>"
    by (intro thm_of_sub; simp)
  show "S5P \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> \<chi>"
    by (auto simp: S5P_def intro: T[rule_format] Five[rule_format])
qed

theorem KTB45_iff_S5:
  "(\<turnstile>\<^sup>p\<^bsub>SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, del_insts) KTB4P_def S5P_def S5_iff_KTB4 ax deriv_iff_deriv_union weaken_axioms)

theorem KDTB45_iff_S5:
  "(\<turnstile>\<^sup>p\<^bsub>SchemaD \<squnion>\<^sup>p SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour \<squnion>\<^sup>p SchemaFive\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>)"
  by (smt (verit, ccfv_threshold) KDTB4_iff_S5 S5P_def SchemaUnion_apply ax weaken_axioms)


subsection\<open>Strong completeness for global consequence\<close>

text\<open>Strong completeness for global consequence, one application of \<open>strong_complete\<close> to the
bundle of each logic.\<close>

theorem K5_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Euclidean \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>K5P\<^esub> \<phi>"
  by (rule K5P.strong_complete) (rule h)

theorem K45_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>K45P\<^esub> \<phi>"
  by (rule K45P.strong_complete) (rule h)

theorem KB5_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Symmetric \<rho> \<and> Transitive \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> \<phi>"
  by (rule KB5P.strong_complete) (rule h)

theorem KD_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. SerialOn W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KDP\<^esub> \<phi>"
  by (rule KDP.strong_complete) (rule h)

theorem KD4_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. SerialOn W \<rho> \<and> Transitive \<rho>
    \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> \<phi>"
  by (rule KD4P.strong_complete) (rule h)

theorem KD5_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. SerialOn W \<rho> \<and> Euclidean \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> \<phi>"
  by (rule KD5P.strong_complete) (rule h)

theorem KD45_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. SerialOn W \<rho> \<and> Transitive \<rho>
    \<and> Euclidean \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma>
    \<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> \<phi>"
  by (rule KD45P.strong_complete) (rule h)

theorem KDB_strong_complete: assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. SerialOn W \<rho> \<and> Symmetric \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> \<phi>"
  by (rule KDBP.strong_complete) (rule h)

subsection\<open>Soundness and completeness with respect to the shallow embeddings\<close>

text\<open>For the logics containing D the maximal shallow embedding, which carries the universe, is
characterized by the class of bounded frames; the minimal shallow embedding, which has the full
universe, by the serial relations.\<close>

theorem K5_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. Euclidean \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule K5P.iff_maxValid)

theorem K5_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>. Euclidean \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule K5P.iff_minValid)

theorem K45_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Transitive \<rho> \<and> Euclidean \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule K45P.iff_maxValid)

theorem K45_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Transitive \<rho> \<and> Euclidean \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule K45P.iff_minValid)

theorem KB5_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Symmetric \<rho> \<and> Transitive \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KB5P.iff_maxValid)

theorem KB5_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Symmetric \<rho> \<and> Transitive \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KB5P.iff_minValid)

theorem KD_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. SerialOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KDP.iff_maxValid)

theorem KD_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>. Serial \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KDP.iff_minValid_of_full) (rule serialOn_full_iff)

theorem KD4_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            SerialOn W \<rho> \<and> Transitive \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KD4P.iff_maxValid)

theorem KD4_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Serial \<rho> \<and> Transitive \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KD4P.iff_minValid_of_full) (rule serialOn_full_and_iff)

theorem KD5_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            SerialOn W \<rho> \<and> Euclidean \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KD5P.iff_maxValid)

theorem KD5_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Serial \<rho> \<and> Euclidean \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KD5P.iff_minValid_of_full) (rule serialOn_full_and_iff)

theorem KD45_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KD45P.iff_maxValid)

theorem KD45_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Serial \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KD45P.iff_minValid_of_full) (rule serialOn_full_and_iff)

theorem KDB_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            SerialOn W \<rho> \<and> Symmetric \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KDBP.iff_maxValid)

theorem KDB_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Serial \<rho> \<and> Symmetric \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KDBP.iff_minValid_of_full) (rule serialOn_full_and_iff)

end
