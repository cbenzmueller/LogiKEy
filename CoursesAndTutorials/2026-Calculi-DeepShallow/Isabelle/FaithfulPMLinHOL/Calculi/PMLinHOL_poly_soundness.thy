(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Soundness of the deep Hilbert calculi\label{sec:poly_soundness}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Soundness.lean\<close>. It relates the calculi
of \<open>PMLinHOL_poly_calculi\<close> to the Kripke semantics of \<open>PMLinHOL_poly_deep\<close>.

The central semantic notion is global truth in a bounded model: a formula is globally true when it
holds at every admitted world. Necessitation preserves global truth but not truth at a single
world, which is why the soundness induction is carried out for global truth and why hypotheses are
read as global assumptions.

The main theorem, \<open>soundness_on\<close>, is parametric in a class \<open>C\<close> of bounded frames and in a proof
that every chosen schema instance is valid on \<open>C\<close>. The version for a class of relations,
\<open>soundness\<close>, is its special case; the distinction is needed because the box of the embeddings
quantifies over the admitted worlds only, so that a condition on the relation alone does not
suffice for the schema D.

The frame vocabulary is that of \<open>PMLinHOL_poly_semantics\<close>, which is Lean's --- \<open>Reflexive\<close>,
\<open>Symmetric\<close>, \<open>Transitive\<close> and \<open>Euclidean\<close> --- so nothing here has to be related to the library
predicates \<open>reflp\<close>, \<open>symp\<close>, \<open>transp\<close> and \<open>equivp\<close>. The three implications between frame conditions
that \<open>PML/Soundness.lean\<close> proves are proved here as well, under its names.

\<^bold>\<open>Names.\<close> Those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>:
\<open>GlobalTrueP\<close>, \<open>SchemaSoundP\<close> and \<open>SchemaSoundOnP\<close> carry it, while \<open>ValidOnClass\<close>,
\<open>ValidOnFrames\<close>, \<open>FrameClass\<close> and \<open>EquivalenceFrame\<close> do not.

Following \<open>PMLinHOL_poly_semantics\<close>, a frame condition is handed to the automatic tools as a
destruction rule --- \<open>dest: ReflexiveD\<close> and its companions --- rather than as a simplification rule,
which keeps it out of the simplifier's rewrite set; with that one precaution the schema instances
and the soundness of the individual logics are discharged by \<open>auto\<close> and \<open>blast\<close>.\<close>

theory PMLinHOL_poly_soundness
  imports PMLinHOL_poly_calculi
begin

subsection\<open>Global truth and validity on a frame class\<close>

text\<open>Global truth of a formula in one bounded model; the counterpart of
\<open>PML.Deep.Soundness.GlobalTrue\<close>.\<close>

definition GlobalTrueP :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  where "GlobalTrueP W \<rho> \<nu> \<phi> \<equiv> \<forall>w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

text\<open>Validity of a formula on every model whose accessibility relation lies in the frame class
\<open>C\<close>; the counterpart of \<open>PML.Deep.Soundness.ValidOnClass\<close>. In Lean the world type is an explicit
argument; here it is determined by the type of \<open>C\<close>.\<close>

definition ValidOnClass :: "('w Relation \<Rightarrow> bool) \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  where "ValidOnClass C \<phi> \<equiv> \<forall>W \<rho> \<nu> w. C \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

text\<open>Validity on all frames is validity on the trivial class.\<close>
lemma valid_iff_validOnClass_true:
  "(\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> \<phi>) \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::'w Relation. True) \<phi>"
  by (auto simp: ValidP_def ValidOnClass_def)

text\<open>A schema is sound for a frame class when each of its instances is valid on that class; the
counterpart of \<open>PML.Deep.Soundness.SchemaSound\<close>.\<close>

definition SchemaSoundP :: "('w Relation \<Rightarrow> bool) \<Rightarrow> 'a Schema \<Rightarrow> bool"
  where "SchemaSoundP C Ax \<equiv> \<forall>\<chi>. Ax \<chi> \<longrightarrow> ValidOnClass C \<chi>"

lemma SchemaSoundP_union:
  "SchemaSoundP C S1 \<Longrightarrow> SchemaSoundP C S2 \<Longrightarrow> SchemaSoundP C (S1 \<squnion>\<^sup>p S2)"
  by (auto simp: SchemaSoundP_def)

lemma SchemaSoundP_none: "SchemaSoundP C (SchemaNone :: 'a Schema)"
  by (simp add: SchemaSoundP_def)

text\<open>Soundness may be transferred along inclusions of frame classes.\<close>
lemma SchemaSoundP_mono: assumes "SchemaSoundP C Ax" and "\<And>\<rho>. C' \<rho> \<Longrightarrow> C \<rho>" shows "SchemaSoundP C' Ax"
  using assms by (auto simp: SchemaSoundP_def ValidOnClass_def)

subsection\<open>Classes of bounded frames\<close>

text\<open>The classes above constrain the accessibility relation only. Under the bounded quantification
of the embeddings, where \<open>\<box>\<close> ranges over the admitted worlds \<open>W\<close>, this is not enough for the
schema D: a world may have \<open>\<rho>\<close>-successors none of which is admitted, and then \<open>\<box>\<phi> \<supset> \<diamond>\<phi>\<close> fails even
on a serial relation. The following generalization lets a class constrain the universe and the
relation together; \<open>ValidOnClass\<close> is the special case of a class that ignores the universe.\<close>

type_synonym 'w FrameClass = "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> bool"

text\<open>Validity on every model whose bounded frame lies in \<open>C\<close>; the counterpart of
\<open>PML.Deep.Soundness.ValidOnFrames\<close>.\<close>

definition ValidOnFrames :: "'w FrameClass \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  where "ValidOnFrames C \<phi> \<equiv> \<forall>W \<rho> \<nu> w. C W \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

text\<open>A relation class is a frame class that ignores the universe.\<close>
lemma validOnClass_iff_validOnFrames: "ValidOnClass C \<phi> \<longleftrightarrow> ValidOnFrames (\<lambda>W \<rho>. C \<rho>) \<phi>"
  by (simp add: ValidOnClass_def ValidOnFrames_def)

text\<open>A schema is sound for a class of bounded frames when each of its instances is valid on that
class; the counterpart of \<open>PML.Deep.Soundness.SchemaSoundOn\<close>.\<close>

definition SchemaSoundOnP :: "'w FrameClass \<Rightarrow> 'a Schema \<Rightarrow> bool"
  where "SchemaSoundOnP C Ax \<equiv> \<forall>\<chi>. Ax \<chi> \<longrightarrow> ValidOnFrames C \<chi>"

lemma SchemaSoundOnP_union:
  "SchemaSoundOnP C S1 \<Longrightarrow> SchemaSoundOnP C S2 \<Longrightarrow> SchemaSoundOnP C (S1 \<squnion>\<^sup>p S2)"
  by (auto simp: SchemaSoundOnP_def)

lemma SchemaSoundOnP_mono: assumes "SchemaSoundOnP C Ax" and "\<And>W \<rho>. C' W \<rho> \<Longrightarrow> C W \<rho>" shows
    "SchemaSoundOnP C' Ax"
  using assms by (auto simp: SchemaSoundOnP_def ValidOnFrames_def)

text\<open>Soundness for a relation class is soundness for the corresponding class of bounded frames.\<close>
lemma SchemaSoundP_toFrames: "SchemaSoundP C Ax \<Longrightarrow> SchemaSoundOnP (\<lambda>W \<rho>. C \<rho>) Ax"
  by (simp add: SchemaSoundP_def SchemaSoundOnP_def validOnClass_iff_validOnFrames)

subsection\<open>The main soundness theorem\<close>

text\<open>Soundness for global consequence over a class of bounded frames: if every chosen schema is
valid on the class, then every derivation from global hypotheses \<open>\<Gamma>\<close> yields a formula that is
globally true in each model over the class in which all members of \<open>\<Gamma>\<close> are globally true.\<close>

theorem soundness_on: assumes "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundOnP C Ax" and "C W \<rho>" and "\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>" shows "GlobalTrueP W \<rho> \<nu> \<phi>"
  using assms
proof (induction rule: DerivP.induct)
  case (ax \<phi>) then show ?case
    by (auto simp: SchemaSoundOnP_def ValidOnFrames_def GlobalTrueP_def)
next
  case (nec \<phi>) then show ?case by (auto simp: GlobalTrueP_def)
qed (auto simp: GlobalTrueP_def)

text\<open>Soundness for theorems: a formula derivable without hypotheses is valid on the frame class.\<close>
theorem soundness_theorem_on: assumes "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundOnP C Ax" shows "ValidOnFrames C
    \<phi>"
  unfolding ValidOnFrames_def
  using soundness_on[OF assms] by (auto simp: GlobalTrueP_def HypsNone_def)

text\<open>Contrapositive form: a formula that fails somewhere on the frame class is not derivable.\<close>
theorem not_deriv_of_counterexample_on: assumes "SchemaSoundOnP C Ax" and "C W \<rho>" and "W w" and "\<not>
    \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>" shows "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>)"
  using assms soundness_theorem_on[OF _ assms(1)] by (auto simp: ValidOnFrames_def)

text\<open>Soundness for global consequence over a class of relations.\<close>
theorem soundness: assumes "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundP C Ax" and "C \<rho>" and "\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow>
    GlobalTrueP W \<rho> \<nu> \<gamma>" shows "GlobalTrueP W \<rho> \<nu> \<phi>"
  using assms by (blast intro: soundness_on SchemaSoundP_toFrames)

text\<open>Soundness for theorems.\<close>
theorem soundness_theorem: assumes "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "SchemaSoundP C Ax" shows "ValidOnClass C \<phi>"
  using soundness_theorem_on[OF assms(1) SchemaSoundP_toFrames[OF assms(2)]]
  by (simp add: validOnClass_iff_validOnFrames)

text\<open>Contrapositive form for a class of relations.\<close>
theorem not_deriv_of_counterexample: assumes "SchemaSoundP C Ax" and "C \<rho>" and "W w" and "\<not>
    \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>" shows "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>)"
  using assms soundness_theorem[OF _ assms(1)] by (auto simp: ValidOnClass_def)

subsection\<open>Soundness of the individual schemata\<close>

text\<open>Soundness of T, B, 4 and 5 on the reflexive, symmetric, transitive and Euclidean frames: one
lemma per schema, each discharging the instance by \<open>auto\<close> with its frame condition supplied as a
destruction rule. The T and the B instance are checked at an \<^emph>\<open>admitted\<close> world, and have to be:
without \<open>W w\<close> the T instance fails on the empty universe, where \<open>\<box>\<phi>\<close> is vacuously true and \<open>\<phi>\<close>
need not be, and the B instance fails at a world outside \<open>W\<close> whose only admitted successor does
not satisfy \<open>\<phi>\<close>. The 4 and the 5 instance hold at \<^emph>\<open>every\<close> world of the type, because each is a
conditional whose antecedent and consequent both quantify over admitted worlds only.\<close>

lemma T_sound: "SchemaSoundP (Reflexive :: 'w Relation \<Rightarrow> bool) (SchemaT :: 'a Schema)"
  by (smt (verit, best) ReflexiveD SchemaSoundP_def SchemaT_def ValidOnClass_def evalP.simps(3,4))

lemma B_sound: "SchemaSoundP (Symmetric :: 'w Relation \<Rightarrow> bool) (SchemaB :: 'a Schema)"
  by (smt (verit, best) SchemaB_def SchemaSoundP_def SymmetricD ValidOnClass_def evalP.simps(3,4)
      evalP_DiaP)

lemma Four_sound: "SchemaSoundP (Transitive :: 'w Relation \<Rightarrow> bool) (SchemaFour :: 'a Schema)"
  by (smt (verit, del_insts) SchemaFour_def SchemaSoundP_def TransitiveD ValidOnClass_def
      evalP.simps(3,4))

lemma Five_sound: "SchemaSoundP (Euclidean :: 'w Relation \<Rightarrow> bool) (SchemaFive :: 'a Schema)"
  by (smt (verit, del_insts) Euclidean_def SchemaFive_def SchemaSoundP_def ValidOnClass_def
      evalP.simps(3,4) evalP_DiaP)

subsection\<open>Frame classes of the modal cube\<close>

text\<open>Reflexive, symmetric and transitive frames, the S5 frames; the counterpart of
\<open>PML.Deep.Soundness.EquivalenceFrame\<close>.\<close>

definition EquivalenceFrame :: "'w Relation \<Rightarrow> bool"
  where "EquivalenceFrame \<rho> \<equiv> Reflexive \<rho> \<and> Symmetric \<rho> \<and> Transitive \<rho>"

text\<open>The three implications between frame conditions that \<open>PML/Soundness.lean\<close> proves, under its
names: symmetric transitive frames are Euclidean, and reflexive Euclidean frames are symmetric and
transitive. As in \<open>PMLinHOL_poly_semantics\<close> the conditions are unfolded before the search.\<close>

lemma euclidean_of_symmetric_transitive: assumes "Symmetric \<rho>" and "Transitive \<rho>" shows "Euclidean
    \<rho>"
  using assms unfolding Symmetric_def Transitive_def Euclidean_def by blast

lemma symmetric_of_reflexive_euclidean: assumes "Reflexive \<rho>" and "Euclidean \<rho>" shows "Symmetric \<rho>"
  using assms unfolding Reflexive_def Euclidean_def Symmetric_def by blast

lemma transitive_of_reflexive_euclidean: assumes "Reflexive \<rho>" and "Euclidean \<rho>" shows "Transitive
    \<rho>"
  using assms unfolding Reflexive_def Euclidean_def Transitive_def by blast

text\<open>The S5 frames are exactly the reflexive Euclidean frames.\<close>
lemma equivalenceFrame_iff_reflexive_euclidean:
  "EquivalenceFrame \<rho> \<longleftrightarrow> (Reflexive \<rho> \<and> Euclidean \<rho>)"
  by (metis EquivalenceFrame_def euclidean_of_symmetric_transitive
      symmetric_of_reflexive_euclidean transitive_of_reflexive_euclidean)

subsection\<open>Soundness of the logics\<close>

lemma K_sound: "SchemaSoundP (\<lambda>\<rho>::'w Relation. True) (KP :: 'a Schema)"
  unfolding KP_def by (rule SchemaSoundP_none)

lemma KT_sound: "SchemaSoundP Reflexive (KTP :: 'a Schema)"
  unfolding KTP_def by (rule T_sound)

lemma KB_sound: "SchemaSoundP Symmetric (KBP :: 'a Schema)"
  unfolding KBP_def by (rule B_sound)

lemma K4_sound: "SchemaSoundP Transitive (K4P :: 'a Schema)"
  unfolding K4P_def by (rule Four_sound)

lemma KTB_sound: "SchemaSoundP (\<lambda>\<rho>. Reflexive \<rho> \<and> Symmetric \<rho>) (KTBP :: 'a Schema)"
  unfolding KTBP_def
  by (blast intro: SchemaSoundP_union SchemaSoundP_mono[OF T_sound]
      SchemaSoundP_mono[OF B_sound])

lemma KB4_sound: "SchemaSoundP (\<lambda>\<rho>. Symmetric \<rho> \<and> Transitive \<rho>) (KB4P :: 'a Schema)"
  unfolding KB4P_def
  by (blast intro: SchemaSoundP_union SchemaSoundP_mono[OF B_sound]
      SchemaSoundP_mono[OF Four_sound])

lemma S4_sound: "SchemaSoundP (\<lambda>\<rho>. Reflexive \<rho> \<and> Transitive \<rho>) (S4P :: 'a Schema)"
  unfolding S4P_def
  by (blast intro: SchemaSoundP_union SchemaSoundP_mono[OF T_sound]
      SchemaSoundP_mono[OF Four_sound])

lemma S5_sound: "SchemaSoundP EquivalenceFrame (S5P :: 'a Schema)"
  unfolding S5P_def
  by (blast intro: SchemaSoundP_union SchemaSoundP_mono[OF T_sound]
      SchemaSoundP_mono[OF Five_sound]
      dest: equivalenceFrame_iff_reflexive_euclidean[THEN iffD1])

text\<open>The alternative presentation of S5 is sound for the same frame class.\<close>
lemma KTB4_sound: "SchemaSoundP EquivalenceFrame (KTB4P :: 'a Schema)"
  unfolding KTB4P_def
  by (blast intro: SchemaSoundP_union SchemaSoundP_mono[OF T_sound]
      SchemaSoundP_mono[OF B_sound] SchemaSoundP_mono[OF Four_sound]
      dest: EquivalenceFrame_def[THEN meta_eq_to_obj_eq, THEN iffD1])

subsection\<open>Theorem-level corollaries\<close>

lemma K_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>" shows "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> \<phi>"
  using soundness_theorem[OF assms K_sound] by (simp add: valid_iff_validOnClass_true)

lemma KT_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>" shows "ValidOnClass (Reflexive :: 'w Relation \<Rightarrow> bool) \<phi>"
  by (rule soundness_theorem[OF assms KT_sound])

lemma KB_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<phi>" shows "ValidOnClass (Symmetric :: 'w Relation \<Rightarrow> bool) \<phi>"
  by (rule soundness_theorem[OF assms KB_sound])

lemma K4_valid: assumes "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>" shows "ValidOnClass (Transitive :: 'w Relation \<Rightarrow> bool) \<phi>"
  by (rule soundness_theorem[OF assms K4_sound])

lemma KTB_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>" shows "ValidOnClass (\<lambda>\<rho>::'w Relation. Reflexive \<rho> \<and> Symmetric
    \<rho>) \<phi>"
  by (rule soundness_theorem[OF assms KTB_sound])

lemma KB4_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>" shows "ValidOnClass (\<lambda>\<rho>::'w Relation. Symmetric \<rho> \<and>
    Transitive \<rho>) \<phi>"
  by (rule soundness_theorem[OF assms KB4_sound])

lemma S4_valid: assumes "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>" shows "ValidOnClass (\<lambda>\<rho>::'w Relation. Reflexive \<rho> \<and> Transitive
    \<rho>) \<phi>"
  by (rule soundness_theorem[OF assms S4_sound])

lemma S5_valid: assumes "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>" shows "ValidOnClass (EquivalenceFrame :: 'w Relation \<Rightarrow> bool) \<phi>"
  by (rule soundness_theorem[OF assms S5_sound])

lemma KTB4_valid: assumes "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi>" shows "ValidOnClass (EquivalenceFrame :: 'w Relation \<Rightarrow>
    bool) \<phi>"
  by (rule soundness_theorem[OF assms KTB4_sound])

end
