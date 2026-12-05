(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: countermodels and non-derivability\label{sec:poly_calculi_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Calculus.lean\<close> together with the
modules it rests on that have no Isabelle home of their own: \<open>PML/Tests/Kripke.lean\<close>,
\<open>PML/Tests/Correspondence.lean\<close>, \<open>PML/Tests/FormulaSuite.lean\<close>, \<open>PML/Tests/Loeb.lean\<close>,
\<open>PML/Tests/SemanticBridge.lean\<close> and \<open>PML/Tests/Joint.lean\<close>. The finite carriers, frames and
valuations of \<open>PML/Tests/Countermodels.lean\<close> are \<^emph>\<open>not\<close> declared here: as in Lean, they are
shared, and the Isabelle theory that holds them is \<open>PMLinHOL_poly_countermodels\<close>, which this
theory imports. So are the single atom \<open>p\<close>, the valuation \<open>onlyA3\<close> and the proper-sublogic
predicates, which Lean declares in \<open>PML/Tests/Calculus.lean\<close> for the later test modules to reuse
and which the sibling test theories of this one therefore have to be able to reach.

Soundness turns every finite countermodel into a non-derivability theorem. The theory collects:

  \<^item> the predicate-level modal operators and the ten test formulas F1\<open>\<dots>\<close>F10 of the CADE suite,
    with the frame conditions that validate them and the finite frames that refute them;
  \<^item> the correspondence facts: a frame is reflexive exactly when it validates T, symmetric exactly
    when it validates B, and transitive exactly when it validates 4, in the predicate-level form
    and in each of the three embeddings;
  \<^item> the frame characterisation of Löb's axiom, converse well-foundedness together with
    transitivity;
  \<^item> the joint deep, maximal-shallow and minimal-shallow statements of the source theory
    \<open>PMLinHOL_joint_tests\<close>, including the refutation of its global schemata;
  \<^item> non-derivability of each characteristic schema in the logics that lack it, strictness of the
    inclusions in the modal cube, and the failure of the deduction theorem.

In the AFP theories the corresponding negative experiments are carried out with a model finder and
left unproved; here every one of them is a theorem.

\<^bold>\<open>Own carriers instead of the entry's opaque signature.\<close> The AFP entry declares the world type \<open>\<w>\<close>
and the atom type \<open>\<S>\<close> by \<^theory_text>\<open>typedecl\<close>, together with two constants \<open>p\<close> and \<open>q\<close> of \<open>\<S>\<close> that are not
asserted to be distinct; nothing in the entry provides two distinct worlds of \<open>\<w>\<close> or two distinct
atoms of \<open>\<S>\<close>. Here the carriers are the datatypes \<open>One\<close>, \<open>Two\<close>, \<open>Three\<close> and \<open>Four\<close> of
\<open>PMLinHOL_poly_countermodels\<close> and the atom types are \<open>unit\<close> and \<open>bool\<close>, so distinctness of worlds
and of atoms is a theorem; Lean likewise declares its carriers as inductive types and uses \<open>Unit\<close>
and \<open>Bool\<close> as atom types. Consequently every statement that needs two distinct atoms is
\<^emph>\<open>unconditional\<close> here, where over
the entry's signature it would have to carry a distinctness hypothesis; \<open>not_AxBs\<close>, \<open>not_Ax4s\<close>,
\<open>not_AxBd\<close> and \<open>not_Ax4d\<close> still take two distinct worlds \<open>a \<noteq> b\<close> of an arbitrary world type as a
hypothesis. The statements concerned are their instances \<open>not_KBd\<close>, \<open>not_K4d\<close>, \<open>not_S5d\<close>,
\<open>not_S5s\<close> and \<open>not_F3d\<close>, the two-world
countermodels \<open>boxDiamond_to_diamondBox_fails_in_S5\<close>, \<open>diamond_to_diamondDiamond_fails_in_K4\<close> and
\<open>diamond_to_diamondDiamond_fails_in_KB\<close>, and the genuine two-atom instance \<open>F6_not_in_S4P\<close>.

\<^bold>\<open>Names.\<close> The names are Lean's, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>.
Four further conventions settle the cases in which Lean distinguishes by namespace what
Isabelle cannot:

  \<^item> Lean's constructors \<open>One.w\<close>, \<open>Two.a\<close>, \<open>\<dots>\<close> become \<open>One_w\<close>, \<open>Two_a\<close>, \<open>\<dots>\<close>, and the
    namespace members \<open>One.forall_iff\<close>, \<open>\<dots>\<close> become \<open>One_forall_iff\<close>, \<open>\<dots>\<close>, just as
    \<open>Maximal.complete\<close> becomes \<open>Maximal_complete\<close> in \<open>PMLinHOL_poly_abstract_consistency\<close>;
this is the
    convention of \<open>PMLinHOL_poly_countermodels\<close>, where the carriers live.
  \<^item> The frame classes \<open>K\<close>, \<open>KT\<close>, \<open>\<dots>\<close> of \<open>PML.Tests.Correspondence\<close> become \<open>FrameK\<close>, \<open>FrameKT\<close>,
    \<open>\<dots>\<close>: the Lean names clash with the logics of the entry, and the suffixed \<open>KP\<close>, \<open>KTP\<close>, \<open>\<dots>\<close>
    are already the schemata of \<open>PMLinHOL_poly_calculi\<close>.
  \<^item> Lean keeps several families of test formulas named \<open>F1\<close>, \<open>\<dots>\<close> apart by their
    namespaces. The predicate-level CADE suite of \<open>PML.Kripke.FormulaSuite\<close> becomes
    \<open>SuiteF1\<close>\<open>\<dots>\<close>\<open>SuiteF10\<close> and its deep counterpart in \<open>PML.Tests.FormulaSuite.Deep\<close> becomes
    \<open>F1P\<close>\<open>\<dots>\<close>\<open>F10P\<close>; the predicate-level joint suite of \<open>PML.Tests.Joint.Predicate\<close> becomes
    \<open>JointF1\<close>\<open>\<dots>\<close>\<open>JointF4\<close> and its deep counterpart \<open>JointF1P\<close>\<open>\<dots>\<close>.
  \<^item> Where one Lean name occurs in the \<open>Deep\<close>, \<open>Maximal\<close> and \<open>Minimal\<close> namespaces at once it
    carries the suffix of the embedding used by \<open>PMLinHOL_poly_deep\<close> and
    \<open>PMLinHOL_poly_shallow\<close>: \<open>P\<close> for the deep embedding, \<open>Max\<close> and \<open>Min\<close> for the two shallow
    ones, as in \<open>FormulaLoebP\<close>, \<open>FormulaLoebMax\<close> and \<open>FormulaLoebMin\<close>. Theorem names that occur
    in two of these namespaces keep the namespace as a prefix, as in \<open>Minimal_cM\<close> and
    \<open>Maximal_cM\<close>.

Since the atom type is a parameter here while Lean leaves \<open>Atom\<close> implicit and supplies it by
\<open>(Atom := \<dots>)\<close> at each use, the schemata whose statement does not mention a formula take the atom
type as an explicit argument \<open>TYPE('a)\<close>, in the style of \<open>\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub>\<close> of
\<open>PMLinHOL_poly_deep\<close>.

The finite carriers below are the plain datatypes of \<open>PMLinHOL_poly_countermodels\<close> and the
quantifications over them are expanded by its \<open>forall_iff\<close> lemmas, exactly as Lean does.\<close>

theory PMLinHOL_poly_calculi_tests
  imports PMLinHOL_poly_soundness PMLinHOL_poly_faithfulness PMLinHOL_poly_countermodels
begin

subsection\<open>The predicate-level modal operators\<close>

text\<open>Necessity and possibility of a \<^emph>\<open>predicate\<close> on worlds, bounded by the admissible-world
predicate \<open>W\<close>, and the two notions of validity of such a predicate; the counterparts of
\<open>PML.Kripke.Box\<close>, \<open>PML.Kripke.Dia\<close>, \<open>PML.Kripke.ValidOn\<close> and \<open>PML.Kripke.Valid\<close>. Lean declares
\<open>Box\<close> as an \<open>abbrev\<close>; here it has to be a \<^theory_text>\<open>definition\<close>, because the test formulas below apply
it to three of its four arguments and an Isabelle abbreviation cannot be folded under a partial
application. As in Lean, \<open>ValidOn\<close> and \<open>Valid\<close> ignore the accessibility relation, which they carry
only to fix the world type.\<close>

definition Box :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "Box W \<rho> \<phi> w \<equiv> \<forall>v. W v \<longrightarrow> \<rho> w v \<longrightarrow> \<phi> v"

definition Dia :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "Dia W \<rho> \<phi> w \<equiv> \<exists>v. W v \<and> \<rho> w v \<and> \<phi> v"

definition ValidOn :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> bool"
  where "ValidOn W \<rho> \<phi> \<equiv> \<forall>w. W w \<longrightarrow> \<phi> w"

definition Valid :: "'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> bool"
  where "Valid \<rho> \<phi> \<equiv> \<forall>w. \<phi> w"

named_theorems DefK
declare Box_def[DefK] Dia_def[DefK] ValidOn_def[DefK] Valid_def[DefK]

text\<open>Over the full universe the bound on the quantified world disappears.\<close>
lemma Box_fullUniverse: "Box fullUniverse \<rho> \<phi> w \<longleftrightarrow> (\<forall>v. \<rho> w v \<longrightarrow> \<phi> v)"
  by (simp add: Box_def)
lemma Dia_fullUniverse: "Dia fullUniverse \<rho> \<phi> w \<longleftrightarrow> (\<exists>v. \<rho> w v \<and> \<phi> v)"
  by (simp add: Dia_def)

subsection\<open>Bridges from the embeddings to the predicate level\<close>

text\<open>The counterparts of \<open>PML.Tests.SemanticBridge\<close>: the box and the diamond of each embedding are
the predicate-level \<open>Box\<close> and \<open>Dia\<close> of the predicate the embedded formula denotes. Lean states only
the diamond bridges, because its box is definitionally the predicate-level one; the box bridges
are added here so that the whole suite can be rewritten by \<open>simp\<close>.\<close>

lemma Deep_eval_box:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> Box W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: Box_def)

lemma Deep_eval_diamond:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> Dia W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: Dia_def evalP_DiaP)

lemma Maximal_holds_box:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p \<phi> \<longleftrightarrow> Box W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>s\<^sup>p \<phi>) w"
  by (simp add: Box_def HoldsMax_def boxMax_def)

lemma Maximal_holds_diamond:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p \<diamond>\<^sup>s\<^sup>p \<phi> \<longleftrightarrow> Dia W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>s\<^sup>p \<phi>) w"
  by (auto simp: Dia_def HoldsMax_def diamondMax_def negMax_def boxMax_def)

lemma Minimal_holds_box:
  "w \<Turnstile>\<^sup>m\<^sup>p boxMin \<rho> \<phi> \<longleftrightarrow> Box fullUniverse \<rho> \<phi> w"
  by (simp add: Box_def HoldsMin_def boxMin_def)

lemma Minimal_holds_diamond:
  "w \<Turnstile>\<^sup>m\<^sup>p diamondMin \<rho> \<phi> \<longleftrightarrow> Dia fullUniverse \<rho> \<phi> w"
  by (auto simp: Dia_def HoldsMin_def diamondMin_def negMin_def boxMin_def)

subsection\<open>The ten test formulas at the predicate level\<close>

text\<open>The CADE test suite as predicates on worlds; the counterparts of the members of
\<open>PML.Kripke.FormulaSuite\<close>.\<close>

text\<open>\<open>\<diamond>\<diamond>\<phi> \<supset> \<diamond>\<phi>\<close>.\<close>
definition SuiteF1 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF1 W \<rho> \<phi> w \<equiv> Dia W \<rho> (Dia W \<rho> \<phi>) w \<longrightarrow> Dia W \<rho> \<phi> w"

text\<open>\<open>\<diamond>\<box>\<phi> \<supset> \<box>\<diamond>\<phi>\<close>.\<close>
definition SuiteF2 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF2 W \<rho> \<phi> w \<equiv> Dia W \<rho> (Box W \<rho> \<phi>) w \<longrightarrow> Box W \<rho> (Dia W \<rho> \<phi>) w"

text\<open>\<open>\<diamond>\<box>\<phi> \<supset> \<box>\<phi>\<close>.\<close>
definition SuiteF3 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF3 W \<rho> \<phi> w \<equiv> Dia W \<rho> (Box W \<rho> \<phi>) w \<longrightarrow> Box W \<rho> \<phi> w"

text\<open>\<open>\<box>\<diamond>\<box>\<diamond>\<phi> \<supset> \<box>\<diamond>\<phi>\<close>.\<close>
definition SuiteF4 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF4 W \<rho> \<phi> w \<equiv>
           Box W \<rho> (Dia W \<rho> (Box W \<rho> (Dia W \<rho> \<phi>))) w \<longrightarrow> Box W \<rho> (Dia W \<rho> \<phi>) w"

text\<open>\<open>\<diamond>(\<phi> \<and> \<diamond>\<psi>) \<supset> (\<diamond>\<phi> \<and> \<diamond>\<psi>)\<close>.\<close>
definition SuiteF5 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF5 W \<rho> \<phi> \<psi> w \<equiv>
           Dia W \<rho> (\<lambda>x. \<phi> x \<and> Dia W \<rho> \<psi> x) w \<longrightarrow> Dia W \<rho> \<phi> w \<and> Dia W \<rho> \<psi> w"

text\<open>\<open>(\<box>(\<phi> \<supset> \<psi>) \<and> \<diamond>\<box>\<not>\<psi>) \<supset> \<not>\<diamond>\<psi>\<close>.\<close>
definition SuiteF6 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF6 W \<rho> \<phi> \<psi> w \<equiv>
           Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> \<psi> x) w \<and> Dia W \<rho> (Box W \<rho> (\<lambda>x. \<not> \<psi> x)) w
             \<longrightarrow> \<not> Dia W \<rho> \<psi> w"

text\<open>\<open>\<diamond>\<phi> \<supset> \<box>(\<phi> \<or> \<diamond>\<phi>)\<close>.\<close>
definition SuiteF7 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF7 W \<rho> \<phi> w \<equiv> Dia W \<rho> \<phi> w \<longrightarrow> Box W \<rho> (\<lambda>x. \<phi> x \<or> Dia W \<rho> \<phi> x) w"

text\<open>\<open>\<diamond>\<box>\<phi> \<supset> (\<phi> \<or> \<diamond>\<phi>)\<close>.\<close>
definition SuiteF8 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF8 W \<rho> \<phi> w \<equiv> Dia W \<rho> (Box W \<rho> \<phi>) w \<longrightarrow> \<phi> w \<or> Dia W \<rho> \<phi> w"

text\<open>\<open>(\<box>\<diamond>\<phi> \<and> \<box>\<diamond>\<not>\<phi>) \<supset> \<diamond>\<diamond>\<phi>\<close>.\<close>
definition SuiteF9 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF9 W \<rho> \<phi> w \<equiv>
           Box W \<rho> (Dia W \<rho> \<phi>) w \<and> Box W \<rho> (Dia W \<rho> (\<lambda>x. \<not> \<phi> x)) w
             \<longrightarrow> Dia W \<rho> (Dia W \<rho> \<phi>) w"

text\<open>\<open>(\<box>(\<phi> \<supset> \<box>\<psi>) \<and> \<box>\<diamond>\<not>\<psi>) \<supset> \<not>\<box>\<psi>\<close>.\<close>
definition SuiteF10 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "SuiteF10 W \<rho> \<phi> \<psi> w \<equiv>
           Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> Box W \<rho> \<psi> x) w \<and> Box W \<rho> (Dia W \<rho> (\<lambda>x. \<not> \<psi> x)) w
             \<longrightarrow> \<not> Box W \<rho> \<psi> w"

named_theorems DefSuite
declare SuiteF1_def[DefSuite] SuiteF2_def[DefSuite] SuiteF3_def[DefSuite] SuiteF4_def[DefSuite]
  SuiteF5_def[DefSuite] SuiteF6_def[DefSuite] SuiteF7_def[DefSuite] SuiteF8_def[DefSuite]
  SuiteF9_def[DefSuite] SuiteF10_def[DefSuite]

subsection\<open>Frame conditions that validate the test formulas\<close>

text\<open>Each frame condition is used only through the destruction rules of
\<open>PMLinHOL_poly_semantics\<close>, so that no automatic tool ever has an unoriented frame condition among
its premises.\<close>

text\<open>F1 is valid on transitive frames (K4).\<close>
lemma f1_of_transitive: assumes t: "Transitive \<rho>" shows "SuiteF1 W \<rho> \<phi> w"
  unfolding SuiteF1_def Dia_def using TransitiveD[OF t] by blast

text\<open>F2 is valid on symmetric frames (KB).\<close>
lemma f2_of_symmetric: assumes s: "Symmetric \<rho>" and hw: "W w" shows "SuiteF2 W \<rho> \<phi> w"
  unfolding SuiteF2_def Dia_def Box_def using SymmetricD[OF s] hw by blast

text\<open>F3 is valid on symmetric and transitive frames (KB4).\<close>
lemma f3_of_symmetric_transitive: assumes s: "Symmetric \<rho>" and t: "Transitive \<rho>" shows "SuiteF3 W \<rho>
    \<phi> w"
  unfolding SuiteF3_def Dia_def Box_def using SymmetricD[OF s] TransitiveD[OF t] by blast

text\<open>F3 is also valid on Euclidean frames (K5): two successors of a world see each other.\<close>
lemma f3_of_euclidean: assumes e: "Euclidean \<rho>" shows "SuiteF3 W \<rho> \<phi> w"
  unfolding SuiteF3_def Dia_def Box_def using EuclideanD[OF e] by blast

text\<open>F4 is valid on symmetric frames.\<close>
lemma f4_of_symmetric: assumes s: "Symmetric \<rho>" shows "SuiteF4 W \<rho> \<phi> w"
  unfolding SuiteF4_def Dia_def Box_def using SymmetricD[OF s] by blast

text\<open>F4 is also valid on transitive frames.\<close>
lemma f4_of_transitive: assumes t: "Transitive \<rho>" shows "SuiteF4 W \<rho> \<phi> w"
  unfolding SuiteF4_def
  by (smt (verit) Box_def Dia_def Transitive_def t)

text\<open>F5 is valid on transitive frames.\<close>
lemma f5_of_transitive: assumes t: "Transitive \<rho>" shows "SuiteF5 W \<rho> \<phi> \<psi> w"
  unfolding SuiteF5_def Dia_def using TransitiveD[OF t] by blast

text\<open>F6 is valid on symmetric and transitive frames.\<close>
lemma f6_of_symmetric_transitive: assumes s: "Symmetric \<rho>" and t: "Transitive \<rho>" shows "SuiteF6 W \<rho>
    \<phi> \<psi> w"
  unfolding SuiteF6_def Dia_def Box_def using SymmetricD[OF s] TransitiveD[OF t] by blast

text\<open>F7 is valid on symmetric and transitive frames.\<close>
lemma f7_of_symmetric_transitive: assumes s: "Symmetric \<rho>" and t: "Transitive \<rho>" shows "SuiteF7 W \<rho>
    \<phi> w"
  unfolding SuiteF7_def Dia_def Box_def using SymmetricD[OF s] TransitiveD[OF t] by blast

text\<open>F8 is valid on reflexive frames.\<close>
lemma f8_of_reflexive: assumes r: "Reflexive \<rho>" shows "SuiteF8 W \<rho> \<phi> w"
  unfolding SuiteF8_def Dia_def Box_def using ReflexiveD[OF r] by blast

text\<open>F8 is also valid on symmetric frames.\<close>
lemma f8_of_symmetric: assumes s: "Symmetric \<rho>" and hw: "W w" shows "SuiteF8 W \<rho> \<phi> w"
  unfolding SuiteF8_def Dia_def Box_def using SymmetricD[OF s] hw by blast

text\<open>F9 is valid on reflexive frames.\<close>
lemma f9_of_reflexive: assumes r: "Reflexive \<rho>" and hw: "W w" shows "SuiteF9 W \<rho> \<phi> w"
  unfolding SuiteF9_def Dia_def Box_def using ReflexiveD[OF r] hw by blast

text\<open>F10 is valid on reflexive frames.\<close>
lemma f10_of_reflexive: assumes r: "Reflexive \<rho>" and hw: "W w" shows "SuiteF10 W \<rho> \<phi> \<psi> w"
  unfolding SuiteF10_def Dia_def Box_def using ReflexiveD[OF r] hw by blast

subsection\<open>Further predicate-level theorems\<close>

text\<open>Normal modal distribution for possibility.\<close>
lemma k_diamond: assumes "Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> \<psi> x) w" and "Dia W \<rho> \<phi> w" shows "Dia W \<rho> \<psi> w"
  using assms unfolding Box_def Dia_def by blast

text\<open>Sider's example 6.10: \<open>\<box>p \<supset> (\<diamond>q \<supset> \<diamond>(p \<and> q))\<close>.\<close>
lemma sider_6_10: assumes "Box W \<rho> \<phi> w" and "Dia W \<rho> \<psi> w" shows "Dia W \<rho> (\<lambda>x. \<phi> x \<and> \<psi> x) w"
  using assms unfolding Box_def Dia_def by blast

text\<open>Boxed implication is compositionally transitive in every K-frame.\<close>
lemma boxed_implication_transitive: assumes "Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> \<psi> x) w" and "Box W \<rho> (\<lambda>x. \<psi> x \<longrightarrow> \<gamma> x)
    w" shows "Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> \<gamma> x) w"
  using assms unfolding Box_def by blast

text\<open>On symmetric and transitive frames, boxed propositions are linearly comparable at every
world; the \<open>K4B\<close> test of the source theories.\<close>
lemma box_linearity_of_symmetric_transitive: assumes s: "Symmetric \<rho>" and t: "Transitive \<rho>" shows
    "Box W \<rho> (\<lambda>x. Box W \<rho> \<phi> x \<longrightarrow> Box W \<rho> \<psi> x) w \<or> Box W \<rho> (\<lambda>x. Box W \<rho> \<psi> x \<longrightarrow> Box W \<rho> \<phi> x) w"
  by (smt (verit, best) Box_def SymmetricD TransitiveD s t)

subsection\<open>Löb's axiom at the predicate level\<close>

text\<open>The predicate semantics of Löb's axiom \<open>\<box>(\<box>\<phi> \<supset> \<phi>) \<supset> \<box>\<phi>\<close>; the counterpart of
\<open>PML.Tests.Loeb.Scheme\<close>. The Lean name is \<open>Scheme\<close>, which would be too close to the \<open>Schema\<close> of
\<open>PMLinHOL_poly_calculi\<close>; the namespace is therefore kept as a prefix.\<close>

definition LoebScheme :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "LoebScheme W \<rho> \<phi> w \<equiv> Box W \<rho> (\<lambda>x. Box W \<rho> \<phi> x \<longrightarrow> \<phi> x) w \<longrightarrow> Box W \<rho> \<phi> w"

text\<open>Converse well-foundedness together with transitivity validates Löb's axiom. Lean carries an
unused hypothesis \<open>W w\<close>; the induction does not need it, so it is omitted here.\<close>
theorem scheme_of_converseWellFounded_transitive: assumes wf: "ConverseWellFounded \<rho>" and t:
    "Transitive \<rho>" shows "LoebScheme W \<rho> \<phi> w"
  unfolding LoebScheme_def
proof (rule impI)
  assume step: "Box W \<rho> (\<lambda>x. Box W \<rho> \<phi> x \<longrightarrow> \<phi> x) w"
  have main: "\<rho> w x \<longrightarrow> W x \<longrightarrow> \<phi> x" for x
  proof (rule ConverseWellFounded_induct[OF wf,
          where P = "\<lambda>z. \<rho> w z \<longrightarrow> W z \<longrightarrow> \<phi> z" and x = x])
    fix u assume ih: "\<And>v. \<rho> u v \<Longrightarrow> \<rho> w v \<longrightarrow> W v \<longrightarrow> \<phi> v"
    show "\<rho> w u \<longrightarrow> W u \<longrightarrow> \<phi> u"
  by (metis (mono_tags, lifting) Box_def Transitive_def ih local.step t)
  qed
  then show "Box W \<rho> \<phi> w" unfolding Box_def by blast
qed

text\<open>Validity of Löb's scheme for all predicates entails converse well-foundedness.\<close>
theorem converseWellFounded_of_scheme: fixes \<rho> :: "'w Relation" assumes h: "\<And>\<phi> w. LoebScheme
    fullUniverse \<rho> \<phi> w" shows "ConverseWellFounded \<rho>"
  unfolding ConverseWellFounded_def
proof (rule allI, rule impI)
  fix P :: "'w \<Rightarrow> bool"
  assume st: "\<forall>x. (\<forall>y. \<rho> x y \<longrightarrow> P y) \<longrightarrow> P x"
  have stD: "P u" if "\<forall>y. \<rho> u y \<longrightarrow> P y" for u using st that by blast
  show "\<forall>x. P x"
  proof (intro allI)
    fix x
    have ante: "Box fullUniverse \<rho> (\<lambda>z. Box fullUniverse \<rho> P z \<longrightarrow> P z) x"
      unfolding Box_fullUniverse
  using st by blast
    have bx: "Box fullUniverse \<rho> P x"
      using h[of P x, unfolded LoebScheme_def] ante by blast
    show "P x" using bx[unfolded Box_fullUniverse] by (rule stD)
  qed
qed

text\<open>Validity of Löb's scheme for all predicates also entails transitivity.\<close>
theorem transitive_of_scheme: fixes \<rho> :: "'w Relation" assumes h: "\<And>\<phi> w. LoebScheme fullUniverse \<rho> \<phi>
    w" shows "Transitive \<rho>"
  unfolding Transitive_def
proof (intro allI impI)
  fix x y z assume xy: "\<rho> x y" and yz: "\<rho> y z"
  show "\<rho> x z"
  proof (rule ccontr)
    assume nxz: "\<not> \<rho> x z"
    have ante: "Box fullUniverse \<rho>
                  (\<lambda>u. Box fullUniverse \<rho> (\<lambda>v. v \<noteq> y \<and> v \<noteq> z) u \<longrightarrow> u \<noteq> y \<and> u \<noteq> z) x"
      unfolding Box_fullUniverse
  using nxz yz by blast
    have bx: "Box fullUniverse \<rho> (\<lambda>v. v \<noteq> y \<and> v \<noteq> z) x"
      using h[of "\<lambda>v. v \<noteq> y \<and> v \<noteq> z" x, unfolded LoebScheme_def] ante by blast
    from bx[unfolded Box_fullUniverse] xy have "y \<noteq> y" by blast
    then show False by simp
  qed
qed

text\<open>Converse well-founded relations are irreflexive; the counterpart of
\<open>PML.Tests.Loeb.irreflexive_of_converseWellFounded\<close>. The induction predicate has to be supplied:
unfolding \<open>ConverseWellFounded_def\<close> and searching leaves the second-order variable \<open>P\<close> to be
invented, and \<open>blast\<close> then diverges. Once \<open>P\<close> is given, the step is immediate.\<close>
lemma irreflexive_of_converseWellFounded: assumes "ConverseWellFounded \<rho>" shows "Irreflexive \<rho>"
  using ConverseWellFounded_induct[OF assms, where P = "\<lambda>x. \<not> \<rho> x x"]
  unfolding Irreflexive_def by blast

text\<open>Hence the unrestricted Löb scheme also forces irreflexivity.\<close>
theorem irreflexive_of_scheme: assumes "\<And>\<phi> w. LoebScheme fullUniverse \<rho> \<phi> w" shows "Irreflexive \<rho>"
  by (rule irreflexive_of_converseWellFounded[OF converseWellFounded_of_scheme[OF assms]])

subsection\<open>Löb's axiom in the deep embedding\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Loeb.Deep\<close>.\<close>

definition FormulaLoebP :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "FormulaLoebP \<phi> \<equiv> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"

text\<open>Truth of the deep Löb axiom is the predicate-level Löb scheme of the predicate the
formula denotes; the rewrite that replaces Lean's \<open>simpa [FormulaLoeb, eval, Scheme]\<close>.\<close>
lemma evalP_FormulaLoebP:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP \<phi> \<longleftrightarrow> LoebScheme W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: FormulaLoebP_def LoebScheme_def Box_def)

lemma valid_of_frameP: assumes wf: "ConverseWellFounded \<rho>" and t: "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w
    \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP \<phi>"
  unfolding evalP_FormulaLoebP
  by (rule scheme_of_converseWellFounded_transitive[OF wf t])

text\<open>Frame-level validity of the deep Löb schema.\<close>
definition FrameValidP :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "FrameValidP \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::'a PMLP) (W::'w Universe) \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP \<phi>"

lemma frameValid_of_conditionsP: assumes "ConverseWellFounded \<rho>" and "Transitive \<rho>" shows
    "FrameValidP TYPE('a) \<rho>"
  unfolding FrameValidP_def using valid_of_frameP[OF assms] by blast

lemma converseWellFounded_of_frameValidityP: fixes a :: 'a and \<rho> :: "'w Relation" assumes h:
    "FrameValidP TYPE('a) \<rho>" shows "ConverseWellFounded \<rho>"
proof (rule converseWellFounded_of_scheme)
  from h have inst: "\<And>\<phi> W \<nu> w. W w \<Longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP (\<phi>::'a PMLP)"
    unfolding FrameValidP_def by blast
  fix \<chi> :: "'w \<Rightarrow> bool" and w
  have "\<langle>fullUniverse,\<rho>,\<lambda>_ x. \<chi> x\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP (a\<^sup>d\<^sup>p)" by (rule inst) simp
  then show "LoebScheme fullUniverse \<rho> \<chi> w"
    by (simp add: evalP_FormulaLoebP)
qed

lemma transitive_of_frameValidityP: fixes a :: 'a and \<rho> :: "'w Relation" assumes h: "FrameValidP
    TYPE('a) \<rho>" shows "Transitive \<rho>"
proof (rule transitive_of_scheme)
  from h have inst: "\<And>\<phi> W \<nu> w. W w \<Longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP (\<phi>::'a PMLP)"
    unfolding FrameValidP_def by blast
  fix \<chi> :: "'w \<Rightarrow> bool" and w
  have "\<langle>fullUniverse,\<rho>,\<lambda>_ x. \<chi> x\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p FormulaLoebP (a\<^sup>d\<^sup>p)" by (rule inst) simp
  then show "LoebScheme fullUniverse \<rho> \<chi> w"
    by (simp add: evalP_FormulaLoebP)
qed

lemma irreflexive_of_frameValidityP: assumes "FrameValidP TYPE('a) \<rho>" shows "Irreflexive \<rho>"
  by (rule irreflexive_of_converseWellFounded
        [OF converseWellFounded_of_frameValidityP[OF assms]])

text\<open>The frame characterisation: the deep Löb schema is valid on a frame exactly when the frame
is transitive and converse well-founded. Lean's explicit atom argument \<open>(p : Atom)\<close> of the reverse
direction has no counterpart, since in Isabelle/HOL every type is non-empty and the atom needed to
build the witness formula is supplied by the logic; it is declared by a \<^theory_text>\<open>fixes\<close> in each
of the two preceding lemmas and does not occur in their statements.\<close>
theorem frame_characterizationP:
  "(ConverseWellFounded \<rho> \<and> Transitive \<rho>) \<longleftrightarrow> FrameValidP TYPE('a) \<rho>"
  using converseWellFounded_of_frameValidityP frameValid_of_conditionsP transitive_of_frameValidityP
      by blast

subsection\<open>Löb's axiom in the maximal shallow embedding\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Loeb.Maximal\<close>. The reverse directions need no
atom here, because a maximal-shallow formula is already a predicate.\<close>

definition FormulaLoebMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x"
  where "FormulaLoebMax \<phi> \<equiv> \<box>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<phi>) \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p \<phi>"

lemma FormulaLoebMax_apply:
  "FormulaLoebMax \<phi> W \<rho> \<nu> w \<longleftrightarrow> LoebScheme W \<rho> (\<lambda>x. \<phi> W \<rho> \<nu> x) w"
  by (simp add: FormulaLoebMax_def LoebScheme_def Box_def impMax_def boxMax_def)

lemma HoldsMax_FormulaLoebMax:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p FormulaLoebMax \<phi> \<longleftrightarrow> LoebScheme W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>s\<^sup>p \<phi>) w"
  by (simp add: FormulaLoebMax_apply HoldsMax_def)

lemma valid_of_frameMax: assumes wf: "ConverseWellFounded \<rho>" and t: "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w
    \<Turnstile>\<^sup>s\<^sup>p FormulaLoebMax \<phi>"
  unfolding HoldsMax_FormulaLoebMax
  by (rule scheme_of_converseWellFounded_transitive[OF wf t])

definition FrameValidMax :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "FrameValidMax \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x) W \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p FormulaLoebMax \<phi>"

lemma frameValid_of_conditionsMax: assumes "ConverseWellFounded \<rho>" and "Transitive \<rho>" shows
    "FrameValidMax TYPE('a) \<rho>"
  unfolding FrameValidMax_def using valid_of_frameMax[OF assms] by blast

lemma converseWellFounded_of_frameValidityMax: fixes \<rho> :: "'w Relation" assumes h: "FrameValidMax
    TYPE('a) \<rho>" shows "ConverseWellFounded \<rho>"
  by (metis FormulaLoebMax_def FormulaLoebP_def FrameValidMax_def FrameValidP_def HoldsMax_def
      deep_max_pointwise frame_characterizationP h toMax.simps(3,4))

lemma transitive_of_frameValidityMax: fixes \<rho> :: "'w Relation" assumes h: "FrameValidMax TYPE('a) \<rho>"
    shows "Transitive \<rho>"
proof (rule transitive_of_scheme)
  from h have inst: "\<And>\<phi> W \<nu> w. W w \<Longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p
                       FormulaLoebMax (\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x)"
    unfolding FrameValidMax_def by blast
  fix \<chi> :: "'w \<Rightarrow> bool" and w
  have "\<langle>fullUniverse,\<rho>,\<lambda>_ _. True\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p
          FormulaLoebMax ((\<lambda>_ _ _ x. \<chi> x) :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x)"
    by (rule inst) simp
  then show "LoebScheme fullUniverse \<rho> \<chi> w"
    by (simp add: FormulaLoebMax_apply HoldsMax_def)
qed

lemma irreflexive_of_frameValidityMax: assumes "FrameValidMax TYPE('a) \<rho>" shows "Irreflexive \<rho>"
  by (rule irreflexive_of_converseWellFounded
        [OF converseWellFounded_of_frameValidityMax[OF assms]])

theorem frame_characterizationMax:
  "(ConverseWellFounded \<rho> \<and> Transitive \<rho>) \<longleftrightarrow> FrameValidMax TYPE('a) \<rho>"
  using converseWellFounded_of_frameValidityMax frameValid_of_conditionsMax
      transitive_of_frameValidityMax by blast

subsection\<open>Löb's axiom in the minimal shallow embedding\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Loeb.Minimal\<close>. A minimal-shallow formula
carries the relation and the valuation, so validity quantifies over the worlds only and the
universe is always the full one.\<close>

definition FormulaLoebMin :: "'w Relation \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n"
  where "FormulaLoebMin \<rho> \<phi> \<equiv> boxMin \<rho> (boxMin \<rho> \<phi> \<supset>\<^sup>m\<^sup>p \<phi>) \<supset>\<^sup>m\<^sup>p boxMin \<rho> \<phi>"

lemma HoldsMin_FormulaLoebMin:
  "w \<Turnstile>\<^sup>m\<^sup>p FormulaLoebMin \<rho> \<phi> \<longleftrightarrow> LoebScheme fullUniverse \<rho> \<phi> w"
  by (simp add: FormulaLoebMin_def LoebScheme_def Box_def HoldsMin_def impMin_def boxMin_def)

lemma valid_of_frameMin: assumes wf: "ConverseWellFounded \<rho>" and t: "Transitive \<rho>" shows "\<Turnstile>\<^sup>m\<^sup>p
    FormulaLoebMin \<rho> \<phi>"
  unfolding ValidMin_def HoldsMin_FormulaLoebMin
  by (intro allI) (rule scheme_of_converseWellFounded_transitive[OF wf t])

lemma converseWellFounded_of_validityMin: fixes \<rho> :: "'w Relation" assumes h: "\<And>\<phi>. \<Turnstile>\<^sup>m\<^sup>p
    FormulaLoebMin \<rho> \<phi>" shows "ConverseWellFounded \<rho>"
  by (meson HoldsMin_FormulaLoebMin ValidMin_def converseWellFounded_of_scheme h)

lemma transitive_of_validityMin: fixes \<rho> :: "'w Relation" assumes h: "\<And>\<phi>. \<Turnstile>\<^sup>m\<^sup>p FormulaLoebMin \<rho> \<phi>"
    shows "Transitive \<rho>"
  by (meson HoldsMin_FormulaLoebMin ValidMin_def h transitive_of_scheme)

lemma irreflexive_of_validityMin: assumes "\<And>\<phi>. \<Turnstile>\<^sup>m\<^sup>p FormulaLoebMin \<rho> \<phi>" shows "Irreflexive \<rho>"
  by (rule irreflexive_of_converseWellFounded[OF converseWellFounded_of_validityMin[OF assms]])

theorem frame_characterizationMin:
  "(ConverseWellFounded \<rho> \<and> Transitive \<rho>) \<longleftrightarrow> (\<forall>\<phi>. \<Turnstile>\<^sup>m\<^sup>p FormulaLoebMin \<rho> \<phi>)"
  using converseWellFounded_of_validityMin transitive_of_validityMin valid_of_frameMin by blast

subsection\<open>Countermodels on the finite frames\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Countermodels\<close>. Each statement is decided by
unfolding the test formula, the predicate-level operators, the frame and the valuation and
expanding the quantifications over the carrier: the Isabelle counterpart of Lean's
\<open>finite_model\<close> tactic.\<close>

text\<open>Three auxiliary non-possibility facts, Lean's \<^emph>\<open>private\<close> lemmas.\<close>

lemma path_no_dia_c_at_a: "\<not> Dia fullUniverse path onlyC3 Three_a"
  by (simp add: DefK FramesP PredsP Carriers)

lemma chain_no_dia_c_at_a: "\<not> Dia fullUniverse nonTransitiveChain onlyC3 Three_a"
  by (simp add: DefK FramesP PredsP Carriers)

lemma star_no_dia_b_at_c: "\<not> Dia fullUniverse star onlyB3 Three_c"
  by (simp add: DefK FramesP PredsP Carriers)

text\<open>F1 is not valid in K, KT, KB or KTB. The reflexive symmetric path is a single countermodel
for all four negative source experiments.\<close>
theorem F1_fails_on_KTB: "\<not> SuiteF1 fullUniverse path onlyC3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F2 fails on a reflexive transitive branching frame, hence it is not an S4 principle.\<close>
theorem F2_fails_on_S4: "\<not> SuiteF2 fullUniverse preorderFork onlyB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F3 fails already on a reflexive transitive branching frame.\<close>
theorem F3_fails_on_S4: "\<not> SuiteF3 fullUniverse preorderFork aAndB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F3 also fails on a reflexive symmetric frame. Together with the S4 countermodel this
separates KB4 from both of its proper two-axiom rivals.\<close>
theorem F3_fails_on_KTB: "\<not> SuiteF3 fullUniverse star aAndB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F4 does not follow from reflexivity alone.\<close>
theorem F4_fails_on_KT: "\<not> SuiteF4 fullUniverse nonTransitiveChain onlyC3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F5 is not a KTB principle.\<close>
theorem F5_fails_on_KTB: "\<not> SuiteF5 fullUniverse path onlyB3 onlyC3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F6 is not a KTB principle.\<close>
theorem F6_fails_on_KTB: "\<not> SuiteF6 fullUniverse star nowhere3 onlyB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F6 is not an S4 principle either: the two terminal branches can disagree on \<open>\<psi>\<close>, while one
branch makes \<open>\<box>\<not>\<psi>\<close> true.\<close>
theorem F6_fails_on_S4: "\<not> SuiteF6 fullUniverse preorderFork nowhere3 onlyB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F7 is not a KTB principle.\<close>
theorem F7_fails_on_KTB: "\<not> SuiteF7 fullUniverse star onlyB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F7 is not an S4 principle either: at the other terminal branch neither \<open>\<phi>\<close> nor \<open>\<diamond>\<phi>\<close> holds.\<close>
theorem F7_fails_on_S4: "\<not> SuiteF7 fullUniverse preorderFork onlyB3 Three_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F8 is not a K4 principle; the endpoint makes the inner box vacuous.\<close>
theorem F8_fails_on_K4: "\<not> SuiteF8 fullUniverse arrow (\<lambda>_. False) Two_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F9 fails on an empty, therefore symmetric and transitive, frame.\<close>
theorem F9_fails_on_KB4: "\<not> SuiteF9 fullUniverse emptyOne falseOne One_w"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>F10 fails on the same empty KB4 frame.\<close>
theorem F10_fails_on_KB4: "\<not> SuiteF10 fullUniverse emptyOne falseOne falseOne One_w"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>Reflexivity does not imply transitivity; the negative \<open>c4\<close> test of the source theories.\<close>
theorem reflexive_not_transitive_witness:
  "Reflexive nonTransitiveChain \<and> \<not> Transitive nonTransitiveChain"
  by (rule conjI[OF nonTransitiveChain_reflexive nonTransitiveChain_not_transitive])

text\<open>Modal collapse \<open>\<phi> \<supset> \<box>\<phi>\<close> fails in K.\<close>
theorem modal_collapse_fails:
  "\<not> (onlyA2 Two_a \<longrightarrow> Box fullUniverse arrow onlyA2 Two_a)"
  by (simp add: DefK FramesP PredsP Carriers)

text\<open>\<open>\<diamond>\<box>\<phi> \<supset> \<box>\<diamond>\<phi>\<close> fails in K.\<close>
theorem diamondBox_to_boxDiamond_fails_in_K:
  "\<not> SuiteF2 fullUniverse arrow (\<lambda>_. False) Two_a"
  by (simp add: DefSuite DefK FramesP PredsP Carriers)

text\<open>Löb's axiom is not valid on arbitrary K-frames.\<close>
theorem loeb_fails_on_reflexive_singleton:
  "\<not> LoebScheme fullUniverse loopOne falseOne One_w"
  by (simp add: LoebScheme_def DefK FramesP PredsP Carriers)

text\<open>Joint-test F3, \<open>\<box>\<diamond>\<phi> \<supset> \<diamond>\<box>\<phi>\<close>, fails even on S5 frames.\<close>
theorem boxDiamond_to_diamondBox_fails_in_S5:
  "\<not> (Box fullUniverse universalTwo (Dia fullUniverse universalTwo onlyA2) Two_a
       \<longrightarrow> Dia fullUniverse universalTwo (Box fullUniverse universalTwo onlyA2) Two_a)"
  by (simp add: DefK FramesP PredsP Carriers)

text\<open>Joint-test F4, \<open>\<diamond>\<phi> \<supset> \<diamond>\<diamond>\<phi>\<close>, is not valid in K4.\<close>
theorem diamond_to_diamondDiamond_fails_in_K4:
  "\<not> (Dia fullUniverse arrow onlyB2 Two_a
       \<longrightarrow> Dia fullUniverse arrow (Dia fullUniverse arrow onlyB2) Two_a)"
  by (simp add: DefK FramesP PredsP Carriers)

text\<open>The same joint-test F4 is not valid in KB.\<close>
theorem diamond_to_diamondDiamond_fails_in_KB:
  "\<not> (Dia fullUniverse twoCycle onlyB2 Two_a
       \<longrightarrow> Dia fullUniverse twoCycle (Dia fullUniverse twoCycle onlyB2) Two_a)"
  by (simp add: DefK FramesP PredsP Carriers)

subsection\<open>Correspondence at the predicate level\<close>

text\<open>The predicate-level T, B and 4 schemata on a fixed full-carrier frame; the counterparts of
\<open>PML.Tests.Correspondence.AxT\<close>, \<open>AxB\<close> and \<open>Ax4\<close>.\<close>

definition AxT :: "'w Relation \<Rightarrow> bool"
  where "AxT \<rho> \<equiv> \<forall>\<phi> w. Box fullUniverse \<rho> \<phi> w \<longrightarrow> \<phi> w"

definition AxB :: "'w Relation \<Rightarrow> bool"
  where "AxB \<rho> \<equiv> \<forall>\<phi> w. \<phi> w \<longrightarrow> Box fullUniverse \<rho> (Dia fullUniverse \<rho> \<phi>) w"

definition Ax4 :: "'w Relation \<Rightarrow> bool"
  where "Ax4 \<rho> \<equiv> \<forall>\<phi> w. Box fullUniverse \<rho> \<phi> w
                    \<longrightarrow> Box fullUniverse \<rho> (Box fullUniverse \<rho> \<phi>) w"

text\<open>A frame is reflexive exactly when it validates T.\<close>
theorem reflexive_iff_axT: "Reflexive \<rho> \<longleftrightarrow> AxT \<rho>"
  by (metis AxT_def Box_def Reflexive_def fullUniverse_apply)

text\<open>A frame is symmetric exactly when it validates B.\<close>
theorem symmetric_iff_axB: "Symmetric \<rho> \<longleftrightarrow> AxB \<rho>"
proof
  assume s: "Symmetric \<rho>"
  show "AxB \<rho>"
    unfolding AxB_def Box_fullUniverse Dia_fullUniverse using SymmetricD[OF s] by blast
next
  assume h: "AxB \<rho>"
  show "Symmetric \<rho>"
    unfolding Symmetric_def
  proof (intro allI impI)
    fix x y assume xy: "\<rho> x y"
    from h[unfolded AxB_def, rule_format, where \<phi> = "\<lambda>z. z = x" and w = x]
    have "Box fullUniverse \<rho> (Dia fullUniverse \<rho> (\<lambda>z. z = x)) x" by simp
    then have "Dia fullUniverse \<rho> (\<lambda>z. z = x) y"
      unfolding Box_fullUniverse using xy by blast
    then show "\<rho> y x" unfolding Dia_fullUniverse by blast
  qed
qed

text\<open>A frame is transitive exactly when it validates 4.\<close>
theorem transitive_iff_ax4: "Transitive \<rho> \<longleftrightarrow> Ax4 \<rho>"
  by (smt (verit) Ax4_def Box_fullUniverse Transitive_def)

subsection\<open>The frame classes of the modal cube\<close>

text\<open>The standard frame classes used in the source experiments; the counterparts of
\<open>PML.Tests.Correspondence.K\<close>, \<open>KT\<close>, \<open>KB\<close>, \<open>K4\<close>, \<open>KTB\<close>, \<open>S4\<close>, \<open>KB4\<close> and \<open>S5\<close>.\<close>

definition FrameK :: "'w Relation \<Rightarrow> bool" where "FrameK \<rho> \<equiv> True"
definition FrameKT :: "'w Relation \<Rightarrow> bool" where "FrameKT \<rho> \<equiv> Reflexive \<rho>"
definition FrameKB :: "'w Relation \<Rightarrow> bool" where "FrameKB \<rho> \<equiv> Symmetric \<rho>"
definition FrameK4 :: "'w Relation \<Rightarrow> bool" where "FrameK4 \<rho> \<equiv> Transitive \<rho>"
definition FrameKTB :: "'w Relation \<Rightarrow> bool"
  where "FrameKTB \<rho> \<equiv> Reflexive \<rho> \<and> Symmetric \<rho>"
definition FrameS4 :: "'w Relation \<Rightarrow> bool"
  where "FrameS4 \<rho> \<equiv> Reflexive \<rho> \<and> Transitive \<rho>"
definition FrameKB4 :: "'w Relation \<Rightarrow> bool"
  where "FrameKB4 \<rho> \<equiv> Symmetric \<rho> \<and> Transitive \<rho>"
definition FrameS5 :: "'w Relation \<Rightarrow> bool"
  where "FrameS5 \<rho> \<equiv> Reflexive \<rho> \<and> Symmetric \<rho> \<and> Transitive \<rho>"

named_theorems DefFrameClass
declare FrameK_def[DefFrameClass] FrameKT_def[DefFrameClass] FrameKB_def[DefFrameClass]
  FrameK4_def[DefFrameClass] FrameKTB_def[DefFrameClass] FrameS4_def[DefFrameClass]
  FrameKB4_def[DefFrameClass] FrameS5_def[DefFrameClass]

text\<open>The S5 frame class of \<open>PMLinHOL_poly_soundness\<close> is the one used by the joint and cube tests.\<close>
theorem equivalenceFrame_eq_S5: "EquivalenceFrame = (FrameS5 :: 'w Relation \<Rightarrow> bool)"
  by (simp add: EquivalenceFrame_def FrameS5_def fun_eq_iff)

subsection\<open>Correspondence for the minimal shallow embedding\<close>

text\<open>The exact minimal-shallow T, B and 4 schemata; the counterparts of
\<open>PML.Tests.Correspondence.Minimal.AxTm\<close>, \<open>AxBm\<close> and \<open>Ax4m\<close>.\<close>

definition AxTm :: "'w Relation \<Rightarrow> bool"
  where "AxTm \<rho> \<equiv> \<forall>\<phi>. \<Turnstile>\<^sup>m\<^sup>p (boxMin \<rho> \<phi> \<supset>\<^sup>m\<^sup>p \<phi>)"
definition AxBm :: "'w Relation \<Rightarrow> bool"
  where "AxBm \<rho> \<equiv> \<forall>\<phi>. \<Turnstile>\<^sup>m\<^sup>p (\<phi> \<supset>\<^sup>m\<^sup>p boxMin \<rho> (diamondMin \<rho> \<phi>))"
definition Ax4m :: "'w Relation \<Rightarrow> bool"
  where "Ax4m \<rho> \<equiv> \<forall>\<phi>. \<Turnstile>\<^sup>m\<^sup>p (boxMin \<rho> \<phi> \<supset>\<^sup>m\<^sup>p boxMin \<rho> (boxMin \<rho> \<phi>))"

lemma axTm_iff: "AxTm \<rho> \<longleftrightarrow> AxT \<rho>"
  by (simp add: AxTm_def AxT_def ValidMin_def HoldsMin_def impMin_def boxMin_def Box_def)

lemma axBm_iff: "AxBm \<rho> \<longleftrightarrow> AxB \<rho>"
  by (auto simp: AxBm_def AxB_def ValidMin_def HoldsMin_def impMin_def boxMin_def
        negMin_def diamondMin_def Box_def Dia_def)

lemma ax4m_iff: "Ax4m \<rho> \<longleftrightarrow> Ax4 \<rho>"
  by (simp add: Ax4m_def Ax4_def ValidMin_def HoldsMin_def impMin_def boxMin_def Box_def)

text\<open>The three correspondence theorems of the minimal shallow embedding; Lean's
\<open>Minimal.cM\<close>, \<open>Minimal.cB\<close> and \<open>Minimal.c4\<close>.\<close>
theorem Minimal_cM: "Reflexive \<rho> \<longleftrightarrow> AxTm \<rho>"
  using reflexive_iff_axT axTm_iff by blast
theorem Minimal_cB: "Symmetric \<rho> \<longleftrightarrow> AxBm \<rho>"
  using symmetric_iff_axB axBm_iff by blast
theorem Minimal_c4: "Transitive \<rho> \<longleftrightarrow> Ax4m \<rho>"
  using transitive_iff_ax4 ax4m_iff by blast

subsection\<open>Correspondence for the maximal shallow embedding\<close>

text\<open>The three schema instances of the maximal shallow embedding, each rewritten into the
predicate-level operators.\<close>

lemma HoldsMax_AxT_instance:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<phi>)
     \<longleftrightarrow> (Box W \<rho> (\<lambda>x. \<phi> W \<rho> \<nu> x) w \<longrightarrow> \<phi> W \<rho> \<nu> w)"
  by (simp add: HoldsMax_def impMax_def boxMax_def Box_def)

lemma HoldsMax_AxB_instance:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p (\<phi> \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p (\<diamond>\<^sup>s\<^sup>p \<phi>))
     \<longleftrightarrow> (\<phi> W \<rho> \<nu> w \<longrightarrow> Box W \<rho> (Dia W \<rho> (\<lambda>x. \<phi> W \<rho> \<nu> x)) w)"
  by (auto simp: HoldsMax_def impMax_def boxMax_def negMax_def diamondMax_def Box_def Dia_def)

lemma HoldsMax_Ax4_instance:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi>))
     \<longleftrightarrow> (Box W \<rho> (\<lambda>x. \<phi> W \<rho> \<nu> x) w \<longrightarrow> Box W \<rho> (Box W \<rho> (\<lambda>x. \<phi> W \<rho> \<nu> x)) w)"
  by (simp add: HoldsMax_def impMax_def boxMax_def Box_def)

text\<open>The fixed-frame variants of the maximal-shallow T, B and 4 schemata. These are the notions
used in the correspondence lemmas of
\<open>PMLinHOL_shallow_tests\<close>, with the relation free; they are not the global \<open>AxTs\<close>, \<open>AxBs\<close> and
\<open>Ax4s\<close> of \<open>PMLinHOL_joint_tests\<close>, which also quantify over the relation and are refuted below.\<close>

definition AxTsOn :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "AxTsOn \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x) W \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<phi>)"
definition AxBsOn :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "AxBsOn \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x) W \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p (\<phi> \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p (\<diamond>\<^sup>s\<^sup>p \<phi>))"
definition Ax4sOn :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "Ax4sOn \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x) W \<nu> w. W w
              \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi>))"

theorem Maximal_cM:
  fixes \<rho> :: "'w Relation"
  shows "Reflexive \<rho> \<longleftrightarrow> AxTsOn TYPE('a) \<rho>"
proof
  assume r: "Reflexive \<rho>"
  show "AxTsOn TYPE('a) \<rho>"
    unfolding AxTsOn_def HoldsMax_AxT_instance Box_def using ReflexiveD[OF r] by blast
next
  assume h: "AxTsOn TYPE('a) \<rho>"
  show "Reflexive \<rho>"
    unfolding Reflexive_def
  proof (intro allI)
    fix x
    show "\<rho> x x"
      using h[unfolded AxTsOn_def HoldsMax_AxT_instance, rule_format,
              where \<phi> = "(\<lambda>_ _ _ y. \<rho> x y) :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x"
                and W = fullUniverse and \<nu> = "\<lambda>_ _. True" and w = x]
      by (simp add: Box_fullUniverse)
  qed
qed

theorem Maximal_cB:
  fixes \<rho> :: "'w Relation"
  shows "Symmetric \<rho> \<longleftrightarrow> AxBsOn TYPE('a) \<rho>"
proof
  assume s: "Symmetric \<rho>"
  show "AxBsOn TYPE('a) \<rho>"
    unfolding AxBsOn_def HoldsMax_AxB_instance Box_def Dia_def
    using SymmetricD[OF s] by blast
next
  assume h: "AxBsOn TYPE('a) \<rho>"
  show "Symmetric \<rho>"
    unfolding Symmetric_def
  proof (intro allI impI)
    fix x y assume xy: "\<rho> x y"
    have "Box fullUniverse \<rho> (Dia fullUniverse \<rho> (\<lambda>z. z = x)) x"
      using h[unfolded AxBsOn_def HoldsMax_AxB_instance, rule_format,
              where \<phi> = "(\<lambda>_ _ _ z. z = x) :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x"
                and W = fullUniverse and \<nu> = "\<lambda>_ _. True" and w = x]
      by simp
    then have "Dia fullUniverse \<rho> (\<lambda>z. z = x) y"
      unfolding Box_fullUniverse using xy by blast
    then show "\<rho> y x" unfolding Dia_fullUniverse by blast
  qed
qed

theorem Maximal_c4:
  fixes \<rho> :: "'w Relation"
  shows "Transitive \<rho> \<longleftrightarrow> Ax4sOn TYPE('a) \<rho>"
proof
  assume t: "Transitive \<rho>"
  show "Ax4sOn TYPE('a) \<rho>"
    unfolding Ax4sOn_def HoldsMax_Ax4_instance Box_def using TransitiveD[OF t] by blast
next
  assume h: "Ax4sOn TYPE('a) \<rho>"
  show "Transitive \<rho>"
    unfolding Transitive_def
  proof (intro allI impI)
    fix x y z assume xy: "\<rho> x y" and yz: "\<rho> y z"
    have "Box fullUniverse \<rho> (Box fullUniverse \<rho> (\<lambda>t. \<rho> x t)) x"
      using h[unfolded Ax4sOn_def HoldsMax_Ax4_instance, rule_format,
              where \<phi> = "(\<lambda>_ _ _ t. \<rho> x t) :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x"
                and W = fullUniverse and \<nu> = "\<lambda>_ _. True" and w = x]
      by (simp add: Box_fullUniverse)
    then show "\<rho> x z" unfolding Box_fullUniverse using xy yz by blast
  qed
qed

subsection\<open>The global schemata of the source joint tests, maximal shallow\<close>

text\<open>\<open>PMLinHOL_joint_tests\<close> abbreviates \<open>AxTs \<equiv> \<forall>\<phi>. \<Turnstile>\<^sup>s \<box>\<^sup>s\<phi> \<supset>\<^sup>s \<phi>\<close>. Since \<open>\<Turnstile>\<^sup>s\<close> quantifies over all
\<open>W\<close>, \<open>R\<close> and \<open>V\<close>, these schemata quantify over every accessibility relation and are therefore
refutable; every source lemma assuming one of them is vacuous.\<close>

definition AxTs :: "'a itself \<Rightarrow> 'w itself \<Rightarrow> bool"
  where "AxTs \<tau>\<^sub>a \<tau>\<^sub>w \<equiv> \<forall>\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x. \<Turnstile>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<phi>)"
definition AxBs :: "'a itself \<Rightarrow> 'w itself \<Rightarrow> bool"
  where "AxBs \<tau>\<^sub>a \<tau>\<^sub>w \<equiv> \<forall>\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x. \<Turnstile>\<^sup>s\<^sup>p (\<phi> \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p (\<diamond>\<^sup>s\<^sup>p \<phi>))"
definition Ax4s :: "'a itself \<Rightarrow> 'w itself \<Rightarrow> bool"
  where "Ax4s \<tau>\<^sub>a \<tau>\<^sub>w \<equiv> \<forall>\<phi>::('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x. \<Turnstile>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi> \<supset>\<^sup>s\<^sup>p \<box>\<^sup>s\<^sup>p (\<box>\<^sup>s\<^sup>p \<phi>))"

lemma AxTs_on: assumes "AxTs TYPE('a) TYPE('w)" shows "AxTsOn TYPE('a) (\<rho>::'w Relation)"
  using assms unfolding AxTs_def AxTsOn_def ValidMax_def by blast

lemma AxBs_on: assumes "AxBs TYPE('a) TYPE('w)" shows "AxBsOn TYPE('a) (\<rho>::'w Relation)"
  using assms unfolding AxBs_def AxBsOn_def ValidMax_def by blast

lemma Ax4s_on: assumes "Ax4s TYPE('a) TYPE('w)" shows "Ax4sOn TYPE('a) (\<rho>::'w Relation)"
  using assms unfolding Ax4s_def Ax4sOn_def ValidMax_def by blast

text\<open>The global T schema is false on every world type: the empty relation is not reflexive. Lean
needs a \<open>[Nonempty World]\<close> instance; in Isabelle/HOL every type is non-empty.\<close>
theorem not_AxTs: "\<not> AxTs TYPE('a) TYPE('w)"
  using AxTs_on Maximal_cM ReflexiveD by fastforce

text\<open>The global B schema is false as soon as there are two distinct worlds. With the carriers of
this theory such worlds are available, so the instances below are unconditional.\<close>
theorem not_AxBs: assumes ab: "(a::'w) \<noteq> b" shows "\<not> AxBs TYPE('a) TYPE('w)"
proof
  assume h: "AxBs TYPE('a) TYPE('w)"
  have "AxBsOn TYPE('a) ((\<lambda>x y. x = a \<and> y = b) :: 'w Relation)" by (rule AxBs_on[OF h])
  then have s: "Symmetric ((\<lambda>x y. x = a \<and> y = b) :: 'w Relation)"
    by (rule iffD2[OF Maximal_cB])
  have "((\<lambda>x y. x = a \<and> y = b) :: 'w Relation) a b" by simp
  from SymmetricD[OF s this] show False using ab by simp
qed

text\<open>The global 4 schema is false as soon as there are two distinct worlds.\<close>
theorem not_Ax4s: assumes ab: "(a::'w) \<noteq> b" shows "\<not> Ax4s TYPE('a) TYPE('w)"
proof
  assume h: "Ax4s TYPE('a) TYPE('w)"
  have "Ax4sOn TYPE('a)
          ((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation)"
    by (rule Ax4s_on[OF h])
  then have t: "Transitive ((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation)"
    by (rule iffD2[OF Maximal_c4])
  have "((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation) a b" by simp
  moreover have "((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation) b a" by simp
  ultimately have "((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation) a a"
    by (rule TransitiveD[OF t])
  then show False using ab by simp
qed

text\<open>Hence every source lemma \<open>assumes KTs shows \<open>\<dots>\<close>\<close> is vacuously true.\<close>
theorem AxTs_vacuous: "AxTs TYPE('a) TYPE('w) \<Longrightarrow> P"
  using not_AxTs by blast

subsection\<open>Correspondence for the deep embedding\<close>

text\<open>The three schema instances of the deep embedding, each rewritten into the predicate-level
operators.\<close>

lemma evalP_AxT_instance:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>)
     \<longleftrightarrow> (Box W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>)"
  by (simp add: Box_def)

lemma evalP_AxB_instance:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))
     \<longleftrightarrow> (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longrightarrow> Box W \<rho> (Dia W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>)) w)"
  by (auto simp: Box_def Dia_def DiaP_def)

lemma evalP_Ax4_instance:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))
     \<longleftrightarrow> (Box W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w
            \<longrightarrow> Box W \<rho> (Box W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>)) w)"
  by (simp add: Box_def)

text\<open>The fixed-frame variants of the deep T, B and 4 schemata.\<close>

definition AxTdOn :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "AxTdOn \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::'a PMLP) (W::'w Universe) \<nu> w. W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>)"
definition AxBdOn :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "AxBdOn \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::'a PMLP) (W::'w Universe) \<nu> w. W w
              \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))"
definition Ax4dOn :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "Ax4dOn \<tau> \<rho> \<equiv>
           \<forall>(\<phi>::'a PMLP) (W::'w Universe) \<nu> w. W w
              \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))"

theorem Deep_cM_forward: assumes r: "Reflexive \<rho>" shows "AxTdOn TYPE('a) \<rho>"
  unfolding AxTdOn_def evalP_AxT_instance Box_def using ReflexiveD[OF r] by blast

theorem Deep_cM_reverse: fixes a :: 'a and \<rho> :: "'w Relation" assumes h: "AxTdOn TYPE('a) \<rho>" shows
    "Reflexive \<rho>"
  unfolding Reflexive_def
proof (intro allI)
  fix x
  show "\<rho> x x"
    using h[unfolded AxTdOn_def evalP_AxT_instance, rule_format,
            where \<phi> = "a\<^sup>d\<^sup>p" and W = fullUniverse and \<nu> = "\<lambda>b y. b = a \<and> \<rho> x y" and w = x]
    by (simp add: Box_fullUniverse)
qed

theorem Deep_cB_forward: assumes s: "Symmetric \<rho>" shows "AxBdOn TYPE('a) \<rho>"
  unfolding AxBdOn_def evalP_AxB_instance Box_def Dia_def using SymmetricD[OF s] by blast

theorem Deep_cB_reverse: fixes a :: 'a and \<rho> :: "'w Relation" assumes h: "AxBdOn TYPE('a) \<rho>" shows
    "Symmetric \<rho>"
  unfolding Symmetric_def
proof (intro allI impI)
  fix x y assume xy: "\<rho> x y"
  have "Box fullUniverse \<rho> (Dia fullUniverse \<rho> (\<lambda>z. z = x)) x"
    using h[unfolded AxBdOn_def evalP_AxB_instance, rule_format,
            where \<phi> = "a\<^sup>d\<^sup>p" and W = fullUniverse and \<nu> = "\<lambda>b z. b = a \<and> z = x" and w = x]
    by simp
  then have "Dia fullUniverse \<rho> (\<lambda>z. z = x) y"
    unfolding Box_fullUniverse using xy by blast
  then show "\<rho> y x" unfolding Dia_fullUniverse by blast
qed

theorem Deep_c4_forward: assumes t: "Transitive \<rho>" shows "Ax4dOn TYPE('a) \<rho>"
  unfolding Ax4dOn_def evalP_Ax4_instance Box_def using TransitiveD[OF t] by blast

theorem Deep_c4_reverse: fixes a :: 'a and \<rho> :: "'w Relation" assumes h: "Ax4dOn TYPE('a) \<rho>" shows
    "Transitive \<rho>"
  unfolding Transitive_def
proof (intro allI impI)
  fix x y z assume xy: "\<rho> x y" and yz: "\<rho> y z"
  have "Box fullUniverse \<rho> (Box fullUniverse \<rho> (\<lambda>t. \<rho> x t)) x"
    using h[unfolded Ax4dOn_def evalP_Ax4_instance, rule_format,
            where \<phi> = "a\<^sup>d\<^sup>p" and W = fullUniverse and \<nu> = "\<lambda>b t. b = a \<and> \<rho> x t" and w = x]
    by (simp add: Box_fullUniverse)
  then show "\<rho> x z" unfolding Box_fullUniverse using xy yz by blast
qed

subsection\<open>The global schemata of the source joint tests, deep\<close>

text\<open>\<open>PMLinHOL_joint_tests\<close> and \<open>PMLinHOL_deep_further_tests_1\<close> abbreviate
\<open>AxTd \<equiv> \<forall>\<phi>. \<Turnstile>\<^sup>d \<box>\<^sup>d\<phi> \<supset>\<^sup>d \<phi>\<close>. Since \<open>\<Turnstile>\<^sup>d\<close> quantifies over all \<open>W\<close>, \<open>R\<close> and \<open>V\<close>, these schemata
quantify over every accessibility relation and are refutable.\<close>

definition AxTd :: "'a itself \<Rightarrow> 'w itself \<Rightarrow> bool"
  where "AxTd \<tau>\<^sub>a \<tau>\<^sub>w \<equiv> \<forall>\<phi>::'a PMLP. \<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>)"
definition AxBd :: "'a itself \<Rightarrow> 'w itself \<Rightarrow> bool"
  where "AxBd \<tau>\<^sub>a \<tau>\<^sub>w \<equiv> \<forall>\<phi>::'a PMLP. \<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))"
definition Ax4d :: "'a itself \<Rightarrow> 'w itself \<Rightarrow> bool"
  where "Ax4d \<tau>\<^sub>a \<tau>\<^sub>w \<equiv> \<forall>\<phi>::'a PMLP. \<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))"

lemma AxTd_on: assumes "AxTd TYPE('a) TYPE('w)" shows "AxTdOn TYPE('a) (\<rho>::'w Relation)"
  using assms unfolding AxTd_def AxTdOn_def ValidP_def by blast

lemma AxBd_on: assumes "AxBd TYPE('a) TYPE('w)" shows "AxBdOn TYPE('a) (\<rho>::'w Relation)"
  using assms unfolding AxBd_def AxBdOn_def ValidP_def by blast

lemma Ax4d_on: assumes "Ax4d TYPE('a) TYPE('w)" shows "Ax4dOn TYPE('a) (\<rho>::'w Relation)"
  using assms unfolding Ax4d_def Ax4dOn_def ValidP_def by blast

text\<open>The global T schema of the deep embedding is false on every world type.\<close>
theorem not_AxTd: "\<not> AxTd TYPE('a) TYPE('w)"
  by (metis AxTd_on AxTsOn_def AxTs_def AxTs_vacuous Deep_cM_reverse Maximal_cM ValidMax_def)

text\<open>The global B schema of the deep embedding is false as soon as there are two distinct
worlds.\<close>
theorem not_AxBd: assumes ab: "(a::'w) \<noteq> b" shows "\<not> AxBd TYPE('c) TYPE('w)"
proof
  assume h: "AxBd TYPE('c) TYPE('w)"
  have s: "Symmetric ((\<lambda>x y. x = a \<and> y = b) :: 'w Relation)"
    by (rule Deep_cB_reverse[OF AxBd_on[OF h]])
  have "((\<lambda>x y. x = a \<and> y = b) :: 'w Relation) a b" by simp
  from SymmetricD[OF s this] show False using ab by simp
qed

text\<open>The global 4 schema of the deep embedding is false as soon as there are two distinct
worlds.\<close>
theorem not_Ax4d: assumes ab: "(a::'w) \<noteq> b" shows "\<not> Ax4d TYPE('c) TYPE('w)"
proof
  assume h: "Ax4d TYPE('c) TYPE('w)"
  have t: "Transitive ((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation)"
    by (rule Deep_c4_reverse[OF Ax4d_on[OF h]])
  have "((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation) a b" by simp
  moreover have "((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation) b a" by simp
  ultimately have "((\<lambda>x y. (x = a \<and> y = b) \<or> (x = b \<and> y = a)) :: 'w Relation) a a"
    by (rule TransitiveD[OF t])
  then show False using ab by simp
qed

text\<open>Hence every source lemma \<open>assumes KTd shows \<open>\<dots>\<close>\<close> is vacuously true.\<close>
theorem AxTd_vacuous: "AxTd TYPE('a) TYPE('w) \<Longrightarrow> P"
  using not_AxTd by blast

text\<open>The global schemata do not even hold on the class they are meant to characterise: a fixed
reflexive frame validates \<open>AxTdOn\<close>, but \<open>AxTd\<close> fails.\<close>
theorem AxTdOn_refl_but_not_AxTd:
  "AxTdOn TYPE('a) ((\<lambda>x y. x = y) :: 'w Relation) \<and> \<not> AxTd TYPE('a) TYPE('w)"
  by (simp add: Deep_cM_forward Reflexive_def not_AxTd)

subsection\<open>The ten test formulas in the deep embedding\<close>

text\<open>The CADE test suite as deeply embedded formulas; the counterparts of the members of
\<open>PML.Tests.FormulaSuite.Deep\<close>.\<close>

definition F1P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F1P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>"
definition F2P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F2P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
definition F3P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F3P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
definition F4P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F4P \<phi> \<equiv> (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)))) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
definition F5P :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP"
  where "F5P \<phi> \<psi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<phi> \<and>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<psi>))) \<supset>\<^sup>d\<^sup>p ((\<diamond>\<^sup>d\<^sup>p \<phi>) \<and>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<psi>))"
definition F6P :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP"
  where "F6P \<phi> \<psi> \<equiv> ((\<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<and>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>)))) \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<psi>)"
definition F7P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F7P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<phi> \<or>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>))"
definition F8P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F8P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p (\<phi> \<or>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<phi>)"
definition F9P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "F9P \<phi> \<equiv> ((\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)) \<and>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)))) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
definition F10P :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP"
  where "F10P \<phi> \<psi> \<equiv>
           ((\<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<psi>)) \<and>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi>)))) \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<psi>)"

named_theorems DefFP
declare F1P_def[DefFP] F2P_def[DefFP] F3P_def[DefFP] F4P_def[DefFP] F5P_def[DefFP]
  F6P_def[DefFP] F7P_def[DefFP] F8P_def[DefFP] F9P_def[DefFP] F10P_def[DefFP]

text\<open>Rewrites turning the truth of a deep test formula into its predicate-level counterpart;
Lean's \<open>simpa [Fk, eval, PML.Kripke.FormulaSuite.Fk, PML.Kripke.Box]\<close>.\<close>

named_theorems DeepToK
declare evalP_DiaP[DeepToK] evalP_AndP[DeepToK] evalP_OrP[DeepToK]
  Dia_def[DeepToK] Box_def[DeepToK]

lemma evalP_F1P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F1P \<phi> \<longleftrightarrow> SuiteF1 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F1P_def SuiteF1_def DeepToK)
lemma evalP_F2P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F2P \<phi> \<longleftrightarrow> SuiteF2 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F2P_def SuiteF2_def DeepToK)
lemma evalP_F3P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F3P \<phi> \<longleftrightarrow> SuiteF3 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F3P_def SuiteF3_def DeepToK)
lemma evalP_F4P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F4P \<phi> \<longleftrightarrow> SuiteF4 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F4P_def SuiteF4_def DeepToK)
lemma evalP_F5P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F5P \<phi> \<psi>
     \<longleftrightarrow> SuiteF5 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<psi>) w"
  by (simp add: F5P_def SuiteF5_def DeepToK)
lemma evalP_F6P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F6P \<phi> \<psi>
     \<longleftrightarrow> SuiteF6 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<psi>) w"
  by (simp add: F6P_def SuiteF6_def DeepToK)
lemma evalP_F7P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F7P \<phi> \<longleftrightarrow> SuiteF7 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F7P_def SuiteF7_def DeepToK)
lemma evalP_F8P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F8P \<phi> \<longleftrightarrow> SuiteF8 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F8P_def SuiteF8_def DeepToK)
lemma evalP_F9P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F9P \<phi> \<longleftrightarrow> SuiteF9 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: F9P_def SuiteF9_def DeepToK)
lemma evalP_F10P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F10P \<phi> \<psi>
     \<longleftrightarrow> SuiteF10 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<psi>) w"
  by (simp add: F10P_def SuiteF10_def DeepToK)

text\<open>The frame conditions that validate the deep test formulas; the counterparts of the frame
theorems of \<open>PML.Tests.FormulaSuite.Deep\<close>.\<close>

lemma f1P_of_transitive: assumes "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F1P \<phi>"
  unfolding evalP_F1P by (rule f1_of_transitive[OF assms])

lemma f2P_of_symmetric: assumes s: "Symmetric \<rho>" and hw: "W w" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F2P \<phi>"
  unfolding evalP_F2P
  by (simp add: f2_of_symmetric hw s)

lemma f3P_of_symmetric_transitive: assumes "Symmetric \<rho>" and "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p
    F3P \<phi>"
  unfolding evalP_F3P by (rule f3_of_symmetric_transitive[OF assms])

lemma f3P_of_euclidean: assumes "Euclidean \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F3P \<phi>"
  unfolding evalP_F3P by (rule f3_of_euclidean[OF assms])

lemma f4P_of_symmetric: assumes "Symmetric \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F4P \<phi>"
  unfolding evalP_F4P by (rule f4_of_symmetric[OF assms])

lemma f4P_of_transitive: assumes "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F4P \<phi>"
  unfolding evalP_F4P by (rule f4_of_transitive[OF assms])

lemma f5P_of_transitive: assumes "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F5P \<phi> \<psi>"
  unfolding evalP_F5P by (rule f5_of_transitive[OF assms])

lemma f6P_of_symmetric_transitive: assumes "Symmetric \<rho>" and "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p
    F6P \<phi> \<psi>"
  unfolding evalP_F6P by (rule f6_of_symmetric_transitive[OF assms])

lemma f7P_of_symmetric_transitive: assumes "Symmetric \<rho>" and "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p
    F7P \<phi>"
  unfolding evalP_F7P by (rule f7_of_symmetric_transitive[OF assms])

lemma f8P_of_reflexive: assumes "Reflexive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F8P \<phi>"
  unfolding evalP_F8P by (rule f8_of_reflexive[OF assms])

lemma f8P_of_symmetric: assumes s: "Symmetric \<rho>" and hw: "W w" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F8P \<phi>"
  unfolding evalP_F8P
  by (simp add: f8_of_symmetric hw s)

lemma f9P_of_reflexive: assumes r: "Reflexive \<rho>" and hw: "W w" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F9P \<phi>"
  unfolding evalP_F9P
  by (simp add: f9_of_reflexive hw r)

lemma f10P_of_reflexive: assumes r: "Reflexive \<rho>" and hw: "W w" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p F10P \<phi> \<psi>"
  unfolding evalP_F10P
  by (simp add: f10_of_reflexive hw r)

subsection\<open>The four formulas of the source joint tests, predicate level\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Joint.Predicate\<close>, together with
\<open>PML.Tests.Joint.ValidOnClass\<close>, whose Lean name is taken by \<open>PMLinHOL_poly_soundness\<close> and which
therefore keeps its namespace as a prefix.\<close>

definition JointValidOnClass :: "('w Relation \<Rightarrow> bool) \<Rightarrow> ('w Relation \<Rightarrow> 'w \<Rightarrow> bool) \<Rightarrow> bool"
  where "JointValidOnClass C \<phi> \<equiv> \<forall>\<rho> w. C \<rho> \<longrightarrow> \<phi> \<rho> w"

text\<open>Joint-test F1: composition of boxed implications.\<close>
definition JointF1 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> bool)
                         \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "JointF1 W \<rho> \<phi> \<psi> \<gamma> w \<equiv>
           Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> \<psi> x) w \<and> Box W \<rho> (\<lambda>x. \<psi> x \<longrightarrow> \<gamma> x) w
             \<longrightarrow> Box W \<rho> (\<lambda>x. \<phi> x \<longrightarrow> \<gamma> x) w"

text\<open>Joint-test F2, the B principle already used in the F1\<open>\<dots>\<close>F10 suite.\<close>
definition JointF2 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "JointF2 W \<rho> \<phi> w \<equiv> Dia W \<rho> (Box W \<rho> \<phi>) w \<longrightarrow> Box W \<rho> (Dia W \<rho> \<phi>) w"

text\<open>Joint-test F3; it is invalid even on S5 frames.\<close>
definition JointF3 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "JointF3 W \<rho> \<phi> w \<equiv> Box W \<rho> (Dia W \<rho> \<phi>) w \<longrightarrow> Dia W \<rho> (Box W \<rho> \<phi>) w"

text\<open>Joint-test F4.\<close>
definition JointF4 :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool"
  where "JointF4 W \<rho> \<phi> w \<equiv> Dia W \<rho> \<phi> w \<longrightarrow> Dia W \<rho> (Dia W \<rho> \<phi>) w"

named_theorems DefJoint
declare JointF1_def[DefJoint] JointF2_def[DefJoint] JointF3_def[DefJoint] JointF4_def[DefJoint]

lemma JointF2_eq_SuiteF2: "JointF2 W \<rho> \<phi> w \<longleftrightarrow> SuiteF2 W \<rho> \<phi> w"
  by (simp add: JointF2_def SuiteF2_def)

theorem JointF1_valid: "JointF1 W \<rho> \<phi> \<psi> \<gamma> w"
  unfolding JointF1_def
  by (simp add: Box_def)

theorem JointF2_of_symmetric: assumes s: "Symmetric \<rho>" and hw: "W w" shows "JointF2 W \<rho> \<phi> w"
  unfolding JointF2_eq_SuiteF2
  by (simp add: f2_of_symmetric hw s)

theorem JointF4_of_reflexive: assumes r: "Reflexive \<rho>" shows "JointF4 W \<rho> \<phi> w"
  unfolding JointF4_def Dia_def using ReflexiveD[OF r] by blast

text\<open>KB4 also proves F4, even though neither KB nor K4 proves it separately.\<close>
theorem JointF4_of_symmetric_transitive: assumes s: "Symmetric \<rho>" and t: "Transitive \<rho>" shows
    "JointF4 W \<rho> \<phi> w"
  unfolding JointF4_def Dia_def using SymmetricD[OF s] TransitiveD[OF t] by blast

subsection\<open>The four formulas of the source joint tests, deep\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Joint.Deep\<close>.\<close>

definition JointF1P :: "'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP"
  where "JointF1P \<phi> \<psi> \<gamma> \<equiv>
           ((\<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)) \<and>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<psi> \<supset>\<^sup>d\<^sup>p \<gamma>))) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<gamma>)"
definition JointF2P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "JointF2P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
definition JointF3P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "JointF3P \<phi> \<equiv> (\<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
definition JointF4P :: "'a PMLP \<Rightarrow> 'a PMLP"
  where "JointF4P \<phi> \<equiv> (\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"

named_theorems DefJointP
declare JointF1P_def[DefJointP] JointF2P_def[DefJointP] JointF3P_def[DefJointP]
  JointF4P_def[DefJointP]

lemma evalP_JointF1P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF1P \<phi> \<psi> \<gamma>
     \<longleftrightarrow> JointF1 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<psi>)
          (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<gamma>) w"
  by (simp add: JointF1P_def JointF1_def DeepToK)
lemma evalP_JointF2P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF2P \<phi> \<longleftrightarrow> JointF2 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: JointF2P_def JointF2_def DeepToK)
lemma evalP_JointF3P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF3P \<phi> \<longleftrightarrow> JointF3 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: JointF3P_def JointF3_def DeepToK)
lemma evalP_JointF4P:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF4P \<phi> \<longleftrightarrow> JointF4 W \<rho> (\<lambda>x. \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>) w"
  by (simp add: JointF4P_def JointF4_def DeepToK)

theorem JointF1P_K: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('w)\<^esub> JointF1P \<phi> \<psi> \<gamma>"
  unfolding ValidP_def by (simp add: evalP_JointF1P JointF1_valid)

theorem JointF2P_KB: assumes s: "Symmetric \<rho>" and hw: "W w" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF2P \<phi>"
  unfolding evalP_JointF2P
  by (simp add: JointF2_of_symmetric hw s)

theorem JointF4P_KT: assumes "Reflexive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF4P \<phi>"
  unfolding evalP_JointF4P by (rule JointF4_of_reflexive[OF assms])

theorem JointF4P_KB4: assumes "Symmetric \<rho>" and "Transitive \<rho>" shows "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p JointF4P \<phi>"
  unfolding evalP_JointF4P by (rule JointF4_of_symmetric_transitive[OF assms])

subsection\<open>S5 validity in the three embeddings\<close>

text\<open>The counterparts of \<open>PML.Tests.Joint.Deep.S5Valid\<close>, \<open>Maximal.S5Valid\<close> and
\<open>Minimal.S5Valid\<close>. The minimal notion keeps the relation and the valuation fixed, as the source
does.\<close>

definition S5ValidP :: "'w itself \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  where "S5ValidP \<tau> \<phi> \<equiv>
           \<forall>(W::'w Universe) \<rho> \<nu> w. W w \<longrightarrow> FrameS5 \<rho> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

definition S5ValidMax :: "('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x \<Rightarrow> bool"
  where "S5ValidMax \<phi> \<equiv> \<forall>W \<rho> \<nu> w. W w \<longrightarrow> FrameS5 \<rho> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>s\<^sup>p \<phi>"

definition S5ValidMin :: "'w Relation \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> bool"
  where "S5ValidMin \<rho> \<phi> \<equiv> FrameS5 \<rho> \<longrightarrow> \<Turnstile>\<^sup>m\<^sup>p \<phi>"

text\<open>Deep and maximal-shallow S5 validity are equivalent.\<close>
theorem deepS5_iff_maxS5:
  "S5ValidP TYPE('w) \<phi> \<longleftrightarrow> S5ValidMax (\<lparr>\<phi>\<rparr>\<^sup>p :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x)"
  by (simp add: S5ValidP_def S5ValidMax_def HoldsMax_def deep_max_pointwise)

text\<open>Deep S5 validity implies validity of the minimal translation in every fixed S5 model; the
valid one-way statement of the source.\<close>
theorem deepS5_to_minS5: fixes \<rho> :: "'w Relation" and \<nu> :: "('a, 'w) Valuation" and \<phi> :: "'a PMLP"
    assumes h: "S5ValidP TYPE('w) \<phi>" shows "S5ValidMin \<rho> (toMin \<rho> \<nu> \<phi>)"
  unfolding S5ValidMin_def
  by (metis HoldsMin_def S5ValidP_def ValidMin_def deep_min_pointwise fullUniverse_apply h)

subsection\<open>The modal cube in the three embeddings\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Joint.Cube\<close>: the combined schemata of each
embedding characterise exactly the corresponding frame class.\<close>

definition MinimalKTB :: "'w Relation \<Rightarrow> bool" where "MinimalKTB \<rho> \<equiv> AxTm \<rho> \<and> AxBm \<rho>"
definition MinimalS4 :: "'w Relation \<Rightarrow> bool" where "MinimalS4 \<rho> \<equiv> AxTm \<rho> \<and> Ax4m \<rho>"
definition MinimalKB4 :: "'w Relation \<Rightarrow> bool" where "MinimalKB4 \<rho> \<equiv> AxBm \<rho> \<and> Ax4m \<rho>"
definition MinimalS5 :: "'w Relation \<Rightarrow> bool"
  where "MinimalS5 \<rho> \<equiv> AxTm \<rho> \<and> AxBm \<rho> \<and> Ax4m \<rho>"

theorem minimalKTB_iff: "MinimalKTB \<rho> \<longleftrightarrow> FrameKTB \<rho>"
  by (simp add: MinimalKTB_def FrameKTB_def Minimal_cM Minimal_cB)
theorem minimalS4_iff: "MinimalS4 \<rho> \<longleftrightarrow> FrameS4 \<rho>"
  by (simp add: MinimalS4_def FrameS4_def Minimal_cM Minimal_c4)
theorem minimalKB4_iff: "MinimalKB4 \<rho> \<longleftrightarrow> FrameKB4 \<rho>"
  by (simp add: MinimalKB4_def FrameKB4_def Minimal_cB Minimal_c4)
theorem minimalS5_iff: "MinimalS5 \<rho> \<longleftrightarrow> FrameS5 \<rho>"
  by (simp add: MinimalS5_def FrameS5_def Minimal_cM Minimal_cB Minimal_c4)

definition MaximalKTB :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "MaximalKTB \<tau> \<rho> \<equiv> AxTsOn \<tau> \<rho> \<and> AxBsOn \<tau> \<rho>"
definition MaximalS4 :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "MaximalS4 \<tau> \<rho> \<equiv> AxTsOn \<tau> \<rho> \<and> Ax4sOn \<tau> \<rho>"
definition MaximalKB4 :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "MaximalKB4 \<tau> \<rho> \<equiv> AxBsOn \<tau> \<rho> \<and> Ax4sOn \<tau> \<rho>"
definition MaximalS5 :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "MaximalS5 \<tau> \<rho> \<equiv> AxTsOn \<tau> \<rho> \<and> AxBsOn \<tau> \<rho> \<and> Ax4sOn \<tau> \<rho>"

text\<open>The correspondences are used from right to left, since their left-hand sides do not fix the
atom type.\<close>
theorem maximalKTB_iff: "MaximalKTB TYPE('a) \<rho> \<longleftrightarrow> FrameKTB \<rho>"
  by (simp add: MaximalKTB_def FrameKTB_def Maximal_cM[symmetric] Maximal_cB[symmetric])
theorem maximalS4_iff: "MaximalS4 TYPE('a) \<rho> \<longleftrightarrow> FrameS4 \<rho>"
  by (simp add: MaximalS4_def FrameS4_def Maximal_cM[symmetric] Maximal_c4[symmetric])
theorem maximalKB4_iff: "MaximalKB4 TYPE('a) \<rho> \<longleftrightarrow> FrameKB4 \<rho>"
  by (simp add: MaximalKB4_def FrameKB4_def Maximal_cB[symmetric] Maximal_c4[symmetric])
theorem maximalS5_iff: "MaximalS5 TYPE('a) \<rho> \<longleftrightarrow> FrameS5 \<rho>"
  by (simp add: MaximalS5_def FrameS5_def Maximal_cM[symmetric] Maximal_cB[symmetric]
        Maximal_c4[symmetric])

definition DeepKTB :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "DeepKTB \<tau> \<rho> \<equiv> AxTdOn \<tau> \<rho> \<and> AxBdOn \<tau> \<rho>"
definition DeepS4 :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "DeepS4 \<tau> \<rho> \<equiv> AxTdOn \<tau> \<rho> \<and> Ax4dOn \<tau> \<rho>"
definition DeepKB4 :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "DeepKB4 \<tau> \<rho> \<equiv> AxBdOn \<tau> \<rho> \<and> Ax4dOn \<tau> \<rho>"
definition DeepS5 :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "DeepS5 \<tau> \<rho> \<equiv> AxTdOn \<tau> \<rho> \<and> AxBdOn \<tau> \<rho> \<and> Ax4dOn \<tau> \<rho>"

text\<open>Lean's reverse directions take an atom; here it is supplied by the logic, as in
\<open>Deep_cM_reverse\<close>. The three correspondences are first combined into equivalences, so that no
automatic tool has the two implications of one correspondence available at the same time.\<close>

lemma Deep_cM: "Reflexive \<rho> \<longleftrightarrow> AxTdOn TYPE('a) \<rho>"
  by (rule iffI[OF Deep_cM_forward Deep_cM_reverse])
lemma Deep_cB: "Symmetric \<rho> \<longleftrightarrow> AxBdOn TYPE('a) \<rho>"
  by (rule iffI[OF Deep_cB_forward Deep_cB_reverse])
lemma Deep_c4: "Transitive \<rho> \<longleftrightarrow> Ax4dOn TYPE('a) \<rho>"
  by (rule iffI[OF Deep_c4_forward Deep_c4_reverse])

theorem deepKTB_iff: "DeepKTB TYPE('a) \<rho> \<longleftrightarrow> FrameKTB \<rho>"
  by (simp add: DeepKTB_def FrameKTB_def Deep_cM[symmetric] Deep_cB[symmetric])
theorem deepS4_iff: "DeepS4 TYPE('a) \<rho> \<longleftrightarrow> FrameS4 \<rho>"
  by (simp add: DeepS4_def FrameS4_def Deep_cM[symmetric] Deep_c4[symmetric])
theorem deepKB4_iff: "DeepKB4 TYPE('a) \<rho> \<longleftrightarrow> FrameKB4 \<rho>"
  by (simp add: DeepKB4_def FrameKB4_def Deep_cB[symmetric] Deep_c4[symmetric])
theorem deepS5_iff: "DeepS5 TYPE('a) \<rho> \<longleftrightarrow> FrameS5 \<rho>"
  by (simp add: DeepS5_def FrameS5_def Deep_cM[symmetric] Deep_cB[symmetric]
        Deep_c4[symmetric])

subsection\<open>The S4 typo of the source joint tests\<close>

text\<open>In \<open>PMLinHOL_joint_tests\<close> the object-level definitions named \<open>S4d\<close>, \<open>S4s\<close> and \<open>S4m\<close>
accidentally combine B and 4, not T and 4. These definitions make that source-level choice
explicit; the counterparts of \<open>PML.Tests.Joint.SourceS4Typo\<close>.\<close>

definition MinimalSchema :: "'w Relation \<Rightarrow> bool"
  where "MinimalSchema \<rho> \<equiv> AxBm \<rho> \<and> Ax4m \<rho>"
definition MaximalSchema :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "MaximalSchema \<tau> \<rho> \<equiv> AxBsOn \<tau> \<rho> \<and> Ax4sOn \<tau> \<rho>"
definition DeepSchema :: "'a itself \<Rightarrow> 'w Relation \<Rightarrow> bool"
  where "DeepSchema \<tau> \<rho> \<equiv> AxBdOn \<tau> \<rho> \<and> Ax4dOn \<tau> \<rho>"

theorem minimalSchema_iff_KB4: "MinimalSchema \<rho> \<longleftrightarrow> FrameKB4 \<rho>"
  using minimalKB4_iff by (simp add: MinimalSchema_def MinimalKB4_def)
theorem maximalSchema_iff_KB4: "MaximalSchema TYPE('a) \<rho> \<longleftrightarrow> FrameKB4 \<rho>"
  using maximalKB4_iff by (simp add: MaximalSchema_def MaximalKB4_def)
theorem deepSchema_iff_KB4: "DeepSchema TYPE('a) \<rho> \<longleftrightarrow> FrameKB4 \<rho>"
  using deepKB4_iff by (simp add: DeepSchema_def DeepKB4_def)

subsection\<open>The global schemata of the source joint tests are false\<close>

text\<open>The source abbreviations \<open>KTd \<equiv> AxTd\<close>, \<open>KBd \<equiv> AxBd\<close> and \<open>S5d \<equiv> AxTd \<and> AxBd \<and> Ax4d\<close>, and
their maximal-shallow analogues, quantify over every accessibility relation, because \<open>\<Turnstile>\<^sup>d\<close> and
\<open>\<Turnstile>\<^sup>s\<close> do. They are therefore false, and every lemma of \<open>PMLinHOL_joint_tests\<close> of the form
\<open>assumes KTd shows \<open>\<dots>\<close>\<close> is vacuous. The following facts make this explicit for the concrete
two-world, one-atom instance; the counterparts of \<open>PML.Tests.Joint.GlobalSource\<close>. Since the two
worlds are the constructors of the datatype \<open>Two\<close>, their distinctness is a theorem and the
statements are unconditional.\<close>

definition S5d :: bool
  where "S5d \<equiv> AxTd TYPE(unit) TYPE(Two) \<and> AxBd TYPE(unit) TYPE(Two)
                 \<and> Ax4d TYPE(unit) TYPE(Two)"
definition S5s :: bool
  where "S5s \<equiv> AxTs TYPE(unit) TYPE(Two) \<and> AxBs TYPE(unit) TYPE(Two)
                 \<and> Ax4s TYPE(unit) TYPE(Two)"
definition F3d :: bool
  where "F3d \<equiv> \<forall>\<phi>::unit PMLP. \<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE(Two)\<^esub> JointF3P \<phi>"

theorem not_KTd: "\<not> AxTd TYPE(unit) TYPE(Two)" by (rule not_AxTd)

theorem not_KBd: "\<not> AxBd TYPE(unit) TYPE(Two)"
  by (rule not_AxBd[where a = Two_a and b = Two_b]) simp

theorem not_K4d: "\<not> Ax4d TYPE(unit) TYPE(Two)"
  by (rule not_Ax4d[where a = Two_a and b = Two_b]) simp

theorem not_S5d: "\<not> S5d" by (simp add: S5d_def not_KTd)

theorem not_S5s: "\<not> S5s" by (simp add: S5s_def not_AxTs)

text\<open>Joint-test F3 fails even on S5 frames; the restatement of
\<open>boxDiamond_to_diamondBox_fails_in_S5\<close>.\<close>
theorem F3_fails_even_S5: "\<not> JointF3 fullUniverse universalTwo onlyA2 Two_a"
  using boxDiamond_to_diamondBox_fails_in_S5 by (simp add: JointF3_def)

text\<open>\<open>F3d\<close> is false: the universal two-world frame is an S5 countermodel.\<close>
theorem not_F3d: "\<not> F3d"
  by (metis Box_fullUniverse[of arrow "Dia fullUniverse arrow (\<lambda>R. \<langle>fullUniverse,arrow,undefined\<rangle>,R
      \<Turnstile>\<^sup>d\<^sup>p undefined)" Two_b] Dia_fullUniverse[of arrow "Box fullUniverse arrow (\<lambda>R.
      \<langle>fullUniverse,arrow,undefined\<rangle>,R \<Turnstile>\<^sup>d\<^sup>p undefined)" Two_b] F3d_def JointF3_def[of fullUniverse
      arrow "\<lambda>R. \<langle>fullUniverse,arrow,undefined\<rangle>,R \<Turnstile>\<^sup>d\<^sup>p undefined" Two_b] Two.simps(2) ValidP_def[of
      "TYPE('a)" "JointF3P undefined"] arrow_def[of Two_b] evalP_JointF3P[of fullUniverse arrow
      undefined Two_b undefined] fullUniverse_apply)

text\<open>Yet the source lemma \<open>assumes S5d shows F3d\<close> holds, vacuously.\<close>
theorem S5d_proves_F3d: "S5d \<Longrightarrow> F3d" using not_S5d by blast

subsection\<open>Joint counterexamples\<close>

text\<open>The counterparts of the members of \<open>PML.Tests.Joint.Counterexamples\<close>.\<close>

text\<open>The reverse fixed-model S5 transfer of the source is false: a minimal translation can be true
in one fixed S5 model while the deep formula is not valid in all S5 models.\<close>
theorem minS5_does_not_imply_deepS5:
  "\<exists>(\<rho>::One Relation) (\<nu>::(unit, One) Valuation) (\<phi>::unit PMLP).
     S5ValidMin \<rho> (toMin \<rho> \<nu> \<phi>) \<and> \<not> S5ValidP TYPE(One) \<phi>"
  by (metis FrameS5_def ReflexiveD S5ValidMin_def S5ValidP_def emptyOne_def evalP.simps(2)
      loopOne_reflexive loopOne_symmetric loopOne_transitive)

text\<open>Joint F4 fails in K4.\<close>
theorem F4_fails_K4: "\<not> JointF4 fullUniverse arrow onlyB2 Two_a"
  using diamond_to_diamondDiamond_fails_in_K4 by (simp add: JointF4_def)

text\<open>Joint F4 also fails in KB.\<close>
theorem F4_fails_KB: "\<not> JointF4 fullUniverse twoCycle onlyB2 Two_a"
  using diamond_to_diamondDiamond_fails_in_KB by (simp add: JointF4_def)

subsection\<open>Alignment with the modal-cube frame classes\<close>

text\<open>At every world type, the theorems of each logic are valid on the frame class of
\<open>PML.Tests.Correspondence\<close>; the counterparts of \<open>KT_valid_on_cube\<close>, \<open>\<dots>\<close>,
\<open>S5_valid_on_cube\<close>.\<close>

theorem KT_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>" shows "ValidOnClass (FrameKT :: 'w Relation \<Rightarrow> bool)
    \<phi>"
  using KT_valid[OF assms] by (simp add: ValidOnClass_def FrameKT_def)

theorem KB_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<phi>" shows "ValidOnClass (FrameKB :: 'w Relation \<Rightarrow> bool)
    \<phi>"
  using KB_valid[OF assms] by (simp add: ValidOnClass_def FrameKB_def)

theorem K4_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>" shows "ValidOnClass (FrameK4 :: 'w Relation \<Rightarrow> bool)
    \<phi>"
  using K4_valid[OF assms] by (simp add: ValidOnClass_def FrameK4_def)

theorem KTB_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>" shows "ValidOnClass (FrameKTB :: 'w Relation \<Rightarrow>
    bool) \<phi>"
  using KTB_valid[OF assms] by (simp add: ValidOnClass_def FrameKTB_def)

theorem KB4_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>" shows "ValidOnClass (FrameKB4 :: 'w Relation \<Rightarrow>
    bool) \<phi>"
  using KB4_valid[OF assms] by (simp add: ValidOnClass_def FrameKB4_def)

theorem S4_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>" shows "ValidOnClass (FrameS4 :: 'w Relation \<Rightarrow> bool)
    \<phi>"
  using S4_valid[OF assms] by (simp add: ValidOnClass_def FrameS4_def)

theorem S5_valid_on_cubeP: assumes "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>" shows "ValidOnClass (FrameS5 :: 'w Relation \<Rightarrow> bool)
    \<phi>"
  using S5_valid[OF assms]
  by (simp add: ValidOnClass_def FrameS5_def EquivalenceFrame_def)

text\<open>Theorems of S5 are valid in the S5 sense of the joint tests.\<close>
theorem S5_jointValid: assumes "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>" shows "S5ValidP TYPE('w) \<phi>"
  using S5_valid[OF assms]
  by (auto simp: S5ValidP_def ValidOnClass_def FrameS5_def EquivalenceFrame_def)

subsection\<open>The simplification bundle of the countermodels\<close>

text\<open>The separation theorems below are stated over the one-element atom type, as Lean's
\<open>abbrev p\<close> is; the atom \<open>p\<close>, the carriers, the frames and the valuations all come from
\<open>PMLinHOL_poly_countermodels\<close>.\<close>

text\<open>The simplification bundle that evaluates a deep formula on one of the finite carriers: the
Isabelle counterpart of Lean's \<open>finite_model\<close> tactic.\<close>
lemmas finite_model = DefFP DefDP FramesP PredsP Carriers
  Reflexive_def Symmetric_def Transitive_def

subsection\<open>Non-derivability of the characteristic schemata\<close>

text\<open>T is not a theorem of K: the irreflexive arrow frame.\<close>
theorem T_not_in_KP: "\<not> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  by (rule not_deriv_of_counterexample[OF K_sound, where \<rho> = arrow and W = fullUniverse
        and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model)

text\<open>T is not a theorem of KB4: the empty one-world frame.\<close>
theorem T_not_in_KB4P: "\<not> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  by (rule not_deriv_of_counterexample[OF KB4_sound, where \<rho> = emptyOne and W = fullUniverse
        and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (simp_all add: finite_model)

theorem T_not_in_KBP: "\<not> \<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  using T_not_in_KB4P weaken_logic[OF _ KB_sub_KB4] by blast

theorem T_not_in_K4P: "\<not> \<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  using T_not_in_KB4P weaken_logic[OF _ K4_sub_KB4] by blast

text\<open>B is not a theorem of S4: the reflexive transitive fork, with the atom true only at the
root.\<close>
theorem B_not_in_S4P: "\<not> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF S4_sound, where \<rho> = preorderFork
        and W = fullUniverse and w = Three_a and \<nu> = "\<lambda>_. onlyA3"])
     (simp_all add: finite_model)

theorem B_not_in_KTP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  using B_not_in_S4P weaken_logic[OF _ KT_sub_S4] by blast

theorem B_not_in_K4P: "\<not> \<turnstile>\<^sup>p\<^bsub>K4P\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  using B_not_in_S4P weaken_logic[OF _ K4_sub_S4] by blast

theorem B_not_in_KP: "\<not> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  using B_not_in_S4P weaken_logic[OF _ K_sub] by blast

text\<open>4 is not a theorem of KTB: the reflexive symmetric path.\<close>
theorem Four_not_in_KTBP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF KTB_sound, where \<rho> = path and W = fullUniverse
        and w = Three_a and \<nu> = "\<lambda>_. aAndB3"])
     (simp_all add: finite_model)

theorem Four_not_in_KTP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  using Four_not_in_KTBP weaken_logic[OF _ KT_sub_KTB] by blast

text\<open>4 is not a theorem of KB: the symmetric two-cycle.\<close>
theorem Four_not_in_KBP: "\<not> \<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF KB_sound, where \<rho> = twoCycle and W = fullUniverse
        and w = Two_a and \<nu> = "\<lambda>_. onlyB2"])
     (simp_all add: finite_model)

theorem Four_not_in_KP: "\<not> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  using Four_not_in_KBP weaken_logic[OF _ K_sub] by blast

text\<open>5 is not a theorem of S4: the reflexive transitive fork.\<close>
theorem Five_not_in_S4P: "\<not> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF S4_sound, where \<rho> = preorderFork
        and W = fullUniverse and w = Three_a and \<nu> = "\<lambda>_. onlyB3"])
     (simp_all add: finite_model)

text\<open>5 is not a theorem of KTB: the reflexive symmetric path, seen from its centre.\<close>
theorem Five_not_in_KTBP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  by (rule not_deriv_of_counterexample[OF KTB_sound, where \<rho> = path and W = fullUniverse
        and w = Three_b and \<nu> = "\<lambda>_. onlyA3"])
     (simp_all add: finite_model)

theorem Five_not_in_KTP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  using Five_not_in_KTBP weaken_logic[OF _ KT_sub_KTB] by blast

subsection\<open>Non-derivability from the existing finite countermodels\<close>

text\<open>F3, \<open>\<diamond>\<box>\<phi> \<supset> \<box>\<phi>\<close>, is not a theorem of S4.\<close>
theorem F3_not_in_S4P: "\<not> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> F3P p"
  by (rule not_deriv_of_counterexample[OF S4_sound, where \<rho> = preorderFork
        and W = fullUniverse and w = Three_a and \<nu> = "\<lambda>_. aAndB3"])
     (simp_all add: finite_model)

text\<open>F3 is not a theorem of KTB either.\<close>
theorem F3_not_in_KTBP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> F3P p"
  by (rule not_deriv_of_counterexample[OF KTB_sound, where \<rho> = star and W = fullUniverse
        and w = Three_a and \<nu> = "\<lambda>_. aAndB3"])
     (simp_all add: finite_model)

text\<open>F1, \<open>\<diamond>\<diamond>\<phi> \<supset> \<diamond>\<phi>\<close>, is not a theorem of KTB.\<close>
theorem F1_not_in_KTBP: "\<not> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> F1P p"
  by (rule not_deriv_of_counterexample[OF KTB_sound, where \<rho> = path and W = fullUniverse
        and w = Three_a and \<nu> = "\<lambda>_. onlyC3"])
     (simp_all add: finite_model)

text\<open>F2, \<open>\<diamond>\<box>\<phi> \<supset> \<box>\<diamond>\<phi>\<close>, is not a theorem of K.\<close>
theorem F2_not_in_KP: "\<not> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> F2P p"
  by (rule not_deriv_of_counterexample[OF K_sound, where \<rho> = arrow and W = fullUniverse
        and w = Two_a and \<nu> = "\<lambda>_ _. False"])
     (simp_all add: finite_model)

text\<open>F6, \<open>(\<box>(\<phi> \<supset> \<psi>) \<and> \<diamond>\<box>\<not>\<psi>) \<supset> \<not>\<diamond>\<psi>\<close>, is not a theorem of S4. Two atoms are needed, so the
atom type is \<^typ>\<open>bool\<close>; the two atoms are the constructors of a datatype and therefore provably
distinct, which is what makes this instance the genuine two-atom one.\<close>
theorem F6_not_in_S4P: "\<not> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> F6P (True\<^sup>d\<^sup>p) (False\<^sup>d\<^sup>p)"
  by (rule not_deriv_of_counterexample[OF S4_sound, where \<rho> = preorderFork
        and W = fullUniverse and w = Three_a
        and \<nu> = "\<lambda>b. if b then nowhere3 else onlyB3"])
     (simp_all add: finite_model)

text\<open>Modal collapse \<open>\<phi> \<supset> \<box>\<phi>\<close> is not a theorem of K.\<close>
theorem collapse_not_in_KP: "\<not> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p"
  by (rule not_deriv_of_counterexample[OF K_sound, where \<rho> = arrow and W = fullUniverse
        and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
     (simp_all add: finite_model)

text\<open>Löb's axiom is not a theorem of K: a reflexive singleton.\<close>
theorem loeb_not_in_KP: "\<not> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> FormulaLoebP p"
  by (rule not_deriv_of_counterexample[OF K_sound, where \<rho> = loopOne and W = fullUniverse
        and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (simp_all add: finite_model FormulaLoebP_def)

subsection\<open>Strictness of the modal cube\<close>

text\<open>\<open>Ax\<^sub>1\<close> is a proper sublogic of \<open>Ax\<^sub>2\<close>: every theorem of the first is a theorem of the second,
and some theorem of the second is not a theorem of the first. \<open>ProperSublogic\<close> and the
introduction rule \<open>ProperSublogicOverI_of_sub\<close>, which takes the inclusion in the schema-inclusion
form in which \<open>PMLinHOL_poly_calculi\<close> states the inclusions of the cube, come from
\<open>PMLinHOL_poly_countermodels\<close>, as they do in Lean, where \<open>PML.Tests.Calculus\<close> defines
\<open>ProperSublogic\<close> once for every later test module.\<close>

text\<open>The schema instances that witness the strict inclusions.\<close>

lemma T_in_KTP: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>"
  by (rule ax) (simp add: KTP_def SchemaT_intro)
lemma B_in_KBP: "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: KBP_def SchemaB_intro)
lemma Four_in_K4P: "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: K4P_def SchemaFour_intro)
lemma T_in_KTBP: "\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>"
  by (rule ax) (simp add: KTBP_def SchemaT_intro)
lemma B_in_KTBP: "\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: KTBP_def SchemaB_intro)
lemma T_in_S4P: "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>"
  by (rule ax) (simp add: S4P_def SchemaT_intro)
lemma Four_in_S4P: "\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: S4P_def SchemaFour_intro)
lemma B_in_KB4P: "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: KB4P_def SchemaB_intro)
lemma Four_in_KB4P: "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: KB4P_def SchemaFour_intro)
lemma Five_in_S5P: "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: S5P_def SchemaFive_intro)
lemma T_in_KTB4P: "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>"
  by (rule ax) (simp add: KTB4P_def SchemaT_intro)
lemma B_in_KTB4P: "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: KTB4P_def SchemaB_intro)
lemma Four_in_KTB4P: "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  by (rule ax) (simp add: KTB4P_def SchemaFour_intro)

theorem K_lt_KTP: "ProperSublogic KP KTP"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF K_sub T_in_KTP T_not_in_KP])
theorem K_lt_KBP: "ProperSublogic KP KBP"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF K_sub B_in_KBP B_not_in_KP])
theorem K_lt_K4P: "ProperSublogic KP K4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF K_sub Four_in_K4P Four_not_in_KP])
theorem KT_lt_S4P: "ProperSublogic KTP S4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KT_sub_S4 Four_in_S4P Four_not_in_KTP])
theorem K4_lt_S4P: "ProperSublogic K4P S4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF K4_sub_S4 T_in_S4P T_not_in_K4P])
theorem KT_lt_KTBP: "ProperSublogic KTP KTBP"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KT_sub_KTB B_in_KTBP B_not_in_KTP])
theorem KB_lt_KTBP: "ProperSublogic KBP KTBP"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KB_sub_KTB T_in_KTBP T_not_in_KBP])
theorem KB_lt_KB4P: "ProperSublogic KBP KB4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KB_sub_KB4 Four_in_KB4P Four_not_in_KBP])
theorem K4_lt_KB4P: "ProperSublogic K4P KB4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF K4_sub_KB4 B_in_KB4P B_not_in_K4P])
theorem KT_lt_S5P: "ProperSublogic KTP S5P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KT_sub_S5 Five_in_S5P Five_not_in_KTP])
theorem S4_lt_KTB4P: "ProperSublogic S4P KTB4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF S4_sub_KTB4 B_in_KTB4P B_not_in_S4P])
theorem KTB_lt_KTB4P: "ProperSublogic KTBP KTB4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KTB_sub_KTB4 Four_in_KTB4P Four_not_in_KTBP])
theorem KB4_lt_KTB4P: "ProperSublogic KB4P KTB4P"
  unfolding ProperSublogic_def
  by (rule ProperSublogicOverI_of_sub[OF KB4_sub_KTB4 T_in_KTB4P T_not_in_KB4P])

text\<open>S4 and KB4 are incomparable: T separates them in one direction and B in the other.\<close>
theorem S4_KB4_incomparableP:
  "(\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>))
     \<and> (\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>))"
  using B_in_KB4P B_not_in_S4P T_in_S4P T_not_in_KB4P by blast

text\<open>S4 and KTB are incomparable: 4 separates them in one direction and B in the other.\<close>
theorem S4_KTB_incomparableP:
  "(\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>))
     \<and> (\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>))"
  using B_in_KTBP B_not_in_S4P Four_in_S4P Four_not_in_KTBP by auto

text\<open>The 5 schema separates S5 from S4 and from KTB.\<close>
theorem S5_not_sub_S4P: "\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>)"
  using Five_in_S5P Five_not_in_S4P by blast

theorem S5_not_sub_KTBP: "\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>)"
  using Five_in_S5P Five_not_in_KTBP by blast

subsection\<open>Failure of the deduction theorem\<close>

text\<open>With necessitation a global hypothesis \<open>\<phi>\<close> yields \<open>\<box>\<phi>\<close>, but the implication \<open>\<phi> \<supset> \<box>\<phi>\<close>, modal
collapse, is not derivable.\<close>

theorem hyp_derives_boxP: "(\<lambda>\<chi>. \<chi> = p) \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p p"
  by (rule hyp_box)

theorem deduction_theorem_failsP:
  "\<exists>\<phi> \<psi>::unit PMLP. ((\<lambda>\<chi>. \<chi> = \<phi>) \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<psi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<psi>)"
  using hyp_derives_boxP collapse_not_in_KP by blast

text\<open>Global soundness still accounts for the hypothesis: in every model in which the atom is
globally true, its necessitation is globally true.\<close>
theorem hyp_box_globally_soundP: assumes "GlobalTrueP W \<rho> \<nu> p" shows "GlobalTrueP W \<rho> \<nu> (\<box>\<^sup>d\<^sup>p p)"
  by (rule soundness[OF hyp_derives_boxP K_sound]) (simp_all add: assms)

end
