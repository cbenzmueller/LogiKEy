(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: derivability by completeness\label{sec:poly_completeness_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Completeness.lean\<close>,
polymorphic in the atom type \<open>'a\<close>.

Soundness turns a countermodel into a non-derivability theorem; completeness turns a validity proof
into a derivation. With both in place every derivability question about the logics of the cube is
settled semantically, and the theory collects what that settles:

  \<^item> the characteristic schemata of each presentation of S5 as theorems of the other, which are the
    derivability questions that the Hilbert lemmas leave open;
  \<^item> each test formula F1\<open>\<dots>\<close>F10, for arbitrary argument formulas, as a theorem of a logic of the
    cube whose frame class validates it, and of two where two incomparable logics do;
  \<^item> three basic modal principles --- the diamond form of distribution, Sider's example 6.10 and
    the contraposition rule --- as theorems of K;
  \<^item> the consistency of K, which follows from soundness alone, and the nonemptiness of the universe
    of admitted worlds of the canonical model of K;
  \<^item> one instance of strong completeness for local consequence;
  \<^item> the per-logic completeness, soundness-and-completeness and strong completeness theorems of
    \<open>PMLinHOL_poly_completeness\<close>, restated verbatim and each discharged by one generic theorem of
    the locale \<open>CanonicalLogicP\<close> of \<open>PMLinHOL_poly_logic\<close> applied to the bundle of the logic.

\<^bold>\<open>What comes from elsewhere.\<close> The ten deeply embedded test formulas \<open>F1P\<close>\<open>\<dots>\<close>\<open>F10P\<close> and the frame
conditions \<open>f1P_of_transitive\<close>\<open>\<dots>\<close>\<open>f10P_of_reflexive\<close> that validate them are those of
\<open>PMLinHOL_poly_calculi_tests\<close>, and the single atom \<open>p\<close> of the two consistency statements is the
one declared in \<open>PMLinHOL_poly_countermodels\<close>, the counterpart of
\<open>PML/Tests/Countermodels.lean\<close>; neither is declared again here. The encoding of collections of
formulas is the one stated in the header of \<open>PMLinHOL_poly_calculi\<close>, whose suffix convention no
name below needs: the twenty-two of the first four groups are free of clashes, and the twenty-four
demonstrations of the last group carry the suffix \<open>_bundle\<close> because their statements are those of
named theorems of \<open>PMLinHOL_poly_completeness\<close>.

\<^bold>\<open>The atom type.\<close> The theorems about schemata hold for an arbitrary atom type \<open>'a\<close> and are stated
so. The two consistency statements name the atom \<open>p\<close> and are therefore statements about the atom
type \<open>unit\<close>, as in Lean.

\<^bold>\<open>The two routes to a derivation.\<close> The schemata of the alternative S5 presentation are obtained
from \<open>S5_iff_KTB4\<close>, which identifies the theorems of the two presentations; everything else is
obtained from the weak completeness theorem of the logic concerned, applied to a validity proof.
The validity proofs of the three basic principles are carried out here, by unfolding the truth
definition.\<close>

theory PMLinHOL_poly_completeness_tests
  imports PMLinHOL_poly_cube PMLinHOL_poly_calculi_tests PMLinHOL_poly_logic
begin

subsection\<open>The two presentations of S5\<close>

text\<open>The B and 4 schemata are theorems of S5 in its presentation by T and 5, and the 5 schema is a
theorem of S5 in its presentation by T, B and 4. In each case the schema is an axiom of the one
presentation, and \<open>S5_iff_KTB4\<close> carries the resulting theorem over to the other.\<close>

text\<open>The B schema is a theorem of S5 presented by T and 5; the counterpart of
\<open>PML.Tests.Completeness.S5_derives_B\<close>.\<close>

theorem S5_derives_B: "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  using B_in_KTB4P S5_iff_KTB4 by blast

text\<open>The 4 schema is a theorem of S5 presented by T and 5; the counterpart of
\<open>PML.Tests.Completeness.S5_derives_Four\<close>.\<close>

theorem S5_derives_Four: "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  using Four_in_KTB4P S5_iff_KTB4 by blast

text\<open>The 5 schema is a theorem of S5 presented by T, B and 4; the counterpart of
\<open>PML.Tests.Completeness.KTB4_derives_Five\<close>.\<close>

theorem KTB4_derives_Five: "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<diamond>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP)) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
  using Five_in_S5P S5_iff_KTB4 by auto

subsection\<open>The F1--F10 matrix at the level of theorems\<close>

text\<open>Each test formula, for arbitrary argument formulas, is a theorem of a logic of the cube whose
frame class validates it, and of two where two incomparable logics do: F4 in KB and K4, F8 in KT
and KB, and F3 in K5 as well as in KB4. Each proof is the weak completeness theorem of the logic
applied to the frame-condition lemma of \<open>PMLinHOL_poly_calculi_tests\<close>: the completeness theorem
leaves the validity of the formula on the frame class, and the frame-condition lemma discharges it
at the world type \<open>'a Canon\<close> of the canonical model.

The counterparts of \<open>PML.Tests.Completeness.F1_in_K4\<close>, \<open>PML.Tests.Completeness.F2_in_KB\<close>,
\<open>PML.Tests.Completeness.F3_in_KB4\<close>, \<open>PML.Tests.Completeness.F3_in_K5\<close>,
\<open>PML.Tests.Completeness.F4_in_KB\<close>,
\<open>PML.Tests.Completeness.F4_in_K4\<close>, \<open>PML.Tests.Completeness.F5_in_K4\<close>,
\<open>PML.Tests.Completeness.F6_in_KB4\<close>, \<open>PML.Tests.Completeness.F7_in_KB4\<close>,
\<open>PML.Tests.Completeness.F8_in_KT\<close>, \<open>PML.Tests.Completeness.F8_in_KB\<close>,
\<open>PML.Tests.Completeness.F9_in_KT\<close> and \<open>PML.Tests.Completeness.F10_in_KT\<close>.\<close>

theorem F1_in_K4: "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> F1P (\<phi> :: 'a PMLP)"
  by (rule K4_complete) (unfold ValidOnClass_def, blast intro: f1P_of_transitive)

theorem F2_in_KB: "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> F2P (\<phi> :: 'a PMLP)"
  by (rule KB_complete) (unfold ValidOnClass_def, blast intro: f2P_of_symmetric)

theorem F3_in_KB4: "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> F3P (\<phi> :: 'a PMLP)"
  by (rule KB4_complete) (unfold ValidOnClass_def, blast intro: f3P_of_symmetric_transitive)

theorem F3_in_K5: "\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> F3P (\<phi> :: 'a PMLP)"
  by (rule K5_complete) (unfold ValidOnClass_def, blast intro: f3P_of_euclidean)

theorem F4_in_KB: "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> F4P (\<phi> :: 'a PMLP)"
  by (rule KB_complete) (unfold ValidOnClass_def, blast intro: f4P_of_symmetric)

theorem F4_in_K4: "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> F4P (\<phi> :: 'a PMLP)"
  by (rule K4_complete) (unfold ValidOnClass_def, blast intro: f4P_of_transitive)

theorem F5_in_K4: "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> F5P (\<phi> :: 'a PMLP) \<psi>"
  by (rule K4_complete) (unfold ValidOnClass_def, blast intro: f5P_of_transitive)

theorem F6_in_KB4: "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> F6P (\<phi> :: 'a PMLP) \<psi>"
  by (rule KB4_complete) (unfold ValidOnClass_def, blast intro: f6P_of_symmetric_transitive)

theorem F7_in_KB4: "\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> F7P (\<phi> :: 'a PMLP)"
  by (rule KB4_complete) (unfold ValidOnClass_def, blast intro: f7P_of_symmetric_transitive)

theorem F8_in_KT: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> F8P (\<phi> :: 'a PMLP)"
  by (rule KT_complete) (unfold ValidOnClass_def, blast intro: f8P_of_reflexive)

theorem F8_in_KB: "\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> F8P (\<phi> :: 'a PMLP)"
  by (rule KB_complete) (unfold ValidOnClass_def, blast intro: f8P_of_symmetric)

theorem F9_in_KT: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> F9P (\<phi> :: 'a PMLP)"
  by (rule KT_complete) (unfold ValidOnClass_def, blast intro: f9P_of_reflexive)

theorem F10_in_KT: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> F10P (\<phi> :: 'a PMLP) \<psi>"
  by (rule KT_complete) (unfold ValidOnClass_def, blast intro: f10P_of_reflexive)

text\<open>F3 is also a theorem of S5, whose canonical frame is an equivalence frame and therefore both
symmetric and transitive, and hence a theorem of the alternative presentation KTB4 as well. The
counterparts of \<open>PML.Tests.Completeness.F3_in_S5\<close> and \<open>PML.Tests.Completeness.F3_in_KTB4\<close>.\<close>

theorem F3_in_S5: "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> F3P (\<phi> :: 'a PMLP)"
  by (rule S5_complete)
    (unfold ValidOnClass_def EquivalenceFrame_def,
      blast intro: f3P_of_symmetric_transitive)

theorem F3_in_KTB4: "\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> F3P (\<phi> :: 'a PMLP)"
  using F3_in_S5 S5_iff_KTB4 by blast

subsection\<open>Basic modal principles as theorems of K\<close>

text\<open>Three principles of the minimal normal modal logic, each valid at every world type and
therefore, by weak completeness of K, a theorem of K. Validity is established by unfolding the
truth definition and the truth conditions of the derived connectives.\<close>

text\<open>The diamond form of the distribution axiom, \<open>\<box>(\<phi> \<supset> \<psi>) \<supset> (\<diamond>\<phi> \<supset> \<diamond>\<psi>)\<close>; the counterpart
of \<open>PML.Tests.Completeness.K_Dia_in_K\<close>.\<close>

theorem K_Dia_in_K:
  "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<box>\<^sup>d\<^sup>p ((\<phi> :: 'a PMLP) \<supset>\<^sup>d\<^sup>p \<psi>)) \<supset>\<^sup>d\<^sup>p ((\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p \<psi>)"
  by (rule K_complete) (auto simp: ValidP_def evalP_DiaP)

text\<open>Example 6.10 of Sider, \<open>\<box>\<phi> \<supset> (\<diamond>\<psi> \<supset> \<diamond>(\<phi> \<and> \<psi>))\<close>; the counterpart of
\<open>PML.Tests.Completeness.Sider610_in_K\<close>.\<close>

theorem Sider610_in_K:
  "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> :: 'a PMLP) \<supset>\<^sup>d\<^sup>p ((\<diamond>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (\<phi> \<and>\<^sup>d\<^sup>p \<psi>))"
  by (rule K_complete) (auto simp: ValidP_def evalP_DiaP evalP_AndP)

text\<open>The contraposition rule \<open>(\<phi> \<supset> \<psi>) \<supset> (\<not>\<psi> \<supset> \<not>\<phi>)\<close>; the counterpart of
\<open>PML.Tests.Completeness.HCderived4_in_K\<close>.\<close>

theorem HCderived4_in_K:
  "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> ((\<phi> :: 'a PMLP) \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<phi>)"
  by (rule K_complete) (auto simp: ValidP_def)

subsection\<open>Consistency of the calculi\<close>

text\<open>K does not derive the negation of \<open>p \<supset> p\<close>; in particular K is consistent. This needs
soundness only: the one-world model in which the atom holds everywhere refutes the negation. The
counterpart of \<open>PML.Tests.Completeness.K_consistent\<close>.\<close>

theorem K_consistent: "\<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<not>\<^sup>d\<^sup>p (p \<supset>\<^sup>d\<^sup>p p))"
  by (rule not_deriv_of_counterexample[OF K_sound,
        where W = "fullUniverse :: unit Universe" and \<rho> = "\<lambda>_ _. True"
          and \<nu> = "\<lambda>_ _. True" and w = "()"])
    simp_all

text\<open>The canonical model of K admits a world: \<open>{p}\<close> is consistent, so the Lindenbaum construction
extends it to a maximal consistent set, which is an admitted world. Consistency of \<open>{p}\<close> is the
underivability of \<open>\<not>p\<close>: a list of members of \<open>{p}\<close> deriving both \<open>\<psi>\<close> and \<open>\<not>\<psi>\<close> yields
\<open>p \<supset> \<psi>\<close> and \<open>p \<supset> \<not>\<psi>\<close>, and reductio turns those into \<open>\<not>p\<close>, which the one-world model refutes.
The counterpart of \<open>PML.Tests.Completeness.canon_K_nonempty\<close>, whose Lean statement is the
nonemptiness of the subtype of maximal members, which here is the nonemptiness of the universe
predicate that replaces it.\<close>

theorem canon_K_nonempty: "\<exists>H. CanonWorld (ConsistentP (KP :: unit Schema)) H"
  using IsACC.model_existence T_not_in_KP consistent_acc consistent_single_neg by blast

subsection\<open>Strong completeness for local consequence, on an instance\<close>

text\<open>\<open>p\<close> follows from the hypothesis set \<open>singleP p\<close> by finitely many of its members, over the
class of all relations and the logic K: one application of \<open>local_strong_completeness_of_class\<close>,
whose semantic premise is the hypothesis read at \<open>p\<close> itself. The list is not inspected; what is
exercised is that the theorem applies to a concrete class, set and formula. The counterpart of
\<open>p_of_single_p_local\<close>.\<close>

lemma p_of_single_p_local:
  "\<exists>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> singleP p \<chi>) \<and> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> impListP L p)"
  by (rule local_strong_completeness_of_class[where Cls = "\<lambda>_. True"]) simp_all

subsection\<open>The per-logic theorems from the bundles\<close>

text\<open>This is the point of \<open>PMLinHOL_poly_logic\<close>. The statements below are, verbatim, those of the
per-logic theorems that \<open>PMLinHOL_poly_completeness\<close> proves one logic at a time ---
\<open>K_complete\<close>, \<open>KT_complete\<close>, \<open>\<dots>\<close>, \<open>KTB4_complete\<close>, then \<open>K_iff\<close>, \<open>\<dots>\<close>, \<open>KTB4_iff\<close>, then
\<open>KT_strong_complete\<close>, \<open>\<dots>\<close> --- and each is here discharged by a single application of a generic
theorem of \<open>CanonicalLogicP\<close> to the interpretation of the logic concerned. The names belong to
\<open>PMLinHOL_poly_completeness\<close>, which keeps them; the demonstrations carry the suffix \<open>_bundle\<close>, and
what they show is that one generic proof does for all nine. \<open>S5_iff_KTB4\<close>, which that theory
obtains from \<open>S5_iff\<close> and \<open>KTB4_iff\<close>, is here one application of \<open>iff_of_frames\<close> to the two
bundles, which is how Lean obtains it as well. Lean has no counterparts of these demonstrations: its
per-logic theorems are themselves the applications, as the header of \<open>PML/Logic.lean\<close> says.\<close>

text\<open>The nine weak completeness theorems.\<close>

lemma K_complete_bundle: "\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> (\<phi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  by (rule KP.complete) (simp add: ValidOnFrames_def ValidP_def)

lemma KT_complete_bundle:
  "ValidOnClass (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
  by (rule KTP.complete) (simp add: validOnClass_iff_validOnFrames)

lemma KB_complete_bundle:
  "ValidOnClass (Symmetric :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KBP\<^esub> \<phi>"
  by (rule KBP.complete) (simp add: validOnClass_iff_validOnFrames)

lemma K4_complete_bundle:
  "ValidOnClass (Transitive :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<phi>"
  by (rule K4P.complete) (simp add: validOnClass_iff_validOnFrames)

lemma KTB_complete_bundle:
  "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Symmetric \<rho>) (\<phi> :: 'a PMLP)
         \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> \<phi>"
  by (rule KTBP.complete) (simp add: validOnClass_iff_validOnFrames)

lemma KB4_complete_bundle:
  "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>) (\<phi> :: 'a PMLP)
         \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> \<phi>"
  by (rule KB4P.complete) (simp add: validOnClass_iff_validOnFrames)

lemma S4_complete_bundle:
  "ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>) (\<phi> :: 'a PMLP)
         \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
  by (rule S4P.complete) (simp add: validOnClass_iff_validOnFrames)

lemma S5_complete_bundle:
  "ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a PMLP)
         \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
  by (rule S5P.complete) (simp add: validOnClass_iff_validOnFrames)

lemma KTB4_complete_bundle:
  "ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) (\<phi> :: 'a PMLP)
         \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi>"
  by (rule KTB4P.complete) (simp add: validOnClass_iff_validOnFrames)

text\<open>The nine soundness-and-completeness equivalences.\<close>

lemma K_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<Turnstile>\<^sup>d\<^sup>p\<^bsub>TYPE('a Canon)\<^esub> \<phi>)"
  unfolding KP.iff by (simp add: ValidOnFrames_def ValidP_def)

lemma KT_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (Reflexive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  unfolding KTP.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma KB_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (Symmetric :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  unfolding KBP.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma K4_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (Transitive :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  unfolding K4P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma KTB_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Symmetric \<rho>) \<phi>"
  unfolding KTBP.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma KB4_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  unfolding KB4P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma S4_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (\<lambda>\<rho>::('a Canon) Relation. Reflexive \<rho> \<and> Transitive \<rho>) \<phi>"
  unfolding S4P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma S5_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  unfolding S5P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

lemma KTB4_iff_bundle: "(\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP))
         \<longleftrightarrow> ValidOnClass (EquivalenceFrame :: ('a Canon) Relation \<Rightarrow> bool) \<phi>"
  unfolding KTB4P.iff by (rule validOnClass_iff_validOnFrames[symmetric])

text\<open>The two presentations of S5, from the two bundles.\<close>

lemma S5_iff_KTB4_bundle: "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> \<phi>)"
  by (rule iff_of_frames[OF S5P.CanonicalLogicP_axioms KTB4P.CanonicalLogicP_axioms]) simp

text\<open>Three of the nine strong completeness theorems; the remaining six differ only in the frame
condition.\<close>

lemma K_strong_complete_bundle:
  assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>.
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)"
  shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  by (rule KP.strong_complete) (rule h)

lemma KT_strong_complete_bundle:
  assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. Reflexive \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)"
  shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<phi>"
  by (rule KTP.strong_complete) (rule h)

lemma S5_strong_complete_bundle:
  assumes h: "\<And>(W::('a Canon) Universe) \<rho> \<nu>. EquivalenceFrame \<rho> \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W \<rho> \<nu> (\<phi> :: 'a PMLP)"
  shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>"
  by (rule S5P.strong_complete) (rule h)

text\<open>The inclusions of \<open>PMLinHOL_poly_calculi\<close> have semantic counterparts: every theorem of KT and
of K4 is a theorem of S4, because the reflexive transitive frames are reflexive and are
transitive. These are applications of \<open>le_of_frames\<close>, as in Lean.\<close>

lemma KT_le_S4_bundle: "\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
  by (rule S4P.le_of_frames[OF KTP.LogicP_axioms]) simp_all

lemma K4_le_S4_bundle: "\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP) \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>"
  by (rule S4P.le_of_frames[OF K4P.LogicP_axioms]) simp_all

end
