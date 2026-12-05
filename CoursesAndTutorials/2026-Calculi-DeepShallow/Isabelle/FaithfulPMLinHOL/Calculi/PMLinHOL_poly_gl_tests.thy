(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: GL\label{sec:poly_gl_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/GL.lean\<close>. GL is separated from
its neighbours by the two one-world frames. The isolated world is transitive and conversely
well-founded, and there \<open>\<box>p\<close> holds vacuously: T is not a theorem of GL, and neither is the
consistency statement \<open>\<not>\<box>\<bottom>\<close>. The reflexive world is transitive and reflexive and refutes Löb's
schema, so K4 \<open><\<close> GL and S4 does not prove Löb either. Put together, GL and S4 are incomparable:
each proves something the other does not.

\<^bold>\<open>What comes from below.\<close> The carrier \<open>One\<close> with its exhaustiveness lemma, the frames \<open>loopOne\<close>
and \<open>emptyOne\<close> with their transitivity and the valuation \<open>falseOne\<close> come from
\<open>PMLinHOL_poly_countermodels\<close>, the counterpart of \<open>PML/Tests/Countermodels.lean\<close>, and so do
\<open>ProperSublogic\<close> with its introduction rule \<open>ProperSublogicI\<close>, which Lean builds by hand at each
use, and the single atom \<open>p\<close>, which every Lean test module declares for itself; the fact bundle
\<open>finite_model\<close> of \<open>PMLinHOL_poly_calculi_tests\<close>, the counterpart of Lean's tactic of that name, is
extended here to \<open>finite_model_gl\<close>, which the proofs use. The one frame fact added here is
\<open>emptyOne_converseWellFounded\<close>, the only use the development makes of converse well-foundedness on
a concrete frame.

\<^bold>\<open>Derivability the other way.\<close> Löb's schema is an axiom of GL and the T instance an axiom of S4,
so the positive halves of the separations are immediate, through \<open>SchemaLoeb_intro\<close> and the
\<open>T_in_S4P\<close> of \<open>PMLinHOL_poly_calculi_tests\<close>. \<open>K_dist_in_GL\<close> is the exception: it is settled
semantically, through the completeness equivalence \<open>GL_iff\<close>, over the uncountable atom type
\<open>nat \<Rightarrow> bool\<close>, which is where the finite-model completeness of GL is put to work.\<close>

theory PMLinHOL_poly_gl_tests
  imports PMLinHOL_poly_gl PMLinHOL_poly_calculi_tests
begin

text\<open>The simplifier set for the finite countermodels, as in \<open>PMLinHOL_poly_cube_tests\<close>: the
equations of the derived connectives together with the carrier and frame equations. The
frame-condition definitions are deliberately absent --- the \<open>finite_model\<close> bundle of
\<open>PMLinHOL_poly_calculi_tests\<close> carries \<open>Transitive_def\<close>, and handing a frame condition to the
simplifier is the one thing that does not terminate here (Sect.~\<open>par:automation\<close> of the paper).
The conditions enter as the proved facts \<open>emptyOne_transitive\<close> and \<open>loopOne_transitive\<close>
instead.\<close>

lemmas finite_model_gl =
  evalP_DiaP evalP_TopP evalP_BotP evalP_OrP evalP_AndP
  Carriers FramesP PredsP

text\<open>The isolated world is conversely well-founded: it has no successors, so the induction
hypothesis is vacuous. The counterpart of \<open>PML.Tests.GL.emptyOne_converseWellFounded\<close>.\<close>

lemma emptyOne_converseWellFounded: "ConverseWellFounded emptyOne"
  by (simp add: ConverseWellFounded_def emptyOne_def)

text\<open>T is not a theorem of GL: at the isolated world \<open>\<box>p\<close> holds vacuously.\<close>

theorem T_not_in_GL: "\<not> \<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  by (rule not_deriv_of_counterexample[OF GL_sound, where \<rho> = emptyOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (rule conjI[OF emptyOne_transitive emptyOne_converseWellFounded],
      simp_all add: finite_model_gl)

text\<open>GL does not prove its own consistency \<open>\<not>\<box>\<bottom>\<close>: at the isolated world \<open>\<box>\<bottom>\<close> holds vacuously.\<close>

theorem Con_not_in_GL: "\<not> \<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<bottom>\<^sup>d\<^sup>p ()))"
  by (rule not_deriv_of_counterexample[OF GL_sound, where \<rho> = emptyOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (rule conjI[OF emptyOne_transitive emptyOne_converseWellFounded],
      simp_all add: finite_model_gl)

text\<open>Löb's schema is not a theorem of K4: the reflexive one-world frame is transitive.\<close>

theorem Loeb_not_in_K4: "\<not> \<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p"
  by (rule not_deriv_of_counterexample[OF K4_sound, where \<rho> = loopOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (rule loopOne_transitive,
      simp_all add: finite_model_gl)

text\<open>Löb's schema is not a theorem of S4 either: that frame is reflexive as well.\<close>

theorem Loeb_not_in_S4: "\<not> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p"
  by (rule not_deriv_of_counterexample[OF S4_sound, where \<rho> = loopOne
        and W = fullUniverse and w = One_w and \<nu> = "\<lambda>_. falseOne"])
     (rule conjI[OF loopOne_reflexive loopOne_transitive],
      simp_all add: finite_model_gl)

text\<open>K4 is a proper sublogic of GL: the inclusion is \<open>K4_sub_GL\<close> of \<open>PMLinHOL_poly_gl\<close>, and Löb's
schema is a theorem of GL that is not one of K4.\<close>

theorem K4_lt_GL: "ProperSublogic K4P GL"
  by (metis (no_types, opaque_lifting) GL_def GL_iff_maxValid K4_iff_maxValid Loeb_not_in_K4
      ProperSublogicI SchemaLoeb_intro SchemaUnion_apply ax)

text\<open>GL and S4 are incomparable: Löb's schema is a theorem of the first and not of the second, and
the T instance a theorem of the second and not of the first.\<close>

theorem GL_S4_incomparable:
  "(\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<phi>) \<and> \<not> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>)
     \<and> (\<exists>\<phi>::unit PMLP. (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<phi>) \<and> \<not> \<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<phi>)"
  by (metis GL_def Loeb_not_in_S4 SchemaLoeb_intro T_in_S4P T_not_in_GL deriv_iff_deriv_union hyp)

text\<open>Two facts that Lean states as anonymous \<^verbatim>\<open>example\<close>s and this theory as anonymous lemmas: GL
proves \<open>\<box>p \<supset> \<box>\<box>p\<close> through its 4 axiom, and the finite model property turns the non-theorem T into
a bounded finite countermodel.\<close>

lemma "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  by (rule ax) (simp add: GL_def SchemaFour_intro)

lemma "FiniteCountermodelP (\<lambda>W (\<rho>::(unit Canon) Relation).
         Transitive \<rho> \<and> ConverseWellFounded \<rho>) (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  by (rule GL_fmp[OF T_not_in_GL])

text\<open>Over the uncountable atom type \<^typ>\<open>nat \<Rightarrow> bool\<close> GL is still complete for its frames: here
the K distribution axiom, settled semantically through \<open>GL_iff\<close>.\<close>

theorem K_dist_in_GL:
  fixes a b :: "nat \<Rightarrow> bool"
  shows "\<turnstile>\<^sup>p\<^bsub>GL\<^esub> \<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p \<supset>\<^sup>d\<^sup>p b\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (b\<^sup>d\<^sup>p))"
  by (rule GL_iff[THEN iffD2]) (auto simp: ValidOnClass_def)

end
