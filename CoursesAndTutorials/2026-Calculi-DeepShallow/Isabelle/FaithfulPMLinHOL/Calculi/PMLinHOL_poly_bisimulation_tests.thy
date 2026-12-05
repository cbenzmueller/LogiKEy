(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: bisimulations on finite frames\label{sec:poly_bisimulation_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Bisimulation.lean\<close>. It instances
the invariance theorem and the Hennessy--Milner theorem of \<open>PMLinHOL_poly_bisimulation\<close> on the
finite frames of the test suite:

  \<^item> the reflexive singleton and the irreflexive two-cycle are bisimilar, so no modal formula
    separates a reflexive point from an irreflexive one --- reflexivity is definable by a schema on
    frames, but not by a formula at a pointed model;
  \<^item> the reflexive singleton and the isolated world are not bisimilar, since \<open>\<box>\<bottom>\<close> separates them
    and bisimilar worlds satisfy the same formulas; this direction is invariance, not the
    Hennessy--Milner theorem.

The Lean module takes the world types \<open>One\<close> and \<open>Two\<close> and the frames \<open>loopOne\<close>, \<open>emptyOne\<close> and
\<open>twoCycle\<close> from \<open>PML/Tests/Countermodels.lean\<close>, and so does this theory: they come from
\<open>PMLinHOL_poly_countermodels\<close>, the counterpart of that module, as \<^theory_text>\<open>datatype\<close>s and as relations
on them, so that the worlds are \<open>One_w\<close>, \<open>Two_a\<close> and \<open>Two_b\<close>, the counterparts
of Lean's \<open>One.w\<close>, \<open>Two.a\<close> and \<open>Two.b\<close>. The Lean module is mirrored completely, the
Hennessy--Milner instances included.

The names are those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> on
\<open>loop_twoCycle_bisimP\<close>, \<open>loop_twoCycle_modEquivP\<close>, \<open>no_formula_separates_irreflexiveP\<close> and
\<open>no_bisim_empty_loopP\<close>. \<open>allTrue\<close>, \<open>T_holds_on_twoCycle\<close>, \<open>boxBot_separates\<close>,
\<open>one_imageFinite\<close>, \<open>two_imageFinite\<close>, \<open>loop_twoCycle_bisim_of_modEquiv\<close> and
\<open>not_modEquiv_empty_loop\<close> keep Lean's name; members of Lean's namespace \<open>Frames\<close> are flattened,
as elsewhere in the polymorphic layer.

Image-finiteness of the two frames comes from \<open>imageFinite_of_list\<close>, with the lists
\<open>[One_w]\<close> and \<open>[Two_a, Two_b]\<close> that exhaust the two world types, exactly as the Lean module uses
\<open>[One.w]\<close> and \<open>[Two.a, Two.b]\<close>.\<close>

theory PMLinHOL_poly_bisimulation_tests
  imports PMLinHOL_poly_bisimulation PMLinHOL_poly_countermodels
begin

subsection\<open>The valuation\<close>

text\<open>The constant valuation making the single atom true everywhere. The atom type is
\<open>unit\<close>, as in Lean. The frames are \<open>loopOne\<close>, \<open>emptyOne\<close> and
\<open>twoCycle\<close> of \<open>PMLinHOL_poly_countermodels\<close>; the counterparts of \<open>Frames.loopOne\<close>,
\<open>Frames.emptyOne\<close> and \<open>Frames.twoCycle\<close>.\<close>

definition allTrue :: "(unit, 'w) Valuation" where "allTrue \<equiv> \<lambda>_ _. True"

lemma allTrue_apply [simp]: "allTrue a w" by (simp add: allTrue_def)

subsection\<open>The reflexive singleton and the irreflexive two-cycle\<close>

text\<open>The total relation is a bisimulation between the reflexive singleton and the two-cycle; the
counterpart of \<open>loop_twoCycle_bisim\<close>.\<close>

lemma loop_twoCycle_bisimP:
  "Bisim fullUniverse loopOne allTrue fullUniverse twoCycle allTrue
     (\<lambda>(_::One) (_::Two). True)"
  by (simp add: Bisim_iff loopOne_def twoCycle_def Two_forall_iff Two_exists_iff
                One_forall_iff One_exists_iff)

text\<open>Every formula has the same truth value at the reflexive point and at the irreflexive points;
the counterpart of \<open>loop_twoCycle_modEquiv\<close>.\<close>

theorem loop_twoCycle_modEquivP:
  "\<langle>fullUniverse,loopOne,allTrue\<rangle>,One_w \<Turnstile>\<^sup>d\<^sup>p \<phi>
     \<longleftrightarrow> \<langle>fullUniverse,twoCycle,allTrue\<rangle>,Two_a \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  by (rule bisim_invariance[OF loop_twoCycle_bisimP]) simp

text\<open>In particular the T instance \<open>\<box>p \<supset> p\<close> holds at the irreflexive point \<open>Two_a\<close>, although the
frame is not reflexive.\<close>

theorem T_holds_on_twoCycle:
  "\<langle>fullUniverse,twoCycle,allTrue\<rangle>,Two_a \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p ((())\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (())\<^sup>d\<^sup>p"
  by (rule loop_twoCycle_modEquivP[THEN iffD1]) simp

text\<open>Irreflexivity of a point is not expressible by a modal formula: no formula is true at the
irreflexive point of the two-cycle and false at the reflexive singleton; the counterpart of
\<open>no_formula_separates_irreflexive\<close>.\<close>

theorem no_formula_separates_irreflexiveP:
  "\<not> (\<exists>\<phi>. \<langle>fullUniverse,twoCycle,allTrue\<rangle>,Two_a \<Turnstile>\<^sup>d\<^sup>p \<phi> \<and>
           \<not> \<langle>fullUniverse,loopOne,allTrue\<rangle>,One_w \<Turnstile>\<^sup>d\<^sup>p \<phi>)"
  using loop_twoCycle_modEquivP by blast

subsection\<open>The reflexive singleton and the isolated world\<close>

text\<open>\<open>\<box>\<bottom>\<close> separates the isolated world from the reflexive singleton.\<close>

theorem boxBot_separates:
  "\<langle>fullUniverse,emptyOne,allTrue\<rangle>,One_w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<bottom>\<^sup>d\<^sup>p ()) \<and>
   \<not> \<langle>fullUniverse,loopOne,allTrue\<rangle>,One_w \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<bottom>\<^sup>d\<^sup>p ())"
  by (simp add: evalP_BotP emptyOne_def loopOne_def)

text\<open>Hence no bisimulation relates the two points; the counterpart of \<open>no_bisim_empty_loop\<close>.\<close>

theorem no_bisim_empty_loopP:
  "\<not> (\<exists>Z. Bisim fullUniverse emptyOne allTrue fullUniverse loopOne allTrue Z \<and> Z One_w One_w)"
  by (meson bisim_invariance boxBot_separates)

subsection\<open>The Hennessy--Milner theorem on the finite frames\<close>

text\<open>Both world types are exhausted by a list, so every model over them is image-finite.\<close>

theorem one_imageFinite: "ImageFinite (W :: One Universe) \<rho>"
  by (rule imageFinite_of_list[of "[One_w]"]) (simp add: One_forall_iff)

theorem two_imageFinite: "ImageFinite (W :: Two Universe) \<rho>"
  by (rule imageFinite_of_list[of "[Two_a, Two_b]"]) (simp add: Two_forall_iff)

text\<open>On the finite frames, modal equivalence and bisimilarity coincide: the points of the
reflexive singleton and of the two-cycle are modally equivalent, and therefore related by some
bisimulation, which the Hennessy--Milner theorem provides without constructing it by hand.\<close>

theorem loop_twoCycle_bisim_of_modEquiv:
  "\<exists>Z. Bisim fullUniverse loopOne allTrue fullUniverse twoCycle allTrue Z \<and> Z One_w Two_a"
  using loop_twoCycle_bisimP by auto

text\<open>Conversely, the isolated world and the reflexive singleton are not modally
equivalent.\<close>

theorem not_modEquiv_empty_loop:
  "\<not> ModEquiv fullUniverse emptyOne allTrue fullUniverse loopOne allTrue One_w One_w"
  by (metis ModEquivD boxBot_separates)

subsection\<open>Invariance is a property of the translations, not of all shallow formulas\<close>

text\<open>The predicate \<open>\<lambda>x. x = a\<close>, a formula of the minimal shallow embedding, and
\<open>\<lambda>W \<rho> \<nu> x. x = a\<close>, one of the maximal shallow embedding, separate the two worlds of the
two-cycle, which the total relation relates as a bisimulation. The counterparts of Lean's
\<open>sepMin\<close>, \<open>sepMax\<close> and \<open>shallow_not_bisim_invariant\<close>. The Lean theorem
\<open>hennessy_milner_needs_atoms\<close> has no counterpart here: every type of HOL is non-empty.\<close>

definition sepMin :: "Two \<Rightarrow> bool" where "sepMin x \<equiv> x = Two_a"

definition sepMax :: "Two Universe \<Rightarrow> Two Relation \<Rightarrow> (unit, Two) Valuation \<Rightarrow> Two \<Rightarrow> bool"
  where "sepMax W \<rho> \<nu> x \<equiv> x = Two_a"

theorem shallow_not_bisim_invariant:
  "Bisim fullUniverse twoCycle allTrue fullUniverse twoCycle allTrue (\<lambda>(_::Two) (_::Two). True)
   \<and> (sepMin Two_a \<and> \<not> sepMin Two_b)
   \<and> (sepMax fullUniverse twoCycle allTrue Two_a \<and> \<not> sepMax fullUniverse twoCycle allTrue Two_b)"
  by (simp add: Bisim_iff twoCycle_def Two_forall_iff Two_exists_iff sepMin_def sepMax_def)

end
