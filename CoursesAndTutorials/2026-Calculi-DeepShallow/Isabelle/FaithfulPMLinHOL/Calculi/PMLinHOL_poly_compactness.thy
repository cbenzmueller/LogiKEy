(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Compactness\label{sec:poly_compactness}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Compactness.lean\<close>.

Compactness is a corollary of model existence: a set of formulas each of whose finite subsets is
satisfiable on a frame class is consistent, by soundness, and therefore satisfiable at an admitted
world of the canonical model, by model existence. The theorem is stated for every logic whose
canonical relation lies in the frame class; the satisfying model is always the canonical one, over
the canonical world type \<open>'a Canon\<close>.

\<^bold>\<open>Finite collections are lists.\<close> Under the encoding fixed by \<open>PMLinHOL_poly_calculi\<close> a finite
collection is a \<^emph>\<open>list\<close>, so \<open>SatisfiableP\<close> takes a formula predicate and finite satisfiability
quantifies over lists, \<open>\<forall>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<Gamma> \<chi>) \<longrightarrow> \<dots>\<close>, with the list turned into a predicate by the
\<open>ofListP\<close> of \<open>PMLinHOL_poly_abstract_consistency\<close>. Finite satisfiability is therefore a notion of
its own rather than a premise inlined at each use: as in Lean, this theory has both the definition
\<open>FinitelySatisfiable\<close> and the equivalence \<open>satisfiable_iff_finitelySatisfiable\<close>.

\<^bold>\<open>Two world types where Lean has a quantified one.\<close> Lean's \<open>Satisfiable\<close> begins
\<open>\<exists> (World : Type v)\<close>, \<open>\<dots>\<close>, and its \<open>Cls\<close> is a \<^emph>\<open>family\<close> \<open>\<forall> World : Type v, FrameClass World\<close>.
Isabelle/HOL cannot quantify over types inside a formula, so \<open>SatisfiableP\<close> fixes the world type
through the type of the class, \<open>'w FrameClass\<close>, and the class is supplied once per type where Lean
supplies the family once. In \<open>compactness\<close> the hypothesis is therefore stated for an arbitrary but
fixed world type \<open>'w\<close> and the conclusion for the canonical world type \<open>'a Canon\<close>, with the class
given twice; the mono-typed form is \<open>satisfiable_iff_finitelySatisfiable\<close>, at \<open>'a Canon\<close>, which
is the instance that model existence produces. This is the same restriction that
\<open>PMLinHOL_poly_logic\<close>, \<open>PMLinHOL_poly_completeness\<close> and \<open>PMLinHOL_poly_cube\<close> record for the
Lean statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close>.

\<^bold>\<open>Names.\<close> Those of the Lean module, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> on \<open>Satisfiable\<close>,
which becomes \<open>SatisfiableP\<close>, while \<open>FinitelySatisfiable\<close> keeps Lean's name.
\<open>FinitelySatisfiable.of_satisfiable\<close> becomes \<open>FinitelySatisfiable_of_satisfiable\<close>, the namespace
being flattened. Everything else is Lean's name verbatim:
\<open>consistent_of_finitelySatisfiable\<close>, \<open>compactness\<close>, \<open>satisfiable_iff_finitelySatisfiable\<close>, and the
five instances \<open>K_compactness\<close>, \<open>KT_compactness\<close>, \<open>KD_compactness\<close>, \<open>S4_compactness\<close> and
\<open>S5_compactness\<close>. Lean's \<open>Logic.compactness\<close>, a member of the namespace \<open>Logic\<close> taking a bundled
logic and a \<open>Logic.Canonical\<close> instance, becomes \<open>LogicP_compactness\<close>, a theorem outside the locale
taking \<open>CanonicalLogicP Ax C\<close> as an assumption; it is outside because the generic locale of
\<open>PMLinHOL_poly_logic\<close> is not this theory's to extend, and \<open>iff_of_frames\<close> there is already a theorem
of that shape.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_compactness
  imports PMLinHOL_poly_cube
begin

subsection\<open>Satisfiability and finite satisfiability\<close>

text\<open>Satisfiability of a set of formulas at an admitted world of some model over the class \<open>C\<close>;
the counterpart of \<open>Satisfiable\<close>. Lean's existential quantifier over the world type becomes the
type variable \<open>'w\<close> of the class.\<close>

definition SatisfiableP :: "'w FrameClass \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool"
  where "SatisfiableP C \<Gamma> \<equiv> \<exists>W \<rho> \<nu> w. C W \<rho> \<and> W w \<and> (\<forall>\<chi>. \<Gamma> \<chi> \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>)"

text\<open>Every finite subset is satisfiable. A finite subset is a \<^emph>\<open>list\<close> of members, turned
into a formula predicate by \<open>ofListP\<close>.\<close>

definition FinitelySatisfiable :: "'w FrameClass \<Rightarrow> 'a FormulaSetP \<Rightarrow> bool"
  where "FinitelySatisfiable C \<Gamma>
           \<equiv> \<forall>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<Gamma> \<chi>) \<longrightarrow> SatisfiableP C (ofListP L)"

text\<open>A satisfiable set is finitely satisfiable; the counterpart of
\<open>FinitelySatisfiable.of_satisfiable\<close>.\<close>

theorem FinitelySatisfiable_of_satisfiable: assumes h: "SatisfiableP C (\<Gamma> :: 'a FormulaSetP)" shows
    "FinitelySatisfiable C \<Gamma>"
  using h unfolding FinitelySatisfiable_def SatisfiableP_def by fastforce

subsection\<open>Finite satisfiability implies consistency\<close>

text\<open>A finitely satisfiable set is consistent in every logic that is sound for the
class.\<close>

theorem consistent_of_finitelySatisfiable: assumes hs: "SchemaSoundOnP (C :: 'w FrameClass) Ax" and
    h: "FinitelySatisfiable C (\<Gamma> :: 'a FormulaSetP)" shows "ConsistentP Ax \<Gamma>"
  unfolding ConsistentP_def
proof (rule notI)
  assume "InconsistentP Ax \<Gamma>"
  then obtain L \<phi> where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<Gamma> \<chi>"
      "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>" "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<not>\<^sup>d\<^sup>p \<phi>)"
    unfolding InconsistentP_def by blast
  obtain W \<rho> \<nu> w where m: "C W \<rho>" "W w" "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>"
    using h L(1) unfolding FinitelySatisfiable_def SatisfiableP_def by auto
  have v: "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p impListP L \<phi>"
    and v': "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p impListP L (\<not>\<^sup>d\<^sup>p \<phi>)"
    using soundness_theorem_on[OF L(2) hs] soundness_theorem_on[OF L(3) hs] m
    unfolding ValidOnFrames_def by blast+
  show False using v v' m(3) by (simp add: eval_impList)
qed

subsection\<open>The compactness theorem\<close>

text\<open>Compactness: a finitely satisfiable set is satisfiable, namely at an admitted world of the
canonical model of any logic that is sound for the class and whose canonical relation lies in
it.\<close>

theorem compactness: assumes hs: "SchemaSoundOnP (C :: 'w FrameClass) (Ax :: 'a Schema)" and hc: "C'
    fullUniverse (canonRP (ConsistentP Ax))" and h: "FinitelySatisfiable C (\<Gamma> :: 'a FormulaSetP)"
    shows "SatisfiableP (C' :: ('a Canon) FrameClass) \<Gamma>"
  using IsACC.model_existence[OF consistent_acc
          consistent_of_finitelySatisfiable[OF hs h]]
  by (metis CanonWorld_def SatisfiableP_def canonEval_full_iff fullUniverse_apply hc)

text\<open>Satisfiability and finite satisfiability coincide on the class. Here the two world types
of \<open>compactness\<close> are the same one, the canonical world type, because an equivalence cannot hold
between two types at once.\<close>

theorem satisfiable_iff_finitelySatisfiable: assumes hs: "SchemaSoundOnP (C :: ('a Canon)
    FrameClass) Ax" and hc: "C fullUniverse (canonRP (ConsistentP Ax))" shows "SatisfiableP C (\<Gamma> ::
    'a FormulaSetP) \<longleftrightarrow> FinitelySatisfiable C \<Gamma>"
  by (metis FinitelySatisfiable_of_satisfiable compactness[where C = C and C' = C, OF hs hc])

text\<open>Compactness for a bundled logic; the counterpart of \<open>Logic.compactness\<close>. The soundness field
and the canonicity fact of the bundle are exactly the two hypotheses of \<open>compactness\<close>, so every
one of the fifteen logics interpreted in \<open>PMLinHOL_poly_logic\<close> and \<open>PMLinHOL_poly_cube\<close>, and the
two of \<open>PMLinHOL_poly_extensions\<close>, is compact by one application of this theorem.\<close>

theorem LogicP_compactness: assumes L: "CanonicalLogicP Ax (C :: ('a Canon) FrameClass)" and h:
    "FinitelySatisfiable C (\<Gamma> :: 'a FormulaSetP)" shows "SatisfiableP C \<Gamma>"
  using CanonicalLogicP.canon_self CanonicalLogicP_def L LogicP.sound compactness h by blast

subsection\<open>Instances for the modal cube\<close>

text\<open>Five instances, each one application of \<open>LogicP_compactness\<close> to the bundle of the logic
concerned. The frame classes are all frames for K, and the reflexive, the serial bounded, the
reflexive transitive and the equivalence frames for the four logics above it.\<close>

text\<open>Compactness on all frames, the logic K.\<close>
theorem K_compactness: assumes h: "FinitelySatisfiable (\<lambda>(W :: ('a Canon) Universe) \<rho>. True) (\<Gamma> ::
    'a FormulaSetP)" shows "SatisfiableP (\<lambda>(W :: ('a Canon) Universe) \<rho>. True) \<Gamma>"
  by (rule LogicP_compactness[OF KP.CanonicalLogicP_axioms h])

text\<open>Compactness on the reflexive frames, KT.\<close>
theorem KT_compactness: assumes h: "FinitelySatisfiable (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho>)
    (\<Gamma> :: 'a FormulaSetP)" shows "SatisfiableP (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho>) \<Gamma>"
  by (rule LogicP_compactness[OF KTP.CanonicalLogicP_axioms h])

text\<open>Compactness on the frames serial within the admitted worlds, KD.\<close>
theorem KD_compactness: assumes h: "FinitelySatisfiable (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W
    \<rho>) (\<Gamma> :: 'a FormulaSetP)" shows "SatisfiableP (\<lambda>(W :: ('a Canon) Universe) \<rho>. SerialOn W \<rho>) \<Gamma>"
  by (rule LogicP_compactness[OF KDP.CanonicalLogicP_axioms h])

text\<open>Compactness on the reflexive transitive frames, S4.\<close>
theorem S4_compactness: assumes h: "FinitelySatisfiable (\<lambda>(W :: ('a Canon) Universe) \<rho>. Reflexive \<rho>
    \<and> Transitive \<rho>) (\<Gamma> :: 'a FormulaSetP)" shows "SatisfiableP (\<lambda>(W :: ('a Canon) Universe) \<rho>.
    Reflexive \<rho> \<and> Transitive \<rho>) \<Gamma>"
  by (rule LogicP_compactness[OF S4P.CanonicalLogicP_axioms h])

text\<open>Compactness on the equivalence frames, S5.\<close>
theorem S5_compactness: assumes h: "FinitelySatisfiable (\<lambda>(W :: ('a Canon) Universe) \<rho>.
    EquivalenceFrame \<rho>) (\<Gamma> :: 'a FormulaSetP)" shows "SatisfiableP (\<lambda>(W :: ('a Canon) Universe) \<rho>.
    EquivalenceFrame \<rho>) \<Gamma>"
  by (rule LogicP_compactness[OF S5P.CanonicalLogicP_axioms h])

end
