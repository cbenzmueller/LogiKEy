-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Soundness
import PML.HilbertLemmas
import PML.Tests.Countermodels
import PML.Tests.Correspondence
import PML.Tests.FormulaSuite
import PML.Tests.Joint

/-!
# Tests: countermodels and non-derivability

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`.

Soundness turns every semantic countermodel of the test suite into a
*non-derivability* theorem.  This module collects:

- the alignment of the soundness frame classes with the modal-cube classes of
  `PML.Tests.Correspondence`;
- non-derivability of each characteristic schema in the logics that lack it;
- non-derivability results obtained directly from the finite countermodels in
  `PML.Tests.Countermodels`, including the CADE test formulas F1, F2, F3, and
  F6, modal collapse, and Löb's axiom;
- strictness of the inclusions in the modal cube at the level of theorems;
- the failure of the deduction theorem for global hypotheses.

**What the suite takes from here.**  The atom `p`, the `Predicates`,
`ProperSublogic` and the `finite_model` tactic are declared for reuse: a
`macro_rules` wrapper over the semantics, the frames, the valuations and the
`forall_iff` lemmas.  It names what the parallel theory bundles as the
`named_theorems` `DefK`, `FramesP`, `PredsP` and `Carriers`, collected there
under the name `finite_model` as well.
-/

namespace PML.Tests.Calculus

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates
open scoped PML.DeepModal

/-! ## Alignment with the modal-cube frame classes -/

section Alignment

variable {Atom : Type v} {World : Type u}

/-- At every world type, the theorems of `KT` are valid on the frame class
`PML.Tests.Correspondence.KT`. -/
theorem KT_valid_on_cube {φ : Formula Atom} (h : ⊢[KT] φ) :
    ValidOnClass World PML.Tests.Correspondence.KT φ :=
  KT_valid h

theorem KB_valid_on_cube {φ : Formula Atom} (h : ⊢[KB] φ) :
    ValidOnClass World PML.Tests.Correspondence.KB φ :=
  KB_valid h

theorem K4_valid_on_cube {φ : Formula Atom} (h : ⊢[K4] φ) :
    ValidOnClass World PML.Tests.Correspondence.K4 φ :=
  K4_valid h

theorem KTB_valid_on_cube {φ : Formula Atom} (h : ⊢[KTB] φ) :
    ValidOnClass World PML.Tests.Correspondence.KTB φ :=
  KTB_valid h

theorem KB4_valid_on_cube {φ : Formula Atom} (h : ⊢[KB4] φ) :
    ValidOnClass World PML.Tests.Correspondence.KB4 φ :=
  KB4_valid h

theorem S4_valid_on_cube {φ : Formula Atom} (h : ⊢[S4] φ) :
    ValidOnClass World PML.Tests.Correspondence.S4 φ :=
  S4_valid h

theorem S5_valid_on_cube {φ : Formula Atom} (h : ⊢[S5] φ) :
    ValidOnClass World PML.Tests.Correspondence.S5 φ :=
  S5_valid h

/-- The S5 frame class of the soundness module is the one used by the joint
and cube tests. -/
theorem equivalenceFrame_eq_S5 :
    (EquivalenceFrame : Relation World → Prop) = PML.Tests.Correspondence.S5 :=
  rfl

/-- Theorems of S5 are valid in the S5 sense of the joint tests. -/
theorem S5_jointValid {φ : Formula Atom} (h : ⊢[S5] φ) :
    PML.Tests.Joint.Deep.S5Valid (World := World) φ := by
  intro W R V w hw hR
  exact S5_valid h W R V w hR hw

end Alignment

/-! ## The simplification bundle of the countermodels

The separation theorems below are stated over the one-element atom type, so
the atom `p` is declared here, together with the one extra valuation `onlyA3`
and the tactic that evaluates a deep formula on a finite carrier.  The
Isabelle theory keeps the atom and the valuation with the shared carriers, in
`PMLinHOL_poly_countermodels.thy`, and its counterpart of the tactic is the
simplification bundle `finite_model`. -/

namespace Predicates

def onlyA3 : Three → Prop
  | .a => True
  | _ => False

end Predicates

open Predicates

/-- Evaluates a deep formula on one of the finite carriers: unfolds the truth
definition, the derived connectives, the frames and the valuations, and
decides the resulting finite conjunctions.  Further frames or valuations are
passed as `finite_model [f, g]`. -/
syntax "finite_model"
  (" [" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
    Lean.Parser.Tactic.simpLemma),* "]")? : tactic
macro_rules
  | `(tactic| finite_model) => `(tactic| finite_model [])
  | `(tactic| finite_model [$ts,*]) =>
    `(tactic| set_option linter.unusedSimpArgs false in
      simp [eval, Formula.diamond, Formula.conj, Formula.disj, fullUniverse,
        One.forall_iff, Two.forall_iff, Three.forall_iff,
        arrow, twoCycle, path, star, preorderFork, nonTransitiveChain, loopOne, emptyOne,
        universalTwo, onlyA2, onlyB2, onlyB3, onlyC3, aAndB3, nowhere3, falseOne, onlyA3,
        PML.Tests.FormulaSuite.Deep.F1, PML.Tests.FormulaSuite.Deep.F2,
        PML.Tests.FormulaSuite.Deep.F3, PML.Tests.FormulaSuite.Deep.F6,
        PML.Tests.Loeb.Deep.FormulaLoeb, $ts,*])

/-- The single atom used by the separation tests. -/
abbrev p : Formula Unit := atom ()

/-! ## Non-derivability of the characteristic schemata -/

/-- T is not a theorem of K: the irreflexive arrow frame. -/
theorem T_not_in_K : ¬ (⊢[K] imp (box p) p) :=
  not_deriv_of_counterexample K_sound (fullUniverse Two) arrow
    (fun _ => onlyB2) Two.a True.intro True.intro (by finite_model)

/-- T is not a theorem of KB4: the empty one-world frame. -/
theorem T_not_in_KB4 : ¬ (⊢[KB4] imp (box p) p) :=
  not_deriv_of_counterexample KB4_sound (fullUniverse One) emptyOne
    (fun _ => falseOne) One.w ⟨emptyOne_symmetric, emptyOne_transitive⟩
    True.intro (by finite_model)

theorem T_not_in_KB : ¬ (⊢[KB] imp (box p) p) :=
  fun h => T_not_in_KB4 (Deriv.weaken_logic KB_sub_KB4 h)

theorem T_not_in_K4 : ¬ (⊢[K4] imp (box p) p) :=
  fun h => T_not_in_KB4 (Deriv.weaken_logic K4_sub_KB4 h)

/-- B is not a theorem of S4: the reflexive transitive fork. -/
theorem B_not_in_S4 : ¬ (⊢[S4] imp p (box (diamond p))) :=
  not_deriv_of_counterexample S4_sound (fullUniverse Three) preorderFork
    (fun _ => onlyA3) Three.a ⟨preorderFork_reflexive, preorderFork_transitive⟩
    True.intro (by finite_model)

theorem B_not_in_KT : ¬ (⊢[KT] imp p (box (diamond p))) :=
  fun h => B_not_in_S4 (Deriv.weaken_logic KT_sub_S4 h)

theorem B_not_in_K4 : ¬ (⊢[K4] imp p (box (diamond p))) :=
  fun h => B_not_in_S4 (Deriv.weaken_logic K4_sub_S4 h)

theorem B_not_in_K : ¬ (⊢[K] imp p (box (diamond p))) :=
  fun h => B_not_in_S4 (Deriv.weaken_logic (K_sub S4) h)

/-- 4 is not a theorem of KTB: the reflexive symmetric path. -/
theorem Four_not_in_KTB : ¬ (⊢[KTB] imp (box p) (box (box p))) :=
  not_deriv_of_counterexample KTB_sound (fullUniverse Three) path
    (fun _ => aAndB3) Three.a ⟨path_reflexive, path_symmetric⟩ True.intro (by finite_model)

theorem Four_not_in_KT : ¬ (⊢[KT] imp (box p) (box (box p))) :=
  fun h => Four_not_in_KTB (Deriv.weaken_logic KT_sub_KTB h)

/-- 4 is not a theorem of KB: the symmetric two-cycle. -/
theorem Four_not_in_KB : ¬ (⊢[KB] imp (box p) (box (box p))) :=
  not_deriv_of_counterexample KB_sound (fullUniverse Two) twoCycle
    (fun _ => onlyB2) Two.a twoCycle_symmetric True.intro (by finite_model)

theorem Four_not_in_K : ¬ (⊢[K] imp (box p) (box (box p))) :=
  fun h => Four_not_in_KB (Deriv.weaken_logic (K_sub KB) h)

/-- 5 is not a theorem of S4: the reflexive transitive fork. -/
theorem Five_not_in_S4 : ¬ (⊢[S4] imp (diamond p) (box (diamond p))) :=
  not_deriv_of_counterexample S4_sound (fullUniverse Three) preorderFork
    (fun _ => onlyB3) Three.a ⟨preorderFork_reflexive, preorderFork_transitive⟩
    True.intro (by finite_model)

/-- 5 is not a theorem of KTB: the reflexive symmetric path. -/
theorem Five_not_in_KTB : ¬ (⊢[KTB] imp (diamond p) (box (diamond p))) :=
  not_deriv_of_counterexample KTB_sound (fullUniverse Three) path
    (fun _ => onlyA3) Three.b ⟨path_reflexive, path_symmetric⟩ True.intro (by finite_model)

/-- 5 is not a theorem of KT either, KT being contained in KTB.  The
counterpart of `Five_not_in_KTP`. -/
theorem Five_not_in_KT : ¬ (⊢[KT] imp (diamond p) (box (diamond p))) :=
  fun h => Five_not_in_KTB (Deriv.weaken_logic KT_sub_KTB h)

/-! ## Non-derivability from the existing finite countermodels

Each result below combines soundness with a countermodel that the test suite
already uses for the corresponding Isabelle `nitpick` experiment. -/

/-- F3, `◇□φ → □φ`, is not a theorem of S4. -/
theorem F3_not_in_S4 : ¬ (⊢[S4] PML.Tests.FormulaSuite.Deep.F3 p) :=
  not_deriv_of_counterexample S4_sound (fullUniverse Three) preorderFork
    (fun _ => aAndB3) Three.a ⟨preorderFork_reflexive, preorderFork_transitive⟩
    True.intro (by finite_model)

/-- F3 is not a theorem of KTB either. -/
theorem F3_not_in_KTB : ¬ (⊢[KTB] PML.Tests.FormulaSuite.Deep.F3 p) :=
  not_deriv_of_counterexample KTB_sound (fullUniverse Three) star
    (fun _ => aAndB3) Three.a ⟨star_reflexive, star_symmetric⟩ True.intro (by finite_model)

/-- F1, `◇◇φ → ◇φ`, is not a theorem of KTB. -/
theorem F1_not_in_KTB : ¬ (⊢[KTB] PML.Tests.FormulaSuite.Deep.F1 p) :=
  not_deriv_of_counterexample KTB_sound (fullUniverse Three) path
    (fun _ => onlyC3) Three.a ⟨path_reflexive, path_symmetric⟩ True.intro (by finite_model)

/-- F2, `◇□φ → □◇φ`, is not a theorem of K. -/
theorem F2_not_in_K : ¬ (⊢[K] PML.Tests.FormulaSuite.Deep.F2 p) :=
  not_deriv_of_counterexample K_sound (fullUniverse Two) arrow
    (fun _ _ => False) Two.a True.intro True.intro (by finite_model)

/-- F6, `(□(φ → ψ) ∧ ◇□¬ψ) → ¬◇ψ`, is not a theorem of S4.  Two atoms are
needed, so the atom type is `Bool`. -/
theorem F6_not_in_S4 :
    ¬ (⊢[S4] PML.Tests.FormulaSuite.Deep.F6 (atom true) (atom false)) :=
  not_deriv_of_counterexample S4_sound (fullUniverse Three) preorderFork
    (fun b => if b then nowhere3 else onlyB3) Three.a
    ⟨preorderFork_reflexive, preorderFork_transitive⟩ True.intro (by finite_model)

/-- Modal collapse `φ → □φ` is not a theorem of K. -/
theorem collapse_not_in_K : ¬ (⊢[K] imp p (box p)) :=
  not_deriv_of_counterexample K_sound (fullUniverse Two) arrow
    (fun _ => onlyA2) Two.a True.intro True.intro (by finite_model)

/-- Löb's axiom is not a theorem of K. -/
theorem loeb_not_in_K : ¬ (⊢[K] PML.Tests.Loeb.Deep.FormulaLoeb p) :=
  not_deriv_of_counterexample K_sound (fullUniverse One) loopOne
    (fun _ => falseOne) One.w True.intro True.intro (by finite_model)

/-! ## Strictness of the modal cube

Each inclusion below is witnessed by a schema instance that is an axiom of the
larger logic and, by soundness, not a theorem of the smaller one. -/

/-- `Ax₁` is a proper sublogic of `Ax₂`: every theorem of the first is a
theorem of the second, and some theorem of the second is not a theorem of the
first, over the atom type `Atom`. -/
def ProperSublogicOver (Atom : Type v) (Ax₁ Ax₂ : Schema Atom) : Prop :=
  (∀ φ, (⊢[Ax₁] φ) → (⊢[Ax₂] φ)) ∧ ∃ φ : Formula Atom, (⊢[Ax₂] φ) ∧ ¬ (⊢[Ax₁] φ)

/-- Proper sublogic over a single atom. -/
def ProperSublogic (Ax₁ Ax₂ : Schema Unit) : Prop := ProperSublogicOver Unit Ax₁ Ax₂

theorem K_lt_KT : ProperSublogic K KT :=
  ⟨fun _ h => Deriv.weaken_logic (K_sub KT) h,
    ⟨_, Deriv.ax (Schema.T.intro p), T_not_in_K⟩⟩

theorem K_lt_KB : ProperSublogic K KB :=
  ⟨fun _ h => Deriv.weaken_logic (K_sub KB) h,
    ⟨_, Deriv.ax (Schema.B.intro p), B_not_in_K⟩⟩

theorem K_lt_K4 : ProperSublogic K K4 :=
  ⟨fun _ h => Deriv.weaken_logic (K_sub K4) h,
    ⟨_, Deriv.ax (Schema.Four.intro p), Four_not_in_K⟩⟩

theorem KT_lt_S4 : ProperSublogic KT S4 :=
  ⟨fun _ h => Deriv.weaken_logic KT_sub_S4 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Four.intro p)), Four_not_in_KT⟩⟩

theorem K4_lt_S4 : ProperSublogic K4 S4 :=
  ⟨fun _ h => Deriv.weaken_logic K4_sub_S4 h,
    ⟨_, Deriv.ax (Or.inl (Schema.T.intro p)), T_not_in_K4⟩⟩

theorem KT_lt_KTB : ProperSublogic KT KTB :=
  ⟨fun _ h => Deriv.weaken_logic KT_sub_KTB h,
    ⟨_, Deriv.ax (Or.inr (Schema.B.intro p)), B_not_in_KT⟩⟩

theorem KB_lt_KTB : ProperSublogic KB KTB :=
  ⟨fun _ h => Deriv.weaken_logic KB_sub_KTB h,
    ⟨_, Deriv.ax (Or.inl (Schema.T.intro p)), T_not_in_KB⟩⟩

theorem KB_lt_KB4 : ProperSublogic KB KB4 :=
  ⟨fun _ h => Deriv.weaken_logic KB_sub_KB4 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Four.intro p)), Four_not_in_KB⟩⟩

theorem K4_lt_KB4 : ProperSublogic K4 KB4 :=
  ⟨fun _ h => Deriv.weaken_logic K4_sub_KB4 h,
    ⟨_, Deriv.ax (Or.inl (Schema.B.intro p)), B_not_in_K4⟩⟩

theorem KT_lt_S5 : ProperSublogic KT S5 :=
  ⟨fun _ h => Deriv.weaken_logic KT_sub_S5 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)),
      fun h => Five_not_in_KTB (Deriv.weaken_logic KT_sub_KTB h)⟩⟩

theorem S4_lt_KTB4 : ProperSublogic S4 KTB4 :=
  ⟨fun _ h => Deriv.weaken_logic S4_sub_KTB4 h,
    ⟨_, Deriv.ax (Or.inl (Or.inr (Schema.B.intro p))), B_not_in_S4⟩⟩

theorem KTB_lt_KTB4 : ProperSublogic KTB KTB4 :=
  ⟨fun _ h => Deriv.weaken_logic KTB_sub_KTB4 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Four.intro p)), Four_not_in_KTB⟩⟩

theorem KB4_lt_KTB4 : ProperSublogic KB4 KTB4 :=
  ⟨fun _ h => Deriv.weaken_logic KB4_sub_KTB4 h,
    ⟨_, Deriv.ax (Or.inl (Or.inl (Schema.T.intro p))), T_not_in_KB4⟩⟩

/-- S4 and KB4 are incomparable: T separates them in one direction and B in
the other. -/
theorem S4_KB4_incomparable :
    (∃ φ : Formula Unit, (⊢[S4] φ) ∧ ¬ (⊢[KB4] φ))
      ∧ (∃ φ : Formula Unit, (⊢[KB4] φ) ∧ ¬ (⊢[S4] φ)) :=
  ⟨⟨_, Deriv.ax (Or.inl (Schema.T.intro p)), T_not_in_KB4⟩,
    ⟨_, Deriv.ax (Or.inl (Schema.B.intro p)), B_not_in_S4⟩⟩

/-- S4 and KTB are incomparable: 4 separates them in one direction and B in
the other. -/
theorem S4_KTB_incomparable :
    (∃ φ : Formula Unit, (⊢[S4] φ) ∧ ¬ (⊢[KTB] φ))
      ∧ (∃ φ : Formula Unit, (⊢[KTB] φ) ∧ ¬ (⊢[S4] φ)) :=
  ⟨⟨_, Deriv.ax (Or.inr (Schema.Four.intro p)), Four_not_in_KTB⟩,
    ⟨_, Deriv.ax (Or.inr (Schema.B.intro p)), B_not_in_S4⟩⟩

/-- The 5 schema separates S5 from S4 and from KTB. -/
theorem S5_not_sub_S4 : ∃ φ : Formula Unit, (⊢[S5] φ) ∧ ¬ (⊢[S4] φ) :=
  ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)), Five_not_in_S4⟩

theorem S5_not_sub_KTB : ∃ φ : Formula Unit, (⊢[S5] φ) ∧ ¬ (⊢[KTB] φ) :=
  ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)), Five_not_in_KTB⟩


/-! ## Failure of the deduction theorem

With necessitation, a global hypothesis `φ` yields `□φ`, but the implication
`φ → □φ` (modal collapse) is not derivable. -/

theorem hyp_derives_box : (fun χ => χ = p) ⊢[K] box p :=
  PML.Deep.Calculus.Examples.hyp_box p

theorem deduction_theorem_fails :
    ∃ φ ψ : Formula Unit,
      ((fun χ => χ = φ) ⊢[K] ψ) ∧ ¬ (⊢[K] imp φ ψ) :=
  ⟨p, box p, hyp_derives_box, collapse_not_in_K⟩

/-- Global soundness still accounts for the hypothesis: in every model in
which `p` is globally true, `□p` is globally true. -/
theorem hyp_box_globally_sound {World : Type u}
    (W : Universe World) (R : Relation World) (V : Valuation Unit World)
    (hp : GlobalTrue W R V p) : GlobalTrue W R V (box p) :=
  soundness K_sound hyp_derives_box W R V True.intro
    (fun _ hχ => hχ ▸ hp)

end PML.Tests.Calculus
