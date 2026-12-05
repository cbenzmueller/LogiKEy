-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.GL
import PML.Tests.Calculus

/-!
# Tests: GL

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_gl_tests.thy`.

GL is separated from its neighbours by the two one-world frames.  The isolated
world is transitive and conversely well-founded, and there `□p` holds
vacuously: T is not a theorem of GL, and neither is the consistency statement
`¬□⊥`.  The reflexive world is transitive and reflexive and refutes Löb's
schema, so K4 < GL and S4 does not prove Löb either.  Put together, GL and S4
are incomparable: each proves something the other does not.

**What comes from below.**  The carrier `One` with its `forall_iff` lemma, the
frames `loopOne` and `emptyOne` and the valuation `falseOne` come from
`PML.Tests.Countermodels`, and `ProperSublogic` with the `finite_model` tactic
from `PML.Tests.Calculus`; the single atom `p` is declared here, as in every
Lean test module, where Isabelle shares one `p` from
`PMLinHOL_poly_countermodels`.  The pair that `ProperSublogic` asks for is
built by hand at each use, where Isabelle applies the introduction rule
`ProperSublogicI`.  The one frame fact added here is
`emptyOne_converseWellFounded`, the only use the development makes of converse
well-foundedness on a concrete frame; `loopOne_transitive` is stated here too,
where Isabelle keeps it with the shared suite, and `emptyOne_transitive` comes
from `PML.Tests.Countermodels`, which declares it already.

**Derivability the other way.**  Löb's schema is an axiom of GL and the T
instance an axiom of S4, so the positive halves of the separations are
immediate, through `Schema.Loeb.intro` and `Schema.T.intro`.  `K_dist_in_GL`
is the exception: it is settled semantically, through the completeness
equivalence `GL_iff`, over the uncountable atom type `Nat → Bool`, which is
where the finite-model completeness of GL is put to work.  The two anonymous
`example`s, the 4 axiom of GL and the bounded countermodel that
`GL_fmp` produces from `T_not_in_GL`, are anonymous lemmas on the Isabelle
side, where an unnamed `lemma` plays the same role.
-/

namespace PML.Tests.GL

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.Completeness
open PML.Deep.FiniteModelProperty
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates
open PML.Tests.Calculus
open scoped PML.DeepModal

abbrev p : Formula Unit := atom ()

theorem emptyOne_converseWellFounded : ConverseWellFounded emptyOne :=
  ⟨fun a => Acc.intro a fun _ h => h.elim⟩

theorem loopOne_transitive : Transitive loopOne := fun _ _ _ _ _ => trivial

/-- T is not a theorem of GL: at the isolated world `□p` holds vacuously. -/
theorem T_not_in_GL : ¬ (⊢[GL] imp (box p) p) :=
  not_deriv_of_counterexample GL_sound (fullUniverse One) emptyOne (fun _ => falseOne) One.w
    ⟨emptyOne_transitive, emptyOne_converseWellFounded⟩ True.intro (by finite_model)

/-- GL does not prove its own consistency `¬□⊥`: at the isolated world `□⊥`
holds vacuously. -/
theorem Con_not_in_GL : ¬ (⊢[GL] neg (box (bottom ()))) :=
  not_deriv_of_counterexample GL_sound (fullUniverse One) emptyOne (fun _ => falseOne) One.w
    ⟨emptyOne_transitive, emptyOne_converseWellFounded⟩ True.intro
    (by finite_model [Formula.bottom, Formula.top])

/-- Löb's schema is not a theorem of K4: the reflexive world is transitive. -/
theorem Loeb_not_in_K4 : ¬ (⊢[K4] imp (box (imp (box p) p)) (box p)) :=
  not_deriv_of_counterexample K4_sound (fullUniverse One) loopOne (fun _ => falseOne) One.w
    loopOne_transitive True.intro (by finite_model)

/-- Löb's schema is not a theorem of S4. -/
theorem Loeb_not_in_S4 : ¬ (⊢[S4] imp (box (imp (box p) p)) (box p)) :=
  not_deriv_of_counterexample S4_sound (fullUniverse One) loopOne (fun _ => falseOne) One.w
    ⟨fun _ => trivial, loopOne_transitive⟩ True.intro (by finite_model)

theorem K4_lt_GL : ProperSublogic K4 GL :=
  ⟨fun _ h => Deriv.weaken_logic K4_sub_GL h,
    ⟨_, Deriv.ax (Or.inr (Schema.Loeb.intro p)), Loeb_not_in_K4⟩⟩

/-- GL and S4 are incomparable. -/
theorem GL_S4_incomparable :
    (∃ φ : Formula Unit, (⊢[GL] φ) ∧ ¬ (⊢[S4] φ)) ∧ ∃ φ : Formula Unit, (⊢[S4] φ) ∧ ¬ (⊢[GL] φ) :=
  ⟨⟨_, Deriv.ax (Or.inr (Schema.Loeb.intro p)), Loeb_not_in_S4⟩,
   ⟨_, Deriv.ax (Or.inl (Schema.T.intro p)), T_not_in_GL⟩⟩

/-- GL proves `□p → □□p` through its 4 axiom. -/
example : ⊢[GL] imp (box p) (box (box p)) := Deriv.ax (Or.inl (Schema.Four.intro p))

/-- The finite model property gives a bounded finite countermodel to T. -/
example : FiniteCountermodel (fun _ R => Transitive R ∧ ConverseWellFounded R) (imp (box p) p) :=
  GL_fmp T_not_in_GL

/-- Over the uncountable atom type `Nat → Bool`, GL is still complete for its
frames: here distribution, settled semantically. -/
theorem K_dist_in_GL (a b : Nat → Bool) :
    ⊢[GL] imp (box (imp (atom a) (atom b))) (imp (box (atom a)) (box (atom b))) :=
  GL_iff.mpr fun _ _ _ _ _ _ _ himp ha v hv hwv => himp v hv hwv (ha v hv hwv)

end PML.Tests.GL
