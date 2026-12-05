-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Bisimulation
import PML.Tests.Countermodels

/-!
# Tests: bisimulations on finite frames

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_bisimulation_tests.thy`.

Concrete instances of the invariance and Hennessy–Milner theorems of
`PML.Bisimulation` on the finite frames of the test suite.

- The reflexive singleton and the irreflexive two-cycle are bisimilar, so no
  modal formula separates a reflexive point from an irreflexive one:
  reflexivity is definable by a schema on frames (`PML.Tests.Correspondence`)
  but not by a formula at a pointed model.
- The reflexive singleton and the isolated world are not bisimilar, since
  `□⊥` separates them and bisimilar worlds satisfy the same formulas; this
  direction is invariance, not the Hennessy–Milner theorem.

**The carriers.**  The world types `One` and `Two` and the frames `loopOne`,
`emptyOne` and `twoCycle` come from `PML.Tests.Countermodels`, as in the
parallel theory, unqualified because its `Frames` namespace is opened.  The
atom type is `Unit`, with `allTrue` the valuation making its single atom true
everywhere; `allTrue` takes `{World : Type}` implicitly, so a use has to name
the world type, as `allTrue (World := One)`, wherever the expected type does
not fix it.  Image-finiteness comes from `imageFinite_of_list` with the lists
`[One.w]` and `[Two.a, Two.b]` that exhaust the two types.

**Reading the proofs.**  The bisimulation of `loop_twoCycle_bisim` is a
`where` block whose `forth` field goes by `cases y` on the target world; the
relation being `fun _ _ => True`, the other two fields are terms.  Everything
after it is a term proof: `invariance` on that bisimulation gives
`loop_twoCycle_modEquiv`, from which the T instance at the irreflexive point
and the inexpressibility of irreflexivity follow by `.mp` and `.mpr`, while
`modEquiv_iff_bisim` run the other way yields a bisimulation from modal
equivalence alone.
-/

namespace PML.Tests.Bisimulation

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Bisimulation
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames

/-! ## The valuation -/

/-- The constant valuation making the single atom true everywhere.  The atom
type is `Unit`. -/
def allTrue {World : Type} : Valuation Unit World := fun _ _ => True

/-! ## The reflexive singleton and the irreflexive two-cycle -/

/-- The total relation is a bisimulation between the reflexive singleton
and the two-cycle. -/
theorem loop_twoCycle_bisim :
    Bisim (fullUniverse One) loopOne (allTrue (World := One))
      (fullUniverse Two) twoCycle (allTrue (World := Two)) (fun _ _ => True) where
  atoms := fun _ _ => Iff.rfl
  forth := by
    intro _ y _ _ _ _
    cases y
    · exact ⟨Two.b, True.intro, trivial, True.intro⟩
    · exact ⟨Two.a, True.intro, trivial, True.intro⟩
  back := fun _ v' _ _ => ⟨One.w, True.intro, trivial, True.intro⟩

/-- Every formula has the same truth value at the reflexive point and at the
irreflexive points. -/
theorem loop_twoCycle_modEquiv (φ : Formula Unit) :
    eval (fullUniverse One) loopOne allTrue One.w φ ↔
      eval (fullUniverse Two) twoCycle allTrue Two.a φ :=
  invariance loop_twoCycle_bisim φ True.intro

/-- In particular, the T instance `□p → p` holds at the irreflexive point
`a`, although the frame is not reflexive. -/
theorem T_holds_on_twoCycle :
    eval (fullUniverse Two) twoCycle allTrue Two.a (imp (box (atom ())) (atom ())) :=
  (loop_twoCycle_modEquiv _).mp (fun _ => True.intro)

/-- Irreflexivity of a point is not expressible by a modal formula: no
formula is true at the irreflexive `a` of the two-cycle and false at the
reflexive singleton. -/
theorem no_formula_separates_irreflexive :
    ¬ ∃ φ : Formula Unit, eval (fullUniverse Two) twoCycle allTrue Two.a φ ∧
      ¬ eval (fullUniverse One) loopOne allTrue One.w φ :=
  fun ⟨φ, h₁, h₂⟩ => h₂ ((loop_twoCycle_modEquiv φ).mpr h₁)

/-! ## The reflexive singleton and the isolated world -/

/-- `□⊥` separates the isolated world from the reflexive singleton. -/
theorem boxBot_separates :
    eval (fullUniverse One) emptyOne allTrue One.w (box (bottom ())) ∧
      ¬ eval (fullUniverse One) loopOne allTrue One.w (box (bottom ())) :=
  ⟨fun _ _ h => False.elim h, fun h => h One.w True.intro trivial (fun hp => hp)⟩

/-- Hence no bisimulation relates the two points. -/
theorem no_bisim_empty_loop :
    ¬ ∃ Z, Bisim (fullUniverse One) emptyOne (allTrue (World := One))
      (fullUniverse One) loopOne (allTrue (World := One)) Z ∧ Z One.w One.w := by
  rintro ⟨Z, hZ, hw⟩
  exact boxBot_separates.2 ((invariance hZ (box (bottom ())) hw).mp boxBot_separates.1)

/-! ## The Hennessy–Milner theorem on the finite frames -/

/-- Both world types are exhausted by a list, so every model over them is
image-finite. -/
theorem one_imageFinite (W : Universe One) (R : Relation One) : ImageFinite W R :=
  imageFinite_of_list [One.w] (fun x => by cases x; simp) W R

theorem two_imageFinite (W : Universe Two) (R : Relation Two) : ImageFinite W R :=
  imageFinite_of_list [Two.a, Two.b] (fun x => by cases x <;> simp) W R

/-- On the finite frames, modal equivalence and bisimilarity coincide: the
points of the reflexive singleton and the two-cycle are modally equivalent,
and therefore related by some bisimulation, which the Hennessy–Milner theorem
provides without constructing it by hand. -/
theorem loop_twoCycle_bisim_of_modEquiv :
    ∃ Z, Bisim (fullUniverse One) loopOne (allTrue (World := One))
      (fullUniverse Two) twoCycle (allTrue (World := Two)) Z ∧ Z One.w Two.a :=
  (modEquiv_iff_bisim (one_imageFinite _ _) (two_imageFinite _ _) One.w Two.a).mp
    loop_twoCycle_modEquiv

/-- Conversely, the isolated world and the reflexive singleton are not modally
equivalent. -/
theorem not_modEquiv_empty_loop :
    ¬ ModEquiv (fullUniverse One) emptyOne (allTrue (World := One))
      (fullUniverse One) loopOne (allTrue (World := One)) One.w One.w :=
  fun h => boxBot_separates.2 ((h (box (bottom ()))).mp boxBot_separates.1)

/-! ## The Hennessy–Milner theorem needs an atom -/

/-- The empty valuation over the empty type of atoms. -/
def noAtoms {World : Type} : Valuation Empty World := fun e _ => e.elim

/-- Over an empty type of atoms there are no formulas, so the isolated world
and the reflexive singleton are modally equivalent; both models are
image-finite, and no bisimulation relates the two worlds.  The assumption
`Nonempty Atom` of `hennessy_milner` therefore cannot be dropped.  There is no
Isabelle counterpart: every type of HOL is non-empty. -/
theorem hennessy_milner_needs_atoms :
    ImageFinite (fullUniverse One) emptyOne ∧ ImageFinite (fullUniverse One) loopOne ∧
      ModEquiv (fullUniverse One) emptyOne (noAtoms (World := One))
        (fullUniverse One) loopOne (noAtoms (World := One)) One.w One.w ∧
      ¬ ∃ Z, Bisim (fullUniverse One) emptyOne (noAtoms (World := One))
        (fullUniverse One) loopOne (noAtoms (World := One)) Z ∧ Z One.w One.w := by
  refine ⟨one_imageFinite _ _, one_imageFinite _ _, ?_, ?_⟩
  · intro φ; exact (Formula.elim_empty (fun e => e.elim) φ).elim
  · rintro ⟨Z, hZ, hw⟩
    obtain ⟨_, _, h, _⟩ := hZ.back hw One.w True.intro trivial
    exact h

/-! ## Invariance is a property of the translations, not of all shallow formulas -/

/-- The predicate `λ x. x = a`, a formula of the minimal shallow embedding. -/
def sepMin : MinimalShallow.Formula Two := fun x => x = Two.a

/-- The predicate `λ W R V x. x = a`, a formula of the maximal shallow embedding. -/
def sepMax : MaximalShallow.Formula Unit Two := fun _ _ _ x => x = Two.a

/-- Both predicates separate the two worlds of the two-cycle, which the total
relation relates as a bisimulation.  Invariance under bisimulation therefore
cannot be stated for all formulas of the shallow embeddings (Remark
"Invariance and the shallow embeddings").  The counterpart of the Isabelle
`shallow_not_bisim_invariant`. -/
theorem shallow_not_bisim_invariant :
    Bisim (fullUniverse Two) twoCycle (allTrue (World := Two))
        (fullUniverse Two) twoCycle (allTrue (World := Two)) (fun _ _ => True) ∧
      (sepMin Two.a ∧ ¬ sepMin Two.b) ∧
      (sepMax (fullUniverse Two) twoCycle allTrue Two.a ∧
        ¬ sepMax (fullUniverse Two) twoCycle allTrue Two.b) := by
  refine ⟨⟨fun _ _ => Iff.rfl, ?_, ?_⟩, ⟨rfl, by simp [sepMin]⟩, ⟨rfl, by simp [sepMax]⟩⟩
  · intro _ v _ _ _ _
    cases v
    · exact ⟨Two.b, True.intro, trivial, True.intro⟩
    · exact ⟨Two.a, True.intro, trivial, True.intro⟩
  · intro w _ _ _ _ _
    cases w
    · exact ⟨Two.b, True.intro, trivial, True.intro⟩
    · exact ⟨Two.a, True.intro, trivial, True.intro⟩

end PML.Tests.Bisimulation
