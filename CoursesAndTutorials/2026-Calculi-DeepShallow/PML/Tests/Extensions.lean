-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Extensions
import PML.Tests.Cube

/-!
# Tests: beyond the modal cube

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_extensions_tests.thy`.

The logics S4.2 and KD! are separated from their neighbours S4, S5, KD and KT
by one further finite frame together with the frames of
`PML.Tests.Countermodels` and `PML.Tests.Cube`, and the inclusion of S4.2 in
S5 is settled semantically.  The atom type is `Unit`, as in the Isabelle
theory.

**What comes from below.**  The carriers `Two` and `Three` with their
`forall_iff` lemmas, the frames `twoCycle`, `universalTwo` and `preorderFork`
and the valuations come from `PML.Tests.Countermodels`; `serialEuclidean` and
`arrowLoop` from `PML.Tests.Cube.Frames`; and `ProperSublogic` and the
`finite_model` tactic from `PML.Tests.Calculus`.  The single atom `p` is
declared here, as in every Lean test module.  The frame added here is `chain`,
the reflexive chain `a → b`, which is reflexive, transitive and confluent but
not Euclidean and so separates 5 from S4.2.  Together the
separations below place the two new logics in the lattice: S4 < S4.2 < S5, an
edge the cube does not have, and KD < KD! beside KT, with which KD! is
incomparable.  `PML.Tests.Sahlqvist` continues the upper chain with
S4.2 < S4.3 < S5.

**The tactic.**  `finite_model_ext` is a `macro` that calls the
`finite_model` tactic of `PML.Tests.Calculus` with `chain` and the two frames
of `PML.Tests.Cube` added to its simp set.  Its body spells both namespaces
out in full, because the local `Frames` namespace is not the one the imported
frames live in.  Isabelle uses a fact bundle of the same name.

**Bounded frame classes.**  Both logics have classes of bounded frames, so
every countermodel below is given to `not_deriv_of_counterexample_on` except
the two against S4 and KT, whose classes constrain the relation only; the
relativised conditions are supplied by `(confluentOn_full_iff _).mpr` and its
companions, every frame of the suite being a frame on the full universe.

**Strictness and incomparability.**  The witness of a strict inclusion is a
schema instance of the larger logic, written inline as
`Deriv.ax (Or.inr (Schema.G.intro p))` and the like, where the Isabelle theory
names the three memberships it needs — `G_in_S4_2`, `Alt1_in_KDAlt1` and
`Five_in_S5` — as lemmas for its own later theories.  KD! and KT are
incomparable, so instead of a `ProperSublogic` they get
`KDAlt1_KT_incomparable`, a conjunction of two existentials, one in each
direction.  No countermodel is left to a model finder: each is a frame, a
valuation and a world given explicitly, and each non-derivability statement is
a proved theorem.
-/

namespace PML.Tests.Extensions

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.Completeness
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates
open PML.Tests.Calculus
open PML.Tests.Calculus.Predicates
open PML.Tests.Cube.Frames
open scoped PML.DeepModal

/-- The single atom of the examples. -/
abbrev p : Formula Unit := atom ()

/-! ## One further finite frame -/

namespace Frames

/-- The reflexive chain `a → b`: reflexive, transitive and confluent, but not
Euclidean, so it separates 5 from S4.2. -/
def chain : Relation Two
  | .a, _ => True
  | .b, .b => True
  | _, _ => False

/-! ## Frame conditions of the finite frames -/

/-- The two-world chain is reflexive.  The last four conditions below concern
frames of the modules this one imports, but are stated here because `Confluent`
and `Functional` are declared in `PML.Extensions`. -/
theorem chain_reflexive : Reflexive chain := by
  intro x
  cases x <;> trivial

theorem chain_transitive : Transitive chain := by
  intro x y z hxy hyz
  cases x <;> cases y <;> cases z <;> simp [chain] at hxy hyz ⊢

theorem chain_confluent : Confluent chain := by
  intro x y z _ _
  exact ⟨Two.b, by cases y <;> trivial, by cases z <;> trivial⟩

/-- The reflexive transitive fork is not confluent: its two leaves have no
common successor. -/
theorem preorderFork_not_confluent : ¬ Confluent preorderFork := by
  intro h
  obtain ⟨w, hbw, hcw⟩ := h Three.a Three.b Three.c trivial trivial
  cases w <;> simp [preorderFork] at hbw hcw

theorem twoCycle_functional : Functional twoCycle := by
  intro x y z hxy hxz
  cases x <;> cases y <;> cases z <;> simp [twoCycle] at hxy hxz ⊢

/-- The serial Euclidean fork is not functional: `b` sees both `b` and `c`. -/
theorem serialEuclidean_not_functional : ¬ Functional serialEuclidean := by
  intro h
  have := h Three.b Three.b Three.c trivial trivial
  cases this

/-- The universal two-world frame is not functional: `a` sees both worlds. -/
theorem universalTwo_not_functional : ¬ Functional universalTwo := by
  intro h
  have := h Two.a Two.a Two.b trivial trivial
  cases this

end Frames

open Frames

/-- `finite_model` with the frames of this module and of `PML.Tests.Cube`
added to the simp set. -/
macro "finite_model_ext" : tactic =>
  `(tactic| finite_model [PML.Tests.Cube.Frames.arrowLoop, PML.Tests.Cube.Frames.serialEuclidean,
      PML.Tests.Extensions.Frames.chain])

/-! ## Non-derivability of the schemata -/

/-- G is not a theorem of S4: on the reflexive transitive fork with `p` only
at `b`, `◇□p` holds at the root via `b` while `□◇p` fails via `c`. -/
theorem G_not_in_S4 : ¬ (⊢[S4] imp (diamond (box p)) (box (diamond p))) :=
  not_deriv_of_counterexample S4_sound (fullUniverse Three) preorderFork
    (fun _ => onlyB3) Three.a ⟨preorderFork_reflexive, preorderFork_transitive⟩ True.intro
    (by finite_model_ext)

/-- 5 is not a theorem of S4.2: on the reflexive chain with `p` only at `a`,
`◇p` holds at `a` but fails at its successor `b`. -/
theorem Five_not_in_S4_2 : ¬ (⊢[S4_2] imp (diamond p) (box (diamond p))) :=
  not_deriv_of_counterexample_on S4_2_sound (fullUniverse Two) chain (fun _ => onlyA2) Two.a
    ⟨chain_reflexive, chain_transitive, (confluentOn_full_iff _).mpr chain_confluent⟩ True.intro
    (by finite_model_ext)

/-- Alt1 is not a theorem of KD: on the serial Euclidean fork, `b` has the two
successors `b` and `c`. -/
theorem Alt1_not_in_KD : ¬ (⊢[KD] imp (diamond p) (box p)) :=
  not_deriv_of_counterexample_on KD_sound (fullUniverse Three) serialEuclidean
    (fun _ => onlyB3) Three.b ((serialOn_full_iff _).mpr serialEuclidean_serial) True.intro
    (by finite_model_ext)

/-- T is not a theorem of KD!: the two-cycle is serial and functional. -/
theorem T_not_in_KDAlt1 : ¬ (⊢[KDAlt1] imp (box p) p) :=
  not_deriv_of_counterexample_on KDAlt1_sound (fullUniverse Two) twoCycle (fun _ => onlyB2) Two.a
    ⟨(serialOn_full_iff _).mpr twoCycle_serial, (functionalOn_full_iff _).mpr twoCycle_functional⟩
    True.intro (by finite_model_ext)

/-- Alt1 is not a theorem of KT: the universal two-world frame is reflexive. -/
theorem Alt1_not_in_KT : ¬ (⊢[KT] imp (diamond p) (box p)) :=
  not_deriv_of_counterexample KT_sound (fullUniverse Two) universalTwo (fun _ => onlyB2) Two.a
    (fun _ => trivial) True.intro (by finite_model_ext)

/-! ## Strictness and incomparability -/

/-- S4 is a proper sublogic of S4.2: the inclusion is the schema inclusion
`S4_sub_S4_2`, and G is not a theorem of S4. -/
theorem S4_lt_S4_2 : ProperSublogic S4 S4_2 :=
  ⟨fun _ h => Deriv.weaken_logic S4_sub_S4_2 h,
    ⟨_, Deriv.ax (Or.inr (Schema.G.intro p)), G_not_in_S4⟩⟩

/-- S4.2 is a proper sublogic of S5: the inclusion is the semantic
`PML.Deep.Completeness.S5_of_S4_2`, and 5 is not a theorem of S4.2. -/
theorem S4_2_lt_S5 : ProperSublogic S4_2 S5 :=
  ⟨fun _ h => S5_of_S4_2 h, ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)), Five_not_in_S4_2⟩⟩

theorem KD_lt_KDAlt1 : ProperSublogic KD KDAlt1 :=
  ⟨fun _ h => Deriv.weaken_logic KD_sub_KDAlt1 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Alt1.intro p)), Alt1_not_in_KD⟩⟩

/-- KD! and KT are incomparable: Alt1 is not a theorem of KT, and T is not a
theorem of KD!. -/
theorem KDAlt1_KT_incomparable :
    (∃ φ : Formula Unit, (⊢[KDAlt1] φ) ∧ ¬ (⊢[KT] φ)) ∧
      ∃ φ : Formula Unit, (⊢[KT] φ) ∧ ¬ (⊢[KDAlt1] φ) :=
  ⟨⟨_, Deriv.ax (Or.inr (Schema.Alt1.intro p)), Alt1_not_in_KT⟩,
   ⟨_, Deriv.ax (Schema.T.intro p), T_not_in_KDAlt1⟩⟩

end PML.Tests.Extensions
