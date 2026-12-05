-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Cube
import PML.Tests.Calculus
import PML.Tests.Completeness

/-!
# Tests: the remaining logics of the modal cube

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_cube_tests.thy`.

Soundness turns every finite countermodel into a *non-derivability* theorem,
and the schema D and the logics KD, K5, K45, KD4, KD5, KD45, KDB and KB5 of
`PML.Cube` are thereby separated from their neighbours by two further finite
frames together with the frames of `PML.Tests.Countermodels`; the remaining
derivability questions are settled semantically, through completeness.  The
atom type is `Unit` and the single atom is `p`, as in the Isabelle theory.

**What comes from below.**  The module takes the carriers `One`, `Two` and
`Three`, their `forall_iff` exhaustiveness lemmas, the frames `emptyOne`,
`twoCycle`, `path` and `preorderFork` and the valuations from
`PML.Tests.Countermodels`; `ProperSublogic`, `ProperSublogicOver` and the
`finite_model` tactic from `PML.Tests.Calculus`; `S5_derives_B` from
`PML.Tests.Completeness`; and `F2` from `PML.Tests.FormulaSuite`.  `F2` is declared in
the Isabelle cube-tests theory itself, and `S5_derives_B`
in its completeness-tests theory, which it imports.  The single atom is declared here, as
in every Lean test
module, where the Isabelle chain declares it once in its countermodels theory.
A proper sublogic is built with the anonymous constructor at each use, where
the Isabelle theory has the introduction rule `ProperSublogicI` with no
counterpart here.

**The tactic.**  `finite_model` is a tactic, declared with `syntax` and
`macro_rules` in `PML.Tests.Calculus`: it unfolds `eval`, the derived
connectives, the frames and the valuations of the suite and decides the finite
conjunctions that remain.  Further frames and valuations are passed in
brackets, and
`finite_model_cube` is the one-line `macro` that passes the two frames of this
module; because a single simp set serves every call, the tactic sets
`linter.unusedSimpArgs` off.  Isabelle, having no tactic language in the
theory, uses a fact bundle of the same name instead.

**Bounded and unbounded frame classes.**  A countermodel against a logic
containing D is given to `not_deriv_of_counterexample_on`, which takes a class
of bounded frames, where one against a logic without D is given to
`not_deriv_of_counterexample`, which takes a class of relations.  Every frame
of the suite is a frame on the full universe, so the relativised condition is
supplied by `(serialOn_full_iff _).mpr` or by `serialOn_of_reflexive`, which
holds on every universe.

**Strictness of the cube.**  The eighteen `ProperSublogic` theorems are the
strict inclusions of the fifteen-logic cube that involve the eight logics of
`PML.Cube`.  The thirteen that involve only the logics of `PML.Calculus` are
in `PML.Tests.Calculus`, and the claim that every edge of the cube is strict
is the two sets together.  No countermodel is left to a model finder: each is
a frame, a valuation and a world given explicitly, and each non-derivability
statement is a proved theorem.  The whole order of the cube, with the 102
non-inclusions, is `CubeLogic.cube_order` at the end of the module.
-/

namespace PML.Tests.Cube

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
open scoped PML.DeepModal

/-- The single atom of the examples. -/
abbrev p : Formula Unit := atom ()

/-! ## Two further finite frames -/

namespace Frames

/-- `a → b` with a loop at `b`: serial, transitive, and Euclidean, but
neither reflexive nor symmetric. -/
def arrowLoop : Relation Two
  | .a, .b => True
  | .b, .b => True
  | _, _ => False

/-- `a → b`, with `b` and `c` forming a reflexive two-cycle: serial and
Euclidean but not transitive, since `a` does not see `c`. -/
def serialEuclidean : Relation Three
  | .a, .b => True
  | .b, .b => True
  | .b, .c => True
  | .c, .b => True
  | .c, .c => True
  | _, _ => False

/-! ## Frame conditions of the finite frames -/

/-- The conditions of the two frames above.  The last two below concern frames
of `PML.Tests.Countermodels`, but are stated here because `Serial` is declared
in `PML.Cube` and therefore not available there. -/
theorem arrowLoop_serial : Serial arrowLoop := by
  intro x
  cases x <;> exact ⟨Two.b, trivial⟩

theorem arrowLoop_transitive : Transitive arrowLoop := by
  intro x y z hxy hyz
  cases x <;> cases y <;> cases z <;> simp [arrowLoop] at hxy hyz ⊢

theorem arrowLoop_euclidean : Euclidean arrowLoop := by
  intro x y z hxy hxz
  cases x <;> cases y <;> cases z <;> simp [arrowLoop] at hxy hxz ⊢

theorem serialEuclidean_serial : Serial serialEuclidean := by
  intro x
  cases x <;> exact ⟨Three.b, trivial⟩

theorem serialEuclidean_euclidean : Euclidean serialEuclidean := by
  intro x y z hxy hxz
  cases x <;> cases y <;> cases z <;> simp [serialEuclidean] at hxy hxz ⊢

theorem serialEuclidean_not_transitive : ¬ Transitive serialEuclidean := by
  intro h
  exact h (x := Three.a) (y := Three.b) (z := Three.c) trivial trivial

/-- The empty relation on `One` is Euclidean. -/
theorem emptyOne_euclidean : Euclidean emptyOne := by
  intro x y z h
  exact False.elim h

theorem twoCycle_serial : Serial twoCycle := by
  intro x
  cases x
  · exact ⟨Two.b, trivial⟩
  · exact ⟨Two.a, trivial⟩

end Frames

open Frames

/-- `finite_model` with the two frames of this module added to the simp set. -/
macro "finite_model_cube" : tactic =>
  `(tactic| finite_model [Frames.arrowLoop, Frames.serialEuclidean])


/-! ## Non-derivability of the schemata in the new logics -/

/-- D is not a theorem of K: the isolated world. -/
theorem D_not_in_K : ¬ (⊢[K] imp (box p) (diamond p)) :=
  not_deriv_of_counterexample K_sound (fullUniverse One) emptyOne
    (fun _ => falseOne) One.w True.intro True.intro (by finite_model_cube)

/-- D is not a theorem of K45: the isolated world is transitive and
Euclidean. -/
theorem D_not_in_K45 : ¬ (⊢[K45] imp (box p) (diamond p)) :=
  not_deriv_of_counterexample K45_sound (fullUniverse One) emptyOne
    (fun _ => falseOne) One.w ⟨emptyOne_transitive, emptyOne_euclidean⟩ True.intro
    (by finite_model_cube)

/-- D is not a theorem of KB4: the isolated world is symmetric and
transitive. -/
theorem D_not_in_KB4 : ¬ (⊢[KB4] imp (box p) (diamond p)) :=
  not_deriv_of_counterexample KB4_sound (fullUniverse One) emptyOne
    (fun _ => falseOne) One.w ⟨emptyOne_symmetric, emptyOne_transitive⟩ True.intro
    (by finite_model_cube)

theorem D_not_in_K4 : ¬ (⊢[K4] imp (box p) (diamond p)) :=
  fun h => D_not_in_K45 (Deriv.weaken_logic K4_sub_K45 h)

theorem D_not_in_K5 : ¬ (⊢[K5] imp (box p) (diamond p)) :=
  fun h => D_not_in_K45 (Deriv.weaken_logic K5_sub_K45 h)

theorem D_not_in_KB : ¬ (⊢[KB] imp (box p) (diamond p)) :=
  fun h => D_not_in_KB4 (Deriv.weaken_logic KB_sub_KB4 h)

/-- T is not a theorem of KD45: the arrow with a loop at its target. -/
theorem T_not_in_KD45 : ¬ (⊢[KD45] imp (box p) p) :=
  not_deriv_of_counterexample_on KD45_sound (fullUniverse Two) arrowLoop
    (fun _ => onlyB2) Two.a
    ⟨(serialOn_full_iff _).mpr arrowLoop_serial, arrowLoop_transitive, arrowLoop_euclidean⟩
    True.intro (by finite_model_cube)

theorem T_not_in_KD : ¬ (⊢[KD] imp (box p) p) :=
  fun h => T_not_in_KD45 (Deriv.weaken_logic KD_sub_KD45 h)

theorem T_not_in_KD4 : ¬ (⊢[KD4] imp (box p) p) :=
  fun h => T_not_in_KD45 (Deriv.weaken_logic KD4_sub_KD45 h)

theorem T_not_in_KD5 : ¬ (⊢[KD5] imp (box p) p) :=
  fun h => T_not_in_KD45 (Deriv.weaken_logic KD5_sub_KD45 h)

theorem T_not_in_K45 : ¬ (⊢[K45] imp (box p) p) :=
  fun h => T_not_in_KD45 (Deriv.weaken_logic K45_sub_KD45 h)

theorem T_not_in_K5 : ¬ (⊢[K5] imp (box p) p) :=
  fun h => T_not_in_KD5 (Deriv.weaken_logic K5_sub_KD5 h)

/-- B is not a theorem of KD45: at `a` of the arrow with a loop, `p` holds
but `□◇p` fails, since `b` only sees itself. -/
theorem B_not_in_KD45 : ¬ (⊢[KD45] imp p (box (diamond p))) :=
  not_deriv_of_counterexample_on KD45_sound (fullUniverse Two) arrowLoop
    (fun _ => onlyA2) Two.a
    ⟨(serialOn_full_iff _).mpr arrowLoop_serial, arrowLoop_transitive, arrowLoop_euclidean⟩
    True.intro (by finite_model_cube)

theorem B_not_in_KD : ¬ (⊢[KD] imp p (box (diamond p))) :=
  fun h => B_not_in_KD45 (Deriv.weaken_logic KD_sub_KD45 h)

theorem B_not_in_K45 : ¬ (⊢[K45] imp p (box (diamond p))) :=
  fun h => B_not_in_KD45 (Deriv.weaken_logic K45_sub_KD45 h)

theorem B_not_in_K5 : ¬ (⊢[K5] imp p (box (diamond p))) :=
  fun h => B_not_in_K45 (Deriv.weaken_logic K5_sub_K45 h)

theorem B_not_in_KD4 : ¬ (⊢[KD4] imp p (box (diamond p))) :=
  fun h => B_not_in_KD45 (Deriv.weaken_logic KD4_sub_KD45 h)

theorem B_not_in_KD5 : ¬ (⊢[KD5] imp p (box (diamond p))) :=
  fun h => B_not_in_KD45 (Deriv.weaken_logic KD5_sub_KD45 h)

/-- 4 is not a theorem of KDB: the symmetric two-cycle is serial. -/
theorem Four_not_in_KDB : ¬ (⊢[KDB] imp (box p) (box (box p))) :=
  not_deriv_of_counterexample_on KDB_sound (fullUniverse Two) twoCycle
    (fun _ => onlyB2) Two.a
    ⟨(serialOn_full_iff _).mpr twoCycle_serial, twoCycle_symmetric⟩ True.intro
    (by finite_model_cube)

theorem Four_not_in_KD : ¬ (⊢[KD] imp (box p) (box (box p))) :=
  fun h => Four_not_in_KDB (Deriv.weaken_logic KD_sub_KDB h)

/-- T is not a theorem of KDB: on the symmetric two-cycle, `p` holds at the
only successor of `a` but not at `a`. -/
theorem T_not_in_KDB : ¬ (⊢[KDB] imp (box p) p) :=
  not_deriv_of_counterexample_on KDB_sound (fullUniverse Two) twoCycle
    (fun _ => onlyB2) Two.a
    ⟨(serialOn_full_iff _).mpr twoCycle_serial, twoCycle_symmetric⟩ True.intro
    (by finite_model_cube)

/-- 4 is not a theorem of KD5: the serial Euclidean fork is not transitive. -/
theorem Four_not_in_KD5 : ¬ (⊢[KD5] imp (box p) (box (box p))) :=
  not_deriv_of_counterexample_on KD5_sound (fullUniverse Three) serialEuclidean
    (fun _ => onlyB3) Three.a
    ⟨(serialOn_full_iff _).mpr serialEuclidean_serial, serialEuclidean_euclidean⟩
    True.intro (by finite_model_cube)

theorem Four_not_in_K5 : ¬ (⊢[K5] imp (box p) (box (box p))) :=
  fun h => Four_not_in_KD5 (Deriv.weaken_logic K5_sub_KD5 h)

/-- 5 is not a theorem of KD4: the reflexive transitive fork. -/
theorem Five_not_in_KD4 : ¬ (⊢[KD4] imp (diamond p) (box (diamond p))) :=
  not_deriv_of_counterexample_on KD4_sound (fullUniverse Three) preorderFork
    (fun _ => onlyB3) Three.a
    ⟨serialOn_of_reflexive preorderFork_reflexive _, preorderFork_transitive⟩ True.intro
    (by finite_model_cube)

theorem Five_not_in_KD : ¬ (⊢[KD] imp (diamond p) (box (diamond p))) :=
  fun h => Five_not_in_KD4 (Deriv.weaken_logic KD_sub_KD4 h)

/-- 5 is not a theorem of KDB: the reflexive symmetric path is serial. -/
theorem Five_not_in_KDB : ¬ (⊢[KDB] imp (diamond p) (box (diamond p))) :=
  not_deriv_of_counterexample_on KDB_sound (fullUniverse Three) path
    (fun _ => onlyA3) Three.b
    ⟨serialOn_of_reflexive path_reflexive _, path_symmetric⟩ True.intro (by finite_model_cube)

theorem Five_not_in_K4 : ¬ (⊢[K4] imp (diamond p) (box (diamond p))) :=
  fun h => Five_not_in_KD4 (Deriv.weaken_logic K4_sub_KD4 h)

theorem Five_not_in_KB : ¬ (⊢[KB] imp (diamond p) (box (diamond p))) :=
  fun h => Five_not_in_KDB (Deriv.weaken_logic KB_sub_KDB h)

/-- 5 is not a theorem of K, since it is not one of KD. -/
theorem Five_not_in_K : ¬ (⊢[K] imp (diamond p) (box (diamond p))) :=
  fun h => Five_not_in_KD (Deriv.weaken_logic (K_sub KD) h)

/-- On a type of worlds with one element the instances of 4, B and 5 at `p` are
valid, although they are not theorems of K: completeness cannot hold at such a
type (Sect. "The polymorphic reformulation", reason (1)).  The counterpart of the
Isabelle `oneWorld_valid_4B5`. -/
theorem oneWorld_valid_4B5 :
    (Valid Unit (imp (box p) (box (box p))) ∧ ¬ (⊢[K] imp (box p) (box (box p)))) ∧
    (Valid Unit (imp p (box (diamond p))) ∧ ¬ (⊢[K] imp p (box (diamond p)))) ∧
    (Valid Unit (imp (diamond p) (box (diamond p))) ∧
      ¬ (⊢[K] imp (diamond p) (box (diamond p)))) := by
  refine ⟨⟨?_, PML.Tests.Calculus.Four_not_in_K⟩, ⟨?_, PML.Tests.Calculus.B_not_in_K⟩,
    ⟨?_, Five_not_in_K⟩⟩ <;>
  · intro W R V w _
    modal_grind

/-! ## Seriality on the type does not suffice for D

`arrowLoop` is serial on the whole type.  With the universe `{a}`, the only
successor `b` of `a` is not admitted; `□p` is then vacuously true at `a` and
`◇p` false, so D fails at an admitted world (Remark "Relativisation").  The
counterpart of the Isabelle `serial_not_enough_for_D`. -/
theorem serial_not_enough_for_D :
    Serial arrowLoop ∧
      ¬ eval (fun x => x = Two.a) arrowLoop (fun _ _ => True) Two.a
          (imp (box p) (diamond p)) := by
  refine ⟨arrowLoop_serial, fun h => ?_⟩
  have hbox : eval (fun x => x = Two.a) arrowLoop (fun _ _ => True) Two.a (box p) := by
    intro v hv hav; subst hv; exact absurd hav (by simp [arrowLoop])
  apply h hbox
  intro v hv hav; subst hv; exact absurd hav (by simp [arrowLoop])

/-! The theorems above settle, for each of the fifteen logics and each of the
five schemata, whether the instance at `p` is a theorem.  `CubeLogic.cube_order`
below turns this table into the order of the cube, and with it every one of
the 102 non-inclusions between the 51 incomparable pairs. -/

/-! ## Strict inclusions involving the new logics -/

/-- K is a proper sublogic of KD: the inclusion is the schema inclusion
`K_sub`, and D is not a theorem of K. -/
theorem K_lt_KD : ProperSublogic K KD :=
  ⟨fun _ h => Deriv.weaken_logic (K_sub KD) h,
    ⟨_, Deriv.ax (Schema.D.intro p), D_not_in_K⟩⟩

/-- KD is a proper sublogic of KT: the inclusion is the syntactic
`PML.Deep.Calculus.Examples.KT_of_KD`, and T is not a theorem of KD. -/
theorem KD_lt_KT : ProperSublogic KD KT :=
  ⟨fun _ h => PML.Deep.Calculus.Examples.KT_of_KD h,
    ⟨_, Deriv.ax (Schema.T.intro p), T_not_in_KD⟩⟩

theorem K_lt_K5 : ProperSublogic K K5 :=
  ⟨fun _ h => Deriv.weaken_logic (K_sub K5) h,
    ⟨_, Deriv.ax (Schema.Five.intro p), fun h => Five_not_in_KD (Deriv.weaken_logic (K_sub KD) h)⟩⟩

theorem KD_lt_KD4 : ProperSublogic KD KD4 :=
  ⟨fun _ h => Deriv.weaken_logic KD_sub_KD4 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Four.intro p)), Four_not_in_KD⟩⟩

theorem KD_lt_KD5 : ProperSublogic KD KD5 :=
  ⟨fun _ h => Deriv.weaken_logic KD_sub_KD5 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)), Five_not_in_KD⟩⟩

theorem KD_lt_KDB : ProperSublogic KD KDB :=
  ⟨fun _ h => Deriv.weaken_logic KD_sub_KDB h,
    ⟨_, Deriv.ax (Or.inr (Schema.B.intro p)), B_not_in_KD⟩⟩

theorem K4_lt_KD4 : ProperSublogic K4 KD4 :=
  ⟨fun _ h => Deriv.weaken_logic K4_sub_KD4 h,
    ⟨_, Deriv.ax (Or.inl (Schema.D.intro p)), D_not_in_K4⟩⟩

theorem K4_lt_K45 : ProperSublogic K4 K45 :=
  ⟨fun _ h => Deriv.weaken_logic K4_sub_K45 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)),
      fun h => Five_not_in_KD4 (Deriv.weaken_logic K4_sub_KD4 h)⟩⟩

theorem K5_lt_K45 : ProperSublogic K5 K45 :=
  ⟨fun _ h => Deriv.weaken_logic K5_sub_K45 h,
    ⟨_, Deriv.ax (Or.inl (Schema.Four.intro p)), Four_not_in_K5⟩⟩

theorem K5_lt_KD5 : ProperSublogic K5 KD5 :=
  ⟨fun _ h => Deriv.weaken_logic K5_sub_KD5 h,
    ⟨_, Deriv.ax (Or.inl (Schema.D.intro p)), D_not_in_K5⟩⟩

theorem K45_lt_KD45 : ProperSublogic K45 KD45 :=
  ⟨fun _ h => Deriv.weaken_logic K45_sub_KD45 h,
    ⟨_, Deriv.ax (Or.inl (Or.inl (Schema.D.intro p))), D_not_in_K45⟩⟩

theorem KD4_lt_KD45 : ProperSublogic KD4 KD45 :=
  ⟨fun _ h => Deriv.weaken_logic KD4_sub_KD45 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)), Five_not_in_KD4⟩⟩

theorem KD5_lt_KD45 : ProperSublogic KD5 KD45 :=
  ⟨fun _ h => Deriv.weaken_logic KD5_sub_KD45 h,
    ⟨_, Deriv.ax (Or.inl (Or.inr (Schema.Four.intro p))), Four_not_in_KD5⟩⟩

theorem KB_lt_KDB : ProperSublogic KB KDB :=
  ⟨fun _ h => Deriv.weaken_logic KB_sub_KDB h,
    ⟨_, Deriv.ax (Or.inl (Schema.D.intro p)), D_not_in_KB⟩⟩

/-- KDB is a proper sublogic of KTB: the inclusion is the syntactic
`PML.Deep.Calculus.Examples.KTB_of_KDB`, and T is not a theorem of KDB. -/
theorem KDB_lt_KTB : ProperSublogic KDB KTB :=
  ⟨fun _ h => PML.Deep.Calculus.Examples.KTB_of_KDB h,
    ⟨_, Deriv.ax (Or.inl (Schema.T.intro p)), T_not_in_KDB⟩⟩


/-! ## Derivability settled semantically -/

/-- The 4 schema is a theorem of KB5, obtained semantically. -/
theorem KB5_derives_Four (φ : Formula Unit) : ⊢[KB5] imp (box φ) (box (box φ)) :=
  KB5_iff_KB4.mpr (Deriv.ax (Or.inr (Schema.Four.intro φ)))

/-- The 5 schema is a theorem of KB4. -/
theorem KB4_derives_Five (φ : Formula Unit) :
    ⊢[KB4] imp (diamond φ) (box (diamond φ)) :=
  KB5_iff_KB4.mp (Deriv.ax (Or.inr (Schema.Five.intro φ)))

/-- Every theorem of K45 is a theorem of KB4: the 4 instances are axioms of
KB4 and the 5 instances are theorems of KB4 (`KB4_derives_Five`). -/
theorem KB4_of_K45 {φ : Formula Unit} (h : ⊢[K45] φ) : ⊢[KB4] φ :=
  Deriv.weaken_axioms (fun _ hχ => by
    rcases hχ with h4 | ⟨ψ, rfl⟩
    · exact Deriv.ax (Or.inr h4)
    · exact KB4_derives_Five ψ) h

/-- Every theorem of KD4 is a theorem of S4: the D instances are theorems of
KT (`KT_D`) and the 4 instances are axioms of S4. -/
theorem S4_of_KD4 {φ : Formula Unit} (h : ⊢[KD4] φ) : ⊢[S4] φ :=
  Deriv.weaken_axioms (fun _ hχ => by
    rcases hχ with ⟨ψ, rfl⟩ | h4
    · exact Deriv.weaken_logic KT_sub_S4 (PML.Deep.Calculus.Examples.KT_D ψ)
    · exact Deriv.ax (Or.inr h4)) h

/-- The D schema is a theorem of KT, obtained semantically; the syntactic
derivation is `PML.Deep.Calculus.Examples.KT_D`. -/
theorem KT_derives_D (φ : Formula Unit) : ⊢[KT] imp (box φ) (diamond φ) :=
  KT_complete fun W R V w hR hw =>
    D_sound _ (Schema.D.intro φ) W R V w (serialOn_of_reflexive hR W) hw

/-- `◇(φ → φ)` is a theorem of KD: something is possible. -/
theorem KD_derives_diamond_top (φ : Formula Unit) : ⊢[KD] diamond (imp φ φ) :=
  KD_complete fun W R V w hR hw => by
    obtain ⟨v, hv, hwv⟩ := hR w hw
    rw [PML.Tests.SemanticBridge.Deep.eval_diamond]
    exact ⟨v, hv, hwv, fun h => h⟩

/-- The D schema is a theorem of KD45 for every formula, by weakening. -/
theorem KD45_derives_D (φ : Formula Unit) : ⊢[KD45] imp (box φ) (diamond φ) :=
  Deriv.weaken_logic KD_sub_KD45 (Deriv.ax (Schema.D.intro φ))

/-- Every theorem of KD45 is a theorem of S5: an equivalence frame is
reflexive, hence serial, and symmetric and transitive, hence Euclidean. -/
theorem S5_of_KD45 {φ : Formula Unit} (h : ⊢[KD45] φ) : ⊢[S5] φ :=
  S5_complete fun W R V w hR hw =>
    KD45_valid h W R V w
      ⟨serialOn_of_reflexive hR.1 W, hR.2.2, euclidean_of_symmetric_transitive hR.2.1 hR.2.2⟩ hw

/-- F2, `◇□φ → □◇φ`, is a theorem of K5, since it holds on all Euclidean
frames. -/
theorem F2_in_K5 (φ : Formula Unit) : ⊢[K5] PML.Tests.FormulaSuite.Deep.F2 φ :=
  K5_complete fun W R V w hR hw => by
    simp only [PML.Tests.FormulaSuite.Deep.F2]
    intro hdia
    rw [PML.Tests.SemanticBridge.Deep.eval_diamond] at hdia
    obtain ⟨u, hu, hwu, hbox⟩ := hdia
    intro v hv hwv
    rw [PML.Tests.SemanticBridge.Deep.eval_diamond]
    exact ⟨u, hu, hR hwv hwu, hbox u hu (hR hwu hwu)⟩

/-- KD45 is a proper sublogic of S5: the inclusion is semantic, and B is not
a theorem of KD45. -/
theorem KD45_lt_S5 : ProperSublogic KD45 S5 :=
  ⟨fun _ h => S5_of_KD45 h, ⟨_, PML.Tests.Completeness.S5_derives_B p, B_not_in_KD45⟩⟩

/-- K45 is a proper sublogic of KB4: the inclusion is `KB4_of_K45`, and B is
not a theorem of K45. -/
theorem K45_lt_KB4 : ProperSublogic K45 KB4 :=
  ⟨fun _ h => KB4_of_K45 h, ⟨_, Deriv.ax (Or.inl (Schema.B.intro p)), B_not_in_K45⟩⟩

/-- KD4 is a proper sublogic of S4: the inclusion is `S4_of_KD4`, and T is
not a theorem of KD4. -/
theorem KD4_lt_S4 : ProperSublogic KD4 S4 :=
  ⟨fun _ h => S4_of_KD4 h, ⟨_, Deriv.ax (Or.inl (Schema.T.intro p)), T_not_in_KD4⟩⟩

/-! ## The order of the cube

The fifteen logics are compared all at once.  The *signature* of a logic is the
set of the five schemata D, T, B, 4 and 5 whose instance at the atom `p` is a
theorem of the logic.  One logic is included in another exactly when its
signature is included in the other's (`cube_order`).  The inclusions, the 26
edges, the 102 non-inclusions between the 51 incomparable pairs and the
distinctness of the fifteen logics are then statements about fifteen subsets
of a five-element set, decided by `decide`.  The counterpart of the Isabelle
theorems of the same names. -/

/-- The five schemata of the cube. -/
inductive CubeSchema where
  | D | T | B | four | five
  deriving DecidableEq

/-- The fifteen logics of the cube, each by the presentation of `PML.Calculus`
or `PML.Cube`. -/
inductive CubeLogic where
  | K | KD | KT | KB | K4 | K5 | KDB | KD4 | KD5 | K45 | KTB | KB4 | S4 | KD45 | S5
  deriving DecidableEq

namespace CubeSchema

/-- The schema as a set of formulas. -/
def schema : CubeSchema → Schema Unit
  | D => Schema.D | T => Schema.T | B => Schema.B | four => Schema.Four | five => Schema.Five

/-- The instance of the schema at the atom `p`. -/
def inst : CubeSchema → Formula Unit
  | D => imp (box p) (diamond p)
  | T => imp (box p) p
  | B => imp p (box (diamond p))
  | four => imp (box p) (box (box p))
  | five => imp (diamond p) (box (diamond p))

theorem inst_mem : ∀ s : CubeSchema, s.schema s.inst
  | D => ⟨p, rfl⟩ | T => ⟨p, rfl⟩ | B => ⟨p, rfl⟩ | four => ⟨p, rfl⟩ | five => ⟨p, rfl⟩

/-- The five schemata, listed. -/
def all : List CubeSchema := [D, T, B, four, five]

theorem mem_all (s : CubeSchema) : s ∈ all := by cases s <;> decide

end CubeSchema

namespace CubeLogic

open CubeSchema in
/-- The presentation of the logic. -/
def ax : CubeLogic → Schema Unit
  | K => PML.Deep.Calculus.K | KD => PML.Deep.Calculus.KD | KT => PML.Deep.Calculus.KT
  | KB => PML.Deep.Calculus.KB | K4 => PML.Deep.Calculus.K4 | K5 => PML.Deep.Calculus.K5
  | KDB => PML.Deep.Calculus.KDB | KD4 => PML.Deep.Calculus.KD4
  | KD5 => PML.Deep.Calculus.KD5 | K45 => PML.Deep.Calculus.K45
  | KTB => PML.Deep.Calculus.KTB | KB4 => PML.Deep.Calculus.KB4
  | S4 => PML.Deep.Calculus.S4 | KD45 => PML.Deep.Calculus.KD45
  | S5 => PML.Deep.Calculus.S5

/-- The signature of the logic: the schemata whose instance at `p` is a theorem
(`sig_iff`). -/
def sig : CubeLogic → CubeSchema → Bool
  | K, _ => false
  | KD, s => s == .D
  | KT, s => s == .D || s == .T
  | KB, s => s == .B
  | K4, s => s == .four
  | K5, s => s == .five
  | KDB, s => s == .D || s == .B
  | KD4, s => s == .D || s == .four
  | KD5, s => s == .D || s == .five
  | K45, s => s == .four || s == .five
  | KTB, s => s == .D || s == .T || s == .B
  | KB4, s => s == .B || s == .four || s == .five
  | S4, s => s == .D || s == .T || s == .four
  | KD45, s => s == .D || s == .four || s == .five
  | S5, _ => true

/-- The fifteen logics, listed. -/
def all : List CubeLogic := [K, KD, KT, KB, K4, K5, KDB, KD4, KD5, K45, KTB, KB4, S4, KD45, S5]

/-- Inclusion of signatures, as a decidable test. -/
def sigLe (L₁ L₂ : CubeLogic) : Bool := CubeSchema.all.all fun s => !sig L₁ s || sig L₂ s

theorem sigLe_iff (L₁ L₂ : CubeLogic) :
    sigLe L₁ L₂ = true ↔ ∀ s, sig L₁ s = true → sig L₂ s = true := by
  simp only [sigLe, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h s hs
    rcases h s (CubeSchema.mem_all s) with h' | h'
    · rw [hs] at h'; cases h'
    · exact h'
  · intro h s _
    cases hs : sig L₁ s
    · exact Or.inl rfl
    · exact Or.inr (h s hs)

/-- Every schema of the signature is a theorem schema of the logic: all its
instances are theorems.  For the schemata that are not axioms of the
presentation this is D in KT, KTB, S4 and S5, B and 4 in S5, and 5 in KB4. -/
theorem sig_sound : ∀ (L : CubeLogic) (s : CubeSchema), sig L s = true →
    ∀ χ, s.schema χ → ⊢[L.ax] χ
  | KD, .D, _ => fun _ h => Deriv.ax h
  | KT, .D, _ => fun _ h => D_thm h (fun _ h' => Deriv.ax h')
  | KT, .T, _ => fun _ h => Deriv.ax h
  | KB, .B, _ => fun _ h => Deriv.ax h
  | K4, .four, _ => fun _ h => Deriv.ax h
  | K5, .five, _ => fun _ h => Deriv.ax h
  | KDB, .D, _ => fun _ h => Deriv.ax (Or.inl h)
  | KDB, .B, _ => fun _ h => Deriv.ax (Or.inr h)
  | KD4, .D, _ => fun _ h => Deriv.ax (Or.inl h)
  | KD4, .four, _ => fun _ h => Deriv.ax (Or.inr h)
  | KD5, .D, _ => fun _ h => Deriv.ax (Or.inl h)
  | KD5, .five, _ => fun _ h => Deriv.ax (Or.inr h)
  | K45, .four, _ => fun _ h => Deriv.ax (Or.inl h)
  | K45, .five, _ => fun _ h => Deriv.ax (Or.inr h)
  | KTB, .D, _ => fun _ h => D_thm h (fun _ h' => Deriv.ax (Or.inl h'))
  | KTB, .T, _ => fun _ h => Deriv.ax (Or.inl h)
  | KTB, .B, _ => fun _ h => Deriv.ax (Or.inr h)
  | KB4, .B, _ => fun _ h => Deriv.ax (Or.inl h)
  | KB4, .four, _ => fun _ h => Deriv.ax (Or.inr h)
  | KB4, .five, _ => fun _ h =>
      Five_thm_B4 h (fun _ h' => Deriv.ax (Or.inl h')) (fun _ h' => Deriv.ax (Or.inr h'))
  | S4, .D, _ => fun _ h => D_thm h (fun _ h' => Deriv.ax (Or.inl h'))
  | S4, .T, _ => fun _ h => Deriv.ax (Or.inl h)
  | S4, .four, _ => fun _ h => Deriv.ax (Or.inr h)
  | KD45, .D, _ => fun _ h => Deriv.ax (Or.inl (Or.inl h))
  | KD45, .four, _ => fun _ h => Deriv.ax (Or.inl (Or.inr h))
  | KD45, .five, _ => fun _ h => Deriv.ax (Or.inr h)
  | S5, .D, _ => fun _ h => D_thm h (fun _ h' => Deriv.ax (Or.inl h'))
  | S5, .T, _ => fun _ h => Deriv.ax (Or.inl h)
  | S5, .B, _ => fun _ ⟨φ, h⟩ => h ▸ PML.Tests.Completeness.S5_derives_B φ
  | S5, .four, _ => fun _ ⟨φ, h⟩ => h ▸ PML.Tests.Completeness.S5_derives_Four φ
  | S5, .five, _ => fun _ h => Deriv.ax (Or.inr h)
  | K, .D, h | K, .T, h | K, .B, h | K, .four, h | K, .five, h
  | KD, .T, h | KD, .B, h | KD, .four, h | KD, .five, h
  | KT, .B, h | KT, .four, h | KT, .five, h
  | KB, .D, h | KB, .T, h | KB, .four, h | KB, .five, h
  | K4, .D, h | K4, .T, h | K4, .B, h | K4, .five, h
  | K5, .D, h | K5, .T, h | K5, .B, h | K5, .four, h
  | KDB, .T, h | KDB, .four, h | KDB, .five, h
  | KD4, .T, h | KD4, .B, h | KD4, .five, h
  | KD5, .T, h | KD5, .B, h | KD5, .four, h
  | K45, .D, h | K45, .T, h | K45, .B, h
  | KTB, .four, h | KTB, .five, h
  | KB4, .D, h | KB4, .T, h
  | S4, .B, h | S4, .five, h
  | KD45, .T, h | KD45, .B, h => nomatch h

/-- No schema outside the signature is a theorem schema: its instance at `p`
is not a theorem.  These are the 44 non-derivability theorems above. -/
theorem sig_complete : ∀ (L : CubeLogic) (s : CubeSchema), sig L s = false → ¬ (⊢[L.ax] s.inst)
  | K, .D, _ => D_not_in_K | K, .T, _ => T_not_in_K | K, .B, _ => B_not_in_K
  | K, .four, _ => Four_not_in_K | K, .five, _ => Five_not_in_K
  | KD, .T, _ => T_not_in_KD | KD, .B, _ => B_not_in_KD | KD, .four, _ => Four_not_in_KD
  | KD, .five, _ => Five_not_in_KD
  | KT, .B, _ => B_not_in_KT | KT, .four, _ => Four_not_in_KT | KT, .five, _ => Five_not_in_KT
  | KB, .D, _ => D_not_in_KB | KB, .T, _ => T_not_in_KB | KB, .four, _ => Four_not_in_KB
  | KB, .five, _ => Five_not_in_KB
  | K4, .D, _ => D_not_in_K4 | K4, .T, _ => T_not_in_K4 | K4, .B, _ => B_not_in_K4
  | K4, .five, _ => Five_not_in_K4
  | K5, .D, _ => D_not_in_K5 | K5, .T, _ => T_not_in_K5 | K5, .B, _ => B_not_in_K5
  | K5, .four, _ => Four_not_in_K5
  | KDB, .T, _ => T_not_in_KDB | KDB, .four, _ => Four_not_in_KDB
  | KDB, .five, _ => Five_not_in_KDB
  | KD4, .T, _ => T_not_in_KD4 | KD4, .B, _ => B_not_in_KD4 | KD4, .five, _ => Five_not_in_KD4
  | KD5, .T, _ => T_not_in_KD5 | KD5, .B, _ => B_not_in_KD5 | KD5, .four, _ => Four_not_in_KD5
  | K45, .D, _ => D_not_in_K45 | K45, .T, _ => T_not_in_K45 | K45, .B, _ => B_not_in_K45
  | KTB, .four, _ => Four_not_in_KTB | KTB, .five, _ => Five_not_in_KTB
  | KB4, .D, _ => D_not_in_KB4 | KB4, .T, _ => T_not_in_KB4
  | S4, .B, _ => B_not_in_S4 | S4, .five, _ => Five_not_in_S4
  | KD45, .T, _ => T_not_in_KD45 | KD45, .B, _ => B_not_in_KD45
  | KD, .D, h | KT, .D, h | KT, .T, h | KB, .B, h | K4, .four, h | K5, .five, h
  | KDB, .D, h | KDB, .B, h | KD4, .D, h | KD4, .four, h | KD5, .D, h | KD5, .five, h
  | K45, .four, h | K45, .five, h | KTB, .D, h | KTB, .T, h | KTB, .B, h
  | KB4, .B, h | KB4, .four, h | KB4, .five, h | S4, .D, h | S4, .T, h | S4, .four, h
  | KD45, .D, h | KD45, .four, h | KD45, .five, h
  | S5, .D, h | S5, .T, h | S5, .B, h | S5, .four, h | S5, .five, h => nomatch h

/-- The signature is what its name says. -/
theorem sig_iff (L : CubeLogic) (s : CubeSchema) : sig L s = true ↔ ⊢[L.ax] s.inst := by
  constructor
  · intro h; exact sig_sound L s h _ s.inst_mem
  · intro h
    cases hs : sig L s
    · exact absurd h (sig_complete L s hs)
    · rfl

/-- Every axiom of a presentation is an instance of a schema of its signature. -/
theorem ax_sig : ∀ (L : CubeLogic) (χ : Formula Unit), L.ax χ →
    ∃ s, sig L s = true ∧ s.schema χ
  | K, _, h => nomatch h
  | KD, _, h => ⟨.D, rfl, h⟩
  | KT, _, h => ⟨.T, rfl, h⟩
  | KB, _, h => ⟨.B, rfl, h⟩
  | K4, _, h => ⟨.four, rfl, h⟩
  | K5, _, h => ⟨.five, rfl, h⟩
  | KDB, _, h => h.elim (⟨.D, rfl, ·⟩) (⟨.B, rfl, ·⟩)
  | KD4, _, h => h.elim (⟨.D, rfl, ·⟩) (⟨.four, rfl, ·⟩)
  | KD5, _, h => h.elim (⟨.D, rfl, ·⟩) (⟨.five, rfl, ·⟩)
  | K45, _, h => h.elim (⟨.four, rfl, ·⟩) (⟨.five, rfl, ·⟩)
  | KTB, _, h => h.elim (⟨.T, rfl, ·⟩) (⟨.B, rfl, ·⟩)
  | KB4, _, h => h.elim (⟨.B, rfl, ·⟩) (⟨.four, rfl, ·⟩)
  | S4, _, h => h.elim (⟨.T, rfl, ·⟩) (⟨.four, rfl, ·⟩)
  | KD45, _, h => h.elim (fun h' => h'.elim (⟨.D, rfl, ·⟩) (⟨.four, rfl, ·⟩)) (⟨.five, rfl, ·⟩)
  | S5, _, h => h.elim (⟨.T, rfl, ·⟩) (⟨.five, rfl, ·⟩)

/-- **The order of the cube.**  One logic of the cube is included in another
exactly when its signature is included in the other's. -/
theorem cube_order (L₁ L₂ : CubeLogic) :
    (∀ φ, (⊢[L₁.ax] φ) → (⊢[L₂.ax] φ)) ↔ sigLe L₁ L₂ = true := by
  rw [sigLe_iff]
  constructor
  · intro h s hs
    exact (sig_iff L₂ s).2 (h _ ((sig_iff L₁ s).1 hs))
  · intro h φ hφ
    refine Deriv.weaken_axioms (fun χ hχ => ?_) hφ
    obtain ⟨s, hs, hχs⟩ := ax_sig L₁ χ hχ
    exact sig_sound L₂ s (h s hs) χ hχs

/-- Strict inclusion of signatures. -/
def sigLt (L₁ L₂ : CubeLogic) : Bool := sigLe L₁ L₂ && !sigLe L₂ L₁

/-- `L₁ < L₂` is an edge of the cube: a strict inclusion with no logic of the
cube strictly between. -/
def edge (L₁ L₂ : CubeLogic) : Bool :=
  sigLt L₁ L₂ && all.all fun L => !(sigLt L₁ L && sigLt L L₂)

/-- The fifteen logics are distinct: two logics with the same theorems are the
same logic. -/
theorem cube_distinct (L₁ L₂ : CubeLogic)
    (h : ∀ φ, (⊢[L₁.ax] φ) ↔ (⊢[L₂.ax] φ)) : L₁ = L₂ := by
  have h₁ := (cube_order L₁ L₂).1 (fun φ => (h φ).1)
  have h₂ := (cube_order L₂ L₁).1 (fun φ => (h φ).2)
  revert h₁ h₂
  cases L₁ <;> cases L₂ <;> decide

/-- The cube has 26 edges. -/
theorem cube_edges :
    ((all.flatMap fun L₁ => all.map fun L₂ => (L₁, L₂)).filter fun e => edge e.1 e.2).length
      = 26 := by decide

/-- The 26 edges as Fig. "The modal cube" of the paper draws them. -/
def figEdges : List (CubeLogic × CubeLogic) :=
  [(K, KD), (K, KB), (K, K4), (K, K5), (KD, KT), (KD, KDB), (KD, KD4), (KD, KD5),
   (KB, KDB), (KB, KB4), (K4, KD4), (K4, K45), (K5, KD5), (K5, K45), (KT, KTB), (KT, S4),
   (KDB, KTB), (KD4, S4), (KD4, KD45), (KD5, KD45), (K45, KD45), (K45, KB4), (KTB, S5),
   (S4, S5), (KB4, S5), (KD45, S5)]

/-- The computed edges are exactly those of the figure. -/
theorem cube_edges_fig :
    (all.all fun L₁ => all.all fun L₂ => edge L₁ L₂ == figEdges.contains (L₁, L₂)) = true := by
  decide

/-- The cube has 102 non-inclusions between incomparable logics, that is, 51
incomparable pairs. -/
theorem cube_noninclusions :
    ((all.flatMap fun L₁ => all.map fun L₂ => (L₁, L₂)).filter
      fun e => !sigLe e.1 e.2 && !sigLe e.2 e.1).length = 102 := by decide

/-- **Non-inclusion.**  If the signature of `L₁` is not included in that of
`L₂`, some theorem of `L₁` is not a theorem of `L₂`; with `cube_noninclusions`
this covers all 102 non-inclusions of the cube. -/
theorem not_included (L₁ L₂ : CubeLogic) (h : sigLe L₁ L₂ = false) :
    ∃ φ, (⊢[L₁.ax] φ) ∧ ¬ (⊢[L₂.ax] φ) := by
  have : ¬ ∀ s, sig L₁ s = true → sig L₂ s = true := by
    rw [← sigLe_iff, h]; exact Bool.false_ne_true
  refine Classical.byContradiction fun hn => this fun s hs => ?_
  refine (sig_iff L₂ s).2 (Classical.byContradiction fun h₂ => hn ⟨_, (sig_iff L₁ s).1 hs, h₂⟩)

end CubeLogic

end PML.Tests.Cube
