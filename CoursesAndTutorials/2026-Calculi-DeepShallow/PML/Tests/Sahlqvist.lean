-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Sahlqvist
import PML.Tests.Extensions

/-!
# Tests: S4.3, density and Tr

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_sahlqvist_tests.thy`.

The new logics are separated from their neighbours by finite frames:
S4.2 < S4.3 < S5 < Triv and K < KDe < KT.  Soundness turns each countermodel
into a non-derivability theorem, and the four inclusions in the other
direction are the semantic `S4_3_of_S4_2` and `S5_of_S4_3` and the syntactic
`Triv_of_S5` and `KT_of_KDe` of `PML.Sahlqvist`.

**One atom.**  The separation of S4.2 from S4.3 uses an instance of `.3` in
which both arguments are formulas in the one atom `p`: with
`φ := □(p → □p)` and `ψ := p ∨ ◇(p ∧ ◇¬p)` it fails at the root of the
five-world frame `dot3Frame` with `p` true exactly at `y1` and `t`.  The frame
is reflexive, transitive and confluent, since every world sees `t`.  At `a`,
`□φ` holds and `ψ` fails; at `y1`, `□ψ` holds and `φ` fails.  So, like every
other separation of the suite, `S4_2_lt_S4_3` is a `ProperSublogic`, over
`Unit`.  (The instance of `.3` with `φ = ψ = p` is a theorem of S4, which is why
the obvious witness needs two atoms.)

**What comes from below.**  The carriers `Two` and `Four` with their
`forall_iff` lemmas, the frames `arrow` and `universalTwo` and the valuations
`onlyA2` and `onlyB2` come from `PML.Tests.Countermodels`; `arrowLoop` from
`PML.Tests.Cube.Frames`, `chain` from `PML.Tests.Extensions.Frames`, and
`ProperSublogicOver` and the `finite_model` tactic from `PML.Tests.Calculus`;
the single atom `p` is declared here, as in every Lean test module.  The frame
added here is `diamond4`, the reflexive transitive diamond, which is confluent
but not weakly connected, and with it the valuation `pq`.  Since a
`Valuation Atom World` is a function from the atoms to predicates on the
worlds, `pq` is a function of a `Bool`, where the one-atom tests pass
`fun _ => onlyA2` and ignore the atom.

**The tactic.**  `Four.forall_iff`, `diamond4` and `pq` are not in the simp set
of `finite_model`, so the two-atom countermodel calls
`finite_model [Four.forall_iff, diamond4, pq]` directly, where the one-atom
proofs use the `finite_model_ext` of `PML.Tests.Extensions` or the bare
`finite_model`.  Isabelle uses a fact bundle of the same name.

**Bounded frame classes.**  The countermodels against S4.2, S4.3 and KDe are
given to `not_deriv_of_counterexample_on`, whose classes constrain the
universe, and those against S5 and K to `not_deriv_of_counterexample`, whose
classes constrain the relation only; the relativised conditions are supplied
by `(confluentOn_full_iff _).mpr` and its companions, every frame of the
suite being a frame on the full universe.

**Derivability the other way.**  Three facts are settled through the
inclusions rather than syntactically, each one application of an inclusion
result of `PML.Sahlqvist` to an axiom instance: `G_in_S4_3` shows the Geach
schema to be a theorem of S4.3 although it is not among its axioms, and
`Dot3_in_S5` and `Dense_in_KT` do the same for `.3` in S5 and for density in
KT.  At the top of the chain, Triv is strictly above S5 because the universal
two-world frame is an equivalence frame in which `a` sees `b`, so it is not
trivial.

**Witnesses.**  The witness of a strict inclusion is a schema instance of the
larger logic, written inline as `Deriv.ax (Or.inr (Schema.Dot3.intro φ ψ))`
and the like, where the Isabelle theory names the three memberships it needs —
`Dot3_in_S4_3`, `Dense_in_KDe` and `Tr_in_Triv` — as lemmas with no
counterpart here.  No countermodel is left to a model finder: each is a frame,
a valuation and a world given explicitly, and each non-derivability statement
is a proved theorem.
-/

namespace PML.Tests.Sahlqvist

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
open PML.Tests.Cube.Frames
open PML.Tests.Extensions.Frames
open scoped PML.DeepModal

/-- The single atom of the one-atom examples. -/
abbrev p : Formula Unit := atom ()

/-! ## One further finite frame and a valuation -/

namespace Frames

/-- The reflexive transitive diamond `w → x, y → z`: confluent, since every
world sees `z`, but not weakly connected, since `x` and `y` are incomparable,
so it separates `.3` from S4.2. -/
def diamond4 : Relation Four
  | .w, _ => True
  | .x, .x => True
  | .x, .z => True
  | .y, .y => True
  | .y, .z => True
  | .z, .z => True
  | _, _ => False

/-! ## Frame conditions of the finite frames -/

/-- The four-world diamond is reflexive.  The last five conditions below concern
frames of the modules this one imports, but are stated here because
`WeaklyConnected`, `Dense` and `Trivial` are declared in `PML.Sahlqvist`. -/
theorem diamond4_reflexive : Reflexive diamond4 := by
  intro t
  cases t <;> trivial

theorem diamond4_transitive : Transitive diamond4 := by
  intro r s t hrs hst
  cases r <;> cases s <;> cases t <;> simp [diamond4] at hrs hst ⊢

theorem diamond4_confluent : Confluent diamond4 := by
  intro _ s t _ _
  exact ⟨Four.z, by cases s <;> trivial, by cases t <;> trivial⟩

/-- The diamond is not weakly connected: its two middle worlds are
incomparable. -/
theorem diamond4_not_weaklyConnected : ¬ WeaklyConnected diamond4 := by
  intro h
  rcases h Four.w Four.x Four.y trivial trivial with h | h <;> simp [diamond4] at h

/-- The reflexive chain of `PML.Tests.Extensions` is weakly connected. -/
theorem chain_weaklyConnected : WeaklyConnected chain := by
  intro x y z hxy hxz
  cases x <;> cases y <;> cases z <;> simp [chain] at hxy hxz ⊢

/-- The arrow into a loop, `a → b ⟲`, is dense: every edge factors through
`b`. -/
theorem arrowLoop_dense : Dense arrowLoop := by
  intro x z hxz
  refine ⟨Two.b, ?_, ?_⟩ <;> cases x <;> cases z <;> simp [arrowLoop] at hxz ⊢

theorem arrow_not_dense : ¬ Dense arrow := by
  intro h
  obtain ⟨y, hay, hyb⟩ := h Two.a Two.b trivial
  cases y <;> simp [arrow] at hay hyb

/-- The universal two-world frame is an equivalence frame, but not trivial:
`a` sees `b`. -/
theorem universalTwo_equivalence : EquivalenceFrame universalTwo :=
  ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

theorem universalTwo_not_trivial : ¬ Trivial universalTwo := by
  intro h
  cases h Two.a Two.b trivial

/-- The five worlds of the one-atom separation of S4.2 from S4.3. -/
inductive Five where
  | w | a | y1 | y2 | t

theorem Five.forall_iff (P : Five → Prop) :
    (∀ x, P x) ↔ P .w ∧ P .a ∧ P .y1 ∧ P .y2 ∧ P .t :=
  ⟨fun h => ⟨h _, h _, h _, h _, h _⟩, fun h x => by cases x <;> simp [h]⟩

/-- The reflexive transitive closure of `w → a`, `w → y1`, `y1 ↔ y2` and of
`a`, `y1`, `y2 → t`: confluent, since every world sees `t`, but not weakly
connected. -/
def dot3Frame : Relation Five
  | .w, _ => True
  | .a, .a => True
  | .a, .t => True
  | .y1, .y1 => True
  | .y1, .y2 => True
  | .y1, .t => True
  | .y2, .y1 => True
  | .y2, .y2 => True
  | .y2, .t => True
  | .t, .t => True
  | _, _ => False

theorem dot3Frame_reflexive : Reflexive dot3Frame := by
  intro x; cases x <;> trivial

theorem dot3Frame_transitive : Transitive dot3Frame := by
  intro x y z hxy hyz
  cases x <;> cases y <;> cases z <;> simp [dot3Frame] at hxy hyz ⊢

theorem dot3Frame_confluent : Confluent dot3Frame := by
  intro _ u v _ _
  exact ⟨Five.t, by cases u <;> trivial, by cases v <;> trivial⟩

/-- The valuation of the one-atom separation: `p` holds at `y1` and `t`. -/
def onlyY1T : Five → Prop
  | .y1 => True
  | .t => True
  | _ => False

end Frames

open Frames

/-! ## Non-derivability of the new schemata -/

/-- The two arguments of the one-atom instance of `.3`. -/
def dot3φ : Formula Unit := box (imp p (box p))
def dot3ψ : Formula Unit := disj p (diamond (conj p (diamond (neg p))))

/-- `.3` is not a theorem of S4.2, already with one atom: on `dot3Frame`, at
`w`, `□(□φ → ψ)` fails at `a` and `□(□ψ → φ)` fails at `y1`. -/
theorem Dot3_not_in_S4_2 :
    ¬ (⊢[S4_2] disj (box (imp (box dot3φ) dot3ψ)) (box (imp (box dot3ψ) dot3φ))) :=
  not_deriv_of_counterexample_on S4_2_sound (fullUniverse Five) dot3Frame (fun _ => onlyY1T)
    Five.w
    ⟨dot3Frame_reflexive, dot3Frame_transitive,
      (confluentOn_full_iff _).mpr dot3Frame_confluent⟩
    True.intro (by finite_model [Five.forall_iff, dot3Frame, onlyY1T, dot3φ, dot3ψ])

/-- 5 is not a theorem of S4.3: the reflexive chain is weakly connected. -/
theorem Five_not_in_S4_3 : ¬ (⊢[S4_3] imp (diamond p) (box (diamond p))) :=
  not_deriv_of_counterexample_on S4_3_sound (fullUniverse Two) chain (fun _ => onlyA2) Two.a
    ⟨chain_reflexive, chain_transitive, (weaklyConnectedOn_full_iff _).mpr chain_weaklyConnected⟩
    True.intro (by finite_model_ext)

/-- Tr is not a theorem of S5: on the universal two-world frame with `p` only
at `a`, `p` holds at `a` and `□p` does not. -/
theorem Tr_not_in_S5 : ¬ (⊢[S5] imp p (box p)) :=
  not_deriv_of_counterexample S5_sound (fullUniverse Two) universalTwo (fun _ => onlyA2) Two.a
    universalTwo_equivalence True.intro (by finite_model)

/-- Density is not a theorem of K: on the arrow, `□□p` holds vacuously at `a`
and `□p` fails. -/
theorem Dense_not_in_K : ¬ (⊢[K] imp (box (box p)) (box p)) :=
  not_deriv_of_counterexample K_sound (fullUniverse Two) arrow (fun _ _ => False) Two.a
    True.intro True.intro (by finite_model)

/-- T is not a theorem of KDe: the arrow into a loop is dense and
irreflexive at `a`. -/
theorem T_not_in_KDe : ¬ (⊢[KDe] imp (box p) p) :=
  not_deriv_of_counterexample_on KDe_sound (fullUniverse Two) arrowLoop (fun _ => onlyB2) Two.a
    ((denseOn_full_iff _).mpr arrowLoop_dense) True.intro (by finite_model_ext)

/-! ## Derivability settled semantically -/

/-- `.3` is a theorem of S5, from the semantic inclusion of S4.3 in S5. -/
theorem Dot3_in_S5 (φ ψ : Formula Unit) :
    ⊢[S5] disj (box (imp (box φ) ψ)) (box (imp (box ψ) φ)) :=
  S5_of_S4_3 (Deriv.ax (Or.inr (Schema.Dot3.intro φ ψ)))

/-- Density is a theorem of KT, from the syntactic inclusion of KDe in KT. -/
theorem Dense_in_KT (φ : Formula Unit) : ⊢[KT] imp (box (box φ)) (box φ) :=
  KT_of_KDe (Deriv.ax (Schema.Dense.intro φ))

/-- G is a theorem of S4.3, from the semantic inclusion of S4.2 in S4.3. -/
theorem G_in_S4_3 (φ : Formula Unit) : ⊢[S4_3] imp (diamond (box φ)) (box (diamond φ)) :=
  S4_3_of_S4_2 (Deriv.ax (Or.inr (Schema.G.intro φ)))

/-! ## Strictness -/

/-- S4.2 is a proper sublogic of S4.3: the inclusion is the semantic
`S4_3_of_S4_2`, and the one-atom instance of `.3` of `Dot3_not_in_S4_2` is not
a theorem of S4.2. -/
theorem S4_2_lt_S4_3 : ProperSublogic S4_2 S4_3 :=
  ⟨fun _ h => S4_3_of_S4_2 h,
    ⟨_, Deriv.ax (Or.inr (Schema.Dot3.intro dot3φ dot3ψ)), Dot3_not_in_S4_2⟩⟩

/-- S4.3 is a proper sublogic of S5: the inclusion is the semantic
`S5_of_S4_3`, and 5 is not a theorem of S4.3. -/
theorem S4_3_lt_S5 : ProperSublogic S4_3 S5 :=
  ⟨fun _ h => S5_of_S4_3 h, ⟨_, Deriv.ax (Or.inr (Schema.Five.intro p)), Five_not_in_S4_3⟩⟩

/-- S5 is a proper sublogic of Triv: the inclusion is the syntactic
`Triv_of_S5`, and Tr is not a theorem of S5. -/
theorem S5_lt_Triv : ProperSublogic S5 Triv :=
  ⟨fun _ h => Triv_of_S5 h, ⟨_, Deriv.ax (Or.inr (Schema.Tr.intro p)), Tr_not_in_S5⟩⟩

/-- K is a proper sublogic of KDe, and KDe a proper sublogic of KT; the latter
inclusion is the syntactic `KT_of_KDe`. -/
theorem K_lt_KDe : ProperSublogic K KDe :=
  ⟨fun _ h => Deriv.weaken_logic (K_sub KDe) h,
    ⟨_, Deriv.ax (Schema.Dense.intro p), Dense_not_in_K⟩⟩

theorem KDe_lt_KT : ProperSublogic KDe KT :=
  ⟨fun _ h => KT_of_KDe h, ⟨_, Deriv.ax (Schema.T.intro p), T_not_in_KDe⟩⟩

/-! ## The textbook form of weak connectedness is not a frame condition -/

/-- The textbook form of weak connectedness is not a frame condition for `.3`
at all.  On the natural numbers with the single edge `0 → 1` the two successors
of `0` coincide, so the textbook form holds by its third disjunct; but `1` sees
nothing, so `□φ` holds and `φ` fails at `1` under the empty valuation, and the
`.3` instance with `φ` for both sides fails at `0`.  This is what `Dot3_sound`
would have to give up were the `y = z` disjunct admitted, and the reason the
development states `WeaklyConnected` without it; the header of `PML.Sahlqvist`
says why.  One edge is the whole of the countermodel; no larger carrier and no
second atom are wanted. -/
theorem Dot3_not_sound_weaklyConnectedTextbookOn :
    ¬ SchemaSoundOn Nat WeaklyConnectedTextbookOn (Schema.Dot3 (Atom := Unit)) := by
  intro hs
  have htb : WeaklyConnectedTextbookOn (fullUniverse Nat) (fun x y => x = 0 ∧ y = 1) :=
    fun _ _ _ _ _ _ hxy hxz => Or.inr (Or.inl (hxy.2.trans hxz.2.symm))
  have hna : ¬ eval (fullUniverse Nat) (fun x y => x = 0 ∧ y = 1)
      (fun (_ : Unit) (_ : Nat) => False)
      0 (Formula.box (Formula.imp (Formula.box (Formula.atom ())) (Formula.atom ()))) :=
    fun hA => hA 1 True.intro ⟨rfl, rfl⟩ fun u _ hu => absurd hu.1 (by decide)
  exact hna (hs _ (Schema.Dot3.intro (Formula.atom ()) (Formula.atom ()))
    (fullUniverse Nat) (fun x y => x = 0 ∧ y = 1) (fun _ _ => False) 0 htb True.intro hna)

end PML.Tests.Sahlqvist
