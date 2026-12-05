-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Cube
import PML.Tests.Calculus

/-!
# Tests: derivability by completeness

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_completeness_tests.thy`.

With soundness and completeness in place, every derivability question about
the logics of the cube is settled semantically.  This module collects:

- the characteristic schemata of the alternative S5 presentation are
  theorems of the standard one, and conversely;
- each test formula F1–F10 of `PML.Tests.FormulaSuite` is derivable in a
  logic of the cube whose frame class validates it, and in two where two
  incomparable logics do;
- the basic modal tests of `PMLinHOL_deep_tests.thy` are theorems of K;
- the consistency of K, which follows from soundness alone, and the
  nonemptiness of the canonical model of K;
- one instance of strong completeness for local consequence.

`PML.Tests.Calculus` complements this with non-derivability results for F1,
F2, F3, and F6 in the logics just below.

**What comes from elsewhere.**  Nothing is defined here but the atom `p`, an
`abbrev` for `atom ()`.  The ten test formulas and the frame conditions
`f1_of_transitive` to `f10_of_reflexive` that validate them belong to
`PML.Tests.FormulaSuite`, whose `Deep` namespace is opened inside
`section Matrix`, and the validity of the three basic principles is `K_Dia`,
`Sider610` and `HCderived4` of `PML.Tests.Basic.Deep`.  No validity argument
is carried out here, which is where this module differs from the parallel
theory: that one proves the three basic principles on the spot.

**The atom type.**  Every statement below is over `Unit`: `p` is a
`Formula Unit`, and `section Matrix` fixes `φ ψ : Formula Unit` as
variables.  The parallel theory
states the schema theorems and the F matrix at an arbitrary atom type `'a`
instead; nothing prevents the same here, `Unit` being a choice of the test
suite.

**The two routes to a derivation.**  `S5_derives_B` is one `S5_iff_KTB4.mpr`
around a single `Deriv.ax`, whose argument is the schema instance
`Schema.B.intro φ` injected into a union of schema sets by nested `Or.inl`
and `Or.inr`: a schema set being a predicate, membership in a union is a
disjunction, discharged by writing the injections out.
Everything else goes through the weak completeness theorem of the logic
concerned.  `K_consistent` needs soundness only, `K_valid` at the one-world
model over `Unit`.
`canon_K_nonempty` is the one extended proof: it feeds `model_existence` the
singleton formula set `FormulaSet.single p` and discharges consistency by
hand, `Deriv.impList_mono` and `Deriv.reductio` turning the two derivations
into `¬p`, which that same model refutes.  Its conclusion is a
`Nonempty (Canon (K (Atom := Unit)))`: a world of the canonical model, not
merely a consistent set.
-/

namespace PML.Tests.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.Completeness
open scoped PML.DeepModal

/-- The single atom of the examples. -/
abbrev p : Formula Unit := atom ()

/-! ## The two presentations of S5

In each case the schema is an axiom of the one presentation, and `S5_iff_KTB4`
carries the resulting theorem over to the other. -/

/-- The B schema is a theorem of S5 presented by T and 5. -/
theorem S5_derives_B (φ : Formula Unit) : ⊢[S5] imp φ (box (diamond φ)) :=
  S5_iff_KTB4.mpr (Deriv.ax (Or.inl (Or.inr (Schema.B.intro φ))))

/-- The 4 schema is a theorem of S5 presented by T and 5. -/
theorem S5_derives_Four (φ : Formula Unit) : ⊢[S5] imp (box φ) (box (box φ)) :=
  S5_iff_KTB4.mpr (Deriv.ax (Or.inr (Schema.Four.intro φ)))

/-- The 5 schema is a theorem of S5 presented by T, B, and 4. -/
theorem KTB4_derives_Five (φ : Formula Unit) :
    ⊢[KTB4] imp (diamond φ) (box (diamond φ)) :=
  S5_iff_KTB4.mp (Deriv.ax (Or.inr (Schema.Five.intro φ)))

/-! ## The F1–F10 matrix at the level of theorems

Each test formula, for arbitrary argument formulas, is derived in a logic of
the cube whose frame class validates it in `PML.Tests.FormulaSuite`, and in two
where two incomparable logics do: F4 in KB and K4, F8 in KT and KB, and F3 in
K5 as well as in KB4.
-/

section Matrix

open PML.Tests.FormulaSuite.Deep

variable (φ ψ : Formula Unit)

/-- F1 is a theorem of K4. -/
theorem F1_in_K4 : ⊢[K4] F1 φ :=
  K4_complete fun W R V w hR hw => f1_of_transitive W R V w hR φ hw

/-- F2 is a theorem of KB. -/
theorem F2_in_KB : ⊢[KB] F2 φ :=
  KB_complete fun W R V w hR hw => f2_of_symmetric W R V w hR φ hw

/-- F3 is a theorem of KB4. -/
theorem F3_in_KB4 : ⊢[KB4] F3 φ :=
  KB4_complete fun W R V w hR hw => f3_of_symmetric_transitive W R V w hR.1 hR.2 φ hw

/-- F3 is also a theorem of K5: two successors of a world see each other in a
Euclidean frame. -/
theorem F3_in_K5 : ⊢[K5] F3 φ :=
  K5_complete fun W R V w hR hw => f3_of_euclidean W R V w hR φ hw

/-- F4 is a theorem of KB. -/
theorem F4_in_KB : ⊢[KB] F4 φ :=
  KB_complete fun W R V w hR hw => f4_of_symmetric W R V w hR φ hw

/-- F4 is a theorem of K4. -/
theorem F4_in_K4 : ⊢[K4] F4 φ :=
  K4_complete fun W R V w hR hw => f4_of_transitive W R V w hR φ hw

/-- F5 is a theorem of K4. -/
theorem F5_in_K4 : ⊢[K4] F5 φ ψ :=
  K4_complete fun W R V w hR hw => f5_of_transitive W R V w hR φ ψ hw

/-- F6 is a theorem of KB4. -/
theorem F6_in_KB4 : ⊢[KB4] F6 φ ψ :=
  KB4_complete fun W R V w hR hw => f6_of_symmetric_transitive W R V w hR.1 hR.2 φ ψ hw

/-- F7 is a theorem of KB4. -/
theorem F7_in_KB4 : ⊢[KB4] F7 φ :=
  KB4_complete fun W R V w hR hw => f7_of_symmetric_transitive W R V w hR.1 hR.2 φ hw

/-- F8 is a theorem of KT. -/
theorem F8_in_KT : ⊢[KT] F8 φ :=
  KT_complete fun W R V w hR hw => f8_of_reflexive W R V w hR φ hw

/-- F8 is a theorem of KB. -/
theorem F8_in_KB : ⊢[KB] F8 φ :=
  KB_complete fun W R V w hR hw => f8_of_symmetric W R V w hR φ hw

/-- F9 is a theorem of KT. -/
theorem F9_in_KT : ⊢[KT] F9 φ :=
  KT_complete fun W R V w hR hw => f9_of_reflexive W R V w hR φ hw

/-- F10 is a theorem of KT. -/
theorem F10_in_KT : ⊢[KT] F10 φ ψ :=
  KT_complete fun W R V w hR hw => f10_of_reflexive W R V w hR φ ψ hw

/-- F3 is also a theorem of S5, whose canonical frame is an equivalence frame
and therefore both symmetric and transitive. -/
theorem F3_in_S5 : ⊢[S5] F3 φ :=
  S5_complete fun W R V w hR hw => f3_of_symmetric_transitive W R V w hR.2.1 hR.2.2 φ hw

/-- Hence F3 is a theorem of the alternative presentation KTB4 of S5 as
well, by `S5_iff_KTB4`. -/
theorem F3_in_KTB4 : ⊢[KTB4] F3 φ := S5_iff_KTB4.mp (F3_in_S5 φ)

end Matrix

/-! ## Basic modal principles as theorems of K

Three principles of the minimal normal modal logic, each valid at every world
type and therefore, by weak completeness of K, a theorem of K.  Validity comes
from the corresponding lemma of `PML.Tests.Basic`. -/

/-- The diamond form of distribution, `□(φ → ψ) → (◇φ → ◇ψ)`, is a theorem
of K. -/
theorem K_Dia_in_K (φ ψ : Formula Unit) :
    ⊢[K] imp (box (imp φ ψ)) (imp (diamond φ) (diamond ψ)) :=
  K_complete (PML.Tests.Basic.Deep.K_Dia φ ψ)

/-- Sider's example 6.10, `□φ → (◇ψ → ◇(φ ∧ ψ))`, is a theorem of K. -/
theorem Sider610_in_K (φ ψ : Formula Unit) :
    ⊢[K] imp (box φ) (imp (diamond ψ) (diamond (conj φ ψ))) :=
  K_complete (PML.Tests.Basic.Deep.Sider610 φ ψ)

/-- The derived Hilbert rule `(φ → ψ) → (¬ψ → ¬φ)` is a theorem of K. -/
theorem HCderived4_in_K (φ ψ : Formula Unit) :
    ⊢[K] imp (imp φ ψ) (imp (neg ψ) (neg φ)) :=
  K_complete (PML.Tests.Basic.Deep.HCderived4 φ ψ)

/-! ## Consistency of the calculi -/

/-- K does not derive the negation of `p → p`; in particular K is consistent.
This needs soundness only: the one-world model in which the atom holds
everywhere refutes the negation. -/
theorem K_consistent : ¬ (⊢[K] neg (imp p p)) := by
  intro h
  have := K_valid (World := Unit) h (fullUniverse Unit) (fun _ _ => True) (fun _ _ => True) ()
    True.intro
  exact this (fun hp => hp)

/-- The canonical model of K admits a world: `{p}` is consistent, so the
Lindenbaum construction extends it to a maximal consistent set, which is an
admitted world.  Consistency of `{p}` is the underivability of `¬p`: a list of
members of `{p}` deriving both `ψ` and `¬ψ` yields `p → ψ` and `p → ¬ψ`, and
reductio turns those into `¬p`, which the one-world model refutes. -/
theorem canon_K_nonempty : Nonempty (Canon (K (Atom := Unit))) := by
  obtain ⟨H, _⟩ := PML.Deep.ModelExistence.model_existence
    (PML.Deep.Completeness.consistent_acc (Ax := K))
    (S := PML.Deep.AbstractConsistency.FormulaSet.single p) (by
      intro ⟨L, ψ, hL, d₁, d₂⟩
      have hsub : ∀ χ ∈ L, χ ∈ [p] := fun χ hχ => by
        have := hL χ hχ
        simp only [PML.Deep.AbstractConsistency.FormulaSet.mem_single_iff] at this
        subst this
        exact List.mem_cons_self ..
      have e₁ : ⊢[K] imp p ψ := Deriv.impList_mono hsub d₁
      have e₂ : ⊢[K] imp p (neg ψ) := Deriv.impList_mono hsub d₂
      have hnp : ⊢[K] neg p := Deriv.mp (Deriv.mp (Deriv.reductio p ψ) e₁) e₂
      have := K_valid (World := Unit) hnp (fullUniverse Unit) (fun _ _ => True)
        (fun _ _ => True) () True.intro
      exact this True.intro)
  exact ⟨H⟩

/-! ## Strong completeness for local consequence, on an instance -/

/-- `p` follows from the hypothesis set `{p}` by finitely many of its members,
over the class of all relations and the logic K: one application of
`local_strong_completeness_of_class`, whose semantic premise is the hypothesis
read at `p` itself.  The list is not inspected; what is exercised is that the
theorem applies to a concrete class, set and formula. -/
theorem p_of_single_p_local :
    ∃ L : List (Formula Unit),
      (∀ χ ∈ L, PML.Deep.AbstractConsistency.FormulaSet.single p χ) ∧ (⊢[K] impList L p) :=
  local_strong_completeness_of_class (Cls := fun _ => True) True.intro
    fun _ _ _ _ h => h p rfl

end PML.Tests.Completeness
