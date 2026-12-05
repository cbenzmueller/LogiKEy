-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Faithfulness
import PML.Tests.FormulaSuite
import PML.Tests.Correspondence
import PML.Tests.Countermodels
import PML.Tests.Joint
import PML.Tests.Loeb

/-!
Parallel Isabelle/HOL theory: none in `Calculi/`; this module ports released AFP test
theories of `Isabelle/FaithfulPMLinHOL/`, which the session leaves unchanged.

# Countermodels stated for the three embeddings

`PML.Tests.Countermodels` refutes the CADE test formulas at the level of
predicate-level Kripke semantics (`PML.Kripke.Box`/`Dia`) and bare frame
properties.  This module lifts those countermodels to statements about the
embeddings themselves: for each `oops`/Nitpick experiment of the source
theories the concrete source formula is shown *not* valid over the relevant
frame class in

* the deep embedding (`¬ DeepValidOn World C φ`),
* the maximal shallow embedding (`¬ MaxValidOn C (toMax World φ)`), and
* the minimal shallow embedding, whose `R` and `V` are HOL constants: there are
  values of these constants satisfying the class condition for which the
  formula is not `⊨ᵐ`-valid (`¬ MinValidOn C (fun R V => toMin R V φ)`).

A single lemma, `refutedOn_of_model`, turns one falsifying full-universe deep
model into all three refutations, using the faithfulness theorems.  The
`toMax_F*`/`toMin_F*` lemmas record that the translations of the deep test
formulas are, definitionally, the maximal and minimal test formulas of
`PML.Tests.FormulaSuite`, so the refutations are about the source formulas of
all three embeddings.
-/

namespace PML.Tests.EmbeddingCountermodels

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates
open PML.Tests.Correspondence (K KT KB K4 KTB S4 KB4 S5)

/-! ## Validity over a frame class in the three embeddings -/

section Generic

variable {Atom : Type v} {World : Type u}

/-- Deep validity on a frame class, in the source form
`C R ⟶ (∀φ W V. ∀w:W. ⟨W,R,V⟩,w ⊨ᵈ φ)`. -/
def DeepValidOn (World : Type u) (C : Relation World → Prop)
    (φ : Deep.Formula Atom) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), C R → W w → eval W R V w φ

/-- Maximal-shallow validity on a frame class. -/
def MaxValidOn (C : Relation World → Prop)
    (φ : MaximalShallow.Formula Atom World) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), C R → W w → φ W R V w

/-- Minimal-shallow validity on a frame class.  `R` and `V` are constants of
the minimal embedding, so the source statement `C R ⟶ ⊨ᵐ φ` is refuted by
exhibiting values of the constants. -/
def MinValidOn (C : Relation World → Prop)
    (φ : Relation World → Valuation Atom World → MinimalShallow.Formula World) :
    Prop :=
  ∀ (R : Relation World) (V : Valuation Atom World), C R →
    MinimalShallow.Valid (φ R V)

/-- A deep formula, together with its maximal and minimal translations, is
refuted on the frame class `C`. -/
def RefutedOn (World : Type u) (C : Relation World → Prop)
    (φ : Deep.Formula Atom) : Prop :=
  ¬ DeepValidOn World C φ ∧
    ¬ MaxValidOn C (Translation.toMax World φ) ∧
    ¬ MinValidOn C (fun R V => Translation.toMin R V φ)

/-- Generic lifting lemma: one falsifying full-universe model refutes the
formula in all three embeddings. -/
theorem refutedOn_of_model {C : Relation World → Prop} (φ : Deep.Formula Atom)
    (R : Relation World) (V : Valuation Atom World) (w : World) (hC : C R)
    (h : ¬ eval (fullUniverse World) R V w φ) : RefutedOn World C φ := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    exact h (hv _ R V w hC True.intro)
  · intro hv
    exact h ((Faithfulness.deep_max_pointwise φ _ R V w).mpr
      (hv _ R V w hC True.intro))
  · intro hv
    exact h ((Faithfulness.deep_min_pointwise R V φ w).mpr (hv R V hC w))

/-- Refutation is inherited by every larger frame class. -/
theorem RefutedOn.mono {C C' : Relation World → Prop} (hC : ∀ R, C R → C' R)
    {φ : Deep.Formula Atom} (h : RefutedOn World C φ) : RefutedOn World C' φ :=
  ⟨fun hv => h.1 fun W R V w hR hw => hv W R V w (hC R hR) hw,
    fun hv => h.2.1 fun W R V w hR hw => hv W R V w (hC R hR) hw,
    fun hv => h.2.2 fun R V hR => hv R V (hC R hR)⟩

/-! ### The translations of the test formulas are the shallow test formulas -/

section Translations

open PML.Tests.FormulaSuite

variable (φ ψ : Deep.Formula Atom) (R : Relation World) (V : Valuation Atom World)

theorem toMax_F1 : Translation.toMax World (Deep.F1 φ) =
    Maximal.F1 (Translation.toMax World φ) := rfl
theorem toMax_F2 : Translation.toMax World (Deep.F2 φ) =
    Maximal.F2 (Translation.toMax World φ) := rfl
theorem toMax_F3 : Translation.toMax World (Deep.F3 φ) =
    Maximal.F3 (Translation.toMax World φ) := rfl
theorem toMax_F4 : Translation.toMax World (Deep.F4 φ) =
    Maximal.F4 (Translation.toMax World φ) := rfl
theorem toMax_F5 : Translation.toMax World (Deep.F5 φ ψ) =
    Maximal.F5 (Translation.toMax World φ) (Translation.toMax World ψ) := rfl
theorem toMax_F6 : Translation.toMax World (Deep.F6 φ ψ) =
    Maximal.F6 (Translation.toMax World φ) (Translation.toMax World ψ) := rfl
theorem toMax_F7 : Translation.toMax World (Deep.F7 φ) =
    Maximal.F7 (Translation.toMax World φ) := rfl
theorem toMax_F8 : Translation.toMax World (Deep.F8 φ) =
    Maximal.F8 (Translation.toMax World φ) := rfl
theorem toMax_F9 : Translation.toMax World (Deep.F9 φ) =
    Maximal.F9 (Translation.toMax World φ) := rfl
theorem toMax_F10 : Translation.toMax World (Deep.F10 φ ψ) =
    Maximal.F10 (Translation.toMax World φ) (Translation.toMax World ψ) := rfl

theorem toMin_F1 : Translation.toMin R V (Deep.F1 φ) =
    Minimal.F1 R (Translation.toMin R V φ) := rfl
theorem toMin_F2 : Translation.toMin R V (Deep.F2 φ) =
    Minimal.F2 R (Translation.toMin R V φ) := rfl
theorem toMin_F3 : Translation.toMin R V (Deep.F3 φ) =
    Minimal.F3 R (Translation.toMin R V φ) := rfl
theorem toMin_F4 : Translation.toMin R V (Deep.F4 φ) =
    Minimal.F4 R (Translation.toMin R V φ) := rfl
theorem toMin_F5 : Translation.toMin R V (Deep.F5 φ ψ) =
    Minimal.F5 R (Translation.toMin R V φ) (Translation.toMin R V ψ) := rfl
theorem toMin_F6 : Translation.toMin R V (Deep.F6 φ ψ) =
    Minimal.F6 R (Translation.toMin R V φ) (Translation.toMin R V ψ) := rfl
theorem toMin_F7 : Translation.toMin R V (Deep.F7 φ) =
    Minimal.F7 R (Translation.toMin R V φ) := rfl
theorem toMin_F8 : Translation.toMin R V (Deep.F8 φ) =
    Minimal.F8 R (Translation.toMin R V φ) := rfl
theorem toMin_F9 : Translation.toMin R V (Deep.F9 φ) =
    Minimal.F9 R (Translation.toMin R V φ) := rfl
theorem toMin_F10 : Translation.toMin R V (Deep.F10 φ ψ) =
    Minimal.F10 R (Translation.toMin R V φ) (Translation.toMin R V ψ) := rfl

end Translations

end Generic

/-! ## Frame-class membership of the finite frames -/

theorem emptyOne_KB4 : KB4 emptyOne := ⟨emptyOne_symmetric, emptyOne_transitive⟩

theorem loopOne_S5 : S5 loopOne :=
  ⟨loopOne_reflexive, fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩

theorem universalTwo_S5 : S5 universalTwo :=
  ⟨fun _ => True.intro, fun _ _ _ => True.intro, fun _ _ _ _ _ => True.intro⟩

theorem arrow_K4 : K4 arrow := arrow_transitive

theorem twoCycle_KB : KB twoCycle := twoCycle_symmetric

theorem path_KTB : KTB path := ⟨path_reflexive, path_symmetric⟩

theorem star_KTB : KTB star := ⟨star_reflexive, star_symmetric⟩

theorem preorderFork_S4 : S4 preorderFork :=
  ⟨preorderFork_reflexive, preorderFork_transitive⟩

theorem nonTransitiveChain_KT : KT nonTransitiveChain := nonTransitiveChain_reflexive

/-! ## Valuations -/

/-- One-atom valuation from a predicate. -/
abbrev V1 {World : Type u} (P : World → Prop) : Valuation Unit World := fun _ => P

/-- Two-atom valuation: `atom true ↦ P`, `atom false ↦ Q`. -/
abbrev V2 {World : Type u} (P Q : World → Prop) : Valuation Bool World
  | true => P
  | false => Q

/-- The single atom `p`. -/
abbrev p : Deep.Formula Unit := atom ()

/-- Two distinct atoms `p` and `q`. -/
abbrev p₂ : Deep.Formula Bool := atom true
abbrev q₂ : Deep.Formula Bool := atom false

/-! ## Schemata and simple formulas of the `*_tests` theories -/

/-- The T schema `□p ⊃ p`. -/
abbrev AxTFormula : Deep.Formula Unit := imp (box p) p
/-- The B schema `p ⊃ □◇p`. -/
abbrev AxBFormula : Deep.Formula Unit := imp p (box (diamond p))
/-- The 4 schema `□p ⊃ □□p`. -/
abbrev Ax4Formula : Deep.Formula Unit := imp (box p) (box (box p))
/-- The 5 schema `◇p ⊃ □◇p`. -/
abbrev Ax5Formula : Deep.Formula Unit := imp (diamond p) (box (diamond p))
/-- Modal collapse `p ⊃ □p`. -/
abbrev CollapseFormula : Deep.Formula Unit := imp p (box p)
/-- The `.3` formula `□(□p ⊃ □q) ∨ □(□q ⊃ □p)` (source `nitpick[card w=3]`). -/
abbrev Dot3Formula : Deep.Formula Bool :=
  disj (box (imp (box p₂) (box q₂))) (box (imp (box q₂) (box p₂)))

/-- T is refuted on the irreflexive one-world frame, hence already in KB4. -/
theorem axT_refuted_KB4 : RefutedOn One KB4 AxTFormula :=
  refutedOn_of_model _ emptyOne (V1 falseOne) One.w emptyOne_KB4 (by
    intro h
    exact h (fun _ _ hx => False.elim hx))

/-- B is refuted on a reflexive transitive fork, hence already in S4. -/
theorem axB_refuted_S4 : RefutedOn Three S4 AxBFormula :=
  refutedOn_of_model _ preorderFork (V1 fun x => x = Three.a) Three.a
    preorderFork_S4 (by
    intro h
    apply h rfl Three.b True.intro True.intro
    intro u _ hbu hua
    subst hua
    exact hbu)

/-- 4 is refuted on a reflexive symmetric frame (KTB, hence KT): this is the
source's incorrect correspondence `reflexive R ⟶ 4` (`nitpick[card w=3]`). -/
theorem ax4_refuted_KTB : RefutedOn Three KTB Ax4Formula :=
  refutedOn_of_model _ path (V1 aAndB3) Three.a path_KTB (by
    intro h
    have hbox : eval (fullUniverse Three) path (V1 aAndB3) Three.a (box p) := by
      intro x _ hax
      cases x
      · exact True.intro
      · exact True.intro
      · exact absurd hax (by simp [path])
    exact h hbox Three.b True.intro True.intro Three.c True.intro True.intro)

/-- `reflexive R ⟶ 4` fails (source `deep/shallow/shallow_minimal_tests`). -/
theorem ax4_refuted_KT : RefutedOn Three KT Ax4Formula :=
  ax4_refuted_KTB.mono fun _ h => h.1

/-- 5 is refuted on a reflexive transitive fork, hence already in S4. -/
theorem ax5_refuted_S4 : RefutedOn Three S4 Ax5Formula :=
  refutedOn_of_model _ preorderFork (V1 onlyB3) Three.a preorderFork_S4 (by
    intro h
    have hdia : eval (fullUniverse Three) preorderFork (V1 onlyB3) Three.a
        (diamond p) := by
      intro hbox
      exact hbox Three.b True.intro True.intro True.intro
    apply h hdia Three.c True.intro True.intro
    intro x _ hcx hx
    cases x <;> first | exact hx | simp_all [preorderFork])

/-- Modal collapse fails even on the universal two-world (S5) frame. -/
theorem collapse_refuted_S5 : RefutedOn Two S5 CollapseFormula :=
  refutedOn_of_model _ universalTwo (V1 onlyA2) Two.a universalTwo_S5 (by
    intro h
    exact h True.intro Two.b True.intro True.intro)

/-- Modal collapse is not valid (class K). -/
theorem collapse_refuted_K : RefutedOn Two K CollapseFormula :=
  collapse_refuted_S5.mono fun _ _ => True.intro

/-- The `.3` formula `□(□p ⊃ □q) ∨ □(□q ⊃ □p)` fails on the reflexive fork
`a → b`, `a → c` (an S4 frame), with `p` true only at `b` and `q` only at `c`.
This is the `nitpick[card w=3]` experiment of `deep_tests`, `shallow_tests`
(where Nitpick reported "unknown"), and `shallow_minimal_tests`. -/
theorem dot3_refuted_S4 : RefutedOn Three S4 Dot3Formula :=
  refutedOn_of_model _ preorderFork (V2 onlyB3 onlyC3) Three.a preorderFork_S4 (by
    intro h
    have hb : ∀ x, preorderFork Three.b x → x = Three.b := by
      intro x hx; cases x <;> simp_all [preorderFork]
    have hc : ∀ x, preorderFork Three.c x → x = Three.c := by
      intro x hx; cases x <;> simp_all [preorderFork]
    have h' := (ModalSimp.Deep.eval_disj _ _ _ _ _ _).mp h
    rcases h' with h₁ | h₁
    · have := h₁ Three.b True.intro True.intro
        (fun x _ hbx => by rw [hb x hbx]; exact True.intro)
      exact this Three.b True.intro True.intro
    · have := h₁ Three.c True.intro True.intro
        (fun x _ hcx => by rw [hc x hcx]; exact True.intro)
      exact this Three.c True.intro True.intro)

/-- `.3` is not valid (class K). -/
theorem dot3_refuted_K : RefutedOn Three K Dot3Formula :=
  dot3_refuted_S4.mono fun _ _ => True.intro

/-- `◇□p ⊃ □◇p` fails on a single transitive edge (class K4, hence K). -/
theorem F2_refuted_K4 : RefutedOn Two K4 (FormulaSuite.Deep.F2 p) :=
  refutedOn_of_model _ arrow (V1 fun _ => False) Two.a arrow_K4 (by
    intro h
    apply diamondBox_to_boxDiamond_fails_in_K
    simpa [FormulaSuite.Deep.F2, eval, Kripke.FormulaSuite.F2] using h)

/-! ## F1–F10: the weakest failing classes of `further_tests_1/2` -/

section F

open PML.Tests.FormulaSuite.Deep

theorem F1_refuted_KTB : RefutedOn Three KTB (F1 p) :=
  refutedOn_of_model _ path (V1 onlyC3) Three.a path_KTB (by
    intro h
    apply F1_fails_on_KTB
    simpa [F1, eval, Kripke.FormulaSuite.F1] using h)

theorem F2_refuted_S4 : RefutedOn Three S4 (F2 p) :=
  refutedOn_of_model _ preorderFork (V1 onlyB3) Three.a preorderFork_S4 (by
    intro h
    apply F2_fails_on_S4
    simpa [F2, eval, Kripke.FormulaSuite.F2] using h)

theorem F3_refuted_S4 : RefutedOn Three S4 (F3 p) :=
  refutedOn_of_model _ preorderFork (V1 aAndB3) Three.a preorderFork_S4 (by
    intro h
    apply F3_fails_on_S4
    simpa [F3, eval, Kripke.FormulaSuite.F3] using h)

theorem F3_refuted_KTB : RefutedOn Three KTB (F3 p) :=
  refutedOn_of_model _ star (V1 aAndB3) Three.a star_KTB (by
    intro h
    apply F3_fails_on_KTB
    simpa [F3, eval, Kripke.FormulaSuite.F3] using h)

theorem F4_refuted_KT : RefutedOn Three KT (F4 p) :=
  refutedOn_of_model _ nonTransitiveChain (V1 onlyC3) Three.a
    nonTransitiveChain_KT (by
    intro h
    apply F4_fails_on_KT
    simpa [F4, eval, Kripke.FormulaSuite.F4] using h)

theorem F5_refuted_KTB : RefutedOn Three KTB (F5 p₂ q₂) :=
  refutedOn_of_model _ path (V2 onlyB3 onlyC3) Three.a path_KTB (by
    intro h
    apply F5_fails_on_KTB
    simpa [F5, eval, Kripke.FormulaSuite.F5] using h)

theorem F6_refuted_KTB : RefutedOn Three KTB (F6 p₂ q₂) :=
  refutedOn_of_model _ star (V2 nowhere3 onlyB3) Three.a star_KTB (by
    intro h
    apply F6_fails_on_KTB
    simpa [F6, eval, Kripke.FormulaSuite.F6] using h)

theorem F6_refuted_S4 : RefutedOn Three S4 (F6 p₂ q₂) :=
  refutedOn_of_model _ preorderFork (V2 nowhere3 onlyB3) Three.a
    preorderFork_S4 (by
    intro h
    apply F6_fails_on_S4
    simpa [F6, eval, Kripke.FormulaSuite.F6] using h)

theorem F7_refuted_KTB : RefutedOn Three KTB (F7 p) :=
  refutedOn_of_model _ star (V1 onlyB3) Three.a star_KTB (by
    intro h
    apply F7_fails_on_KTB
    simpa [F7, eval, Kripke.FormulaSuite.F7] using h)

theorem F7_refuted_S4 : RefutedOn Three S4 (F7 p) :=
  refutedOn_of_model _ preorderFork (V1 onlyB3) Three.a preorderFork_S4 (by
    intro h
    apply F7_fails_on_S4
    simpa [F7, eval, Kripke.FormulaSuite.F7] using h)

theorem F8_refuted_K4 : RefutedOn Two K4 (F8 p) :=
  refutedOn_of_model _ arrow (V1 fun _ => False) Two.a arrow_K4 (by
    intro h
    apply F8_fails_on_K4
    simpa [F8, eval, Kripke.FormulaSuite.F8] using h)

theorem F9_refuted_KB4 : RefutedOn One KB4 (F9 p) :=
  refutedOn_of_model _ emptyOne (V1 falseOne) One.w emptyOne_KB4 (by
    intro h
    apply F9_fails_on_KB4
    simpa [F9, eval, Kripke.FormulaSuite.F9] using h)

theorem F10_refuted_KB4 : RefutedOn One KB4 (F10 p₂ p₂) :=
  refutedOn_of_model _ emptyOne (V2 falseOne falseOne) One.w emptyOne_KB4 (by
    intro h
    apply F10_fails_on_KB4
    simpa [F10, eval, Kripke.FormulaSuite.F10] using h)

end F

/-! ## Löb and the joint tests -/

/-- Löb's axiom fails on the reflexive singleton, an S5 frame (source
`Loeb1`, `nitpick[card w=1, card S=1]`). -/
theorem loeb_refuted_S5 : RefutedOn One S5 (PML.Tests.Loeb.Deep.FormulaLoeb p) :=
  refutedOn_of_model _ loopOne (V1 falseOne) One.w loopOne_S5 (by
    intro h
    apply loeb_fails_on_reflexive_singleton
    simpa [PML.Tests.Loeb.Deep.FormulaLoeb, eval, PML.Tests.Loeb.Scheme] using h)

/-- Löb's axiom is not valid (class K). -/
theorem loeb_refuted_K : RefutedOn One K (PML.Tests.Loeb.Deep.FormulaLoeb p) :=
  loeb_refuted_S5.mono fun _ _ => True.intro

/-- Joint F2, `◇□p ⊃ □◇p` (the same formula as suite F2), fails in S4. -/
theorem jointF2_refuted_S4 : RefutedOn Three S4 (PML.Tests.Joint.Deep.F2 p) :=
  F2_refuted_S4

/-- Joint F3, `□◇p ⊃ ◇□p`, fails in S5. -/
theorem jointF3_refuted_S5 : RefutedOn Two S5 (PML.Tests.Joint.Deep.F3 p) :=
  refutedOn_of_model _ universalTwo (V1 onlyA2) Two.a universalTwo_S5 (by
    intro h
    apply boxDiamond_to_diamondBox_fails_in_S5
    simpa [PML.Tests.Joint.Deep.F3, eval] using h)

/-- Joint F4, `◇p ⊃ ◇◇p`, fails in K4. -/
theorem jointF4_refuted_K4 : RefutedOn Two K4 (PML.Tests.Joint.Deep.F4 p) :=
  refutedOn_of_model _ arrow (V1 onlyB2) Two.a arrow_K4 (by
    intro h
    apply diamond_to_diamondDiamond_fails_in_K4
    simpa [PML.Tests.Joint.Deep.F4, eval] using h)

/-- Joint F4 also fails in KB. -/
theorem jointF4_refuted_KB : RefutedOn Two KB (PML.Tests.Joint.Deep.F4 p) :=
  refutedOn_of_model _ twoCycle (V1 onlyB2) Two.a twoCycle_KB (by
    intro h
    apply diamond_to_diamondDiamond_fails_in_KB
    simpa [PML.Tests.Joint.Deep.F4, eval] using h)

end PML.Tests.EmbeddingCountermodels
