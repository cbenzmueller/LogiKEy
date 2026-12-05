-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.Kripke
import PML.Tests.Loeb

/-!
# Countermodels on the finite frames

Parallel Isabelle/HOL theories: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_countermodels.thy`
for the carriers, the frames and the valuations, which are shared with the
other test theories, and `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`
for the refutations themselves.

Each of the ten CADE test formulas fails on a finite frame of a logic that
does not validate it, and so do modal collapse, Löb's axiom and the three
converse principles.  Quantification over the carriers unfolds to a finite
conjunction, so every refutation is decided rather than left to a model
finder.

**Names.**  The carriers, their constructors and their quantifier lemmas live
in namespaces, and so do the frames and the valuations: `One.w`, `Two.a`,
`Two.b`, `Three.a` to `Three.c`, `Four.w` to `Four.z`, `One.forall_iff` to
`Four.forall_iff`, and the members of `Frames` and `Predicates`.  Nothing here
needs renaming, because the namespace keeps each name apart from the others.
The parallel theory has one flat space, so every one of these loses its
namespace and gains an underscore --- `One_w`, `Two_a`, `Three_a`,
`Four_w`, `One_forall_iff` --- which is the same device by which
`Maximal.complete` becomes `Maximal_complete` in the abstract-consistency theory.

**Frames by pattern match.**  Each frame and each valuation is a pattern match
whose default case is `False`, so the equation compiler supplies the defining
equations and `simp` finds them without being told.  The parallel theory lists
the same pairs as explicit equations and collects them in the named-theorem
bundles `FramesP`, `PredsP` and `Carriers`, which its own `finite_model` fact
bundles hand to `simp`.  On this side `finite_model` is not a bundle but a
tactic, declared with `syntax` and `macro_rules` in `PML.Tests.Calculus`, which
imports this module; the refutations here are therefore written out, while
those of the later test modules read as one tactic call and the Isabelle ones
as a `simp` with a list of bundles.

**Own carriers, not an opaque signature.**  The carriers are plain `inductive`
types and the atom types `Unit` and `Bool`, so distinctness of worlds and of
atoms is a theorem and every refutation here is unconditional, where the AFP
source's opaque types would need a distinctness hypothesis.
-/

namespace PML.Tests.Countermodels

open PML
open PML.Kripke
open PML.Kripke.FormulaSuite

/-- A one-world carrier. -/
inductive One where
  | w

/-- A two-world carrier. -/
inductive Two where
  | a | b

/-- A three-world carrier. -/
inductive Three where
  | a | b | c

/-- A four-world carrier. -/
inductive Four where
  | w | x | y | z

/-- `Two` and `Three` are inhabited; `PML.Tests.Joint` and `PML.Tests.LocalAxioms`
need this to apply the countermodel theorems of `PML.Tests.Correspondence`,
which quantify over a world. -/
instance : Nonempty Two := ⟨Two.a⟩
instance : Nonempty Three := ⟨Three.a⟩

/-- Quantification over the finite carriers unfolds to finite conjunctions, so
that `simp` can evaluate deep formulas on them; the lemmas are not global
`simp` lemmas, since other test modules reason about these carriers directly. -/
theorem One.forall_iff (P : One → Prop) : (∀ x, P x) ↔ P .w :=
  ⟨fun h => h _, fun h x => by cases x; exact h⟩
theorem Two.forall_iff (P : Two → Prop) : (∀ x, P x) ↔ P .a ∧ P .b :=
  ⟨fun h => ⟨h _, h _⟩, fun h x => by cases x <;> simp [h]⟩
theorem Three.forall_iff (P : Three → Prop) : (∀ x, P x) ↔ P .a ∧ P .b ∧ P .c :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun h x => by cases x <;> simp [h]⟩
theorem Four.forall_iff (P : Four → Prop) : (∀ t, P t) ↔ P .w ∧ P .x ∧ P .y ∧ P .z :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, fun h t => by cases t <;> simp [h]⟩

namespace Frames

/-- One reflexive world. -/
def loopOne : Relation One := fun _ _ => True

/-- One isolated world. -/
def emptyOne : Relation One := fun _ _ => False

/-- A single directed edge `a → b`. -/
def arrow : Relation Two
  | .a, .b => True
  | _, _ => False

/-- A symmetric two-cycle without loops. -/
def twoCycle : Relation Two
  | .a, .b => True
  | .b, .a => True
  | _, _ => False

/-- The universal two-world relation. -/
def universalTwo : Relation Two := fun _ _ => True

/-- Reflexive symmetric path `a — b — c`, without the edge `a — c`. -/
def path : Relation Three
  | .a, .a => True
  | .b, .b => True
  | .c, .c => True
  | .a, .b => True
  | .b, .a => True
  | .b, .c => True
  | .c, .b => True
  | _, _ => False

/-- Reflexive symmetric fork, with centre `a` and leaves `b,c`. -/
def star : Relation Three
  | .a, .a => True
  | .b, .b => True
  | .c, .c => True
  | .a, .b => True
  | .b, .a => True
  | .a, .c => True
  | .c, .a => True
  | _, _ => False

/-- Reflexive transitive fork: `a` sees both terminal leaves. -/
def preorderFork : Relation Three
  | .a, .a => True
  | .b, .b => True
  | .c, .c => True
  | .a, .b => True
  | .a, .c => True
  | _, _ => False

/-- Reflexive directed chain `a → b → c` with the transitive edge omitted. -/
def nonTransitiveChain : Relation Three
  | .a, .a => True
  | .b, .b => True
  | .c, .c => True
  | .a, .b => True
  | .b, .c => True
  | _, _ => False

/-- The one-world loop is reflexive. -/
theorem loopOne_reflexive : Reflexive loopOne := by
  intro x
  trivial

theorem emptyOne_symmetric : Symmetric emptyOne := by
  intro x y h
  exact False.elim h

theorem emptyOne_transitive : Transitive emptyOne := by
  intro x y z h
  exact False.elim h

theorem arrow_transitive : Transitive arrow := by
  intro x y z hxy hyz
  cases x <;> cases y <;> cases z <;> simp [arrow] at hxy hyz ⊢

theorem twoCycle_symmetric : Symmetric twoCycle := by
  intro x y h
  cases x <;> cases y <;> simp [twoCycle] at h ⊢

theorem path_reflexive : Reflexive path := by
  intro x
  cases x <;> trivial

theorem path_symmetric : Symmetric path := by
  intro x y h
  cases x <;> cases y <;> simp [path] at h ⊢

theorem star_reflexive : Reflexive star := by
  intro x
  cases x <;> trivial

theorem star_symmetric : Symmetric star := by
  intro x y h
  cases x <;> cases y <;> simp [star] at h ⊢

theorem preorderFork_reflexive : Reflexive preorderFork := by
  intro x
  cases x <;> trivial

theorem preorderFork_transitive : Transitive preorderFork := by
  intro x y z hxy hyz
  cases x <;> cases y <;> cases z <;>
    simp [preorderFork] at hxy hyz ⊢

theorem nonTransitiveChain_reflexive : Reflexive nonTransitiveChain := by
  intro x
  cases x <;> trivial

/-- The first of the three frames that are deliberately not transitive. -/
theorem path_not_transitive : ¬ Transitive path := by
  intro h
  exact h (x := Three.a) (y := Three.b) (z := Three.c) trivial trivial

theorem star_not_transitive : ¬ Transitive star := by
  intro h
  exact h (x := Three.b) (y := Three.a) (z := Three.c) trivial trivial

theorem nonTransitiveChain_not_transitive : ¬ Transitive nonTransitiveChain := by
  intro h
  exact h (x := Three.a) (y := Three.b) (z := Three.c) trivial trivial

end Frames

namespace Predicates

/-- The world predicates of the countermodels. A valuation of the one-atom type
`Unit` is `fun _ => π` for one of these predicates `π`; this one is false
everywhere on `One`. -/
def falseOne : One → Prop := fun _ => False

def onlyA2 : Two → Prop
  | .a => True
  | .b => False

def onlyB2 : Two → Prop
  | .a => False
  | .b => True

def onlyB3 : Three → Prop
  | .b => True
  | _ => False

def onlyC3 : Three → Prop
  | .c => True
  | _ => False

def aAndB3 : Three → Prop
  | .a => True
  | .b => True
  | .c => False

def nowhere3 : Three → Prop := fun _ => False

end Predicates

open Frames Predicates

/-- The first of three auxiliary non-possibility facts: `c` is not reachable
from `a` in `path`. -/
private theorem path_no_dia_c_at_a :
    ¬ Dia (fullUniverse Three) path onlyC3 Three.a := by
  rintro ⟨x, _hx, hax, hcx⟩
  cases x <;> simp [path, onlyC3] at hax hcx


private theorem chain_no_dia_c_at_a :
    ¬ Dia (fullUniverse Three) nonTransitiveChain onlyC3 Three.a := by
  rintro ⟨x, _hx, hax, hcx⟩
  cases x <;> simp [nonTransitiveChain, onlyC3] at hax hcx

private theorem star_no_dia_b_at_c :
    ¬ Dia (fullUniverse Three) star onlyB3 Three.c := by
  rintro ⟨x, _hx, hcx, hbx⟩
  cases x <;> simp [star, onlyB3] at hcx hbx

/-- F1 is not valid in K, KT, KB, or KTB. The reflexive symmetric path is a
single countermodel for all four negative source experiments. -/
theorem F1_fails_on_KTB :
    ¬ F1 (fullUniverse Three) path onlyC3 Three.a := by
  intro h
  apply path_no_dia_c_at_a
  apply h
  exact ⟨Three.b, True.intro, True.intro,
    Three.c, True.intro, True.intro, True.intro⟩

/-- F2 fails on a reflexive transitive branching frame (hence it is not an S4
principle). -/
theorem F2_fails_on_S4 :
    ¬ F2 (fullUniverse Three) preorderFork onlyB3 Three.a := by
  intro h
  have hant : Dia (fullUniverse Three) preorderFork
      (Box (fullUniverse Three) preorderFork onlyB3) Three.a := by
    exact ⟨Three.b, True.intro, True.intro, by
      intro x _ hbx
      cases x <;> simp [preorderFork, onlyB3] at hbx ⊢⟩
  have hbox := h hant
  have hdia := hbox Three.c True.intro True.intro
  rcases hdia with ⟨x, _hx, hcx, hφx⟩
  cases x <;> simp [preorderFork, onlyB3] at hcx hφx

/-- F3 fails already on a reflexive transitive branching frame. -/
theorem F3_fails_on_S4 :
    ¬ F3 (fullUniverse Three) preorderFork aAndB3 Three.a := by
  intro h
  have hant : Dia (fullUniverse Three) preorderFork
      (Box (fullUniverse Three) preorderFork aAndB3) Three.a := by
    exact ⟨Three.b, True.intro, True.intro, by
      intro x _ hbx
      cases x <;> simp [preorderFork, aAndB3] at hbx ⊢⟩
  have hbox := h hant
  exact hbox Three.c True.intro True.intro

/-- F3 also fails on a reflexive symmetric frame. Together with the S4
countermodel, this separates KB4 from both of its proper two-axiom rivals. -/
theorem F3_fails_on_KTB :
    ¬ F3 (fullUniverse Three) star aAndB3 Three.a := by
  intro h
  have hant : Dia (fullUniverse Three) star
      (Box (fullUniverse Three) star aAndB3) Three.a := by
    exact ⟨Three.b, True.intro, True.intro, by
      intro x _ hbx
      cases x <;> simp [star, aAndB3] at hbx ⊢⟩
  have hbox := h hant
  exact hbox Three.c True.intro True.intro

/-- F4 does not follow from reflexivity alone. -/
theorem F4_fails_on_KT :
    ¬ F4 (fullUniverse Three) nonTransitiveChain onlyC3 Three.a := by
  intro h
  have hant : Box (fullUniverse Three) nonTransitiveChain
      (Dia (fullUniverse Three) nonTransitiveChain
        (Box (fullUniverse Three) nonTransitiveChain
          (Dia (fullUniverse Three) nonTransitiveChain onlyC3))) Three.a := by
    intro x _ hax
    cases x with
    | a =>
        exact ⟨Three.b, True.intro, True.intro, by
          intro y _ hby
          cases y with
          | a => exact absurd hby (by simp [nonTransitiveChain])
          | b => exact ⟨Three.c, True.intro, True.intro, True.intro⟩
          | c => exact ⟨Three.c, True.intro, True.intro, True.intro⟩⟩
    | b =>
        exact ⟨Three.c, True.intro, True.intro, by
          intro y _ hcy
          cases y with
          | a => exact absurd hcy (by simp [nonTransitiveChain])
          | b => exact absurd hcy (by simp [nonTransitiveChain])
          | c => exact ⟨Three.c, True.intro, True.intro, True.intro⟩⟩
    | c => exact absurd hax (by simp [nonTransitiveChain])
  have hconcl := h hant
  exact chain_no_dia_c_at_a (hconcl Three.a True.intro True.intro)

/-- F5 is not a KTB principle. -/
theorem F5_fails_on_KTB :
    ¬ F5 (fullUniverse Three) path onlyB3 onlyC3 Three.a := by
  intro h
  have hant : Dia (fullUniverse Three) path
      (fun x => onlyB3 x ∧ Dia (fullUniverse Three) path onlyC3 x) Three.a :=
    ⟨Three.b, True.intro, True.intro, True.intro,
      Three.c, True.intro, True.intro, True.intro⟩
  exact path_no_dia_c_at_a (h hant).2

/-- F6 is not a KTB principle. -/
theorem F6_fails_on_KTB :
    ¬ F6 (fullUniverse Three) star nowhere3 onlyB3 Three.a := by
  intro h
  have himp : Box (fullUniverse Three) star
      (fun x => nowhere3 x → onlyB3 x) Three.a := by
    intro x _ hax hfalse
    exact False.elim hfalse
  have hnot : Dia (fullUniverse Three) star
      (Box (fullUniverse Three) star (fun x => ¬ onlyB3 x)) Three.a := by
    exact ⟨Three.c, True.intro, True.intro, by
      intro x _ hcx
      cases x <;> simp [star, onlyB3] at hcx ⊢⟩
  have hn := h ⟨himp, hnot⟩
  exact hn ⟨Three.b, True.intro, True.intro, True.intro⟩

/-- F6 is not an S4 principle: the two terminal branches can disagree on
`ψ`, while one branch makes `□¬ψ` true. -/
theorem F6_fails_on_S4 :
    ¬ F6 (fullUniverse Three) preorderFork nowhere3 onlyB3 Three.a := by
  intro h
  have himp : Box (fullUniverse Three) preorderFork
      (fun x => nowhere3 x → onlyB3 x) Three.a := by
    intro x _ hax hfalse
    exact False.elim hfalse
  have hnot : Dia (fullUniverse Three) preorderFork
      (Box (fullUniverse Three) preorderFork (fun x => ¬ onlyB3 x)) Three.a := by
    exact ⟨Three.c, True.intro, True.intro, by
      intro x _ hcx
      cases x <;> simp [preorderFork, onlyB3] at hcx ⊢⟩
  have hn := h ⟨himp, hnot⟩
  exact hn ⟨Three.b, True.intro, True.intro, True.intro⟩

/-- F7 is not a KTB principle. -/
theorem F7_fails_on_KTB :
    ¬ F7 (fullUniverse Three) star onlyB3 Three.a := by
  intro h
  have hbox := h ⟨Three.b, True.intro, True.intro, True.intro⟩
  have hbad := hbox Three.c True.intro True.intro
  cases hbad with
  | inl hc => exact hc
  | inr hdia => exact star_no_dia_b_at_c hdia

/-- F7 is also not an S4 principle: at the other terminal branch neither
`φ` nor `◇φ` holds. -/
theorem F7_fails_on_S4 :
    ¬ F7 (fullUniverse Three) preorderFork onlyB3 Three.a := by
  intro h
  have hbox := h ⟨Three.b, True.intro, True.intro, True.intro⟩
  have hbad := hbox Three.c True.intro True.intro
  cases hbad with
  | inl hc => exact hc
  | inr hdia =>
      rcases hdia with ⟨x, _hxW, hcx, hbx⟩
      cases x <;> simp [preorderFork, onlyB3] at hcx hbx

/-- F8 is not a K4 principle; the endpoint makes the inner box vacuous. -/
theorem F8_fails_on_K4 :
    ¬ F8 (fullUniverse Two) arrow (fun _ => False) Two.a := by
  intro h
  have hant : Dia (fullUniverse Two) arrow
      (Box (fullUniverse Two) arrow (fun _ => False)) Two.a := by
    exact ⟨Two.b, True.intro, True.intro, by
      intro x _ hbx
      cases x <;> simp [arrow] at hbx⟩
  have hc := h hant
  cases hc with
  | inl ha => exact ha
  | inr hdia =>
      rcases hdia with ⟨x, _hx, hax, hfalse⟩
      exact hfalse

/-- F9 fails on an empty (therefore symmetric and transitive) frame. -/
theorem F9_fails_on_KB4 :
    ¬ F9 (fullUniverse One) emptyOne falseOne One.w := by
  intro h
  have hbox₁ : Box (fullUniverse One) emptyOne
      (Dia (fullUniverse One) emptyOne falseOne) One.w := by
    intro x _ hx
    exact False.elim hx
  have hbox₂ : Box (fullUniverse One) emptyOne
      (Dia (fullUniverse One) emptyOne (fun x => ¬ falseOne x)) One.w := by
    intro x _ hx
    exact False.elim hx
  rcases h ⟨hbox₁, hbox₂⟩ with ⟨x, _hx, hx, _⟩
  exact hx

/-- F10 fails on the same empty KB4 frame. -/
theorem F10_fails_on_KB4 :
    ¬ F10 (fullUniverse One) emptyOne falseOne falseOne One.w := by
  intro h
  have hboxImp : Box (fullUniverse One) emptyOne
      (fun x => falseOne x → Box (fullUniverse One) emptyOne falseOne x) One.w := by
    intro x _ hx
    exact False.elim hx
  have hboxDia : Box (fullUniverse One) emptyOne
      (Dia (fullUniverse One) emptyOne (fun x => ¬ falseOne x)) One.w := by
    intro x _ hx
    exact False.elim hx
  have hnbox := h ⟨hboxImp, hboxDia⟩
  apply hnbox
  intro x _ hx
  exact False.elim hx

/-- Reflexivity does not imply transitivity (the source's negative `c4` test). -/
theorem reflexive_not_transitive_witness :
    Reflexive nonTransitiveChain ∧ ¬ Transitive nonTransitiveChain :=
  ⟨nonTransitiveChain_reflexive, nonTransitiveChain_not_transitive⟩

/-- Modal collapse `φ → □φ` fails in K. -/
theorem modal_collapse_fails :
    ¬ (onlyA2 Two.a → Box (fullUniverse Two) arrow onlyA2 Two.a) := by
  intro h
  exact h True.intro Two.b True.intro True.intro

/-- `◇□φ → □◇φ` fails in K. -/
theorem diamondBox_to_boxDiamond_fails_in_K :
    ¬ F2 (fullUniverse Two) arrow (fun _ => False) Two.a := by
  intro h
  have hant : Dia (fullUniverse Two) arrow
      (Box (fullUniverse Two) arrow (fun _ => False)) Two.a :=
    ⟨Two.b, True.intro, True.intro, by
      intro x _ hbx
      cases x <;> simp [arrow] at hbx⟩
  have hbox := h hant
  have hdia := hbox Two.b True.intro True.intro
  rcases hdia with ⟨x, _hx, hbx, _⟩
  cases x <;> simp [arrow] at hbx

/-- Löb's axiom is not valid on arbitrary K-frames. -/
theorem loeb_fails_on_reflexive_singleton :
    ¬ PML.Tests.Loeb.Scheme (fullUniverse One) loopOne falseOne One.w := by
  intro h
  have hante : Box (fullUniverse One) loopOne
      (fun x => Box (fullUniverse One) loopOne falseOne x → falseOne x) One.w := by
    intro x _ _ hbox
    exact False.elim (hbox x True.intro True.intro)
  have hbox := h hante
  exact hbox One.w True.intro True.intro

/-- Joint-test F3, `□◇φ → ◇□φ`, fails even on S5 frames. -/
theorem boxDiamond_to_diamondBox_fails_in_S5 :
    ¬ (Box (fullUniverse Two) universalTwo
          (Dia (fullUniverse Two) universalTwo onlyA2) Two.a →
        Dia (fullUniverse Two) universalTwo
          (Box (fullUniverse Two) universalTwo onlyA2) Two.a) := by
  intro h
  have hante : Box (fullUniverse Two) universalTwo
      (Dia (fullUniverse Two) universalTwo onlyA2) Two.a := by
    intro x _ _
    exact ⟨Two.a, True.intro, True.intro, True.intro⟩
  rcases h hante with ⟨x, _hx, _hax, hbox⟩
  exact hbox Two.b True.intro True.intro

/-- Joint-test F4, `◇φ → ◇◇φ`, is not valid in K4. -/
theorem diamond_to_diamondDiamond_fails_in_K4 :
    ¬ (Dia (fullUniverse Two) arrow onlyB2 Two.a →
        Dia (fullUniverse Two) arrow
          (Dia (fullUniverse Two) arrow onlyB2) Two.a) := by
  intro h
  have hante : Dia (fullUniverse Two) arrow onlyB2 Two.a :=
    ⟨Two.b, True.intro, True.intro, True.intro⟩
  rcases h hante with ⟨x, _hx, hax, hdia⟩
  cases x with
  | a => simp [arrow] at hax
  | b =>
      rcases hdia with ⟨y, _hy, hby, _⟩
      cases y <;> simp [arrow] at hby

/-- The same joint-test F4 is not valid in KB. -/
theorem diamond_to_diamondDiamond_fails_in_KB :
    ¬ (Dia (fullUniverse Two) twoCycle onlyB2 Two.a →
        Dia (fullUniverse Two) twoCycle
          (Dia (fullUniverse Two) twoCycle onlyB2) Two.a) := by
  intro h
  have hante : Dia (fullUniverse Two) twoCycle onlyB2 Two.a :=
    ⟨Two.b, True.intro, True.intro, True.intro⟩
  rcases h hante with ⟨x, _hx, hax, hdia⟩
  cases x with
  | a => simp [twoCycle] at hax
  | b =>
      rcases hdia with ⟨y, _hy, hby, hφy⟩
      cases y <;> simp [twoCycle, onlyB2] at hby hφy

end PML.Tests.Countermodels
