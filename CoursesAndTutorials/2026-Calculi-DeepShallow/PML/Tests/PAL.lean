-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.PAL.Calculus
import PML.Tests.Cube

/-!
# Tests: public announcement logic

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_pal_tests.thy`.

The Moore sentence `p ∧ ¬□p` becomes false when announced: `[p ∧ ¬□p]¬(p ∧ ¬□p)`
is a theorem of PAL over S5, and so `[φ]φ` is not valid in general.
Announcements restrict the universe, which destroys seriality within the
admitted worlds: the D instance is valid on serial bounded frames, but its
announced form is not, which is why PAL is stated for classes of relations only.

**The carriers.**  The countermodels live on the small inductive world types
of `PML.Tests.Countermodels`: `Two`, with its worlds `Two.a` and `Two.b`, the
frames `arrow` and `universalTwo` and the valuation predicate `onlyA2`, together
with the frame `arrowLoop` of `PML.Tests.Cube`, which is why this module imports that
one.  The atom type of the Moore examples is `Unit` and of the D example
`Bool`; the announcement atom `p` is a `PAL.Formula Unit`, a different term
from the `Deep.Formula Unit` atom of the same name, kept apart from it by the
namespace rather than by a suffix.

**Derivations without Hilbert proofs.**  `ann_atom_self` and
`moore_unsuccessful` are `K_iff.mpr` and `S5_iff.mpr` applied to a proof
term: the completeness half of the equivalence turns a validity argument
written in the truth definition into a derivation.  The equivalence of
`universalTwo` is discharged inline, as an anonymous constructor of three
trivial components.  And `reduce` is a `def` by structural recursion, so
`reduce (ann p p)` is literally `p ⊃ p` and the `example` recording it closes
by `rfl`.

**The countermodels.**  None is left to a model finder: each is a frame, a
valuation and a world given explicitly and fed to `soundness`, the resulting
false statement discharged by `simp` with the carrier lemma `Two.forall_iff`.
-/
namespace PML.Tests.PAL

open PML
open PML.PAL
open PML.PAL.Formula
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates
open PML.Tests.Cube.Frames

/-! ## Announcing an atom -/

/-- The single atom of the Moore examples. -/
abbrev p : Formula Unit := atom ()

/-- Announcing an atom makes it true. -/
theorem ann_atom_self : Deriv Deep.Calculus.K (ann p p) :=
  K_iff.mpr fun _ _ _ _ _ _ h => h

/-- The reduction of an announced atom. -/
example : reduce (ann p p) = Deep.Formula.imp (Deep.Formula.atom ()) (Deep.Formula.atom ()) := rfl

/-! ## The Moore sentence -/

/-- The Moore sentence `p ∧ ¬□p`. -/
abbrev moore : Formula Unit := conj p (neg (box p))

/-- After the Moore sentence is announced, it is false: every remaining world
satisfies `p`, so `□p` holds.  A theorem of PAL over S5. -/
theorem moore_unsuccessful : Deriv Deep.Calculus.S5 (ann moore (neg moore)) :=
  S5_iff.mpr fun _ _ _ _ _ _ _ _ hm' => hm' fun _ hnb => hnb fun _ hv _ =>
    Classical.byContradiction fun hp => hv.2 fun h => absurd h hp

/-- `[φ]φ` is not valid in general: the Moore sentence holds at `a` in the
universal two-world model with `p` only at `a`, but not after it has been
announced, because then `a` is the only admitted world and it satisfies
`p`. -/
theorem ann_self_not_valid : ¬ Deriv Deep.Calculus.S5 (ann moore moore) := by
  intro h
  have := soundness Deep.Soundness.S5_sound h (fullUniverse Two) universalTwo
    (fun _ => onlyA2) Two.a ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    True.intro
  simp [eval, Formula.conj, fullUniverse, universalTwo, onlyA2, Two.forall_iff] at this

/-! ## Announcements do not preserve seriality within the universe -/

/-- The D instance `□p → ◇p`, with `p := atom true`. -/
abbrev dInstance : Deep.Formula Bool :=
  Deep.Formula.imp (Deep.Formula.box (Deep.Formula.atom true))
    (Deep.Formula.diamond (Deep.Formula.atom true))

/-- Announcements do not preserve validity on serial bounded frames: D holds
on all of them, but after announcing `q := atom false`, true only at `a`, the
arrow into a loop leaves `a` without an admitted successor, so `□p` holds
vacuously while `◇p` fails. -/
theorem D_not_preserved_by_announcement :
    (∀ (World : Type) (W : Universe World) (R : Relation World) (V : Valuation Bool World)
      (w : World), SerialOn W R → W w → Deep.eval W R V w dInstance) ∧
    ¬ eval arrowLoop (fun b x => b = false ∧ onlyA2 x) (ann (atom false) (embed dInstance))
      (fullUniverse Two) Two.a := by
  refine ⟨fun World W R V w hR hw =>
    Deep.Soundness.KD_valid (Deep.Calculus.Deriv.ax (Deep.Calculus.Schema.D.intro _))
      W R V w hR hw, ?_⟩
  simp [eval, embed, Deep.Formula.diamond, fullUniverse, arrowLoop, onlyA2, Two.forall_iff]

/-! ## Predicates on worlds admit no compositional announcement operator -/

/-- For PML the minimal shallow embedding sends a formula to a predicate on
worlds, for a fixed relation and valuation, and has no universe to restrict.
What is minimal depends on the language: an announcement restricts the
universe, so the formulas of a compositional embedding of it must depend on more
than a world, on the universe or, as `toRel` below shows, on the relation.  This is stated
here as what is actually provable: *no* binary operation on world predicates
agrees with the announcement for all arguments.
One frame, one valuation and two formulas suffice, and the quantifier over the
operation is what makes this a non-expressibility result rather than an
observation about the translation we happen to have written.

On the frame `a → b` with the atom true at `a` alone, `□p` and `¬p` have the
same minimal translation, both false at `a` and true at `b`: at `a` the
successor `b` refutes `p`, and at `b` there is no successor at all.  Announcing
`p` separates them at `a`, since the announcement discards `b`, so `□p` becomes
vacuously true there while `¬p` is false at `a` whatever the universe is.

What this does *not* say is that an announcement formula has no minimal
translation: by `deriv_reduce` every one of them is provably equivalent to a
static formula, which has one.  It is the operator that has no compositional
interpretation on world predicates, not the formulas that cannot be translated.
Formulas that take the universe as an argument, as in the maximal shallow
embedding, suffice (`eval_iff_toMax`).  Announcements are an example; the
argument is expected to carry over to other operators that change a component
of the model which the minimal embedding keeps fixed.  The counterpart of the Isabelle theorem
`no_minimal_announcement_operator`. -/
theorem no_minimal_announcement_operator :
    ¬ ∃ F : MinimalShallow.Formula Two → MinimalShallow.Formula Two →
            MinimalShallow.Formula Two,
        ∀ ψ φ : Deep.Formula Unit,
          (fun w => eval arrow (fun _ => onlyA2) (ann (embed ψ) (embed φ))
                      (fullUniverse Two) w)
            = F (Translation.toMin arrow (fun _ => onlyA2) ψ)
                (Translation.toMin arrow (fun _ => onlyA2) φ) := by
  rintro ⟨F, hF⟩
  -- The two formulas have the same minimal translation.
  have heq : Translation.toMin arrow (fun _ => onlyA2)
               (Deep.Formula.box (Deep.Formula.atom ()))
             = Translation.toMin arrow (fun _ => onlyA2)
               (Deep.Formula.neg (Deep.Formula.atom ())) := by
    funext x
    cases x <;>
      simp [Translation.toMin, MinimalShallow.box, MinimalShallow.neg,
            MinimalShallow.atom, arrow, onlyA2, Two.forall_iff]
  -- So an operation fed them returns one predicate, and the two announcements
  -- would agree at every world.
  have h := (hF (Deep.Formula.atom ()) (Deep.Formula.box (Deep.Formula.atom ()))).trans
              (heq ▸ (hF (Deep.Formula.atom ())
                        (Deep.Formula.neg (Deep.Formula.atom ()))).symm)
  have ha := congrFun h Two.a
  simp [eval, embed, arrow, onlyA2, fullUniverse, Two.forall_iff] at ha

/-! ## Relation-dependent formulas admit a compositional announcement operator -/

/-- Predicates on worlds do not suffice, but the universe is not the only
remedy.  If a formula may depend on the relation, an announcement can be read
as removing the edges into the worlds at which the announced formula is false.
`toRel` interprets every connective, the announcement included, by an operation
on the interpretations of its arguments.  The counterpart of the Isabelle
`toRelAP`. -/
def toRel {World : Type u} (V : Valuation Atom World) :
    PAL.Formula Atom → Relation World → World → Prop
  | .atom a, _, w => V a w
  | .neg φ, R, w => ¬ toRel V φ R w
  | .imp φ ψ, R, w => toRel V φ R w → toRel V ψ R w
  | .box φ, R, w => ∀ v, R w v → toRel V φ R v
  | .ann ψ φ, R, w => toRel V ψ R w → toRel V φ (fun x y => R x y ∧ toRel V ψ R y) w

/-- Faithfulness of `toRel`: truth relative to a universe is truth over the
relation restricted to that universe.  The counterpart of the Isabelle
`eval_iff_toRel`. -/
theorem eval_iff_toRel {World : Type u} (R : Relation World) (V : Valuation Atom World)
    (φ : PAL.Formula Atom) :
    ∀ (W : Universe World) (w : World),
      PAL.eval R V φ W w ↔ toRel V φ (fun x y => R x y ∧ W y) w := by
  induction φ generalizing R with
  | atom a => intro W w; rfl
  | neg φ ih => intro W w; simp only [PAL.eval, toRel, ih]
  | imp φ ψ ih1 ih2 => intro W w; simp only [PAL.eval, toRel, ih1, ih2]
  | box φ ih =>
      intro W w; simp only [PAL.eval, toRel, ih]; constructor
      · intro h v ⟨h1, h2⟩; exact h v h2 h1
      · intro h v h2 h1; exact h v ⟨h1, h2⟩
  | ann ψ φ ihψ ihφ =>
      intro W w
      simp only [PAL.eval, toRel]
      have hR : (fun x y => R x y ∧ (W y ∧ PAL.eval R V ψ W y)) =
          (fun x y => (R x y ∧ W y) ∧ toRel V ψ (fun x y => R x y ∧ W y) y) := by
        funext x y; apply propext; rw [← ihψ R W y]; constructor
        · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, c⟩
        · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, c⟩
      rw [ihψ R W w, ihφ R (fun x => W x ∧ PAL.eval R V ψ W x) w, hR]

/-- On the full universe, truth of every formula with announcements is the
relation-dependent interpretation.  The counterpart of the Isabelle
`eval_full_iff_toRel`. -/
theorem eval_full_iff_toRel {World : Type u} (R : Relation World) (V : Valuation Atom World)
    (φ : PAL.Formula Atom) (w : World) :
    PAL.eval R V φ (fullUniverse World) w ↔ toRel V φ R w := by
  simpa [fullUniverse] using eval_iff_toRel R V φ (fullUniverse World) w

end PML.Tests.PAL
