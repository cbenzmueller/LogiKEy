-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Deep
import PML.MaximalShallow

/-!
# Public announcement logic: semantics, the maximal shallow embedding, reduction

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_pal.thy`.

The announcement `[ψ]φ` restricts the bounded universe `W` of the deep
embedding to the worlds where `ψ` holds: `[ψ]φ` is true at `w` when, if `ψ` is
true at `w`, `φ` is true at `w` in the model restricted to the `ψ`-worlds.  The
universe is the one argument that changes in the recursion, so it comes after
the formula in `eval`.  This is exactly what the bounded quantification of the
embeddings was made for: no new model is built, only `W` changes.

The maximal shallow embedding carries the universe as an argument and so
expresses announcements directly (`toMax`, `eval_iff_toMax`).  The minimal
shallow embedding has no universe to restrict and does not express them.

Announcements are eliminated innermost first, without the complexity measure
of the textbook reduction: `annStatic ψ φ` is `[ψ]φ` for announcement-free `ψ`
and `φ`, by structural recursion on `φ`, and `reduce` applies it bottom-up.
Truth is preserved (`eval_reduce`).

**One theory, two modules.**  The parallel Isabelle theory is one theory
whose two sections are these two modules; the split here follows the imports.
This module needs only `PML.Deep` and `PML.MaximalShallow`, so the language,
the truth predicate, the static fragment, the shallow translation and the
reduction *function* are available without the completeness chain, which
`PML.PAL.Calculus` imports.

**A separate datatype, and what the separation costs.**  `PAL.Formula` is its
own `inductive` with five constructors rather than `Deep.Formula` over an
enlarged signature.  A signature parameter would not have served: an
announcement is not a modality picked out by a parameter, but takes a formula
as its argument and changes the model the rest of the formula is read in.
The cost is that
nothing proved about `Deep.Formula` applies to a term of
`PAL.Formula`: `conj` and `diamond` are declared a second time, `eval` is a
second truth predicate, the Hilbert rules reappear as constructors of
`PAL.Deriv`, and soundness and completeness are proved again, the two layers
meeting only at the explicit bridges `embed` and `reduce`.  What it buys is
that the static development is untouched, no formula of `PML.Deep` being able
to contain an announcement.

**Reading the proofs.**  `eval_embed`, `eval_iff_toMax`, `eval_annStatic`
and `eval_reduce` are `induction φ with` over the formula, each stating its
world, and all but `eval_annStatic` their universe, *after* the formula, and
opening every case with `intro W w` or `intro w`.  That is not stylistic: the `.ann` case
applies the induction
hypothesis at the *restricted* universe, which it may do only if the
hypothesis is quantified over the universe.  In the same case `simp only`
cannot rewrite under the lambda that builds that universe, so the two
restricted universes are first proved equal by `funext` and `propext`.
-/

namespace PML.PAL

universe u v

open PML

/-! ## Formulas with public announcements -/

/-- Formulas with public announcements: `ann ψ φ` is `[ψ]φ`, polymorphic in the
atoms. -/
inductive Formula (Atom : Type v) where
  | atom : Atom → Formula Atom
  | neg : Formula Atom → Formula Atom
  | imp : Formula Atom → Formula Atom → Formula Atom
  | box : Formula Atom → Formula Atom
  | ann : Formula Atom → Formula Atom → Formula Atom

namespace Formula

variable {Atom : Type v}

def conj (φ ψ : Formula Atom) : Formula Atom := neg (imp φ (neg ψ))
def diamond (φ : Formula Atom) : Formula Atom := neg (box (neg φ))

end Formula

open Formula

variable {Atom : Type v} {World : Type u}

/-! ## Truth, with the universe as the argument that announcements change -/

/-- Truth: the universe comes after the formula, because it is the argument
that the recursion changes. -/
def eval (R : Relation World) (V : Valuation Atom World) :
    Formula Atom → Universe World → World → Prop
  | .atom a, _, w => V a w
  | .neg φ, W, w => ¬ eval R V φ W w
  | .imp φ ψ, W, w => eval R V φ W w → eval R V ψ W w
  | .box φ, W, w => ∀ v, W v → R w v → eval R V φ W v
  | .ann ψ φ, W, w => eval R V ψ W w → eval R V φ (fun x => W x ∧ eval R V ψ W x) w

/-! ## The static, announcement-free fragment -/

/-- The static, announcement-free formulas. -/
def embed : Deep.Formula Atom → Formula Atom
  | .atom a => .atom a
  | .neg φ => .neg (embed φ)
  | .imp φ ψ => .imp (embed φ) (embed ψ)
  | .box φ => .box (embed φ)

/-- The embedding of a static formula has the truth of that static formula, in
every universe. -/
theorem eval_embed (R : Relation World) (V : Valuation Atom World) (χ : Deep.Formula Atom) :
    ∀ (W : Universe World) (w : World), eval R V (embed χ) W w ↔ Deep.eval W R V w χ := by
  induction χ with
  | atom a => intro W w; rfl
  | neg φ ih => intro W w; simp only [embed, eval, Deep.eval, ih]
  | imp φ ψ ihφ ihψ => intro W w; simp only [embed, eval, Deep.eval, ihφ, ihψ]
  | box φ ih => intro W w; simp only [embed, eval, Deep.eval, ih]

/-! ## The maximal shallow embedding -/

/-- The shallow announcement: it restricts the universe argument of its
second component. -/
def annS (ψ φ : MaximalShallow.Formula Atom World) : MaximalShallow.Formula Atom World :=
  fun W R V w => ψ W R V w → φ (fun x => W x ∧ ψ W R V x) R V w

/-- The translation into the maximal shallow embedding. -/
def toMax (World : Type u) : Formula Atom → MaximalShallow.Formula Atom World
  | .atom a => MaximalShallow.atom a
  | .neg φ => MaximalShallow.neg (toMax World φ)
  | .imp φ ψ => MaximalShallow.imp (toMax World φ) (toMax World ψ)
  | .box φ => MaximalShallow.box (toMax World φ)
  | .ann ψ φ => annS (toMax World ψ) (toMax World φ)

/-- Faithfulness of the maximal shallow embedding of announcements, with the
universe generalised. -/
theorem eval_iff_toMax (R : Relation World) (V : Valuation Atom World) (φ : Formula Atom) :
    ∀ (W : Universe World) (w : World), eval R V φ W w ↔ toMax World φ W R V w := by
  induction φ with
  | atom a => intro W w; rfl
  | neg φ ih => intro W w; simp only [eval, toMax, MaximalShallow.neg, ih]
  | imp φ ψ ihφ ihψ => intro W w; simp only [eval, toMax, MaximalShallow.imp, ihφ, ihψ]
  | box φ ih => intro W w; simp only [eval, toMax, MaximalShallow.box, ih]
  | ann ψ φ ihψ ihφ =>
      intro W w
      have hW : (fun x => W x ∧ eval R V ψ W x) = (fun x => W x ∧ toMax World ψ W R V x) :=
        funext fun x => propext (and_congr Iff.rfl (ihψ W x))
      simp only [eval, toMax, annS, ihψ W w, ihφ, hW]

/-! ## Reduction to the static fragment -/

/-- `annStatic ψ φ` is `[ψ]φ` for static `ψ` and `φ`, by structural recursion
on `φ`. -/
def annStatic (ψ : Deep.Formula Atom) : Deep.Formula Atom → Deep.Formula Atom
  | .atom a => .imp ψ (.atom a)
  | .neg φ => .imp ψ (.neg (annStatic ψ φ))
  | .imp φ χ => .imp (annStatic ψ φ) (annStatic ψ χ)
  | .box φ => .imp ψ (.box (annStatic ψ φ))

/-- Elimination of announcements, innermost first and by structural recursion
only. -/
def reduce : Formula Atom → Deep.Formula Atom
  | .atom a => .atom a
  | .neg φ => .neg (reduce φ)
  | .imp φ ψ => .imp (reduce φ) (reduce ψ)
  | .box φ => .box (reduce φ)
  | .ann ψ φ => annStatic (reduce ψ) (reduce φ)

/-- The semantics of `annStatic`: it restricts the universe, exactly as an
announcement does. -/
theorem eval_annStatic (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (ψ φ : Deep.Formula Atom) :
    ∀ w, Deep.eval W R V w (annStatic ψ φ) ↔
      (Deep.eval W R V w ψ → Deep.eval (fun x => W x ∧ Deep.eval W R V x ψ) R V w φ) := by
  induction φ with
  | atom a => intro w; exact Iff.rfl
  | neg φ ih =>
      intro w
      simp only [annStatic, Deep.eval, ih]
      exact ⟨fun h hψ hφ => h hψ fun _ => hφ, fun h hψ h' => h hψ (h' hψ)⟩
  | imp φ χ ihφ ihχ =>
      intro w
      simp only [annStatic, Deep.eval, ihφ, ihχ]
      exact ⟨fun h hψ hφ => h (fun _ => hφ) hψ, fun h h₁ hψ => h hψ (h₁ hψ)⟩
  | box φ ih =>
      intro w
      simp only [annStatic, Deep.eval, ih]
      exact ⟨fun h hψ v hv hwv => h hψ v hv.1 hwv hv.2,
        fun h hψ v hv hwv hψv => h hψ v ⟨hv, hψv⟩ hwv⟩

/-- The reduction preserves truth. -/
theorem eval_reduce (R : Relation World) (V : Valuation Atom World) (φ : Formula Atom) :
    ∀ (W : Universe World) (w : World), eval R V φ W w ↔ Deep.eval W R V w (reduce φ) := by
  induction φ with
  | atom a => intro W w; rfl
  | neg φ ih => intro W w; simp only [eval, reduce, Deep.eval, ih]
  | imp φ ψ ihφ ihψ => intro W w; simp only [eval, reduce, Deep.eval, ihφ, ihψ]
  | box φ ih => intro W w; simp only [eval, reduce, Deep.eval, ih]
  | ann ψ φ ihψ ihφ =>
      intro W w
      have hW : (fun x => W x ∧ eval R V ψ W x) = (fun x => W x ∧ Deep.eval W R V x (reduce ψ)) :=
        funext fun x => propext (and_congr Iff.rfl (ihψ W x))
      simp only [eval, reduce, eval_annStatic, ihψ W w, ihφ, hW]

end PML.PAL
