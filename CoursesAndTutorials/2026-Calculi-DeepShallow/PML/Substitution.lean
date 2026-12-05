-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Extensions

/-!
# Uniform substitution

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_substitution.thy`.

A substitution replaces every atom of a formula by a formula.  Two facts are
established here, both of which are only expressible for the deep embedding,
since only it has formula objects to substitute into.

* *Semantic substitution lemma*: truth of `φ[σ]` in a model is truth of `φ` in
  the model whose valuation interprets each atom by its image under `σ`.
  Consequently validity, on every frame class, is closed under uniform
  substitution.

* *Syntactic closure*: the Hilbert calculi of `PML.Calculus` are closed under
  uniform substitution whenever their schema set is, and the schemata D, T, B,
  4, 5, G, and Alt1 all are.  Hence every logic of the modal cube, and S4.2
  and KD! beyond it, is closed under substitution, which is what makes a set
  of schema instances behave as a set of *schemata*.

**Predicates, not sets.**  A schema set is a `Formula Atom → Prop`, so
closure under substitution is the pointwise `∀ σ φ, Ax φ → Ax (subst σ φ)`,
and `Hyps.subst σ Γ` is the predicate `fun χ => ∃ γ, Γ γ ∧ χ = subst σ γ`
rather than a set-library image — which is why `Deriv.subst_theorem` passes
through `Deriv.weaken_hyps` to see that the substituted image of the empty
hypothesis predicate is again empty.

**Equations by `rfl`.**  `Formula.subst` is a `def` by structural recursion,
so `subst_atom`, `subst_neg`, `subst_imp` and `subst_box` hold by `rfl` and
carry `@[simp]`, which is what makes `subst_id` and `subst_subst` two-line
inductions; `subst_diamond` and `subst_disj` are `rfl` too, the derived
connectives unfolding definitionally.

**Names.**  Each result is placed in the namespace of what it is about, so
dot notation does the work a suffix does on the Isabelle side:
`Calculus.Schema.SubstClosed`, `Calculus.Hyps.subst`, `Calculus.Deriv.subst`
and `Soundness.ValidOnFrames.subst`, the last applied as `h.subst σ` to a
validity proof.  Isabelle flattens these to `SchemaSubstClosed`, `HypsSubst`,
`DerivP_subst` and `ValidOnFrames_subst`.

**Where the counterparts sit.**  Importing `PML.Extensions` puts the schemata
D, G and Alt1 and the ten further logics in scope, so `Schema.D_substClosed`,
`Schema.G_substClosed`, `Schema.Alt1_substClosed` and `KD_substClosed` to
`KDAlt1_substClosed` are proved here; the parallel theory sits lower in its
chain and can speak only of the nine logics of `PML.Calculus`, so their
thirteen counterparts are proved in `PMLinHOL_poly_sahlqvist.thy`, the first
theory that imports it together with `PMLinHOL_poly_extensions`, just as Löb's
schema is handled in `PMLinHOL_poly_gl.thy`.

**Reading the proofs.**  `eval_subst` states its world *after* the formula,
so the box case can apply the induction hypothesis at a successor.  The
seven schema closure proofs are one `rintro σ χ ⟨φ, rfl⟩` and one `exact`
each, the `rfl` pattern destructing the instance and rewriting in one step, and
`Deriv.subst` is an `induction h with` over the derivation whose `hyp` case
supplies the witness `⟨_, hφ, rfl⟩` and whose `ax` case is the one place the
closure hypothesis is used, the remaining six cases rebuilding their rule.
-/

namespace PML.Deep

universe u v

open PML
open PML.Deep.Formula
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-! ## Substitution -/

/-- A uniform substitution of formulas for atoms. -/
abbrev Subst (Atom : Type v) := Atom → Formula Atom

namespace Formula

/-- Application of a substitution: an atom goes to its image, and each
connective to itself. -/
def subst (σ : Subst Atom) : Formula Atom → Formula Atom
  | atom a  => σ a
  | neg φ   => neg (subst σ φ)
  | imp φ ψ => imp (subst σ φ) (subst σ ψ)
  | box φ   => box (subst σ φ)

/-- The four defining equations, each holding by `rfl`. -/
@[simp] theorem subst_atom (σ : Subst Atom) (a : Atom) : subst σ (atom a) = σ a := rfl
@[simp] theorem subst_neg (σ : Subst Atom) (φ : Formula Atom) :
    subst σ (neg φ) = neg (subst σ φ) := rfl
@[simp] theorem subst_imp (σ : Subst Atom) (φ ψ : Formula Atom) :
    subst σ (imp φ ψ) = imp (subst σ φ) (subst σ ψ) := rfl
@[simp] theorem subst_box (σ : Subst Atom) (φ : Formula Atom) :
    subst σ (box φ) = box (subst σ φ) := rfl

/-- The derived connectives commute with substitution. -/
theorem subst_diamond (σ : Subst Atom) (φ : Formula Atom) :
    subst σ (diamond φ) = diamond (subst σ φ) := rfl
theorem subst_disj (σ : Subst Atom) (φ ψ : Formula Atom) :
    subst σ (disj φ ψ) = disj (subst σ φ) (subst σ ψ) := rfl

/-- The identity substitution. -/
def idSubst : Subst Atom := atom

@[simp] theorem subst_id (φ : Formula Atom) : subst idSubst φ = φ := by
  induction φ with
  | atom a => rfl
  | neg φ ih => simp [ih]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | box φ ih => simp [ih]

/-- Composition of substitutions. -/
def compSubst (σ τ : Subst Atom) : Subst Atom := fun a => subst σ (τ a)

theorem subst_subst (σ τ : Subst Atom) (φ : Formula Atom) :
    subst σ (subst τ φ) = subst (compSubst σ τ) φ := by
  induction φ with
  | atom a => rfl
  | neg φ ih => simp [ih]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | box φ ih => simp [ih]

end Formula

/-! ## The semantic substitution lemma -/

/-- The valuation induced by a substitution: an atom is true where its image
is. -/
def substVal (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (σ : Subst Atom) : Valuation Atom World :=
  fun a w => eval W R V w (σ a)

/-- Truth of a substitution instance is truth of the schema under the induced
valuation. -/
theorem eval_subst (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (σ : Subst Atom) (φ : Formula Atom) :
    ∀ w, eval W R V w (Formula.subst σ φ) ↔ eval W R (substVal W R V σ) w φ := by
  induction φ with
  | atom a => intro w; rfl
  | neg φ ih => intro w; simp only [Formula.subst, eval, ih]
  | imp φ ψ ihφ ihψ => intro w; simp only [Formula.subst, eval, ihφ, ihψ]
  | box φ ih =>
      intro w
      simp only [Formula.subst, eval]
      constructor
      · intro h v hv hwv; exact (ih v).mp (h v hv hwv)
      · intro h v hv hwv; exact (ih v).mpr (h v hv hwv)

/-- Validity on a class of bounded frames is closed under substitution. -/
theorem Soundness.ValidOnFrames.subst {C : Soundness.FrameClass World} {φ : Formula Atom}
    (h : Soundness.ValidOnFrames World C φ) (σ : Subst Atom) :
    Soundness.ValidOnFrames World C (Formula.subst σ φ) := by
  intro W R V w hR hw
  exact (eval_subst W R V σ φ w).mpr (h W R (substVal W R V σ) w hR hw)

/-! ## Closure of the calculi under substitution -/

namespace Calculus

/-- A schema set is closed under substitution when every substitution
instance of an instance is again an instance.  Since a schema set is a
predicate, the condition is pointwise. -/
def Schema.SubstClosed (Ax : Schema Atom) : Prop :=
  ∀ (σ : Subst Atom) (φ : Formula Atom), Ax φ → Ax (Formula.subst σ φ)

theorem Schema.SubstClosed.union {S₁ S₂ : Schema Atom}
    (h₁ : S₁.SubstClosed) (h₂ : S₂.SubstClosed) : (S₁ ∪ S₂).SubstClosed := by
  intro σ φ hφ
  cases hφ with
  | inl h => exact Or.inl (h₁ σ φ h)
  | inr h => exact Or.inr (h₂ σ φ h)

theorem Schema.none_substClosed : (Schema.none (Atom := Atom)).SubstClosed :=
  fun _ _ h => False.elim h

theorem Schema.T_substClosed : (Schema.T (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

theorem Schema.B_substClosed : (Schema.B (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

theorem Schema.Four_substClosed : (Schema.Four (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

theorem Schema.Five_substClosed : (Schema.Five (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

theorem Schema.D_substClosed : (Schema.D (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

/-- The image of a hypothesis set under a substitution.  Hypotheses are
predicates, so the image is the predicate that recognizes the substitution
instances of the members. -/
def Hyps.subst (σ : Subst Atom) (Γ : Hyps Atom) : Hyps Atom :=
  fun χ => ∃ γ, Γ γ ∧ χ = Formula.subst σ γ

/-- Derivability is closed under substitution: a derivation from `Γ` becomes a
derivation of the substituted conclusion from the substituted hypotheses,
provided the schema set is closed under substitution. -/
theorem Deriv.subst {Ax : Schema Atom} (hAx : Ax.SubstClosed) {Γ : Hyps Atom}
    (σ : Subst Atom) {φ : Formula Atom} (h : Γ ⊢[Ax] φ) :
    Hyps.subst σ Γ ⊢[Ax] Formula.subst σ φ := by
  induction h with
  | hyp hφ => exact Deriv.hyp ⟨_, hφ, rfl⟩
  | ax hφ => exact Deriv.ax (hAx σ _ hφ)
  | h1 φ ψ => exact Deriv.h1 _ _
  | h2 φ ψ γ => exact Deriv.h2 _ _ _
  | h3 φ ψ => exact Deriv.h3 _ _
  | k φ ψ => exact Deriv.k _ _
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec ih

/-- Theorems are closed under substitution. -/
theorem Deriv.subst_theorem {Ax : Schema Atom} (hAx : Ax.SubstClosed) (σ : Subst Atom)
    {φ : Formula Atom} (h : ⊢[Ax] φ) : ⊢[Ax] Formula.subst σ φ := by
  have h' := Deriv.subst hAx σ h
  exact Deriv.weaken_hyps (fun _ ⟨_, hγ, _⟩ => False.elim hγ) h'

/-! ## The logics of the cube are closed under substitution -/

/-- All fifteen logics of the modal cube are closed under substitution. -/
theorem K_substClosed : (K (Atom := Atom)).SubstClosed := Schema.none_substClosed
theorem KD_substClosed : (KD (Atom := Atom)).SubstClosed := Schema.D_substClosed
theorem KT_substClosed : (KT (Atom := Atom)).SubstClosed := Schema.T_substClosed
theorem KB_substClosed : (KB (Atom := Atom)).SubstClosed := Schema.B_substClosed
theorem K4_substClosed : (K4 (Atom := Atom)).SubstClosed := Schema.Four_substClosed
theorem K5_substClosed : (K5 (Atom := Atom)).SubstClosed := Schema.Five_substClosed
theorem KDB_substClosed : (KDB (Atom := Atom)).SubstClosed :=
  Schema.D_substClosed.union Schema.B_substClosed
theorem KD4_substClosed : (KD4 (Atom := Atom)).SubstClosed :=
  Schema.D_substClosed.union Schema.Four_substClosed
theorem KD5_substClosed : (KD5 (Atom := Atom)).SubstClosed :=
  Schema.D_substClosed.union Schema.Five_substClosed
theorem K45_substClosed : (K45 (Atom := Atom)).SubstClosed :=
  Schema.Four_substClosed.union Schema.Five_substClosed
theorem KTB_substClosed : (KTB (Atom := Atom)).SubstClosed :=
  Schema.T_substClosed.union Schema.B_substClosed
theorem KB4_substClosed : (KB4 (Atom := Atom)).SubstClosed :=
  Schema.B_substClosed.union Schema.Four_substClosed
theorem KB5_substClosed : (KB5 (Atom := Atom)).SubstClosed :=
  Schema.B_substClosed.union Schema.Five_substClosed
theorem S4_substClosed : (S4 (Atom := Atom)).SubstClosed :=
  Schema.T_substClosed.union Schema.Four_substClosed
theorem KD45_substClosed : (KD45 (Atom := Atom)).SubstClosed :=
  (Schema.D_substClosed.union Schema.Four_substClosed).union Schema.Five_substClosed
theorem S5_substClosed : (S5 (Atom := Atom)).SubstClosed :=
  Schema.T_substClosed.union Schema.Five_substClosed
theorem KTB4_substClosed : (KTB4 (Atom := Atom)).SubstClosed :=
  (Schema.T_substClosed.union Schema.B_substClosed).union Schema.Four_substClosed

/-- The schemata G and Alt1 of `PML.Extensions` are closed under substitution,
and so are the two logics beyond the cube built from them. -/
theorem Schema.G_substClosed : (Schema.G (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

theorem Schema.Alt1_substClosed : (Schema.Alt1 (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

theorem S4_2_substClosed : (S4_2 (Atom := Atom)).SubstClosed :=
  (Schema.T_substClosed.union Schema.Four_substClosed).union Schema.G_substClosed
theorem KDAlt1_substClosed : (KDAlt1 (Atom := Atom)).SubstClosed :=
  Schema.D_substClosed.union Schema.Alt1_substClosed

/-! ## An example -/

/-- From the K4 theorem `□p → □□□p` for an atom `p`, the instance for an
arbitrary formula follows by substitution.  The atom is a parameter of the
statement that does not occur in it. -/
theorem Examples.K4_box_imp_box3_of_atom (p : Atom) (ψ : Formula Atom) :
    ⊢[K4] imp (box ψ) (box (box (box ψ))) :=
  Deriv.subst_theorem K4_substClosed (fun _ => ψ) (Examples.K4_box_imp_box3 (atom p))

end Calculus

end PML.Deep
