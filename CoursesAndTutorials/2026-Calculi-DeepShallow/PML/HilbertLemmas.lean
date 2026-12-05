-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Calculus
import PML.Simp

/-!
# Propositional lemmas and local consequence in the Hilbert calculi

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_hilbert_lemmas.thy`.

The completeness proof needs classical propositional reasoning inside the
Hilbert calculus of `PML.Calculus`: double negation, contraposition,
explosion, and reductio.  All of these are derived from H1–H3 alone.

The derivations are organized around *local consequence from a finite list
of hypotheses*, represented by the nested implication
`impList [χ₁, …, χₙ] φ = χₙ → ⋯ → χ₁ → φ`.  Since the head hypothesis is the
innermost implication, the deduction theorem for the head holds by
definition, and the remaining structural rules (hypotheses, weakening,
modus ponens, and monotonicity in the list) are derived once and for all.
This is the propositional toolbox that BBK's Lemma 7.5 needs when the
calculus is Hilbert-style rather than natural deduction.  Two semantic facts
about lists of formulas sit next to `impList` because every module from
`PML.Compactness` on reads them: `eval_impList`, a nested implication is true
exactly when its conclusion is true once all its hypotheses are, and
`eval_conjList`, the truth condition of the conjunction `conjList` of a list
over a base formula, which `PML.Sahlqvist` pairs with `impList`.

**Reading the proofs.**  `impList` is defined by pattern matching, so
`impList_nil` and `impList_cons` hold by `rfl` and are `@[simp]`; the
structural rules go by `induction L generalizing φ`; and membership is the
`χ ∈ L` of core `List`, which does what `MemL` and its lemmas do in the
parallel theory, and the `..` of `List.mem_cons_self ..` fills the implicit
arguments.  `eval_impList` and `eval_conjList` are an `induction L` each:
`simp` for the empty list, and `simp only` on the `_cons` equation, `eval`
or the `eval_conj` of `PML.Simp`, `List.mem_cons` and `forall_eq_or_imp`
followed by a `constructor` for the step.  A module boundary is no namespace boundary in Lean: these
facts re-enter `PML.Deep.Calculus.Deriv`, where the Isabelle names are flat and
only `impListP` carries the suffix.
-/

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v}

/-- Nested implication with the head hypothesis innermost. -/
def impList : List (Formula Atom) → Formula Atom → Formula Atom
  | [], φ => φ
  | χ :: L, φ => impList L (imp χ φ)

@[simp] theorem impList_nil (φ : Formula Atom) : impList [] φ = φ := rfl

@[simp] theorem impList_cons (χ : Formula Atom) (L : List (Formula Atom))
    (φ : Formula Atom) : impList (χ :: L) φ = impList L (imp χ φ) := rfl

/-- A local consequence holds at a world exactly when its conclusion does once
all its hypotheses do. -/
theorem eval_impList {World : Type v} (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World) :
    ∀ (L : List (Formula Atom)) (φ : Formula Atom),
      eval W R V w (impList L φ) ↔ ((∀ χ ∈ L, eval W R V w χ) → eval W R V w φ) := by
  intro L
  induction L with
  | nil => intro φ; simp [impList]
  | cons χ L ih =>
      intro φ
      simp only [impList_cons, ih, eval, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro h ⟨hχ, hL⟩; exact h hL hχ
      · intro h hL hχ; exact h ⟨hχ, hL⟩

/-- The conjunction of a list of formulas over a base formula, which is its
value on the empty list; the dual of `impList`, which `PML.Sahlqvist` pairs
with it. -/
def conjList (base : Formula Atom) : List (Formula Atom) → Formula Atom
  | [] => base
  | ψ :: L => conj ψ (conjList base L)

/-- Its truth condition. -/
theorem eval_conjList {World : Type v} (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World) (base : Formula Atom) :
    ∀ L : List (Formula Atom),
      eval W R V w (conjList base L) ↔ (eval W R V w base ∧ ∀ ψ ∈ L, eval W R V w ψ) := by
  intro L
  induction L with
  | nil => simp [conjList]
  | cons ψ L ih =>
      simp only [conjList, PML.ModalSimp.Deep.eval_conj, ih, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hψ, hbase, hL⟩; exact ⟨hbase, hψ, hL⟩
      · rintro ⟨hbase, hψ, hL⟩; exact ⟨hψ, hbase, hL⟩

namespace Deriv

variable {Ax : Schema Atom} {Γ : Hyps Atom}

/-! ## Basic propositional theorems -/

/-- Weakening by an arbitrary antecedent. -/
theorem imp_weaken (χ : Formula Atom) {φ : Formula Atom} (h : Γ ⊢[Ax] φ) :
    Γ ⊢[Ax] imp χ φ :=
  Deriv.mp (Deriv.h1 φ χ) h

/-- Composition: `(ψ → γ) → ((φ → ψ) → (φ → γ))`. -/
theorem imp_comp (φ ψ γ : Formula Atom) :
    Γ ⊢[Ax] imp (imp ψ γ) (imp (imp φ ψ) (imp φ γ)) :=
  imp_trans (Deriv.h1 (imp ψ γ) φ) (Deriv.h2 φ ψ γ)

/-- Explosion: `¬φ → (φ → ψ)`. -/
theorem explosion (φ ψ : Formula Atom) : Γ ⊢[Ax] imp (neg φ) (imp φ ψ) :=
  imp_trans (Deriv.h1 (neg φ) (neg ψ)) (Deriv.h3 ψ φ)

/-! ## Local consequence -/

/-- A theorem holds under any list of hypotheses. -/
theorem impList_of_theorem (L : List (Formula Atom)) {φ : Formula Atom}
    (h : Γ ⊢[Ax] φ) : Γ ⊢[Ax] impList L φ := by
  induction L generalizing φ with
  | nil => exact h
  | cons χ L ih => exact ih (imp_weaken χ h)

/-- Modus ponens under a list of hypotheses. -/
theorem impList_mp (L : List (Formula Atom)) {φ ψ : Formula Atom}
    (h : Γ ⊢[Ax] impList L (imp φ ψ)) (h' : Γ ⊢[Ax] impList L φ) :
    Γ ⊢[Ax] impList L ψ := by
  induction L generalizing φ ψ with
  | nil => exact Deriv.mp h h'
  | cons χ L ih =>
      simp only [impList_cons] at h h' ⊢
      have hdist : Γ ⊢[Ax] impList L (imp (imp χ φ) (imp χ ψ)) :=
        ih (impList_of_theorem L (Deriv.h2 χ φ ψ)) h
      exact ih hdist h'

/-- A hypothesis is derivable from its list. -/
theorem impList_hyp (L : List (Formula Atom)) {χ : Formula Atom} (h : χ ∈ L) :
    Γ ⊢[Ax] impList L χ := by
  induction L with
  | nil => exact absurd h (List.not_mem_nil)
  | cons a L ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact impList_of_theorem L (imp_self χ)
      · exact impList_mp L (impList_of_theorem L (Deriv.h1 χ a)) (ih h)

/-- Monotonicity in the hypothesis list, covering weakening, contraction,
and permutation. -/
theorem impList_mono {L L' : List (Formula Atom)} (hsub : ∀ χ ∈ L, χ ∈ L')
    {φ : Formula Atom} (h : Γ ⊢[Ax] impList L φ) : Γ ⊢[Ax] impList L' φ := by
  induction L generalizing φ with
  | nil => exact impList_of_theorem L' h
  | cons χ L ih =>
      simp only [impList_cons] at h
      have h₁ : Γ ⊢[Ax] impList L' (imp χ φ) :=
        ih (fun ψ hψ => hsub ψ (List.mem_cons_of_mem χ hψ)) h
      exact impList_mp L' h₁ (impList_hyp L' (hsub χ (List.mem_cons_self ..)))

/-- Theorems lift to local consequences, in applied form. -/
theorem impList_apply (L : List (Formula Atom)) {φ ψ : Formula Atom}
    (hthm : Γ ⊢[Ax] imp φ ψ) (h : Γ ⊢[Ax] impList L φ) : Γ ⊢[Ax] impList L ψ :=
  impList_mp L (impList_of_theorem L hthm) h

theorem impList_imp_trans (L : List (Formula Atom)) {φ ψ γ : Formula Atom}
    (h₁ : Γ ⊢[Ax] impList L (imp φ ψ)) (h₂ : Γ ⊢[Ax] impList L (imp ψ γ)) :
    Γ ⊢[Ax] impList L (imp φ γ) :=
  impList_mp L (impList_apply L (imp_comp φ ψ γ) h₂) h₁

/-- `φ → ((φ → ψ) → ψ)`. -/
theorem imp_app (φ ψ : Formula Atom) : Γ ⊢[Ax] imp φ (imp (imp φ ψ) ψ) := by
  show Γ ⊢[Ax] impList [imp φ ψ, φ] ψ
  exact impList_mp _ (impList_hyp _ (List.mem_cons_self ..))
    (impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-! ## Negation -/

/-- Double negation elimination. -/
theorem dne (φ : Formula Atom) : Γ ⊢[Ax] imp (neg (neg φ)) φ := by
  -- Work under the hypothesis `¬¬φ`.
  show Γ ⊢[Ax] impList [neg (neg φ)] φ
  have hhyp : Γ ⊢[Ax] impList [neg (neg φ)] (neg (neg φ)) :=
    impList_hyp _ (List.mem_cons_self ..)
  have hexp : Γ ⊢[Ax] impList [neg (neg φ)] (imp (neg φ) (neg (neg (neg φ)))) :=
    impList_apply _ (explosion (neg φ) (neg (neg (neg φ)))) hhyp
  have hh3 : Γ ⊢[Ax] impList [neg (neg φ)] (imp (neg (neg φ)) φ) :=
    impList_apply _ (Deriv.h3 φ (neg (neg φ))) hexp
  exact impList_mp _ hh3 hhyp

/-- Double negation introduction. -/
theorem dni (φ : Formula Atom) : Γ ⊢[Ax] imp φ (neg (neg φ)) :=
  Deriv.mp (Deriv.h3 (neg (neg φ)) φ) (dne (neg φ))

/-- Contraposition. -/
theorem contrapos (φ ψ : Formula Atom) :
    Γ ⊢[Ax] imp (imp φ ψ) (imp (neg ψ) (neg φ)) := by
  show Γ ⊢[Ax] impList [imp φ ψ] (imp (neg ψ) (neg φ))
  have hhyp : Γ ⊢[Ax] impList [imp φ ψ] (imp φ ψ) :=
    impList_hyp _ (List.mem_cons_self ..)
  have h₁ : Γ ⊢[Ax] impList [imp φ ψ] (imp (neg (neg φ)) ψ) :=
    impList_imp_trans _ (impList_of_theorem _ (dne φ)) hhyp
  have h₂ : Γ ⊢[Ax] impList [imp φ ψ] (imp (neg (neg φ)) (neg (neg ψ))) :=
    impList_imp_trans _ h₁ (impList_of_theorem _ (dni ψ))
  exact impList_apply _ (Deriv.h3 (neg φ) (neg ψ)) h₂

/-- `(φ → ¬φ) → ¬φ`. -/
theorem neg_of_imp_neg (φ : Formula Atom) : Γ ⊢[Ax] imp (imp φ (neg φ)) (neg φ) := by
  show Γ ⊢[Ax] impList [imp φ (neg φ)] (neg φ)
  -- Under `φ → ¬φ` and `¬¬φ` derive anything, in particular `¬(φ → φ)`.
  have hcore : Γ ⊢[Ax] impList [neg (neg φ), imp φ (neg φ)] (neg (imp φ φ)) := by
    have hnn : Γ ⊢[Ax] impList [neg (neg φ), imp φ (neg φ)] (neg (neg φ)) :=
      impList_hyp _ (List.mem_cons_self ..)
    have hφ : Γ ⊢[Ax] impList [neg (neg φ), imp φ (neg φ)] φ :=
      impList_apply _ (dne φ) hnn
    have himp : Γ ⊢[Ax] impList [neg (neg φ), imp φ (neg φ)] (imp φ (neg φ)) :=
      impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hnφ : Γ ⊢[Ax] impList [neg (neg φ), imp φ (neg φ)] (neg φ) :=
      impList_mp _ himp hφ
    exact impList_mp _ (impList_apply _ (explosion φ (neg (imp φ φ))) hnφ) hφ
  -- `hcore` is `(φ → ¬φ) → (¬¬φ → ¬(φ → φ))`; apply H3.
  have h₁ : Γ ⊢[Ax] impList [imp φ (neg φ)] (imp (neg (neg φ)) (neg (imp φ φ))) :=
    hcore
  have h₂ : Γ ⊢[Ax] impList [imp φ (neg φ)] (imp (imp φ φ) (neg φ)) :=
    impList_apply _ (Deriv.h3 (neg φ) (imp φ φ)) h₁
  exact impList_mp _ h₂ (impList_of_theorem _ (imp_self φ))

/-- Reductio: `(φ → ψ) → ((φ → ¬ψ) → ¬φ)`. -/
theorem reductio (φ ψ : Formula Atom) :
    Γ ⊢[Ax] imp (imp φ ψ) (imp (imp φ (neg ψ)) (neg φ)) := by
  show Γ ⊢[Ax] impList [imp φ (neg ψ), imp φ ψ] (neg φ)
  have h₁ : Γ ⊢[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp φ ψ) :=
    impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h₂ : Γ ⊢[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp φ (neg ψ)) :=
    impList_hyp _ (List.mem_cons_self ..)
  -- `φ → ¬¬ψ` and `¬¬ψ → ¬φ`, hence `φ → ¬φ`.
  have h₃ : Γ ⊢[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp φ (neg (neg ψ))) :=
    impList_imp_trans _ h₁ (impList_of_theorem _ (dni ψ))
  have h₄ : Γ ⊢[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp (neg (neg ψ)) (neg φ)) :=
    impList_apply _ (contrapos φ (neg ψ)) h₂
  have h₅ : Γ ⊢[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp φ (neg φ)) :=
    impList_imp_trans _ h₃ h₄
  exact impList_apply _ (neg_of_imp_neg φ) h₅

/-! ## Modal lifting -/

/-- Necessitation under hypotheses: boxing a local consequence boxes the
hypotheses. -/
theorem impList_box (L : List (Formula Atom)) {φ : Formula Atom}
    (h : Γ ⊢[Ax] impList L φ) : Γ ⊢[Ax] impList (L.map box) (box φ) := by
  induction L generalizing φ with
  | nil => exact Deriv.nec h
  | cons χ L ih =>
      simp only [impList_cons, List.map_cons] at h ⊢
      exact impList_apply _ (Deriv.k χ φ) (ih h)

end Deriv

end PML.Deep.Calculus
