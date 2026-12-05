-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Multi.Completeness

/-!
# Multimodal logic: the bridge to the unimodal development

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_multi_completeness.thy`.

Unimodal formulas embed into the multimodal language with the single agent
`()`.  The embedding preserves truth when every agent gets the same relation
(`eval_embed`) and maps derivations to derivations (`deriv_embed`).  With the
unimodal completeness theorems the converse holds as well, so the multimodal
development is a conservative generalisation of the unimodal one, for K
(`deriv_embed_iff`) and for S5 (`deriv_embed_iff_S5`), over every atom type.

**One agent is `Unit`.**  The agent type is `Unit` and the agent is `()`, so
`Multi.Formula Atom Unit` lives in `Type v` and the `max v w` of
`PML.Multi.Completeness` collapses.  `PML.Multi.Bridge` is a third namespace
level, which is what lets `embed`, `eval_embed` and `deriv_embed` be short
names; the parallel theory flattens them to `embedN`, `eval_embedN` and
`deriv_embedN`.  Both notations are in scope at once, by
`open scoped PML.MultiModal PML.DeepModal`, so `⊢[Ax] φ` and `⊢ₘ[Ax'] embed φ`
stand in one statement.

**Reading the proofs.**  `embed_dia` is `rfl`: both diamonds unfold to the
same negated box.  `eval_embed` is an `induction φ with` closed by
`simp only`, and `deriv_embed` an `induction h with` over the eight unimodal
rules in which each case is the corresponding multimodal constructor, with
`()` supplied at `k` and at `nec`.  The converse directions are not
inductions: they compose `soundness_theorem_on Kn_sound` (or `S5n_sound`) with
`eval_embed` and finish through `Deep.Completeness.K_iff.mpr` and
`S5_iff.mpr`, so conservativity is semantic.
-/

namespace PML.Multi.Bridge

universe u v

open PML
open PML.Multi
open PML.Multi.Formula
open scoped PML.MultiModal PML.DeepModal

variable {Atom : Type v}

/-- The embedding of unimodal formulas, with the single agent `()`. -/
def embed : Deep.Formula Atom → Multi.Formula Atom Unit
  | .atom a => .atom a
  | .neg φ => .neg (embed φ)
  | .imp φ ψ => .imp (embed φ) (embed ψ)
  | .box φ => .box () (embed φ)

/-- The embedding commutes with the diamond. -/
theorem embed_dia (φ : Deep.Formula Atom) :
    embed (Deep.Formula.diamond φ) = Multi.Formula.diamond () (embed φ) := rfl

/-- Truth is preserved when every agent has the same relation. -/
theorem eval_embed {World : Type u} (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (φ : Deep.Formula Atom) :
    ∀ w, Multi.eval W (fun _ => R) V w (embed φ) ↔ Deep.eval W R V w φ := by
  induction φ with
  | atom a => intro w; rfl
  | neg φ ih => intro w; simp only [embed, Multi.eval, Deep.eval, ih]
  | imp φ ψ ihφ ihψ => intro w; simp only [embed, Multi.eval, Deep.eval, ihφ, ihψ]
  | box φ ih => intro w; simp only [embed, Multi.eval, Deep.eval, ih]

/-- Unimodal derivations embed into multimodal ones. -/
theorem deriv_embed {Ax : Deep.Calculus.Schema Atom} {Ax' : Multi.Schema Atom Unit}
    {Γ : Deep.Calculus.Hyps Atom} {Γ' : Multi.Hyps Atom Unit}
    (hAx : ∀ χ, Ax χ → Ax' (embed χ)) (hΓ : ∀ χ, Γ χ → Γ' (embed χ))
    {φ : Deep.Formula Atom} (h : Γ ⊢[Ax] φ) : Γ' ⊢ₘ[Ax'] embed φ := by
  induction h with
  | hyp hφ => exact Deriv.hyp (hΓ _ hφ)
  | ax hφ => exact Deriv.ax (hAx _ hφ)
  | h1 φ ψ => exact Deriv.h1 _ _
  | h2 φ ψ γ => exact Deriv.h2 _ _ _
  | h3 φ ψ => exact Deriv.h3 _ _
  | k φ ψ => exact Deriv.k () _ _
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec () ih

/-- Conservativity of the embedding, generically: a unimodal presentation whose
axioms embed into the multimodal one, sound for a class of frames that contains
the lifted frames of a class for which the unimodal presentation is complete. -/
theorem deriv_embed_iff_of {Ax : Deep.Calculus.Schema Atom} {Axn : Multi.Schema Atom Unit}
    {Cls : ∀ World : Type v, Relation World → Prop}
    {Clsn : ∀ World : Type v, FrameClass Unit World}
    (hAx : ∀ χ, Ax χ → Axn (embed χ))
    (hs : ∀ World : Type v, SchemaSoundOn World (Clsn World) Axn)
    (link : ∀ (World : Type v) (W : Universe World) (R : Relation World),
      Cls World R → Clsn World W (fun _ => R))
    (hcomp : ∀ χ : Deep.Formula Atom,
      (∀ World : Type v, Deep.Soundness.ValidOnClass World (Cls World) χ) → ⊢[Ax] χ)
    {φ : Deep.Formula Atom} : (⊢[Ax] φ) ↔ (⊢ₘ[Axn] embed φ) :=
  ⟨deriv_embed hAx (fun _ h => False.elim h),
   fun h => hcomp φ fun World W R V w hR hw => (eval_embed W R V φ w).mp
     (soundness_theorem_on (hs World) h W (fun _ => R) V w (link World W R hR) hw)⟩

/-- The instance for K. -/
theorem deriv_embed_iff {φ : Deep.Formula Atom} :
    (⊢[Deep.Calculus.K] φ) ↔ (⊢ₘ[Kn] embed φ) :=
  deriv_embed_iff_of (Cls := fun _ _ => True) (Clsn := fun _ _ _ => True)
    (fun _ h => False.elim h) (fun _ => Kn_sound) (fun _ _ _ _ => True.intro)
    (fun _ h => Deep.Completeness.K_iff.mpr fun World W R V w hw => h World W R V w True.intro hw)

/-- The instance for S5: the instances of T and 5 embed into those of agent `()`. -/
theorem deriv_embed_iff_S5 {φ : Deep.Formula Atom} :
    (⊢[Deep.Calculus.S5] φ) ↔ (⊢ₘ[S5n] embed φ) :=
  deriv_embed_iff_of (Cls := fun _ => Deep.Soundness.EquivalenceFrame)
    (Clsn := fun _ _ R => ∀ i, Deep.Soundness.EquivalenceFrame (R i))
    (fun _ hχ => hχ.elim
      (fun ⟨ψ, h⟩ => Or.inl ⟨(), embed ψ, by rw [h]; rfl⟩)
      (fun ⟨ψ, h⟩ => Or.inr ⟨(), embed ψ, by rw [h]; rfl⟩))
    (fun _ => S5n_sound) (fun _ _ _ hR _ => hR)
    (fun _ h => Deep.Completeness.S5_iff.mpr h)

end PML.Multi.Bridge
