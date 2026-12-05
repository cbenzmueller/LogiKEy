-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Multi.Syntax
import PML.Cube

/-!
# Multimodal logic: Hilbert calculi and soundness

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_multi.thy`.

The calculus of `PML.Calculus` with one distribution axiom and one
necessitation rule per agent.  The schemata are indexed by agents
(`Schema.T i`), and `Schema.all S` collects the instances for every agent.
The logics are Kₙ, KTₙ, S4ₙ, S5ₙ, KD45ₙ, and the interaction logic `KIncl i j`
of the axiom `□ᵢφ → □ⱼφ`.  Soundness is stated for classes of bounded frames
with one relation per agent; the Hilbert toolbox of `PML.HilbertLemmas` is
reproduced for the indexed language.

**Collections of formulas.**  A schema and a set of hypotheses are
`Prop`-valued predicates, and a *finite* collection is a `List`, so the
local-consequence lemmas about `impList` are made of `List.mem_cons`,
`List.mem_cons_self` and `List.mem_cons_of_mem`.  The union of two schemata is
the `∪` of a `Union (Schema Atom Agent)` instance, so the operator is Lean's
own and its introductions are `Or.inl` and `Or.inr`; the parallel theory
declares that operation and its mixfix by hand, as `SchemaUnionN`.

**Namespaces.**  `Schema.none`, `Schema.T` and their companions are members of
a namespace named after the type `Schema`, their introduction lemmas sit one
level deeper as `Schema.T.intro`, and `SchemaSoundOn.union`, `.mono` and
`.all` are reached by dot notation on a hypothesis, as in
`(SchemaSoundOn.all T_sound).mono`.  Isabelle flattens all of these to
`SchemaTN`, `SchemaAllN` and `SchemaSoundOn_union`; `PML.Multi.Syntax`
explains why that flattening forces a suffix rule there and none here.

**The notation.**  `Γ ⊢ₘ[Ax] φ` and `⊢ₘ[Ax] φ` are `scoped notation`s in a
namespace of their own, `PML.MultiModal`, which is why this module closes
`PML.Multi`, opens that namespace to declare them and then reopens
`PML.Multi`: the notation is made visible by `open scoped PML.MultiModal`
alone, without the rest of the development.  Both forms unfold to
`Deriv Ax Γ φ` directly, so the two abbreviations `DerivFromN` and `ThmN` that
carry the notation in the parallel theory have no counterpart here.

**Reading the proofs.**  Every proof about `Deriv` is an `induction h with`
over the eight rules, the case names being the constructor names `hyp`, `ax`,
`h1`, `h2`, `h3`, `k`, `mp`, `nec`; Isabelle must spell them `hypN` to `necN`,
since an `inductive` there also binds each rule name unqualified and those of
the unimodal calculus are already in scope.  The soundness theorems of the six
logics fix their implicit type variables by named arguments,
`Kn (Atom := Atom) (Agent := Agent)`, nothing in the goal determining them,
and `World` is explicit in `FrameClass`, `ValidOnFrames` and `SchemaSoundOn`
for the same reason.  Soundness of a logic is assembled from
`SchemaSoundOn.all`, `.union` and `.mono` rather than reproved, each frame
condition projected out of the class by hand rather than left to a search.
-/

namespace PML.Multi

universe u v w

open PML
open PML.Multi.Formula

variable {Atom : Type v} {Agent : Type w}

/-! ## Schemata and hypotheses -/

/-- Axiom schemata and hypothesis sets. -/
abbrev Schema (Atom : Type v) (Agent : Type w) := Formula Atom Agent → Prop
abbrev Hyps (Atom : Type v) (Agent : Type w) := Formula Atom Agent → Prop

instance : Union (Schema Atom Agent) := ⟨fun S₁ S₂ χ => S₁ χ ∨ S₂ χ⟩

namespace Schema

def none : Schema Atom Agent := fun _ => False
/-- T for agent `i`: `□ᵢφ → φ`. -/
def T (i : Agent) : Schema Atom Agent := fun χ => ∃ φ, χ = imp (box i φ) φ
/-- B for agent `i`: `φ → □ᵢ◇ᵢφ`. -/
def B (i : Agent) : Schema Atom Agent := fun χ => ∃ φ, χ = imp φ (box i (diamond i φ))
/-- 4 for agent `i`: `□ᵢφ → □ᵢ□ᵢφ`. -/
def Four (i : Agent) : Schema Atom Agent := fun χ => ∃ φ, χ = imp (box i φ) (box i (box i φ))
/-- 5 for agent `i`: `◇ᵢφ → □ᵢ◇ᵢφ`. -/
def Five (i : Agent) : Schema Atom Agent :=
  fun χ => ∃ φ, χ = imp (diamond i φ) (box i (diamond i φ))
/-- D for agent `i`: `□ᵢφ → ◇ᵢφ`. -/
def D (i : Agent) : Schema Atom Agent := fun χ => ∃ φ, χ = imp (box i φ) (diamond i φ)
/-- The interaction axiom `□ᵢφ → □ⱼφ`. -/
def Incl (i j : Agent) : Schema Atom Agent := fun χ => ∃ φ, χ = imp (box i φ) (box j φ)
/-- The instances of an indexed schema for every agent. -/
def all (S : Agent → Schema Atom Agent) : Schema Atom Agent := fun χ => ∃ i, S i χ

theorem T.intro (i : Agent) (φ : Formula Atom Agent) : T i (imp (box i φ) φ) := ⟨φ, rfl⟩
theorem Four.intro (i : Agent) (φ : Formula Atom Agent) :
    Four i (imp (box i φ) (box i (box i φ))) :=
  ⟨φ, rfl⟩
theorem Five.intro (i : Agent) (φ : Formula Atom Agent) :
    Five i (imp (diamond i φ) (box i (diamond i φ))) := ⟨φ, rfl⟩
theorem B.intro (i : Agent) (φ : Formula Atom Agent) : B i (imp φ (box i (diamond i φ))) := ⟨φ, rfl⟩
theorem D.intro (i : Agent) (φ : Formula Atom Agent) : D i (imp (box i φ) (diamond i φ)) := ⟨φ, rfl⟩
theorem Incl.intro (i j : Agent) (φ : Formula Atom Agent) : Incl i j (imp (box i φ) (box j φ)) :=
  ⟨φ, rfl⟩

end Schema

def Hyps.none : Hyps Atom Agent := fun _ => False

/-! ## Derivability -/

/-- Hilbert-style multimodal derivability from the global hypotheses `Γ` in the
logic axiomatized by `Ax`.  There is one distribution axiom and one
necessitation rule per agent. -/
inductive Deriv (Ax : Schema Atom Agent) (Γ : Hyps Atom Agent) : Formula Atom Agent → Prop
  | hyp {φ : Formula Atom Agent} : Γ φ → Deriv Ax Γ φ
  | ax {φ : Formula Atom Agent} : Ax φ → Deriv Ax Γ φ
  | h1 (φ ψ : Formula Atom Agent) : Deriv Ax Γ (imp φ (imp ψ φ))
  | h2 (φ ψ γ : Formula Atom Agent) :
      Deriv Ax Γ (imp (imp φ (imp ψ γ)) (imp (imp φ ψ) (imp φ γ)))
  | h3 (φ ψ : Formula Atom Agent) : Deriv Ax Γ (imp (imp (neg φ) (neg ψ)) (imp ψ φ))
  | k (i : Agent) (φ ψ : Formula Atom Agent) :
      Deriv Ax Γ (imp (box i (imp φ ψ)) (imp (box i φ) (box i ψ)))
  | mp {φ ψ : Formula Atom Agent} : Deriv Ax Γ (imp φ ψ) → Deriv Ax Γ φ → Deriv Ax Γ ψ
  | nec (i : Agent) {φ : Formula Atom Agent} : Deriv Ax Γ φ → Deriv Ax Γ (box i φ)

end PML.Multi

namespace PML.MultiModal

/-- `Γ ⊢ₘ[Ax] φ`: multimodal derivability from global hypotheses. -/
scoped notation:25 Γ " ⊢ₘ[" Ax "] " φ:26 => PML.Multi.Deriv Ax Γ φ
/-- `⊢ₘ[Ax] φ`: multimodal theoremhood. -/
scoped notation:25 "⊢ₘ[" Ax "] " φ:26 => PML.Multi.Deriv Ax PML.Multi.Hyps.none φ

end PML.MultiModal

namespace PML.Multi

universe u v w

open PML
open PML.Multi.Formula
open scoped PML.MultiModal

variable {Atom : Type v} {Agent : Type w}

/-! ## The logics -/

/-- Kₙ, axiomatized by the empty schema. -/
def Kn : Schema Atom Agent := Schema.none
/-- KTₙ: the T family for every agent. -/
def KTn : Schema Atom Agent := Schema.all Schema.T
/-- S4ₙ: T together with 4 for every agent. -/
def S4n : Schema Atom Agent := Schema.all Schema.T ∪ Schema.all Schema.Four
/-- S5ₙ, the logic of knowledge. -/
def S5n : Schema Atom Agent := Schema.all Schema.T ∪ Schema.all Schema.Five
/-- KD45ₙ, the logic of belief. -/
def KD45n : Schema Atom Agent :=
  Schema.all Schema.D ∪ Schema.all Schema.Four ∪ Schema.all Schema.Five
/-- K with the interaction axiom `□ᵢφ → □ⱼφ`. -/
def KIncl (i j : Agent) : Schema Atom Agent := Schema.Incl i j

/-! ## Inclusions between the logics -/

/-! ## Structural properties and derived rules -/

/-- Nested implication with the head hypothesis innermost. -/
def impList : List (Formula Atom Agent) → Formula Atom Agent → Formula Atom Agent
  | [], φ => φ
  | χ :: L, φ => impList L (imp χ φ)

/-! The two defining equations of `impList`. -/

@[simp] theorem impList_nil (φ : Formula Atom Agent) : impList [] φ = φ := rfl
@[simp] theorem impList_cons (χ : Formula Atom Agent) (L : List (Formula Atom Agent))
    (φ : Formula Atom Agent) : impList (χ :: L) φ = impList L (imp χ φ) := rfl

namespace Deriv

variable {Ax Ax' : Schema Atom Agent} {Γ Γ' : Hyps Atom Agent}

/-- Derivations are monotone in the schemata and in the hypotheses. -/
theorem mono (hAx : ∀ χ, Ax χ → Ax' χ) (hΓ : ∀ χ, Γ χ → Γ' χ)
    {φ : Formula Atom Agent} (h : Γ ⊢ₘ[Ax] φ) : Γ' ⊢ₘ[Ax'] φ := by
  induction h with
  | hyp hφ => exact Deriv.hyp (hΓ _ hφ)
  | ax hφ => exact Deriv.ax (hAx _ hφ)
  | h1 φ ψ => exact Deriv.h1 φ ψ
  | h2 φ ψ γ => exact Deriv.h2 φ ψ γ
  | h3 φ ψ => exact Deriv.h3 φ ψ
  | k i φ ψ => exact Deriv.k i φ ψ
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec i _ ih => exact Deriv.nec i ih

/-- Weakening of the logic: every theorem of a weaker logic is a theorem of a
stronger one. -/
theorem weaken_logic (hAx : ∀ χ, Ax χ → Ax' χ) {φ : Formula Atom Agent}
    (h : Γ ⊢ₘ[Ax] φ) : Γ ⊢ₘ[Ax'] φ := mono hAx (fun _ hχ => hχ) h

/-- Weakening of the hypotheses. -/
theorem weaken_hyps (hΓ : ∀ χ, Γ χ → Γ' χ) {φ : Formula Atom Agent}
    (h : Γ ⊢ₘ[Ax] φ) : Γ' ⊢ₘ[Ax] φ := mono (fun _ hχ => hχ) hΓ h

/-- Theorems remain derivable under any hypotheses. -/
theorem of_theorem {φ : Formula Atom Agent} (h : ⊢ₘ[Ax] φ) : Γ ⊢ₘ[Ax] φ :=
  weaken_hyps (fun _ hχ => False.elim hχ) h

/-- The identity law `φ → φ`. -/
theorem imp_self (φ : Formula Atom Agent) : Γ ⊢ₘ[Ax] imp φ φ :=
  Deriv.mp (Deriv.mp (Deriv.h2 φ (imp φ φ) φ) (Deriv.h1 φ (imp φ φ))) (Deriv.h1 φ φ)

/-- Hypothetical syllogism: implication is transitive. -/
theorem imp_trans {φ ψ γ : Formula Atom Agent}
    (h₁ : Γ ⊢ₘ[Ax] imp φ ψ) (h₂ : Γ ⊢ₘ[Ax] imp ψ γ) : Γ ⊢ₘ[Ax] imp φ γ :=
  Deriv.mp (Deriv.mp (Deriv.h2 φ ψ γ) (Deriv.mp (Deriv.h1 _ _) h₂)) h₁

/-- Weakening by an arbitrary antecedent. -/
theorem imp_weaken (χ : Formula Atom Agent) {φ : Formula Atom Agent} (h : Γ ⊢ₘ[Ax] φ) :
    Γ ⊢ₘ[Ax] imp χ φ := Deriv.mp (Deriv.h1 φ χ) h

/-- Composition: `(ψ → γ) → ((φ → ψ) → (φ → γ))`. -/
theorem imp_comp (φ ψ γ : Formula Atom Agent) :
    Γ ⊢ₘ[Ax] imp (imp ψ γ) (imp (imp φ ψ) (imp φ γ)) :=
  imp_trans (Deriv.h1 (imp ψ γ) φ) (Deriv.h2 φ ψ γ)

/-- Explosion: `¬φ → (φ → ψ)`. -/
theorem explosion (φ ψ : Formula Atom Agent) : Γ ⊢ₘ[Ax] imp (neg φ) (imp φ ψ) :=
  imp_trans (Deriv.h1 (neg φ) (neg ψ)) (Deriv.h3 ψ φ)

/-- The derived rule of regularity: `□ᵢ` is monotone with respect to derivable
implications. -/
theorem box_mono (i : Agent) {φ ψ : Formula Atom Agent} (h : Γ ⊢ₘ[Ax] imp φ ψ) :
    Γ ⊢ₘ[Ax] imp (box i φ) (box i ψ) :=
  Deriv.mp (Deriv.k i φ ψ) (Deriv.nec i h)

/-- Under a boxed implication, `□ᵢ` distributes over modus ponens. -/
theorem box_mp (i : Agent) {φ ψ : Formula Atom Agent}
    (h₁ : Γ ⊢ₘ[Ax] box i (imp φ ψ)) (h₂ : Γ ⊢ₘ[Ax] box i φ) : Γ ⊢ₘ[Ax] box i ψ :=
  Deriv.mp (Deriv.mp (Deriv.k i φ ψ) h₁) h₂

/-! ## Local consequence -/

/-- A theorem holds under any list of hypotheses. -/
theorem impList_of_theorem (L : List (Formula Atom Agent)) {φ : Formula Atom Agent}
    (h : Γ ⊢ₘ[Ax] φ) : Γ ⊢ₘ[Ax] impList L φ := by
  induction L generalizing φ with
  | nil => exact h
  | cons χ L ih => exact ih (imp_weaken χ h)

/-- Modus ponens under a list of hypotheses. -/
theorem impList_mp (L : List (Formula Atom Agent)) {φ ψ : Formula Atom Agent}
    (h : Γ ⊢ₘ[Ax] impList L (imp φ ψ)) (h' : Γ ⊢ₘ[Ax] impList L φ) :
    Γ ⊢ₘ[Ax] impList L ψ := by
  induction L generalizing φ ψ with
  | nil => exact Deriv.mp h h'
  | cons χ L ih =>
      simp only [impList_cons] at h h' ⊢
      exact ih (ih (impList_of_theorem L (Deriv.h2 χ φ ψ)) h) h'

/-- A hypothesis is derivable from its list. -/
theorem impList_hyp (L : List (Formula Atom Agent)) {χ : Formula Atom Agent} (h : χ ∈ L) :
    Γ ⊢ₘ[Ax] impList L χ := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons a L ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact impList_of_theorem L (imp_self χ)
      · exact impList_mp L (impList_of_theorem L (Deriv.h1 χ a)) (ih h)

/-- Monotonicity in the hypothesis list, covering weakening, contraction, and
permutation. -/
theorem impList_mono {L L' : List (Formula Atom Agent)} (hsub : ∀ χ ∈ L, χ ∈ L')
    {φ : Formula Atom Agent} (h : Γ ⊢ₘ[Ax] impList L φ) : Γ ⊢ₘ[Ax] impList L' φ := by
  induction L generalizing φ with
  | nil => exact impList_of_theorem L' h
  | cons χ L ih =>
      simp only [impList_cons] at h
      exact impList_mp L' (ih (fun ψ hψ => hsub ψ (List.mem_cons_of_mem χ hψ)) h)
        (impList_hyp L' (hsub χ (List.mem_cons_self ..)))

/-- Theorems lift to local consequences, in applied form. -/
theorem impList_apply (L : List (Formula Atom Agent)) {φ ψ : Formula Atom Agent}
    (hthm : Γ ⊢ₘ[Ax] imp φ ψ) (h : Γ ⊢ₘ[Ax] impList L φ) : Γ ⊢ₘ[Ax] impList L ψ :=
  impList_mp L (impList_of_theorem L hthm) h

theorem impList_imp_trans (L : List (Formula Atom Agent)) {φ ψ γ : Formula Atom Agent}
    (h₁ : Γ ⊢ₘ[Ax] impList L (imp φ ψ)) (h₂ : Γ ⊢ₘ[Ax] impList L (imp ψ γ)) :
    Γ ⊢ₘ[Ax] impList L (imp φ γ) :=
  impList_mp L (impList_apply L (imp_comp φ ψ γ) h₂) h₁

/-! ## Negation -/

/-- Double negation elimination. -/
theorem dne (φ : Formula Atom Agent) : Γ ⊢ₘ[Ax] imp (neg (neg φ)) φ := by
  show Γ ⊢ₘ[Ax] impList [neg (neg φ)] φ
  have hhyp : Γ ⊢ₘ[Ax] impList [neg (neg φ)] (neg (neg φ)) := impList_hyp _ (List.mem_cons_self ..)
  have hexp := impList_apply _ (explosion (neg φ) (neg (neg (neg φ)))) hhyp
  exact impList_mp _ (impList_apply _ (Deriv.h3 φ (neg (neg φ))) hexp) hhyp

/-- Double negation introduction. -/
theorem dni (φ : Formula Atom Agent) : Γ ⊢ₘ[Ax] imp φ (neg (neg φ)) :=
  Deriv.mp (Deriv.h3 (neg (neg φ)) φ) (dne (neg φ))

/-- Contraposition. -/
theorem contrapos (φ ψ : Formula Atom Agent) :
    Γ ⊢ₘ[Ax] imp (imp φ ψ) (imp (neg ψ) (neg φ)) := by
  show Γ ⊢ₘ[Ax] impList [imp φ ψ] (imp (neg ψ) (neg φ))
  have hhyp : Γ ⊢ₘ[Ax] impList [imp φ ψ] (imp φ ψ) := impList_hyp _ (List.mem_cons_self ..)
  have h₁ := impList_imp_trans _ (impList_of_theorem _ (dne φ)) hhyp
  have h₂ := impList_imp_trans _ h₁ (impList_of_theorem _ (dni ψ))
  exact impList_apply _ (Deriv.h3 (neg φ) (neg ψ)) h₂

/-- `(φ → ¬φ) → ¬φ`. -/
theorem neg_of_imp_neg (φ : Formula Atom Agent) : Γ ⊢ₘ[Ax] imp (imp φ (neg φ)) (neg φ) := by
  show Γ ⊢ₘ[Ax] impList [imp φ (neg φ)] (neg φ)
  have hcore : Γ ⊢ₘ[Ax] impList [neg (neg φ), imp φ (neg φ)] (neg (imp φ φ)) := by
    have hnn : Γ ⊢ₘ[Ax] impList [neg (neg φ), imp φ (neg φ)] (neg (neg φ)) :=
      impList_hyp _ (List.mem_cons_self ..)
    have hφ := impList_apply _ (dne φ) hnn
    have himp : Γ ⊢ₘ[Ax] impList [neg (neg φ), imp φ (neg φ)] (imp φ (neg φ)) :=
      impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    exact impList_mp _ (impList_apply _ (explosion φ (neg (imp φ φ))) (impList_mp _ himp hφ)) hφ
  have h₂ : Γ ⊢ₘ[Ax] impList [imp φ (neg φ)] (imp (imp φ φ) (neg φ)) :=
    impList_apply _ (Deriv.h3 (neg φ) (imp φ φ)) hcore
  exact impList_mp _ h₂ (impList_of_theorem _ (imp_self φ))

/-- Reductio: `(φ → ψ) → ((φ → ¬ψ) → ¬φ)`. -/
theorem reductio (φ ψ : Formula Atom Agent) :
    Γ ⊢ₘ[Ax] imp (imp φ ψ) (imp (imp φ (neg ψ)) (neg φ)) := by
  show Γ ⊢ₘ[Ax] impList [imp φ (neg ψ), imp φ ψ] (neg φ)
  have h₁ : Γ ⊢ₘ[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp φ ψ) :=
    impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h₂ : Γ ⊢ₘ[Ax] impList [imp φ (neg ψ), imp φ ψ] (imp φ (neg ψ)) :=
    impList_hyp _ (List.mem_cons_self ..)
  have h₃ := impList_imp_trans _ h₁ (impList_of_theorem _ (dni ψ))
  have h₄ := impList_apply _ (contrapos φ (neg ψ)) h₂
  exact impList_apply _ (neg_of_imp_neg φ) (impList_imp_trans _ h₃ h₄)

/-- `φ → ((φ → ψ) → ψ)`. -/
theorem imp_app (φ ψ : Formula Atom Agent) : Γ ⊢ₘ[Ax] imp φ (imp (imp φ ψ) ψ) := by
  show Γ ⊢ₘ[Ax] impList [imp φ ψ, φ] ψ
  exact impList_mp _ (impList_hyp _ (List.mem_cons_self ..))
    (impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

/-! ## Modal lifting -/

/-- Necessitation under hypotheses, for agent `i`. -/
theorem impList_box (i : Agent) (L : List (Formula Atom Agent)) {φ : Formula Atom Agent}
    (h : Γ ⊢ₘ[Ax] impList L φ) : Γ ⊢ₘ[Ax] impList (L.map (box i)) (box i φ) := by
  induction L generalizing φ with
  | nil => exact Deriv.nec i h
  | cons χ L ih =>
      simp only [impList_cons, List.map_cons] at h ⊢
      exact impList_apply _ (Deriv.k i χ φ) (ih h)

end Deriv

/-! ## Soundness on classes of bounded frames -/

variable {World : Type u}

/-- A class of bounded frames with one relation per agent, on which validity
below is taken. -/
abbrev FrameClass (Agent : Type w) (World : Type u) := Universe World → Relations Agent World → Prop

/-- Global truth of a formula in one bounded multimodal model. -/
def GlobalTrue (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World)
    (φ : Formula Atom Agent) : Prop := ∀ w, W w → eval W R V w φ

/-- Validity on every model whose bounded frame lies in `C`, at every world
that its universe admits. -/
def ValidOnFrames (World : Type u) (C : FrameClass Agent World) (φ : Formula Atom Agent) : Prop :=
  ∀ (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World) (w : World),
    C W R → W w → eval W R V w φ

/-- A schema is sound for a class of bounded frames when each of its instances
is valid on that class. -/
def SchemaSoundOn (World : Type u) (C : FrameClass Agent World) (Ax : Schema Atom Agent) : Prop :=
  ∀ χ, Ax χ → ValidOnFrames World C χ

/-! Soundness is preserved by unions of schemata and by shrinking the frame
class. -/

theorem SchemaSoundOn.union {C : FrameClass Agent World} {S₁ S₂ : Schema Atom Agent}
    (h₁ : SchemaSoundOn World C S₁) (h₂ : SchemaSoundOn World C S₂) :
    SchemaSoundOn World C (S₁ ∪ S₂) := fun χ hχ => hχ.elim (h₁ χ) (h₂ χ)

theorem SchemaSoundOn.mono {C C' : FrameClass Agent World} (hC : ∀ W R, C' W R → C W R)
    {Ax : Schema Atom Agent} (h : SchemaSoundOn World C Ax) : SchemaSoundOn World C' Ax :=
  fun χ hχ W R V w hR hw => h χ hχ W R V w (hC W R hR) hw

/-- Soundness of the instances of an indexed schema for every agent, on the
intersection of the classes. -/
theorem SchemaSoundOn.all {S : Agent → Schema Atom Agent} {C : Agent → FrameClass Agent World}
    (h : ∀ i, SchemaSoundOn World (C i) (S i)) :
    SchemaSoundOn World (fun W R => ∀ i, C i W R) (Schema.all S) :=
  fun _ ⟨i, hχ⟩ W R V w hR hw => h i _ hχ W R V w (hR i) hw

/-- Soundness for global consequence over a class of bounded frames. -/
theorem soundness_on {C : FrameClass Agent World} {Ax : Schema Atom Agent}
    (hAx : SchemaSoundOn World C Ax) {Γ : Hyps Atom Agent} {φ : Formula Atom Agent}
    (h : Γ ⊢ₘ[Ax] φ) :
    ∀ (W : Universe World) (R : Relations Agent World) (V : Valuation Atom World),
      C W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ := by
  intro W R V hR hΓ
  induction h with
  | hyp hγ => exact hΓ _ hγ
  | ax hχ => exact fun w hw => hAx _ hχ W R V w hR hw
  | h1 φ ψ => intro w _ hφ _; exact hφ
  | h2 φ ψ γ => intro w _ h₁ h₂ hφ; exact h₁ hφ (h₂ hφ)
  | h3 φ ψ =>
      intro w _ h hψ
      exact Classical.byContradiction fun hφ => h hφ hψ
  | k i φ ψ => intro w _ hi hφ v hv hwv; exact hi v hv hwv (hφ v hv hwv)
  | mp _ _ ih₁ ih₂ => exact fun w hw => ih₁ w hw (ih₂ w hw)
  | nec i _ ih => exact fun w _ v hv _ => ih v hv

/-- Soundness for theorems: a formula derivable without hypotheses is valid on
the frame class. -/
theorem soundness_theorem_on {C : FrameClass Agent World} {Ax : Schema Atom Agent}
    (hAx : SchemaSoundOn World C Ax) {φ : Formula Atom Agent} (h : ⊢ₘ[Ax] φ) :
    ValidOnFrames World C φ :=
  fun W R V w hR hw => soundness_on hAx h W R V hR (fun _ hγ => False.elim hγ) w hw

/-- Contrapositive form: a formula that fails somewhere on the frame class is
not derivable. -/
theorem not_deriv_of_counterexample_on {C : FrameClass Agent World} {Ax : Schema Atom Agent}
    (hAx : SchemaSoundOn World C Ax) {φ : Formula Atom Agent} (W : Universe World)
    (R : Relations Agent World) (V : Valuation Atom World) (w : World) (hR : C W R) (hw : W w)
    (hfail : ¬ eval W R V w φ) : ¬ (⊢ₘ[Ax] φ) :=
  fun h => hfail (soundness_theorem_on hAx h W R V w hR hw)

/-! ### Soundness of the individual schemata, per agent -/

/-- T for agent `i` is valid on the frames whose relation for `i` is
reflexive. -/
theorem T_sound (i : Agent) :
    SchemaSoundOn World (fun _ R => Reflexive (R i)) (Schema.T (Atom := Atom) i) := by
  rintro χ ⟨φ, rfl⟩ W R V w hR hw hb
  exact hb w hw (hR w)

/-- B for agent `i` is valid on the frames whose relation for `i` is
symmetric. -/
theorem B_sound (i : Agent) :
    SchemaSoundOn World (fun _ R => Symmetric (R i)) (Schema.B (Atom := Atom) i) := by
  rintro χ ⟨φ, rfl⟩ W R V w hR hw hφ v hv hwv
  simp only [diamond, eval]
  intro hneg
  exact hneg w hw (hR hwv) hφ

/-- 4 for agent `i` is valid on the frames whose relation for `i` is
transitive. -/
theorem Four_sound (i : Agent) :
    SchemaSoundOn World (fun _ R => Transitive (R i)) (Schema.Four (Atom := Atom) i) := by
  rintro χ ⟨φ, rfl⟩ W R V w hR _ hb v _ hwv u hu hvu
  exact hb u hu (hR hwv hvu)

/-- 5 for agent `i` is valid on the frames whose relation for `i` is
Euclidean. -/
theorem Five_sound (i : Agent) :
    SchemaSoundOn World (fun _ R => Euclidean (R i)) (Schema.Five (Atom := Atom) i) := by
  rintro χ ⟨φ, rfl⟩ W R V w hR _ hd v _ hwv hb
  exact hd fun u hu hwu => hb u hu (hR hwv hwu)

/-- D for agent `i` is valid on the frames whose relation for `i` is serial
within the admitted worlds. -/
theorem D_sound (i : Agent) :
    SchemaSoundOn World (fun W R => SerialOn W (R i)) (Schema.D (Atom := Atom) i) := by
  rintro χ ⟨φ, rfl⟩ W R V w hR hw hb hbn
  obtain ⟨v, hv, hwv⟩ := hR w hw
  exact hbn v hv hwv (hb v hv hwv)

theorem Incl_sound (i j : Agent) :
    SchemaSoundOn World (fun _ R => ∀ x y, R j x y → R i x y) (Schema.Incl (Atom := Atom) i j) := by
  rintro χ ⟨φ, rfl⟩ W R V w hR _ hb v hv hwv
  exact hb v hv (hR w v hwv)

/-! ### Soundness of the logics -/

/-! Soundness of Kₙ, KTₙ and S4ₙ: all bounded frames, the frames all of whose
relations are reflexive, and the frames all of whose relations are reflexive and
transitive. -/

theorem Kn_sound : SchemaSoundOn World (fun _ _ => True) (Kn (Atom := Atom) (Agent := Agent)) :=
  fun _ h => False.elim h

theorem KTn_sound :
    SchemaSoundOn World (fun _ R => ∀ i, Reflexive (R i)) (KTn (Atom := Atom) (Agent := Agent)) :=
  SchemaSoundOn.all T_sound

theorem S4n_sound :
    SchemaSoundOn World (fun _ R => ∀ i, Reflexive (R i) ∧ Transitive (R i))
      (S4n (Atom := Atom) (Agent := Agent)) :=
  SchemaSoundOn.union ((SchemaSoundOn.all T_sound).mono fun _ _ h i => (h i).1)
    ((SchemaSoundOn.all Four_sound).mono fun _ _ h i => (h i).2)

/-- S5ₙ is sound for the frames all of whose relations are equivalences; the 5
instances are reached through `euclidean_of_symmetric_transitive`. -/
theorem S5n_sound :
    SchemaSoundOn World (fun _ R => ∀ i, Deep.Soundness.EquivalenceFrame (R i))
      (S5n (Atom := Atom) (Agent := Agent)) :=
  SchemaSoundOn.union ((SchemaSoundOn.all T_sound).mono fun _ _ h i => (h i).1)
    ((SchemaSoundOn.all Five_sound).mono fun _ _ h i =>
      Deep.Soundness.euclidean_of_symmetric_transitive (h i).2.1 (h i).2.2)

theorem KD45n_sound :
    SchemaSoundOn World (fun W R => ∀ i, SerialOn W (R i) ∧ Transitive (R i) ∧ Euclidean (R i))
      (KD45n (Atom := Atom) (Agent := Agent)) :=
  SchemaSoundOn.union
    (SchemaSoundOn.union ((SchemaSoundOn.all D_sound).mono fun _ _ h i => (h i).1)
      ((SchemaSoundOn.all Four_sound).mono fun _ _ h i => (h i).2.1))
    ((SchemaSoundOn.all Five_sound).mono fun _ _ h i => (h i).2.2)

theorem KIncl_sound (i j : Agent) :
    SchemaSoundOn World (fun _ R => ∀ x y, R j x y → R i x y) (KIncl (Atom := Atom) i j) :=
  Incl_sound i j

/-! ### Theorem-level corollaries -/

/-! The theorem-level corollaries of soundness, one per logic: each is one
application of `soundness_theorem_on` to the soundness of that logic, and gives
the soundness half of the corresponding `_iff` theorem of
`PML.Multi.Completeness`. -/

end PML.Multi
