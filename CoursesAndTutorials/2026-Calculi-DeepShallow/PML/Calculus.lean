-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Notation

/-!
# Hilbert-style proof calculi for the deep embedding

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi.thy`.

The deep embedding represents object-level formulas as data, so it can also
represent object-level *derivations*.  This module adds a family of
Hilbert-style calculi for the normal modal logics K, KT, KB, K4, KTB, KB4, S4,
and S5.

All calculi share the propositional Hilbert axioms H1–H3 and the distribution
axiom K, together with the rules modus ponens and necessitation, exactly as in
`PMLinHOL_deep_tests.thy`.  A particular logic is obtained by choosing a set
of additional axiom schemata.

A collection of formulas is a *predicate* on formulas throughout: `Schema` and
`Hyps` are both abbreviations of `Formula Atom → Prop`, and so is the
`FormulaSet` of `PML.AbstractConsistency`.  An axiom schema *is* the collection
of its instances, and to be an instance of it is a property of a formula, so
the schema and that property are one and the same datum; membership is then
application, `Ax χ` and `Γ χ`, and inclusion is pointwise implication,
`∀ χ, Ax χ → Ax' χ`, which is how the monotonicity theorems below take their
hypotheses.  Finite collections are *lists*: the hypothesis lists of local
consequence in `PML.HilbertLemmas`, and the lists over which the
finite-character condition of an abstract consistency class quantifies.

**There is no set library here to prefer that encoding to.**  The project
depends on nothing outside the Lean core library — `lake-manifest.json` lists
no packages — and core Lean 4.35 has no `Set` type, no `Finite` or
`Fintype` class, and no cardinal arithmetic: that is all Mathlib's, left out so
that the development stays self-contained.  What it does supply is what the
encoding asks for: `Prop`-valued functions for collections, `List` for the
finite ones, and the `χ ∈ L` of `List.Mem` with the lemmas this and the later
modules use — `List.not_mem_nil`, `List.mem_cons`, `List.mem_cons_self`,
`List.mem_cons_of_mem`, `List.mem_append`, `List.mem_map`, and
`List.mem_filter`.  The parallel theory has the set library in scope and
declines it, defining its own `MemL`; that constant and its six lemmas pair
with nothing here, core Lean having them already.

`Schema` and `Hyps` are `abbrev`s rather than `def`s, hence reducible:
`Formula Atom → Prop` is accepted wherever one of them is expected, and a
`Hyps Atom` may be handed to a function asking for a `Schema Atom`, which is
how `PML.Completeness` comes to write `Ax ∪ Γ` for the logic extended by its
global hypotheses.  Isabelle's `type_synonym`s are transparent in the same way.
One universe variable carries the polymorphism: `universe v` is declared
and `variable {Atom : Type v}` fixes the parameter, so
`Formula Atom`, `Schema Atom` and `Hyps Atom` all live in `Type v`.  No world
type occurs here, the calculus being pure syntax, which is why `PML.Soundness`
needs two universe variables where this module needs one.

**The union of schemata is a type-class instance.**  Declared as
`instance : Union (Schema Atom)`, it makes the `∪` of the logics below the core
notation, resolved by instance search, and `@[simp] Schema.union_def` puts the
unfolding into the default `simp` set; Isabelle's `∪` belongs to the set
library, so the parallel theory defines `SchemaUnion` with a lattice-join
notation of its own.

**The turnstile is syntax, not a constant.**  Both notations are declared in a
namespace of their own, `PML.DeepModal`, and are `scoped`, so a module that
wants them asks by `open scoped PML.DeepModal`.  Being syntax, `⊢[Ax] φ`
expands to `Deriv Ax Hyps.none φ` with no constant in between, so Isabelle's
abbreviation `ThmP` has nothing to pair with; and `Γ ⊢[Ax] φ` may put the
hypotheses first although `Deriv` takes them second, where an Isabelle mixfix
template consumes the arguments of its constant in order and the parallel
theory must introduce `DerivFromP` with the first two exchanged.

**Names.**  Both differences from the Isabelle names follow from Lean having
namespaces where the Isabelle chain has one flat space of constants.  The five
schemata and their `intro` lemmas live in the namespace `Schema`, and
`Hyps.none` in `Hyps`; there they are flattened, `Schema.T.intro` becoming
`SchemaT_intro`, the first dot vanishing and the second becoming an underscore.  And nothing here
carries a disambiguating suffix: `Deriv` and the nine logics are qualified by
`PML.Deep.Calculus`, whereas the Isabelle names must stand beside those of the
AFP entry `FaithfulPMLinHOL` in one scope, which is what the `P` of `DerivP`
and `KP` to `KTB4P` and the superscript on its turnstile and its join are for.

**Reading the proofs.**  `Deriv` is an `inductive ... : Prop` whose eight
constructors are the rules above, so a derivation is a term and the derived
rules below are assembled from them rather than searched for.  The theorems
that transform a whole derivation, `Deriv.mono` and `Deriv.weaken_axioms` here
and `deriv_iff_deriv_union` in `PML.Completeness`, go by `induction h with`
over those eight cases, named after the constructors.  The inclusions between
the logics are shorter still: `K` unfolds to `Schema.none`, which is
`fun _ => False`, so `K_sub` eliminates its hypothesis by `False.elim`, and the
other ten are `Or.inl` and `Or.inr` on the unfolded union, where Isabelle needs
the simplification rules `SchemaNone_apply` and `HypsNone_apply` that pair with
nothing here.

Derivations may use global hypotheses `Γ`.  Because necessitation applies to
every derived formula, hypotheses are *global* assumptions: `Γ ⊢ φ` means that
`φ` follows from the assumption that every member of `Γ` holds everywhere.
This is the reading under which the Hilbert calculus is sound for global
consequence, and under which the classical deduction theorem fails
(see `PML.Tests.Calculus`).

Neither the shallow embeddings nor the Isabelle/HOL source theories can
express these calculi, because they have no formula objects to derive.
-/

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula

variable {Atom : Type v}

/-! ## Schemata and hypotheses -/

/-- An axiom schema, represented by the predicate that recognizes its
instances. -/
abbrev Schema (Atom : Type v) := Formula Atom → Prop

/-- Global hypotheses of a derivation. -/
abbrev Hyps (Atom : Type v) := Formula Atom → Prop

/-- The union of two schemata admits the instances of either. -/
instance : Union (Schema Atom) := ⟨fun S₁ S₂ χ => S₁ χ ∨ S₂ χ⟩

@[simp] theorem Schema.union_def (S₁ S₂ : Schema Atom) (χ : Formula Atom) :
    (S₁ ∪ S₂) χ ↔ (S₁ χ ∨ S₂ χ) := Iff.rfl

/-- Inclusion of lists of formulas survives adjoining one formula to both: the
one fact about lists that the development needs beyond the `List.mem_*` lemmas
of the core.  `PML.Tableau` uses it on branches. -/
theorem cons_sub {Γ Δ : List (Formula Atom)} (h : ∀ χ ∈ Γ, χ ∈ Δ) (a : Formula Atom) :
    ∀ χ ∈ a :: Γ, χ ∈ a :: Δ := by
  intro χ hχ
  rcases List.mem_cons.mp hχ with rfl | hχ
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (h χ hχ)

namespace Schema

/-- The empty schema: no additional axioms. -/
def none : Schema Atom := fun _ => False

/-- The T schema `□φ → φ`. -/
def T : Schema Atom := fun χ => ∃ φ, χ = imp (box φ) φ

/-- The B schema `φ → □◇φ`. -/
def B : Schema Atom := fun χ => ∃ φ, χ = imp φ (box (diamond φ))

/-- The 4 schema `□φ → □□φ`. -/
def Four : Schema Atom := fun χ => ∃ φ, χ = imp (box φ) (box (box φ))

/-- The 5 schema `◇φ → □◇φ`. -/
def Five : Schema Atom := fun χ => ∃ φ, χ = imp (diamond φ) (box (diamond φ))

theorem T.intro (φ : Formula Atom) : T (imp (box φ) φ) := ⟨φ, rfl⟩
theorem B.intro (φ : Formula Atom) : B (imp φ (box (diamond φ))) := ⟨φ, rfl⟩
theorem Four.intro (φ : Formula Atom) : Four (imp (box φ) (box (box φ))) :=
  ⟨φ, rfl⟩
theorem Five.intro (φ : Formula Atom) :
    Five (imp (diamond φ) (box (diamond φ))) := ⟨φ, rfl⟩

end Schema

/-- No hypotheses. -/
def Hyps.none : Hyps Atom := fun _ => False

/-! ## Derivability -/

/-- Hilbert-style derivability of a formula from the global hypotheses `Γ` in
the normal modal logic axiomatized by the schemata `Ax`. -/
inductive Deriv (Ax : Schema Atom) (Γ : Hyps Atom) : Formula Atom → Prop
  /-- A global hypothesis. -/
  | hyp {φ : Formula Atom} : Γ φ → Deriv Ax Γ φ
  /-- An instance of one of the chosen schemata. -/
  | ax {φ : Formula Atom} : Ax φ → Deriv Ax Γ φ
  /-- Hilbert axiom H1: `φ → (ψ → φ)`. -/
  | h1 (φ ψ : Formula Atom) : Deriv Ax Γ (imp φ (imp ψ φ))
  /-- Hilbert axiom H2: `(φ → (ψ → γ)) → ((φ → ψ) → (φ → γ))`. -/
  | h2 (φ ψ γ : Formula Atom) :
      Deriv Ax Γ (imp (imp φ (imp ψ γ)) (imp (imp φ ψ) (imp φ γ)))
  /-- Hilbert axiom H3: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | h3 (φ ψ : Formula Atom) : Deriv Ax Γ (imp (imp (neg φ) (neg ψ)) (imp ψ φ))
  /-- The distribution axiom K: `□(φ → ψ) → (□φ → □ψ)`. -/
  | k (φ ψ : Formula Atom) :
      Deriv Ax Γ (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  /-- Modus ponens. -/
  | mp {φ ψ : Formula Atom} : Deriv Ax Γ (imp φ ψ) → Deriv Ax Γ φ → Deriv Ax Γ ψ
  /-- Necessitation. -/
  | nec {φ : Formula Atom} : Deriv Ax Γ φ → Deriv Ax Γ (box φ)

end PML.Deep.Calculus

namespace PML.DeepModal

/-- `Γ ⊢[Ax] φ`: `φ` is derivable from the global hypotheses `Γ` in the logic
axiomatized by `Ax`. -/
scoped notation:25 Γ " ⊢[" Ax "] " φ:26 => PML.Deep.Calculus.Deriv Ax Γ φ

/-- `⊢[Ax] φ`: `φ` is a theorem of the logic axiomatized by `Ax`. -/
scoped notation:25 "⊢[" Ax "] " φ:26 =>
  PML.Deep.Calculus.Deriv Ax PML.Deep.Calculus.Hyps.none φ

end PML.DeepModal

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## The logics of the modal cube -/

/-- The minimal normal modal logic K. -/
def K : Schema Atom := Schema.none
/-- KT, also called M: K with the T schema. -/
def KT : Schema Atom := Schema.T
/-- KB: K with the B schema. -/
def KB : Schema Atom := Schema.B
/-- K4: K with the 4 schema. -/
def K4 : Schema Atom := Schema.Four
/-- KTB, also called B: K with the T and B schemata. -/
def KTB : Schema Atom := Schema.T ∪ Schema.B
/-- KB4: K with the B and 4 schemata.  This is the logic that the definitions
named `S4d`, `S4s`, and `S4m` in `PMLinHOL_joint_tests.thy` actually
axiomatize; see `PML.Tests.Joint.SourceS4Typo`. -/
def KB4 : Schema Atom := Schema.B ∪ Schema.Four
/-- Standard S4: K with the T and 4 schemata. -/
def S4 : Schema Atom := Schema.T ∪ Schema.Four
/-- S5 in its standard presentation: K with the T and 5 schemata. -/
def S5 : Schema Atom := Schema.T ∪ Schema.Five
/-- S5 in its alternative presentation: K with the T, B, and 4 schemata. -/
def KTB4 : Schema Atom := Schema.T ∪ Schema.B ∪ Schema.Four

/-! ## Structural properties and derived rules -/

namespace Deriv

variable {Ax Ax' : Schema Atom} {Γ Γ' : Hyps Atom}

/-- Derivations are monotone in the schemata and in the hypotheses. -/
theorem mono (hAx : ∀ χ, Ax χ → Ax' χ) (hΓ : ∀ χ, Γ χ → Γ' χ)
    {φ : Formula Atom} (h : Γ ⊢[Ax] φ) : Γ' ⊢[Ax'] φ := by
  induction h with
  | hyp hφ => exact Deriv.hyp (hΓ _ hφ)
  | ax hφ => exact Deriv.ax (hAx _ hφ)
  | h1 φ ψ => exact Deriv.h1 φ ψ
  | h2 φ ψ γ => exact Deriv.h2 φ ψ γ
  | h3 φ ψ => exact Deriv.h3 φ ψ
  | k φ ψ => exact Deriv.k φ ψ
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec ih

/-- Weakening of the logic: every theorem of a weaker logic is a theorem of a
stronger one. -/
theorem weaken_logic (hAx : ∀ χ, Ax χ → Ax' χ) {φ : Formula Atom}
    (h : Γ ⊢[Ax] φ) : Γ ⊢[Ax'] φ :=
  mono hAx (fun _ hχ => hχ) h

/-- If every axiom of `Ax` is derivable in `Ax'` from `Γ`, then every
derivation in `Ax` from `Γ` transfers to `Ax'`.  `weaken_logic` is the special
case in which the axioms of `Ax` are axioms of `Ax'`. -/
theorem weaken_axioms (hAx : ∀ χ, Ax χ → Γ ⊢[Ax'] χ) {φ : Formula Atom}
    (h : Γ ⊢[Ax] φ) : Γ ⊢[Ax'] φ := by
  induction h with
  | hyp hφ => exact Deriv.hyp hφ
  | ax hφ => exact hAx _ hφ
  | h1 φ ψ => exact Deriv.h1 φ ψ
  | h2 φ ψ γ => exact Deriv.h2 φ ψ γ
  | h3 φ ψ => exact Deriv.h3 φ ψ
  | k φ ψ => exact Deriv.k φ ψ
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec ih

/-- Weakening of the hypotheses. -/
theorem weaken_hyps (hΓ : ∀ χ, Γ χ → Γ' χ) {φ : Formula Atom}
    (h : Γ ⊢[Ax] φ) : Γ' ⊢[Ax] φ :=
  mono (fun _ hχ => hχ) hΓ h

/-- Theorems remain derivable under any hypotheses. -/
theorem of_theorem {φ : Formula Atom} (h : ⊢[Ax] φ) : Γ ⊢[Ax] φ :=
  weaken_hyps (fun _ hχ => False.elim hχ) h

/-- The identity law `φ → φ`, derived from H1, H2, and modus ponens as in the
source theory `PMLinHOL_deep_tests.thy`. -/
theorem imp_self (φ : Formula Atom) : Γ ⊢[Ax] imp φ φ := by
  have h₁ : Γ ⊢[Ax] imp φ (imp (imp φ φ) φ) := Deriv.h1 φ (imp φ φ)
  have h₂ : Γ ⊢[Ax] imp (imp φ (imp (imp φ φ) φ))
      (imp (imp φ (imp φ φ)) (imp φ φ)) := Deriv.h2 φ (imp φ φ) φ
  exact Deriv.mp (Deriv.mp h₂ h₁) (Deriv.h1 φ φ)

/-- Hypothetical syllogism: implication is transitive. -/
theorem imp_trans {φ ψ γ : Formula Atom}
    (h₁ : Γ ⊢[Ax] imp φ ψ) (h₂ : Γ ⊢[Ax] imp ψ γ) : Γ ⊢[Ax] imp φ γ := by
  have h₃ : Γ ⊢[Ax] imp φ (imp ψ γ) := Deriv.mp (Deriv.h1 _ _) h₂
  exact Deriv.mp (Deriv.mp (Deriv.h2 φ ψ γ) h₃) h₁

/-- The derived rule of regularity: `□` is monotone with respect to derivable
implications. -/
theorem box_mono {φ ψ : Formula Atom} (h : Γ ⊢[Ax] imp φ ψ) :
    Γ ⊢[Ax] imp (box φ) (box ψ) :=
  Deriv.mp (Deriv.k φ ψ) (Deriv.nec h)

/-- Under a boxed implication, `□` distributes over modus ponens. -/
theorem box_mp {φ ψ : Formula Atom}
    (h₁ : Γ ⊢[Ax] box (imp φ ψ)) (h₂ : Γ ⊢[Ax] box φ) : Γ ⊢[Ax] box ψ :=
  Deriv.mp (Deriv.mp (Deriv.k φ ψ) h₁) h₂

end Deriv

/-! ## Inclusions between the logics -/

theorem K_sub (Ax : Schema Atom) : ∀ χ, K χ → Ax χ := fun _ h => False.elim h

theorem KT_sub_S4 : ∀ χ : Formula Atom, KT χ → S4 χ := fun _ h => Or.inl h
theorem K4_sub_S4 : ∀ χ : Formula Atom, K4 χ → S4 χ := fun _ h => Or.inr h
theorem KT_sub_S5 : ∀ χ : Formula Atom, KT χ → S5 χ := fun _ h => Or.inl h
theorem KT_sub_KTB : ∀ χ : Formula Atom, KT χ → KTB χ := fun _ h => Or.inl h
theorem KB_sub_KTB : ∀ χ : Formula Atom, KB χ → KTB χ := fun _ h => Or.inr h
theorem KB_sub_KB4 : ∀ χ : Formula Atom, KB χ → KB4 χ := fun _ h => Or.inl h
theorem K4_sub_KB4 : ∀ χ : Formula Atom, K4 χ → KB4 χ := fun _ h => Or.inr h
theorem S4_sub_KTB4 : ∀ χ : Formula Atom, S4 χ → KTB4 χ := fun _ h =>
  h.elim (fun hT => Or.inl (Or.inl hT)) (fun h4 => Or.inr h4)
theorem KTB_sub_KTB4 : ∀ χ : Formula Atom, KTB χ → KTB4 χ := fun _ h => Or.inl h
theorem KB4_sub_KTB4 : ∀ χ : Formula Atom, KB4 χ → KTB4 χ := fun _ h =>
  h.elim (fun hB => Or.inl (Or.inr hB)) (fun h4 => Or.inr h4)

/-! ## Sample theorems of the individual logics -/

namespace Examples

variable {Γ : Hyps Atom}

/-- `□□φ → φ` is a theorem of KT. -/
theorem KT_box_box_imp (φ : Formula Atom) : Γ ⊢[KT] imp (box (box φ)) φ :=
  Deriv.imp_trans (Deriv.ax (Schema.T.intro (box φ))) (Deriv.ax (Schema.T.intro φ))

/-- `□φ → □□□φ` is a theorem of K4. -/
theorem K4_box_imp_box3 (φ : Formula Atom) :
    Γ ⊢[K4] imp (box φ) (box (box (box φ))) :=
  Deriv.imp_trans (Deriv.ax (Schema.Four.intro φ))
    (Deriv.box_mono (Deriv.ax (Schema.Four.intro φ)))

/-- `□φ → □□φ` is a theorem of S4, obtained from K4 by weakening. -/
theorem S4_four (φ : Formula Atom) : Γ ⊢[S4] imp (box φ) (box (box φ)) :=
  Deriv.weaken_logic K4_sub_S4 (Deriv.ax (Schema.Four.intro φ))

/-- `□□φ → φ` is a theorem of S5, obtained from KT by weakening. -/
theorem S5_box_box_imp (φ : Formula Atom) : Γ ⊢[S5] imp (box (box φ)) φ :=
  Deriv.weaken_logic KT_sub_S5 (KT_box_box_imp φ)

/-- `□(φ → φ)` is a theorem of K. -/
theorem K_box_imp_self (φ : Formula Atom) : Γ ⊢[K] box (imp φ φ) :=
  Deriv.nec (Deriv.imp_self φ)

/-- Necessitation applies to global hypotheses: from `φ` as a global
assumption one derives `□φ`. -/
theorem hyp_box (φ : Formula Atom) : (fun χ => χ = φ) ⊢[K] box φ :=
  Deriv.nec (Deriv.hyp rfl)

end Examples

end PML.Deep.Calculus
