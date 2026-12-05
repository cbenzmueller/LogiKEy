-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Calculus
import PML.Zorn

/-!
# Abstract consistency classes for propositional modal logic

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_abstract_consistency.thy`.

This module follows the model-existence method of Benzmüller, Brown, and
Kohlhase (BBK, Section 6), adapted to propositional modal logic in the style of
Fitting's consistency properties.

An *abstract consistency class* is a collection `C` of formula sets, closed
under subsets and of finite character, that satisfies the closure conditions of
Smullyan's uniform notation for the connectives `¬`, `→`, and `□`, is saturated
(BBK's `∇_sat`), and admits the instances of the chosen axiom schemata `Ax`.
The only reference to a proof calculus is through `Ax`: the schemata are
predicates on formulas, as in `PML.Calculus`.

The main result here is the Lindenbaum lemma: every member of such a class
extends to a *maximal* member.  Maximal members are the worlds of the canonical
model constructed in `PML.ModelExistence`.

**A formula set is a predicate, a class a predicate on predicates.**
`FormulaSet Atom` is an `abbrev` for `Formula Atom → Prop`, so it unfolds by
`rfl`, `S φ` *is* membership, and `C : FormulaSet Atom → Prop` needs nothing
further.  Inclusion is `Subset` of `PML.Zorn`, pointwise implication, and the
`⊆` of this module is that relation through the `HasSubset` instance declared
there, which Isabelle does not mirror: it writes `SubsetP` out at every use.
Finite character is stated over `List`:
`(∀ L, (∀ χ ∈ L, S χ) → C (ofList L)) → C S`.  That is not a preference but a
consequence of excluding Mathlib, which is where `Finset` and finiteness of a
set live; the Isabelle theory has them and states finite character over lists
all the same, so that the two `compact` conditions are the same condition.

**The Lindenbaum lemma runs on Zorn's lemma, proved in `PML.Zorn`.**
`lindenbaum₀` applies `zorn` of that module to the family of members of `C`
above the given set; the union of a nonempty chain of such members is one of
them by finite character, which is `Union_mem` below, and its one ingredient
from the Zorn layer is `list_subset_chain`.  Why the lemma is proved inside the
development, and why over an arbitrary carrier, is said in the header of
`PML.Zorn`; `PML.Multi.Completeness` reuses the same theorem at multimodal
formulas.

**The two classes are structures, the second `extends` the first.**  A
hypothesis `hC : IsACC₀ Ax C` is applied as `hC.subset`, `hC.compact`,
`hC.atom`, `hC.negneg`, `hC.imp`, `hC.negimp`, `hC.box` and `hC.ax`, and
`hC : IsACC Ax C` adds `hC.sat` and the coercion `hC.toIsACC₀`; most of the
unsubscripted `Maximal` lemmas and `IsACC.not_both` are re-exports along that
coercion, while `Maximal.complete` and `neg_of_not_mem` are where `hC.sat` is
used.  Isabelle uses two locales and locale import, whose assumptions carry
these same field names; its re-exports are the inherited facts and `lemmas`
aliases.  There the subscript `₀` is a trailing `0` —
`lindenbaum0`, `Maximal_negneg0` — and the namespaces `FormulaSet` and
`Maximal` are flattened into prefixes, so `insert` is `insertP` and
`Maximal.negneg₀` is `Maximal_negneg0`.  `BoxT`, Fitting's condition for the
schema T, is a `def` rather than a field on either side, so that a tableau
calculus can supply it separately; and the subscripted layer is what
`PML.Tableau` needs, the Lindenbaum lemma, the truth lemma and model existence
all holding without saturation.

**Reading the proofs.**  There is no `auto` and no `blast`: `IsACC₀.not_both`
is a structural induction whose four cases apply the matching closure condition
and then name the membership steps `mem_insert_self` and `mem_insert_of_mem`,
which the Isabelle proof leaves to automation.  A stage is unfolded by
`simp only [ext, h, ite_true]` once its branch is decided, `ext_mono` turns
`n ≤ m` into an addition by `omega`, and the four `@[simp]` membership lemmas
keep the pointwise encoding out of sight.  By the audit in `Check.lean`,
`lindenbaum` depends on `propext`, `Classical.choice` and `Quot.sound`.  The
imports are `PML.Calculus` and `PML.Zorn`, as the Isabelle theory's are.
-/

namespace PML.Deep.AbstractConsistency

universe u v w

open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus

variable {Atom : Type v}

/-! ## Sets of formulas -/

/-- A set of formulas, as a predicate. -/
abbrev FormulaSet (Atom : Type v) := Formula Atom → Prop

namespace FormulaSet

/-- Adjoining one formula. -/
def insert (S : FormulaSet Atom) (φ : Formula Atom) : FormulaSet Atom :=
  fun χ => χ = φ ∨ S χ

/-- The set of members of a list. -/
def ofList (L : List (Formula Atom)) : FormulaSet Atom := fun χ => χ ∈ L

/-- The singleton set. -/
def single (φ : Formula Atom) : FormulaSet Atom := fun χ => χ = φ

/-- The box projection `{φ | □φ ∈ S}`. -/
def boxProj (S : FormulaSet Atom) : FormulaSet Atom := fun χ => S (box χ)

@[simp] theorem mem_insert_iff {S : FormulaSet Atom} {φ χ : Formula Atom} :
    S.insert φ χ ↔ (χ = φ ∨ S χ) := Iff.rfl

theorem mem_insert_self (S : FormulaSet Atom) (φ : Formula Atom) : S.insert φ φ :=
  Or.inl rfl

theorem mem_insert_of_mem {S : FormulaSet Atom} {φ χ : Formula Atom} (h : S χ) :
    S.insert φ χ := Or.inr h

theorem subset_insert (S : FormulaSet Atom) (φ : Formula Atom) : S ⊆ S.insert φ :=
  fun _ h => Or.inr h

theorem insert_mono {S T : FormulaSet Atom} (h : S ⊆ T) (φ : Formula Atom) :
    S.insert φ ⊆ T.insert φ := by
  intro χ hχ
  rcases hχ with rfl | hχ
  · exact Or.inl rfl
  · exact Or.inr (h χ hχ)

@[simp] theorem mem_ofList_iff {L : List (Formula Atom)} {χ : Formula Atom} :
    ofList L χ ↔ χ ∈ L := Iff.rfl

@[simp] theorem mem_single_iff {φ χ : Formula Atom} : single φ χ ↔ χ = φ := Iff.rfl

@[simp] theorem mem_boxProj_iff {S : FormulaSet Atom} {χ : Formula Atom} :
    boxProj S χ ↔ S (box χ) := Iff.rfl

end FormulaSet

open FormulaSet

/-! ## Abstract consistency classes -/

/-- An abstract consistency class without saturation.  The conditions
`negneg`, `imp`, `negimp` are the propositional uniform-notation conditions,
`box` is the modal condition (Fitting's K condition), and `ax` makes the
chosen schemata available.  The Lindenbaum lemma, the truth lemma and model
existence need no more than this (`lindenbaum₀`, `truth_lemma₀`,
`model_existence₀`); saturation is exactly the cut rule, and a cut-free
calculus yields a class of this kind (`PML.Tableau`). -/
structure IsACC₀ (Ax : Schema Atom) (C : FormulaSet Atom → Prop) : Prop where
  /-- Closure under subsets. -/
  subset : ∀ {S T : FormulaSet Atom}, C S → T ⊆ S → C T
  /-- Finite character: a set all of whose finite subsets are in `C` is in `C`. -/
  compact : ∀ {S : FormulaSet Atom},
    (∀ L : List (Formula Atom), (∀ χ ∈ L, S χ) → C (ofList L)) → C S
  /-- No member contains an atom together with its negation. -/
  atom : ∀ {S : FormulaSet Atom} (a : Atom),
    C S → ¬ (S (Formula.atom a) ∧ S (Formula.neg (Formula.atom a)))
  /-- `¬¬φ ∈ S` allows adjoining `φ`. -/
  negneg : ∀ {S : FormulaSet Atom} {φ : Formula Atom},
    C S → S (Formula.neg (Formula.neg φ)) → C (S.insert φ)
  /-- `φ → ψ ∈ S` allows adjoining `¬φ` or adjoining `ψ`. -/
  imp : ∀ {S : FormulaSet Atom} {φ ψ : Formula Atom},
    C S → S (Formula.imp φ ψ) → C (S.insert (Formula.neg φ)) ∨ C (S.insert ψ)
  /-- `¬(φ → ψ) ∈ S` allows adjoining both `φ` and `¬ψ`. -/
  negimp : ∀ {S : FormulaSet Atom} {φ ψ : Formula Atom},
    C S → S (Formula.neg (Formula.imp φ ψ)) → C ((S.insert φ).insert (Formula.neg ψ))
  /-- `¬□φ ∈ S` allows passing to the box projection with `¬φ` adjoined. -/
  box : ∀ {S : FormulaSet Atom} {φ : Formula Atom},
    C S → S (Formula.neg (Formula.box φ)) → C ((boxProj S).insert (Formula.neg φ))
  /-- Instances of the chosen schemata can be adjoined. -/
  ax : ∀ {S : FormulaSet Atom} {φ : Formula Atom}, C S → Ax φ → C (S.insert φ)

/-- An abstract consistency class for the normal modal logic axiomatized by
the schemata `Ax`: an `IsACC₀` that is saturated (BBK's `∇_sat`). -/
structure IsACC (Ax : Schema Atom) (C : FormulaSet Atom → Prop) : Prop extends IsACC₀ Ax C where
  /-- Saturation: every formula or its negation can be adjoined. -/
  sat : ∀ {S : FormulaSet Atom} (φ : Formula Atom),
    C S → C (S.insert φ) ∨ C (S.insert (Formula.neg φ))

/-- Fitting's condition for the schema T: `□φ ∈ S` allows adjoining `φ`.  For
the consistent sets of the Hilbert calculus it follows from `ax` and modus
ponens; for a tableau calculus it is the T rule read backwards. -/
def BoxT (C : FormulaSet Atom → Prop) : Prop :=
  ∀ {S : FormulaSet Atom} {φ : Formula Atom}, C S → S (Formula.box φ) → C (S.insert φ)

/-- A condition for the schema 4, in the same shape: `□φ ∈ S` allows
adjoining `□□φ`.  For the consistent sets of the Hilbert calculus it follows
from `ax` and modus ponens; for a tableau calculus it is the 4 rule read
backwards.  The counterpart of `Box4`. -/
def Box4 (C : FormulaSet Atom → Prop) : Prop :=
  ∀ {S : FormulaSet Atom} {φ : Formula Atom},
    C S → S (Formula.box φ) → C (S.insert (Formula.box (Formula.box φ)))

variable {Ax : Schema Atom} {C : FormulaSet Atom → Prop}

/-- No member of an abstract consistency class contains a formula together
with its negation.  The atom condition lifts to all formulas by induction. -/
theorem IsACC₀.not_both (hC : IsACC₀ Ax C) :
    ∀ (φ : Formula Atom) {S : FormulaSet Atom}, C S → S φ → S (neg φ) → False := by
  intro φ
  induction φ with
  | atom a =>
      intro S hS h₁ h₂
      exact hC.atom a hS ⟨h₁, h₂⟩
  | neg φ ih =>
      intro S hS h₁ h₂
      have hS' := hC.negneg hS h₂
      exact ih hS' (mem_insert_self S φ) (mem_insert_of_mem h₁)
  | imp φ ψ ihφ ihψ =>
      intro S hS h₁ h₂
      have hS' := hC.negimp hS h₂
      have hmem : ((S.insert φ).insert (neg ψ)) (Formula.imp φ ψ) :=
        mem_insert_of_mem (mem_insert_of_mem h₁)
      rcases hC.imp hS' hmem with h | h
      · exact ihφ h (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self S φ)))
          (mem_insert_self _ _)
      · exact ihψ h (mem_insert_self _ _)
          (mem_insert_of_mem (mem_insert_self _ _))
  | box φ ih =>
      intro S hS h₁ h₂
      have hS' := hC.box hS h₂
      exact ih hS' (mem_insert_of_mem h₁) (mem_insert_self _ _)

/-- The same for a saturated class: `IsACC₀.not_both` along the `toIsACC₀`
projection. -/
theorem IsACC.not_both (hC : IsACC Ax C) :
    ∀ (φ : Formula Atom) {S : FormulaSet Atom}, C S → S φ → S (neg φ) → False :=
  hC.toIsACC₀.not_both

/-! ## Maximal members -/

/-- A member of `C` to which no formula can be added without leaving `C`. -/
def Maximal (C : FormulaSet Atom → Prop) (H : FormulaSet Atom) : Prop :=
  C H ∧ ∀ φ, C (H.insert φ) → H φ

namespace Maximal

variable {H : FormulaSet Atom}

/-! ### Without saturation -/

/-- The closure properties of maximal members that need no saturation: no
formula together with its negation, double negation, the two implication
conditions, the schemata, and modus ponens. -/
theorem not_both₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom}
    (h₁ : H φ) (h₂ : H (neg φ)) : False :=
  hC.not_both φ hH.1 h₁ h₂

theorem negneg₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom}
    (h : H (neg (neg φ))) : H φ :=
  hH.2 φ (hC.negneg hH.1 h)

theorem imp_elim₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ ψ : Formula Atom}
    (h : H (imp φ ψ)) : H (neg φ) ∨ H ψ := by
  rcases hC.imp hH.1 h with h' | h'
  · exact Or.inl (hH.2 _ h')
  · exact Or.inr (hH.2 _ h')

theorem negimp₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ ψ : Formula Atom}
    (h : H (neg (imp φ ψ))) : H φ ∧ H (neg ψ) := by
  have h' := hC.negimp hH.1 h
  have hφ : H φ := hH.2 φ (hC.subset h' (subset_insert _ _))
  have hψ : H (neg ψ) :=
    hH.2 _ (hC.subset h' (insert_mono (subset_insert H φ) _))
  exact ⟨hφ, hψ⟩

theorem ax₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom} (h : Ax φ) : H φ :=
  hH.2 φ (hC.ax hH.1 h)

theorem mp₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ ψ : Formula Atom}
    (himp : H (imp φ ψ)) (hφ : H φ) : H ψ := by
  rcases imp_elim₀ hC hH himp with h | h
  · exact False.elim (not_both₀ hC hH hφ h)
  · exact h

/-! ### With saturation -/

/-- Maximal members are complete. -/
theorem complete (hC : IsACC Ax C) (hH : Maximal C H) (φ : Formula Atom) :
    H φ ∨ H (neg φ) := by
  rcases hC.sat φ hH.1 with h | h
  · exact Or.inl (hH.2 φ h)
  · exact Or.inr (hH.2 _ h)

/-- Maximal members contain no formula together with its negation, and
non-membership of a formula is membership of its negation. -/
theorem not_both (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom}
    (h₁ : H φ) (h₂ : H (neg φ)) : False :=
  not_both₀ hC.toIsACC₀ hH h₁ h₂

theorem neg_of_not_mem (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom}
    (h : ¬ H φ) : H (neg φ) :=
  (complete hC hH φ).resolve_left h

theorem not_mem_of_neg (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom}
    (h : H (neg φ)) : ¬ H φ :=
  fun h' => not_both₀ hC hH h' h

/-- The saturated forms of the remaining closure properties: re-exports of the
subscripted lemmas along the `toIsACC₀` projection. -/
theorem negneg (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom}
    (h : H (neg (neg φ))) : H φ :=
  negneg₀ hC.toIsACC₀ hH h

theorem imp_elim (hC : IsACC Ax C) (hH : Maximal C H) {φ ψ : Formula Atom}
    (h : H (imp φ ψ)) : H (neg φ) ∨ H ψ :=
  imp_elim₀ hC.toIsACC₀ hH h

theorem negimp (hC : IsACC Ax C) (hH : Maximal C H) {φ ψ : Formula Atom}
    (h : H (neg (imp φ ψ))) : H φ ∧ H (neg ψ) :=
  negimp₀ hC.toIsACC₀ hH h

theorem ax (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom} (h : Ax φ) : H φ :=
  ax₀ hC.toIsACC₀ hH h

/-- Maximal members are closed under modus ponens. -/
theorem mp (hC : IsACC Ax C) (hH : Maximal C H) {φ ψ : Formula Atom}
    (himp : H (imp φ ψ)) (hφ : H φ) : H ψ :=
  mp₀ hC.toIsACC₀ hH himp hφ

end Maximal

/-! ## The Lindenbaum lemma -/

section Lindenbaum

variable {Ax : Schema Atom} {C : FormulaSet Atom → Prop} {S : FormulaSet Atom}

/-- Finite character makes the family of members of `C` above a fixed `S`
closed under unions of nonempty chains: a list of members of such a union lies
in a single member of the chain by `list_subset_chain`, and that member is in
`C`.  The counterpart of `UnionP_mem`. -/
theorem Union_mem (hC : IsACC₀ Ax C) {Ch : (Formula Atom → Prop) → Prop}
    (ch : Chain Ch) (ne : Ch T₀) (mem : ∀ T, Ch T → C T) : C (Union Ch) := by
  apply hC.compact
  intro L hL
  obtain ⟨T, hT, hTL⟩ := list_subset_chain ch ne L hL
  exact hC.subset (mem T hT) fun χ hχ => hTL χ hχ

/-- The Lindenbaum lemma without saturation: it uses only closure under
subsets and finite character.  The counterpart of `lindenbaum0`.  The maximal
member is the one `zorn` supplies, over the family of members of `C` above
`S`; no enumeration of the formulas is involved, so the atom type stays
arbitrary. -/
theorem lindenbaum₀ (hC : IsACC₀ Ax C) (hS : C S) :
    ∃ H, Maximal C H ∧ S ⊆ H := by
  obtain ⟨M, ⟨hM, hSM⟩, _, max⟩ :=
    zorn (A := fun T => C T ∧ S ⊆ T) (S₀ := S) ⟨hS, Subset.refl S⟩
      (by
        intro Ch T ch ne mem
        refine ⟨Union_mem hC ch ne fun T' hT' => (mem T' hT').1, ?_⟩
        exact Subset.trans (mem T ne).2 (subset_union ne))
  refine ⟨M, ⟨hM, fun φ hins => ?_⟩, hSM⟩
  have hSins : S ⊆ FormulaSet.insert M φ := Subset.trans hSM (subset_insert M φ)
  exact max (FormulaSet.insert M φ) ⟨hins, hSins⟩ (subset_insert M φ) φ
    (mem_insert_self M φ)

/-- The Lindenbaum lemma: every member of an abstract consistency class
extends to a maximal member.  The counterpart of `lindenbaum`. -/
theorem lindenbaum (hC : IsACC Ax C) (hS : C S) :
    ∃ H, Maximal C H ∧ S ⊆ H :=
  lindenbaum₀ hC.toIsACC₀ hS

end Lindenbaum

end PML.Deep.AbstractConsistency
