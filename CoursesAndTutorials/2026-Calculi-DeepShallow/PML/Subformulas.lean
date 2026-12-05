-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Deep

/-!
# Subformulas and finite lists

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_subformulas.thy`.

Three things are developed here: the subformula list of a formula, closure of a
list of formulas under subformulas, and the list of all sublists of a list
(with its length `2 ^ n`), which is how the filtration construction of
`PML.Filtration` represents the finiteness of the filtrated model.

**Finiteness is the existence of a list.**  A collection is finite here when
some list contains every one of its members, and the counting below is
`List.length` with the arithmetic of `Nat`: `length_powerList`, `length_filter_le_of_imp`,
`length_filter_lt`, and the bound `2 ^ S.length` of `finite_preds`.  Neither
`Finite` nor `Fintype` is available: both belong to Mathlib, which this
development does not depend on, so Lean core 4.35 leaves it no finite sets, no
cardinality and no powerset operator.  Representing a finite collection as a
list is therefore a consequence of excluding Mathlib and not of either
language; the Isabelle theory has the set library at hand and still states
these four facts with `List.length` and `nat`, in order to follow this module.
The sublist machinery itself is computable — `powerList` is a plain recursive
definition and `filter_mem_powerList` places a filter among its output — and it
is the subformula side, together with the enumeration inside `finite_preds`,
that is classical.

**The subformula list is duplicate-free** (`nodup_subformulas`), so its length
is the number of *distinct* subformulas and the bound
`2 ^ (subformulas φ).length` of `PML.Filtration` and `PML.FiniteModelProperty`
is the cardinality bound of the Isabelle development.  Duplicate-freeness is
`List.Nodup` of the core library, and the proofs need no more of it than
`List.nodup_nil` and `List.nodup_cons`; Isabelle must define its own `Nodup`,
the library's `distinct` being defined through `set`.  The list is built with
the insert-if-absent step `insertNew`, which has to be classical: over an
arbitrary atom type equality of formulas is not decidable, so the step needs
the law of excluded middle, and `insertNew`, `unionNew` and `subformulas` are
therefore `noncomputable` and declared under `open Classical in`.  In
Isabelle/HOL that distinction does not arise, membership being a Boolean term
and `if` the classical conditional, and the counterparts are ordinary
definitions.

**`SubClosed` is a structure**, and its four fields are the four closure
conditions.  A hypothesis `hS : SubClosed S` is applied as `hS.neg`,
`hS.imp_left`, `hS.imp_right` and `hS.box`, which are definitional projections,
so the structural inductions of `PML.Filtration` and `PML.GL` instantiate the
closure conditions where they need them without an intermediate lemma, and
`subClosed_subformulas` is the anonymous constructor
`⟨neg_mem, imp_mem_left, imp_mem_right, box_mem⟩`.  Its counterpart
`SubClosedP` is an `inductive` predicate: the constructor is free there too, as
the single introduction rule, and the case rule comes with the declaration, but
the four instantiated eliminations that the Isabelle proofs chain forward
through `[OF ...]` compositions are written out by hand.

**`finite_preds` enumerates a subtype.**  An element of `{T // P T}` is a
predicate together with the proof that it satisfies `P`, so `rintro ⟨T, hT⟩`
opens it, `Subtype.ext` reduces equality of two of them to equality of the
predicates, and the conclusion has to say nothing about the members of the
enumerating list beyond their type.  Isabelle has no subtype that may depend on
the parameter `P`, and states the theorem with the third conjunct
`∀ T.  MemL T L ⟶ P T`, which is exactly what is read off the type here.  The
proof is classical twice over: the partial function `g` decides
`P (fun a => a ∈ L)` in a dependent `if` under the `classical` tactic, and the
filter that produces the sublist of `S` tests `decide (T a)` through the
decidability instance that the tactic supplies.

**What a reader of the proofs needs.**  The six `mem_` lemmas are `@[simp]`,
and the proofs use them in both directions by name — `rw`, `.mp` and `.mpr`,
and `simp [mem_subformulas_self]` in the four immediate-subformula lemmas — so
the membership bookkeeping that the Isabelle proofs leave to `auto` and `blast`
is here a named rewrite followed by `rcases` on the disjunction it produces.
The arithmetic of the two filter lemmas is `omega`, where the Isabelle proofs
use `auto` with `le_imp_less_Suc`.  The only import is `PML.Deep`: list
membership is `List.Mem` of the core library, where the Isabelle theory imports
`PMLinHOL_poly_calculi` for its own `MemL`.

**Names and universes.**  The list material lives in the namespace `PML.Deep`
at an arbitrary element type `α : Type u`, the subformula material in
`PML.Deep.Formula` at the atom universe `v`; `finite_preds` is stated at
`Type u` and applied at `Type v` by `GL_fmp`, whose traces are predicates on
formulas, and by `fworld_finite` of `PML.Filtration`.  Isabelle has no namespaces for
constants, so `Formula` is flattened there and the suffix `P` is added wherever the flat
name would clash with the AFP entry or with the `PMLinHOL_deep_` chain: `subformulas`, `SubClosed`,
`mem_subformulas_self`, `subformulas_trans` and `subClosed_subformulas` are the
five names affected; everything else keeps the name it has here.
-/

namespace PML.Deep

universe u v

open PML

/-! ## Insertion and union without duplication -/

section InsertNew

variable {α : Type u}

open Classical in
/-- `insertNew a L` is `L` with `a` in front unless `a` is a member already.
Equality on `α` need not be decidable, so the step is classical. -/
noncomputable def insertNew (a : α) (L : List α) : List α := if a ∈ L then L else a :: L

theorem insertNew_of_mem {a : α} {L : List α} (h : a ∈ L) : insertNew a L = L := by
  simp only [insertNew, ite_eq_left h]
theorem insertNew_of_not_mem {a : α} {L : List α} (h : a ∉ L) : insertNew a L = a :: L := by
  simp only [insertNew, ite_eq_right h]

@[simp] theorem mem_insertNew {a b : α} {L : List α} :
    b ∈ insertNew a L ↔ b = a ∨ b ∈ L := by
  by_cases h : a ∈ L
  · rw [insertNew_of_mem h]
    exact ⟨Or.inr, fun hb => hb.elim (fun hb => hb ▸ h) id⟩
  · rw [insertNew_of_not_mem h]; exact List.mem_cons

theorem mem_insertNew_self {a : α} {L : List α} : a ∈ insertNew a L :=
  mem_insertNew.mpr (Or.inl rfl)

theorem nodup_insertNew {a : α} {L : List α} (h : L.Nodup) : (insertNew a L).Nodup := by
  by_cases ha : a ∈ L
  · rwa [insertNew_of_mem ha]
  · rw [insertNew_of_not_mem ha]; exact List.nodup_cons.mpr ⟨ha, h⟩

/-- The union of two lists without duplication: the members of `L₂`, preceded
by those members of `L₁` that are not there already. -/
noncomputable def unionNew : List α → List α → List α
  | [], L₂ => L₂
  | a :: L₁, L₂ => insertNew a (unionNew L₁ L₂)

@[simp] theorem mem_unionNew {a : α} {L₁ L₂ : List α} :
    a ∈ unionNew L₁ L₂ ↔ a ∈ L₁ ∨ a ∈ L₂ := by
  induction L₁ with
  | nil => simp [unionNew]
  | cons b L₁ ih => simp [unionNew, ih, List.mem_cons, or_assoc]

theorem nodup_unionNew {L₁ L₂ : List α} (h : L₂.Nodup) : (unionNew L₁ L₂).Nodup := by
  induction L₁ with
  | nil => exact h
  | cons a L₁ ih => exact nodup_insertNew ih

end InsertNew

namespace Formula

variable {Atom : Type v}

/-! ## The subformulas of a formula -/

/-- The subformulas of a formula, the formula itself first and without
repetitions. -/
noncomputable def subformulas : Formula Atom → List (Formula Atom)
  | atom a => [atom a]
  | neg φ => insertNew (neg φ) (subformulas φ)
  | imp φ ψ => insertNew (imp φ ψ) (unionNew (subformulas φ) (subformulas ψ))
  | box φ => insertNew (box φ) (subformulas φ)

/-- Membership in the subformula list, one lemma per constructor: the
subformulas of an atom are the atom itself. -/
@[simp] theorem mem_subformulas_atom {χ : Formula Atom} {a : Atom} :
    χ ∈ subformulas (atom a) ↔ χ = atom a := List.mem_singleton
@[simp] theorem mem_subformulas_neg {χ φ : Formula Atom} :
    χ ∈ subformulas (neg φ) ↔ χ = neg φ ∨ χ ∈ subformulas φ := mem_insertNew
@[simp] theorem mem_subformulas_imp {χ φ ψ : Formula Atom} :
    χ ∈ subformulas (imp φ ψ) ↔
      χ = imp φ ψ ∨ χ ∈ subformulas φ ∨ χ ∈ subformulas ψ := by
  simp only [subformulas, mem_insertNew, mem_unionNew]
@[simp] theorem mem_subformulas_box {χ φ : Formula Atom} :
    χ ∈ subformulas (box φ) ↔ χ = box φ ∨ χ ∈ subformulas φ := mem_insertNew

theorem mem_subformulas_self : ∀ φ : Formula Atom, φ ∈ subformulas φ
  | atom _ => List.mem_singleton_self _
  | neg _ => mem_insertNew_self
  | imp _ _ => mem_insertNew_self
  | box _ => mem_insertNew_self

/-- The subformula list has no duplicates, so its length is the number of
distinct subformulas. -/
theorem nodup_subformulas : ∀ φ : Formula Atom, (subformulas φ).Nodup
  | atom _ => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | neg φ => nodup_insertNew (nodup_subformulas φ)
  | imp _ ψ => nodup_insertNew (nodup_unionNew (nodup_subformulas ψ))
  | box φ => nodup_insertNew (nodup_subformulas φ)

/-- A subformula of a subformula is a subformula. -/
theorem subformulas_trans {φ ψ χ : Formula Atom} (h₁ : χ ∈ subformulas ψ)
    (h₂ : ψ ∈ subformulas φ) : χ ∈ subformulas φ := by
  induction φ with
  | atom a =>
      rw [mem_subformulas_atom] at h₂
      subst h₂; exact h₁
  | neg φ ih =>
      rcases mem_subformulas_neg.mp h₂ with rfl | h₂
      · exact h₁
      · exact mem_subformulas_neg.mpr (Or.inr (ih h₂))
  | imp φ θ ihφ ihθ =>
      rcases mem_subformulas_imp.mp h₂ with rfl | h₂ | h₂
      · exact h₁
      · exact mem_subformulas_imp.mpr (Or.inr (Or.inl (ihφ h₂)))
      · exact mem_subformulas_imp.mpr (Or.inr (Or.inr (ihθ h₂)))
  | box φ ih =>
      rcases mem_subformulas_box.mp h₂ with rfl | h₂
      · exact h₁
      · exact mem_subformulas_box.mpr (Or.inr (ih h₂))

/-! ## Closure under subformulas -/

/-- A list of formulas is closed under subformulas; the four fields are the
four closure conditions, one per connective.  As a `structure` this gives both
halves at once: the anonymous constructor `⟨_, _, _, _⟩` builds it, and each
field is a definitional projection, so `hS.box` is usable wherever the
hypothesis is, with no lemma and no name to maintain.  Isabelle has no single
idiom for both, which is what its parallel theory records. -/
structure SubClosed (S : List (Formula Atom)) : Prop where
  neg : ∀ {φ}, neg φ ∈ S → φ ∈ S
  imp_left : ∀ {φ ψ}, imp φ ψ ∈ S → φ ∈ S
  imp_right : ∀ {φ ψ}, imp φ ψ ∈ S → ψ ∈ S
  box : ∀ {φ}, box φ ∈ S → φ ∈ S

/-- The immediate subformulas of a member of a subformula list are members
too. -/
theorem neg_mem {φ ψ : Formula Atom} (h : neg ψ ∈ subformulas φ) : ψ ∈ subformulas φ :=
  subformulas_trans (by simp [mem_subformulas_self]) h
theorem imp_mem_left {φ ψ θ : Formula Atom} (h : imp ψ θ ∈ subformulas φ) :
    ψ ∈ subformulas φ :=
  subformulas_trans (by simp [mem_subformulas_self]) h
theorem imp_mem_right {φ ψ θ : Formula Atom} (h : imp ψ θ ∈ subformulas φ) :
    θ ∈ subformulas φ :=
  subformulas_trans (by simp [mem_subformulas_self]) h
theorem box_mem {φ ψ : Formula Atom} (h : box ψ ∈ subformulas φ) : ψ ∈ subformulas φ :=
  subformulas_trans (by simp [mem_subformulas_self]) h

/-- The subformulas of a formula are closed under subformulas. -/
theorem subClosed_subformulas (φ : Formula Atom) : SubClosed (subformulas φ) :=
  ⟨neg_mem, imp_mem_left, imp_mem_right, box_mem⟩

end Formula

/-! ## Finite types and sublists -/

/-- All sublists of a list, as a list. -/
def powerList {α : Type u} : List α → List (List α)
  | [] => [[]]
  | a :: L => (powerList L).map (a :: ·) ++ powerList L

/-- `powerList L` has `2 ^ n` members, where `n` is the length of `L`. -/
theorem length_powerList {α : Type u} (L : List α) : (powerList L).length = 2 ^ L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [powerList, ih, Nat.pow_succ, Nat.mul_two]

/-- Every filter of a list is one of its sublists. -/
theorem filter_mem_powerList {α : Type u} (p : α → Bool) (L : List α) :
    L.filter p ∈ powerList L := by
  induction L with
  | nil => simp [powerList]
  | cons a L ih =>
      by_cases h : p a
      · simp only [List.filter_cons, h, ite_true, powerList, List.mem_append, List.mem_map]
        exact Or.inl ⟨_, ih, rfl⟩
      · simp only [List.filter_cons, h, powerList, List.mem_append]
        exact Or.inr (by simpa using ih)

/-- A filter by a weaker predicate is at least as long. -/
theorem length_filter_le_of_imp {α : Type u} (L : List α) {p q : α → Bool}
    (hpq : ∀ a ∈ L, p a = true → q a = true) : (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
      have ih' := ih fun b hb => hpq b (List.mem_cons_of_mem _ hb)
      by_cases hp : p a = true
      · have hq := hpq a (List.mem_cons_self ..) hp
        simp [hp, hq, ih']
      · by_cases hq : q a = true
        · simp only [List.filter_cons, hp, hq]; simp; omega
        · simp only [List.filter_cons, hp, hq]; simpa using ih'

/-- A filter by a strictly weaker predicate is strictly longer. -/
theorem length_filter_lt {α : Type u} (L : List α) {p q : α → Bool}
    (hpq : ∀ a ∈ L, p a = true → q a = true) (hw : ∃ a ∈ L, q a = true ∧ p a = false) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => obtain ⟨a, ha, _⟩ := hw; cases ha
  | cons a L ih =>
      have hle := length_filter_le_of_imp L fun b hb => hpq b (List.mem_cons_of_mem _ hb)
      obtain ⟨b, hb, hqb, hpb⟩ := hw
      rcases List.mem_cons.mp hb with rfl | hb
      · simp only [List.filter_cons, hqb, hpb]; simp; omega
      · have ih' := ih (fun c hc => hpq c (List.mem_cons_of_mem _ hc)) ⟨b, hb, hqb, hpb⟩
        by_cases hp : p a = true
        · have hq := hpq a (List.mem_cons_self ..) hp
          simp [hp, hq, ih']
        · by_cases hq : q a = true
          · simp only [List.filter_cons, hp, hq]; simp; omega
          · simp only [List.filter_cons, hp, hq]; simpa using ih'

/-- A type of predicates that all hold only on members of a list `S` has at
most `2 ^ S.length` elements: such a predicate is the membership predicate of
one of the sublists of `S`, so `powerList S` filtered by `P` enumerates the
subtype. -/
theorem finite_preds {α : Type u} (S : List α) {P : (α → Prop) → Prop}
    (hP : ∀ T, P T → ∀ a, T a → a ∈ S) :
    ∃ L : List {T // P T}, (∀ T, T ∈ L) ∧ L.length ≤ 2 ^ S.length := by
  classical
  let g : List α → Option {T // P T} := fun L =>
    if h : P (fun a => a ∈ L) then some ⟨_, h⟩ else none
  refine ⟨(powerList S).filterMap g, ?_, ?_⟩
  · rintro ⟨T, hT⟩
    let L := S.filter fun a => decide (T a)
    have hL : (fun a => a ∈ L) = T := by
      funext a
      apply propext
      simp only [L, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨hP T hT a h, h⟩⟩
    refine List.mem_filterMap.mpr ⟨L, filter_mem_powerList _ S, ?_⟩
    have hex : P (fun a => a ∈ L) := hL ▸ hT
    simp only [g]
    split
    · exact congrArg some (Subtype.ext hL)
    · exact absurd hex ‹_›
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq (length_powerList S))

end PML.Deep
