-- Christoph Benzmüller and Luca Pasetto, 2026
/-!
# Zorn's lemma for predicates

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_zorn.thy`.

This module holds the carrier-generic layer on which the Lindenbaum lemmas of
the development rest: the inclusion order of predicates on an arbitrary type
`β`, chains and their unions, and Zorn's lemma in the form in which the
Lindenbaum lemma uses it, proved by a Bourbaki–Witt argument.  It is imported
by `PML.AbstractConsistency`, whose Lindenbaum lemma applies it at
`β := Formula Atom`, and used again by `PML.Multi.Completeness` at
`β := Multi.Formula Atom Agent`.

**Why it is proved here.**  Mathlib, and with it `zorn_subset`, is not
available, so Zorn's lemma is proved internally over the inclusion order of
predicates — the same construction as the Isabelle theory's `zornP`,
declaration for declaration: `Subset`, `Chain`, `Union`, `list_subset_chain`,
`Infl`, the inductive tower `Reach`, `Normal` and `zorn`.  Nothing in Lean's
logic stands in the way: predicates form a complete lattice with suprema given
pointwise, the tower is accepted as an inductive predicate over predicates
whose third rule takes the supremum of a chain of its own members, and
`Classical.choice` stands in for Hilbert choice, which is the one library step
the argument takes.  The construction is reproduced rather than the formulas
being decided one at a time along an enumeration, which is what buys the
arbitrary atom type of every completeness theorem downstream.

**Why the carrier is arbitrary.**  The Bourbaki–Witt argument never inspects
the predicates it orders: it uses only pointwise inclusion, unions of chains
and choice.  So the whole layer is stated over a type variable `β`, and the
multimodal Lindenbaum lemma reuses the one theorem `zorn` instead of repeating
the argument, exactly as Isabelle's `zornN` is an abbreviation for `zornP`.
Only `list_subset_chain` mentions anything else, and that is list membership,
which is generic as well.

**Names and namespace.**  The declarations live in the namespace
`PML.Deep.AbstractConsistency`, where `PML.Multi.Completeness` and the audit in
`Check.lean` address them as `Deep.AbstractConsistency.zorn` and so on; the
module boundary is no namespace boundary.  Isabelle writes `SubsetP`, `ChainP`,
`UnionP`, `InflP`, `ReachP`, `NormalP` and `zornP`, and the three rules of
`Reach` are its `reach_base`, `reach_step` and `reach_lim`.  The `⊆` of this
module and of `PML.AbstractConsistency` is `Subset` through the `HasSubset`
instance declared with it, which Isabelle does not mirror: it writes `SubsetP`
out at every use.  The module imports nothing of the development, `List.Mem`
being in the core, where the parallel theory imports `PMLinHOL_poly_calculi`
for its list membership `MemL`.
-/

namespace PML.Deep.AbstractConsistency

universe w

/-! ## Inclusion of predicates -/

/-- Set inclusion, which is pointwise implication; the `⊆` notation below is
its `HasSubset` instance.  The carrier is arbitrary, exactly as Isabelle's
`SubsetP` is: the instance at `Formula Atom` is the one `PML.AbstractConsistency`
uses, and the one at `Multi.Formula Atom Agent` is what `PML.Multi.Completeness`
uses. -/
def Subset {β : Type w} (S T : β → Prop) : Prop := ∀ χ, S χ → T χ

instance {β : Type w} : HasSubset (β → Prop) := ⟨Subset⟩

theorem Subset.refl {β : Type w} (S : β → Prop) : S ⊆ S := fun _ h => h

theorem Subset.trans {β : Type w} {S T U : β → Prop} (h₁ : S ⊆ T) (h₂ : T ⊆ U) : S ⊆ U :=
  fun χ h => h₂ χ (h₁ χ h)

/-- Inclusion both ways is equality, by function and propositional
extensionality.  The counterpart of `SubsetP_antisym`. -/
theorem Subset.antisym {β : Type w} {S T : β → Prop} (h₁ : S ⊆ T) (h₂ : T ⊆ S) : S = T :=
  funext fun χ => propext ⟨fun h => h₁ χ h, fun h => h₂ χ h⟩

/-- The counterpart of `SubsetP_D`. -/
theorem Subset.D {β : Type w} {S T : β → Prop} (h : S ⊆ T) {χ : β} (hχ : S χ) : T χ :=
  h χ hχ

/-! ## Chains of predicates -/

/-- A chain for the inclusion order of predicates on an arbitrary type.  The
union below is the pointwise disjunction, so no vocabulary of a set library is
involved.  As with `Subset`, the carrier `β` is arbitrary: the instance
`β := Formula Atom` is the one the Lindenbaum lemma of `PML.AbstractConsistency`
uses, and `β := Multi.Formula Atom Agent` the one `PML.Multi.Completeness` uses.
The counterpart of `ChainP`. -/
def Chain {β : Type w} (Ch : (β → Prop) → Prop) : Prop :=
  ∀ S T, Ch S → Ch T → S ⊆ T ∨ T ⊆ S

/-- The union of a collection of predicates, pointwise.  The counterpart of
`UnionP`. -/
def Union {β : Type w} (Ch : (β → Prop) → Prop) : β → Prop :=
  fun χ => ∃ S, Ch S ∧ S χ

@[simp] theorem union_apply {β : Type w} {Ch : (β → Prop) → Prop} {χ : β} :
    Union Ch χ ↔ ∃ S, Ch S ∧ S χ := Iff.rfl

/-- The counterpart of `SubsetP_UnionP`. -/
theorem subset_union {β : Type w} {Ch : (β → Prop) → Prop} {S : β → Prop}
    (h : Ch S) : S ⊆ Union Ch :=
  fun _ hχ => ⟨S, h, hχ⟩

/-- The counterpart of `UnionP_least`. -/
theorem union_least {β : Type w} {Ch : (β → Prop) → Prop} {T : β → Prop}
    (h : ∀ S, Ch S → S ⊆ T) : Union Ch ⊆ T :=
  fun _ ⟨S, hS, hχ⟩ => h S hS _ hχ

/-- A list of members of the union of a nonempty chain lies in a single member
of the chain.  This is the only property of the union of a chain that finite
character needs, and it is an induction on the list.  Its only vocabulary
beyond the chain operations is list membership, so it is stated over the same
arbitrary carrier.  The counterpart of `list_subset_chain`. -/
theorem list_subset_chain {β : Type w} {Ch : (β → Prop) → Prop} {S₀ : β → Prop}
    (ch : Chain Ch) (ne : Ch S₀) :
    ∀ L : List β, (∀ χ ∈ L, Union Ch χ) → ∃ T, Ch T ∧ ∀ χ ∈ L, T χ := by
  intro L
  induction L with
  | nil => exact fun _ => ⟨S₀, ne, fun _ h => nomatch h⟩
  | cons φ L ih =>
      intro hL
      obtain ⟨T, hT, hTL⟩ := ih fun χ hχ => hL χ (List.mem_cons_of_mem φ hχ)
      obtain ⟨T', hT', hT'φ⟩ := hL φ (List.mem_cons_self ..)
      rcases ch T T' hT hT' with hle | hle
      · refine ⟨T', hT', fun χ hχ => ?_⟩
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hT'φ
        · exact hle χ (hTL χ hχ)
      · refine ⟨T, hT, fun χ hχ => ?_⟩
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hle _ hT'φ
        · exact hTL χ hχ

/-! ## Zorn's lemma for predicates

The maximality principle on which the Lindenbaum lemmas rest.  It is Zorn's
lemma for the inclusion order of predicates, in the form in which the
Lindenbaum lemma uses it, and it is proved internally: Lean has no Zorn's
lemma without Mathlib, and the construction is reproduced here rather than the
formulas being decided one at a time along an enumeration, which is what buys
the arbitrary atom type.

The proof is the Bourbaki--Witt argument, which is short here because
predicates form a complete lattice: the union `Union` of *any* collection
exists, so chain-completeness of the order is free and only
chain-completeness of the family `A` has to be assumed.  Given an inflationary
`f`, the collection `Reach f S₀` is defined inductively as the least
collection of predicates containing `S₀` and closed under `f` and under unions
of nonempty chains.  It is shown to be a chain, so its union is one of its own
members and therefore a fixed point of `f`; choosing `f` by classical choice
to step strictly upwards wherever that is possible makes a fixed point a
maximal element.  Not one step of it looks at the carrier `β`, which is why the
whole section is stated for an arbitrary one, and why the multimodal layer
reuses it instead of repeating it. -/

/-- An inflationary map on predicates: it never loses a member.  The
counterpart of `InflP`. -/
def Infl {β : Type w} (f : (β → Prop) → (β → Prop)) : Prop := ∀ T, T ⊆ f T

/-- The counterpart of `InflP_D`. -/
theorem Infl.D {β : Type w} {f : (β → Prop) → (β → Prop)} (h : Infl f)
    (T : β → Prop) : T ⊆ f T := h T

/-- The predicates reachable from `S₀`: the least collection that contains
`S₀` and is closed under `f` and under unions of nonempty chains.  The
counterpart of `ReachP`, whose three rules this mirrors. -/
inductive Reach {β : Type w} (f : (β → Prop) → (β → Prop)) (S₀ : β → Prop) :
    (β → Prop) → Prop
  | base : Reach f S₀ S₀
  | step {T : β → Prop} : Reach f S₀ T → Reach f S₀ (f T)
  | lim (Ch : (β → Prop) → Prop) {T₀ : β → Prop} :
      Chain Ch → Ch T₀ → (∀ T, Ch T → Reach f S₀ T) → Reach f S₀ (Union Ch)

variable {β : Type w} {f : (β → Prop) → (β → Prop)} {S₀ : β → Prop}

/-- Every reachable predicate contains the starting one.  The counterpart of
`ReachP_lower`. -/
theorem Reach.lower (infl : Infl f) {y : β → Prop} (hy : Reach f S₀ y) : S₀ ⊆ y := by
  induction hy with
  | base => exact Subset.refl _
  | step _ ih => exact Subset.trans ih (infl.D _)
  | lim Ch _ hT₀ _ ih => exact Subset.trans (ih _ hT₀) (subset_union hT₀)

/-- A reachable predicate that a step of `f` cannot slip past: no reachable
predicate lies strictly below it with its `f`-image not below it either.  This
is the *normal*, or extreme, element of the Bourbaki--Witt argument.  The
counterpart of `NormalP`. -/
def Normal (f : (β → Prop) → (β → Prop)) (S₀ x : β → Prop) : Prop :=
  ∀ y, Reach f S₀ y → y ⊆ x → y = x ∨ f y ⊆ x

/-- The counterpart of `NormalP_D`. -/
theorem Normal.D {x : β → Prop} (h : Normal f S₀ x) {y : β → Prop}
    (hy : Reach f S₀ y) (le : y ⊆ x) : y = x ∨ f y ⊆ x := h y hy le

/-- A normal reachable predicate splits the reachable ones: each of them is
below it, or else above its `f`-image.  The counterpart of `ReachP_split`. -/
theorem Reach.split (infl : Infl f) {x : β → Prop} (hx : Reach f S₀ x)
    (nx : Normal f S₀ x) {y : β → Prop} (hy : Reach f S₀ y) :
    y ⊆ x ∨ f x ⊆ y := by
  induction hy with
  | base => exact Or.inl (Reach.lower infl hx)
  | @step T hT ih =>
      by_cases hTx : T ⊆ x
      · rcases nx.D hT hTx with rfl | hfT
        · exact Or.inr (Subset.refl _)
        · exact Or.inl hfT
      · rcases ih with h | h
        · exact absurd h hTx
        · exact Or.inr (Subset.trans h (infl.D T))
  | lim Ch hch hT₀ hmem ih =>
      by_cases hex : ∃ T, Ch T ∧ f x ⊆ T
      · obtain ⟨T, hT, hfx⟩ := hex
        exact Or.inr (Subset.trans hfx (subset_union hT))
      · refine Or.inl (union_least fun T hT => ?_)
        rcases ih T hT with h | h
        · exact h
        · exact absurd ⟨T, hT, h⟩ hex

/-- Every reachable predicate is normal.  The counterpart of
`ReachP_NormalP`. -/
theorem Reach.normal (infl : Infl f) {x : β → Prop} (hx : Reach f S₀ x) :
    Normal f S₀ x := by
  induction hx with
  | base =>
      intro y hy le
      exact Or.inl (Subset.antisym le (Reach.lower infl hy))
  | @step T hT ih =>
      intro y hy le
      rcases Reach.split infl hT ih hy with hyT | hfTy
      · rcases ih.D hy hyT with rfl | hfy
        · exact Or.inr (Subset.refl _)
        · exact Or.inr (Subset.trans hfy (infl.D T))
      · exact Or.inl (Subset.antisym le hfTy)
  | lim Ch hch hT₀ hmem ih =>
      intro y hy le
      by_cases hall : ∀ T, Ch T → T ⊆ y
      · exact Or.inl (Subset.antisym le (union_least hall))
      · obtain ⟨T, hT, hnle⟩ : ∃ T, Ch T ∧ ¬ T ⊆ y := by
          apply Classical.byContradiction
          intro hno
          exact hall fun T hT => by
            apply Classical.byContradiction
            intro hc
            exact hno ⟨T, hT, hc⟩
        have hyT : y ⊆ T := by
          rcases Reach.split infl (hmem T hT) (ih T hT) hy with h | h
          · exact h
          · exact absurd (Subset.trans (infl.D T) h) hnle
        rcases (ih T hT).D hy hyT with rfl | hfy
        · exact absurd (Subset.refl _) hnle
        · exact Or.inr (Subset.trans hfy (subset_union hT))

/-- The reachable predicates form a chain.  The counterpart of
`ReachP_ChainP`. -/
theorem Reach.chain (infl : Infl f) : Chain (Reach f S₀) := by
  intro S T hS hT
  rcases Reach.split infl hS (Reach.normal infl hS) hT with h | h
  · exact Or.inr h
  · exact Or.inl (Subset.trans (infl.D S) h)

/-- Hence the union of all reachable predicates is itself reachable.  The
counterpart of `ReachP_UnionP`. -/
theorem Reach.union (infl : Infl f) : Reach f S₀ (Union (Reach f S₀)) :=
  Reach.lim (Reach f S₀) (Reach.chain infl) Reach.base fun _ h => h

/-- And is a fixed point of `f`.  The counterpart of `ReachP_fixpoint`. -/
theorem Reach.fixpoint (infl : Infl f) :
    f (Union (Reach f S₀)) = Union (Reach f S₀) :=
  Subset.antisym (subset_union (Reach.union infl).step) (infl.D _)

/-- Zorn's lemma in the form the Lindenbaum lemma uses: a family `A` of
predicates that has a member `S₀` and is closed under unions of nonempty
chains has a member that contains `S₀` and is maximal for inclusion.  The
carrier `β` is arbitrary, so this one statement serves the unimodal Lindenbaum
lemma of `PML.AbstractConsistency` and the multimodal one of
`PML.Multi.Completeness`.  The counterpart of `zornP`. -/
theorem zorn {A : (β → Prop) → Prop} (start : A S₀)
    (chainclosed : ∀ Ch T, Chain Ch → Ch T → (∀ T', Ch T' → A T') → A (Union Ch)) :
    ∃ M, A M ∧ S₀ ⊆ M ∧ ∀ X, A X → M ⊆ X → X ⊆ M := by
  classical
  -- `Up T X`: `X` is a member of `A` strictly above `T`.
  let Up : (β → Prop) → (β → Prop) → Prop :=
    fun T X => A X ∧ T ⊆ X ∧ ¬ X ⊆ T
  let f : (β → Prop) → (β → Prop) :=
    fun T => if h : ∃ X, Up T X then h.choose else T
  have fUp : ∀ T, (∃ X, Up T X) → Up T (f T) := by
    intro T h
    simp only [f]
    split
    · next h' => exact h'.choose_spec
    · next h' => exact absurd h h'
  have fNone : ∀ T, ¬ (∃ X, Up T X) → f T = T := by
    intro T h
    simp only [f]
    split
    · next h' => exact absurd h' h
    · next _ => rfl
  have infl : Infl f := by
    intro T
    by_cases h : ∃ X, Up T X
    · exact (fUp T h).2.1
    · rw [fNone T h]; exact Subset.refl _
  have pres : ∀ T, A T → A (f T) := by
    intro T hT
    by_cases h : ∃ X, Up T X
    · exact (fUp T h).1
    · rw [fNone T h]; exact hT
  -- A fixed point has nothing strictly above it, so it is maximal.
  have fix_max : ∀ T, f T = T → ∀ X, A X → T ⊆ X → X ⊆ T := by
    intro T hfix X hX hTX
    apply Classical.byContradiction
    intro hc
    have hup := fUp T ⟨X, hX, hTX, hc⟩
    rw [hfix] at hup
    exact hup.2.2 (Subset.refl _)
  -- Every reachable predicate is a member of `A`.
  have reachA : ∀ T, Reach f S₀ T → A T := by
    intro T hT
    induction hT with
    | base => exact start
    | step hT ih => exact pres _ ih
    | lim Ch hch hT₀ hmem ih => exact chainclosed Ch _ hch hT₀ ih
  exact ⟨Union (Reach f S₀), reachA _ (Reach.union infl),
    Reach.lower infl (Reach.union infl), fix_max _ (Reach.fixpoint infl)⟩

end PML.Deep.AbstractConsistency
