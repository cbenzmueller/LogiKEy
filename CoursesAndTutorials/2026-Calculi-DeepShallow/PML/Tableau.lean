-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Completeness

/-!
# A second calculus: cut-free tableaux for K, KT, K4 and S4

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_tableau.thy`.

The abstract-consistency factoring of `PML.ModelExistence` is a method, not a
device for one calculus.  This module shows it on a second kind of calculus:
sign-free, list-based tableau calculi *without a cut rule*, for K and, with
Fitting's rule T and a rule 4 switched on by two flags, for KT, K4 and S4.

**Why `IsACC₀` exists.**  The tableau-consistent sets form an abstract
consistency class *without saturation*, that is an `IsACC₀`, and no rule of the
calculus delivers the saturation condition.  Saturation says that for every
formula `φ` at least one of the two extensions by `φ` and by `¬φ` is again in
the class; read as a rule on branches this is exactly the *cut rule*, and a
cut-free calculus cannot deliver it, since a direct proof would need a case
distinction on an arbitrary formula that no rule of the calculus provides.
This is why `IsACC₀` was split off from `IsACC`, and why the Lindenbaum lemma,
the truth lemma and model existence are proved there without saturation
(`lindenbaum₀`, `truth_lemma₀`, `model_existence₀`).  The conditions
`BoxT` and `Box4`, which the rules T and 4 yield when read backwards, replace
the axiom route to a reflexive and to a transitive canonical relation.

Hence the tableau calculus is complete through the *same* model-existence
theorem as the Hilbert calculi of `PML.Calculus`: `complete_list` is
`model_existence₀` applied to `tab_acc₀`.  Soundness is an induction on closed
branches.  The tableau and the Hilbert calculi therefore prove the same formulas
(`tab_iff_hilbert_K` to `tab_iff_hilbert_S4`), and the cut rule is admissible
(`cut_admissible`, `cut_admissible_K`); admissibility is obtained
semantically, through soundness and completeness, which is the point of the
method.

**And back again.**  Saturation and cut are one condition read two ways, and
`tab_acc` is the second reading: from `cut_admissible` the saturation condition
*follows*, by weakening the two closed branches to a common branch and cutting,
so the tableau-consistent sets are an `IsACC` after all.  What the split of the
structure records is then the *order* of the development, and not a gap in it:
`tab_acc` rests on `cut_admissible`, which rests on `complete_list`, which is
`model_existence₀` applied to `tab_acc₀`.  Saturation is a theorem *about* the
finished calculus and not a condition available to prove it complete, so
`IsACC₀` stays the layer the proof is built from.  The one step the two
readings need beyond weakening is `closed_of_insert`, which carries a
derivation across `split_insert`.

**Branches are lists.**  A tableau branch *is* a `List (Formula Atom)`, and
that choice shows in every proof here: membership is `χ ∈ Γ`, and the
vocabulary used on it is `List.mem_cons`, `List.mem_append`, `List.mem_map`,
`List.mem_filter` and `List.mem_filterMap`.  `unbox` is `Γ.filterMap unboxF`,
so `mem_unbox` is one rewrite with `List.mem_filterMap` and a case split on
the formula, where the parallel theory, keeping its layer free of list
vocabulary beyond the constructors, writes out the primitive recursion that
`List.filterMap` specialises to.  `split_insert` builds its witness with
`List.filter (fun χ => χ ≠ φ)` and so opens with `classical`.  No branch is
measured and no numeric induction is performed anywhere in the module.

**A predicate, a structure and two flags.**  `Closed` is an inductive
predicate on branches whose seven constructors are the rules, and the flags
`useT useFour : Bool` are parameters of it rather than further predicates, so
the four settings are the four calculi.  Isabelle flattens `Closed.mono` and
`Closed.sound`, applied here by dot notation on a derivation, to `Closed_mono`
and `Closed_sound`, but spells the seven constructors as they are written here,
qualifying them by the predicate in any case.  `IsACC₀` is a `structure`, so
`tab_acc₀` is one `where` block with eight field proofs, while `BoxT` is a
separate definition, so `tab_boxT` and `tab_box4` stand outside it and feed
`canonR_reflexive_of_boxT` and `canonR_transitive_of_box4`.  `IsACC` *extends* `IsACC₀`,
so `tab_acc` is a
`where` block of two fields, the `IsACC₀` instance and the saturation proof,
where the parallel theory discharges the imported locale by `tab_acc0` and is
left with the one assumption.  `TabConsistent` unfolds to a negated existential
that Lean takes apart by anonymous-constructor patterns in the binder,
`fun ⟨L, hL, hc⟩ => …`, so the rules `TabConsistentI` and `TabConsistentD` of
the parallel theory have no counterpart here.  The subscript `₀` of `tab_acc₀`
is a trailing `0` there.

**Reading the proofs.**  Each of the eight fields of `tab_acc₀` has one shape:
`split_insert` peels the adjoined formula off the branch, one `Closed`
constructor rebuilds the branch over the original set, and `Closed.mono`
reconciles the two lists.  `Closed.sound` is an `induction h with` whose cases
name their implicit arguments and open with `intro _ W R V w hrefl htr hw hΓ`: the
world varies, the modal rule passing to a successor, so the model and the
world are quantified *after* the branch and the induction generalises over
them.

`Closed.sound` is polymorphic in the world type over an auto-bound universe
variable `u'`, as the parallel theory's soundness is.  `complete_list` fixes
`Type v`, where `Canon Ax` lives, and quantifies the world type inside its
hypothesis; Isabelle cannot quantify over types inside a formula and states
that hypothesis at the canonical world type.  `section Completeness` groups
`complete_list` and what follows; no theorem
constrains the atom type, on either side.
-/

namespace PML.Deep.Tableau

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.AbstractConsistency
open PML.Deep.AbstractConsistency.FormulaSet
open PML.Deep.ModelExistence
open PML.Deep.Soundness
open PML.Deep.Completeness
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## The calculus -/

/-- The body of a boxed formula, and `none` on a formula that is not
boxed. -/
def unboxF : Formula Atom → Option (Formula Atom)
  | box χ => some χ
  | _ => none

/-- The bodies of the boxed members of a list, by `List.filterMap`. -/
def unbox (Γ : List (Formula Atom)) : List (Formula Atom) := Γ.filterMap unboxF

/-- A formula is a member of the unboxing of a branch exactly when its box is a
member of the branch. -/
theorem mem_unbox {Γ : List (Formula Atom)} {χ : Formula Atom} : χ ∈ unbox Γ ↔ box χ ∈ Γ := by
  unfold unbox
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases a <;> simp [unboxF] at h
    subst h
    exact ha
  · intro h
    exact ⟨box χ, h, rfl⟩

/-- Closed tableaux, as an inductive closure predicate on branches.  A branch
is a list of formulas and carries no signs.  The flags `useT` and `useFour`
switch the rules T and 4 on.  **There is no cut rule**: every rule either closes a
branch by an
explicit contradiction on it, or analyses a formula that is already on it. -/
inductive Closed (useT useFour : Bool) : List (Formula Atom) → Prop
  | ax {Γ : List (Formula Atom)} {φ : Formula Atom} :
      φ ∈ Γ → neg φ ∈ Γ → Closed useT useFour Γ
  | negneg {Γ : List (Formula Atom)} {φ : Formula Atom} :
      neg (neg φ) ∈ Γ → Closed useT useFour (φ :: Γ) → Closed useT useFour Γ
  | imp {Γ : List (Formula Atom)} {φ ψ : Formula Atom} :
      imp φ ψ ∈ Γ → Closed useT useFour (neg φ :: Γ) → Closed useT useFour (ψ :: Γ) →
      Closed useT useFour Γ
  | negimp {Γ : List (Formula Atom)} {φ ψ : Formula Atom} :
      neg (imp φ ψ) ∈ Γ → Closed useT useFour (neg ψ :: φ :: Γ) → Closed useT useFour Γ
  | box {Γ : List (Formula Atom)} {φ : Formula Atom} :
      neg (box φ) ∈ Γ → Closed useT useFour (neg φ :: unbox Γ) → Closed useT useFour Γ
  | t {Γ : List (Formula Atom)} {φ : Formula Atom} :
      useT = true → box φ ∈ Γ → Closed useT useFour (φ :: Γ) → Closed useT useFour Γ
  | four {Γ : List (Formula Atom)} {φ : Formula Atom} :
      useFour = true → box φ ∈ Γ →
      Closed useT useFour (box (box φ) :: Γ) → Closed useT useFour Γ

/-- Weakening is admissible: a closed branch stays closed when formulas are
added. -/
theorem Closed.mono {u u4 : Bool} {Γ : List (Formula Atom)} (h : Closed u u4 Γ) :
    ∀ {Δ : List (Formula Atom)}, (∀ χ ∈ Γ, χ ∈ Δ) → Closed u u4 Δ := by
  induction h with
  | ax h₁ h₂ => intro Δ hsub; exact Closed.ax (hsub _ h₁) (hsub _ h₂)
  | negneg hm _ ih => intro Δ hsub; exact Closed.negneg (hsub _ hm) (ih (cons_sub hsub _))
  | imp hm _ _ ih₁ ih₂ =>
      intro Δ hsub
      exact Closed.imp (hsub _ hm) (ih₁ (cons_sub hsub _)) (ih₂ (cons_sub hsub _))
  | negimp hm _ ih =>
      intro Δ hsub
      exact Closed.negimp (hsub _ hm) (ih (cons_sub (cons_sub hsub _) _))
  | box hm _ ih =>
      intro Δ hsub
      exact Closed.box (hsub _ hm)
        (ih (cons_sub (fun χ hχ => mem_unbox.mpr (hsub _ (mem_unbox.mp hχ))) _))
  | t hu hm _ ih => intro Δ hsub; exact Closed.t hu (hsub _ hm) (ih (cons_sub hsub _))
  | four hu hm _ ih => intro Δ hsub; exact Closed.four hu (hsub _ hm) (ih (cons_sub hsub _))

/-- Tableau consistency: no finite subset closes. -/
def TabConsistent (u u4 : Bool) (S : FormulaSet Atom) : Prop :=
  ¬ ∃ L : List (Formula Atom), (∀ χ ∈ L, S χ) ∧ Closed u u4 L

/-! ## Tableau consistency is an abstract consistency class without saturation -/

/-- A list of members of the extension of `S` by `φ` is covered by `φ` together
with a list of members of `S`.  The witness is `List.filter`, the members of the
list other than `φ`, and the proof is `List.mem_filter`.  This is the lemma that
lets each tableau rule be read backwards over an extended set. -/
theorem split_insert {S : FormulaSet Atom} {φ : Formula Atom} {L : List (Formula Atom)}
    (hL : ∀ χ ∈ L, (S.insert φ) χ) :
    ∃ Γ : List (Formula Atom), (∀ χ ∈ Γ, S χ) ∧ ∀ χ ∈ L, χ ∈ φ :: Γ := by
  classical
  refine ⟨L.filter (fun χ => χ ≠ φ), fun χ hχ => ?_, fun χ hχ => ?_⟩
  · have h := List.mem_filter.mp hχ
    rcases hL χ h.1 with rfl | h'
    · simp at h
    · exact h'
  · by_cases hc : χ = φ
    · subst hc; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hχ, by simpa using hc⟩)

/-- `split_insert` with the derivation carried across: a closed branch over the
extension of `S` by `φ` yields a list of members of `S` whose extension by `φ`
closes.  It is `split_insert` followed by `Closed.mono`, and it is what turns a
*set-level* hypothesis into a *branch* of the shape `φ :: Γ` that a rule — or
`cut_admissible` — can consume. -/
theorem closed_of_insert {u u4 : Bool} {S : FormulaSet Atom} {φ : Formula Atom}
    {L : List (Formula Atom)} (hL : ∀ χ ∈ L, (S.insert φ) χ) (hc : Closed u u4 L) :
    ∃ Γ : List (Formula Atom), (∀ χ ∈ Γ, S χ) ∧ Closed u u4 (φ :: Γ) := by
  obtain ⟨Γ, hΓ, hsub⟩ := split_insert hL
  exact ⟨Γ, hΓ, hc.mono hsub⟩

/-- The tableau-consistent sets form an abstract consistency class *without
saturation* for the empty schema.  Each condition is the corresponding tableau
rule read backwards: a closed branch over the extended set is turned into a
closed branch over the original set by one application of that rule and by
weakening.  Saturation is not among the conditions, and could not be: it is the
cut rule. -/
theorem tab_acc₀ (u u4 : Bool) : IsACC₀ Schema.none (TabConsistent (Atom := Atom) u u4) where
  subset := by
    intro S T hS hTS ⟨L, hL, hc⟩
    exact hS ⟨L, fun χ hχ => hTS χ (hL χ hχ), hc⟩
  compact := by
    intro S hfin ⟨L, hL, hc⟩
    exact hfin L hL ⟨L, fun _ hχ => hχ, hc⟩
  atom := by
    intro S a hS ⟨h₁, h₂⟩
    refine hS ⟨[atom a, neg (atom a)], ?_, Closed.ax (φ := atom a) (by simp) (by simp)⟩
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact h₁
    · rcases List.mem_singleton.mp hχ with rfl
      exact h₂
  negneg := by
    intro S φ hS hnn ⟨L, hL, hc⟩
    obtain ⟨Γ, hΓ, hsub⟩ := split_insert hL
    refine hS ⟨neg (neg φ) :: Γ, ?_, Closed.negneg (List.mem_cons_self ..) (hc.mono ?_)⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hnn
      · exact hΓ χ hχ
    · intro χ hχ
      rcases List.mem_cons.mp (hsub χ hχ) with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  imp := by
    intro S φ ψ hS himp
    apply Classical.byContradiction
    intro hboth
    have h₁ : ¬ TabConsistent u u4 (S.insert (neg φ)) := fun h => hboth (Or.inl h)
    have h₂ : ¬ TabConsistent u u4 (S.insert ψ) := fun h => hboth (Or.inr h)
    obtain ⟨L₁, hL₁, hc₁⟩ := Classical.not_not.mp h₁
    obtain ⟨L₂, hL₂, hc₂⟩ := Classical.not_not.mp h₂
    obtain ⟨Γ₁, hΓ₁, hsub₁⟩ := split_insert hL₁
    obtain ⟨Γ₂, hΓ₂, hsub₂⟩ := split_insert hL₂
    refine hS ⟨imp φ ψ :: (Γ₁ ++ Γ₂), ?_, Closed.imp (List.mem_cons_self ..) (hc₁.mono ?_)
      (hc₂.mono ?_)⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact himp
      · rcases List.mem_append.mp hχ with h | h
        · exact hΓ₁ χ h
        · exact hΓ₂ χ h
    · intro χ hχ
      rcases List.mem_cons.mp (hsub₁ χ hχ) with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    · intro χ hχ
      rcases List.mem_cons.mp (hsub₂ χ hχ) with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h))
  negimp := by
    intro S φ ψ hS hni ⟨L, hL, hc⟩
    obtain ⟨Γ₁, hΓ₁, hsub₁⟩ := split_insert hL
    obtain ⟨Γ₂, hΓ₂, hsub₂⟩ := split_insert hΓ₁
    refine hS ⟨neg (imp φ ψ) :: Γ₂, ?_, Closed.negimp (List.mem_cons_self ..) (hc.mono ?_)⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hni
      · exact hΓ₂ χ hχ
    · intro χ hχ
      rcases List.mem_cons.mp (hsub₁ χ hχ) with rfl | h
      · exact List.mem_cons_self ..
      · rcases List.mem_cons.mp (hsub₂ χ h) with rfl | h'
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'))
  box := by
    intro S φ hS hnb ⟨L, hL, hc⟩
    obtain ⟨Γ, hΓ, hsub⟩ := split_insert hL
    refine hS ⟨neg (box φ) :: Γ.map box, ?_, Closed.box (List.mem_cons_self ..) (hc.mono ?_)⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hnb
      · obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ
        exact hΓ θ hθ
    · intro χ hχ
      rcases List.mem_cons.mp (hsub χ hχ) with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _
          (mem_unbox.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨χ, h, rfl⟩)))
  ax := by
    intro _ _ _ h
    exact False.elim h

/-- With the rule T, tableau consistency satisfies Fitting's T condition.  This
is the one place where the flag is switched on, and it is what replaces the
axiom route to a reflexive canonical relation. -/
theorem tab_boxT : BoxT (TabConsistent (Atom := Atom) true u4) := by
  intro S φ hS hb ⟨L, hL, hc⟩
  obtain ⟨Γ, hΓ, hsub⟩ := split_insert hL
  refine hS ⟨box φ :: Γ, ?_, Closed.t rfl (List.mem_cons_self ..) (hc.mono ?_)⟩
  · intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact hb
    · exact hΓ χ hχ
  · intro χ hχ
    rcases List.mem_cons.mp (hsub χ hχ) with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- And with the rule 4, tableau consistency satisfies the 4 condition,
by the same argument with `□□φ` in place of `φ`.  The two are independent, so
the four combinations of the flags give K, KT, K4 and S4.  The counterpart of
Isabelle's `tab_box4`. -/
theorem tab_box4 : Box4 (TabConsistent (Atom := Atom) u true) := by
  intro S φ hS hb ⟨L, hL, hc⟩
  obtain ⟨Γ, hΓ, hsub⟩ := split_insert hL
  refine hS ⟨box φ :: Γ, ?_, Closed.four rfl (List.mem_cons_self ..) (hc.mono ?_)⟩
  · intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact hb
    · exact hΓ χ hχ
  · intro χ hχ
    rcases List.mem_cons.mp (hsub χ hχ) with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-! ## Soundness -/

/-- Soundness: no world of a model satisfies every formula of a closed branch;
with the rule T, no world of a model whose relation is reflexive, and with the
rule 4, no world of a model whose relation is transitive.  An induction
on closed branches, in which the world varies, because the modal rule passes to
a successor.  The theorem is polymorphic in the world type, which the universe
variable `u'` records. -/
theorem Closed.sound {u u4 : Bool} {Γ : List (Formula Atom)} (h : Closed u u4 Γ) :
    ∀ {World : Type u'} (W : Universe World) (R : Relation World) (V : Valuation Atom World)
      (w : World), (u = true → Reflexive R) → (u4 = true → Transitive R) → W w →
      (∀ χ ∈ Γ, eval W R V w χ) → False := by
  induction h with
  | ax h₁ h₂ => intro _ W R V w _ _ _ hΓ; exact hΓ _ h₂ (hΓ _ h₁)
  | @negneg Γ φ hm _ ih =>
      intro _ W R V w hrefl htr hw hΓ
      refine ih W R V w hrefl htr hw fun χ hχ => ?_
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact Classical.byContradiction (hΓ _ hm)
      · exact hΓ χ hχ
  | @imp Γ φ ψ hm _ _ ih₁ ih₂ =>
      intro _ W R V w hrefl htr hw hΓ
      by_cases hφ : eval W R V w φ
      · refine ih₂ W R V w hrefl htr hw fun χ hχ => ?_
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hΓ _ hm hφ
        · exact hΓ χ hχ
      · refine ih₁ W R V w hrefl htr hw fun χ hχ => ?_
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · exact hΓ χ hχ
  | @negimp Γ φ ψ hm _ ih =>
      intro _ W R V w hrefl htr hw hΓ
      have hni := hΓ _ hm
      refine ih W R V w hrefl htr hw fun χ hχ => ?_
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact fun hψ => hni fun _ => hψ
      · rcases List.mem_cons.mp hχ with rfl | hχ
        · exact Classical.byContradiction fun hφ => hni fun h => absurd h hφ
        · exact hΓ χ hχ
  | @box Γ φ hm _ ih =>
      intro _ W R V w hrefl htr hw hΓ
      have hnb := hΓ _ hm
      obtain ⟨v, hv, hwv, hnφ⟩ : ∃ v, W v ∧ R w v ∧ ¬ eval W R V v φ :=
        Classical.byContradiction fun hno => hnb fun v hv hwv =>
          Classical.byContradiction fun hφ => hno ⟨v, hv, hwv, hφ⟩
      refine ih W R V v hrefl htr hv fun χ hχ => ?_
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hnφ
      · exact hΓ _ (mem_unbox.mp hχ) v hv hwv
  | @t Γ φ hu hm _ ih =>
      intro _ W R V w hrefl htr hw hΓ
      refine ih W R V w hrefl htr hw fun χ hχ => ?_
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hΓ _ hm w hw (hrefl hu w)
      · exact hΓ χ hχ
  | @four Γ φ hu hm _ ih =>
      -- The 4 rule is the only one needing a frame condition beyond the T rule:
      -- a boxed formula is boxed again at the same world exactly because the
      -- relation is transitive.
      intro _ W R V w hrefl htr hw hΓ
      refine ih W R V w hrefl htr hw fun χ hχ => ?_
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact fun v _ hwv x hx hvx => hΓ _ hm x hx (htr hu hwv hvx)
      · exact hΓ χ hχ

/-! ## Completeness, through the model-existence theorem -/

section Completeness

/-- Completeness for branches: a branch satisfied at no world of any model
(with the rule T: of any reflexive model; with the rule 4: of any transitive
model) closes.  Otherwise its members form a
tableau-consistent set, which `model_existence₀` satisfies at an admitted world
of the canonical model of tableau consistency; reflexivity of that model, when
the rule T is on, comes from `tab_boxT` through `canonR_reflexive_of_boxT`, and
transitivity, when the rule 4 is on, from `tab_box4` through
`canonR_transitive_of_box4`.
This is the *same* model-existence theorem that the Hilbert calculi use, applied
to a different abstract consistency class. -/
theorem complete_list {u u4 : Bool} {Γ : List (Formula Atom)}
    (h : ∀ (World : Type v) (W : Universe World) (R : Relation World) (V : Valuation Atom World)
      (w : World), (u = true → Reflexive R) → (u4 = true → Transitive R) → W w →
      (∀ χ ∈ Γ, eval W R V w χ) → False) :
    Closed u u4 Γ := by
  apply Classical.byContradiction
  intro hn
  have hcons : TabConsistent u u4 (ofList Γ) := fun ⟨L, hL, hc⟩ => hn (hc.mono hL)
  obtain ⟨H, hH⟩ := model_existence₀ (tab_acc₀ u u4) hcons
  refine h _ (fullUniverse _) (canonR _) (canonV _) H ?_ ?_ True.intro fun χ hχ => hH χ hχ
  · intro hu; subst hu; exact canonR_reflexive_of_boxT tab_boxT
  · intro hu; subst hu; exact canonR_transitive_of_box4 tab_box4

/-- Completeness of the tableau calculus for K: the negation of a formula valid
at every world type closes without the rule T. -/
theorem tab_complete_K {φ : Formula Atom} (h : ∀ World : Type v, Valid World φ) :
    Closed false false [neg φ] :=
  complete_list fun World W R V w _ _ hw hΓ =>
    hΓ _ (List.mem_cons_self ..) (h World W R V w hw)

/-- Completeness of the tableau calculus with the rule T for KT: the negation
of a formula valid on the reflexive frames closes. -/
theorem tab_complete_KT {φ : Formula Atom}
    (h : ∀ World : Type v, ValidOnClass World Reflexive φ) : Closed true false [neg φ] :=
  complete_list fun World W R V w hrefl _ hw hΓ =>
    hΓ _ (List.mem_cons_self ..) (h World W R V w (hrefl rfl) hw)

/-- The tableau calculus and the Hilbert calculus prove the same formulas of K.
Left to right is `Closed.sound` followed by `K_complete`, right to left is
`K_valid` followed by `tab_complete_K`. -/
theorem tab_iff_hilbert_K {φ : Formula Atom} : Closed false false [neg φ] ↔ ⊢[K] φ :=
  ⟨fun h => K_iff.mpr fun _ W R V w hw => Classical.byContradiction fun hφ =>
      h.sound W R V w (fun h => nomatch h) (fun h => nomatch h) hw fun χ hχ => by
        rcases List.mem_singleton.mp hχ with rfl; exact hφ,
   fun h => tab_complete_K fun _ => K_valid h⟩

/-- The tableau calculus with the rule T and the Hilbert calculus prove the
same formulas of KT, by the same two detours through the semantics, with
`KT_complete` and `KT_valid`. -/
theorem tab_iff_hilbert_KT {φ : Formula Atom} : Closed true false [neg φ] ↔ ⊢[KT] φ :=
  ⟨fun h => KT_iff.mpr fun _ W R V w hR hw => Classical.byContradiction fun hφ =>
      h.sound W R V w (fun _ => hR) (fun h => nomatch h) hw fun χ hχ => by
        rcases List.mem_singleton.mp hχ with rfl; exact hφ,
   fun h => tab_complete_KT fun _ => KT_valid h⟩

/-- Completeness of the tableau calculus with the rule 4 for K4: the negation
of a formula valid on the transitive frames closes.  The counterpart of the
Isabelle theorem `tab_complete_K4`. -/
theorem tab_complete_K4 {φ : Formula Atom}
    (h : ∀ World : Type v, ValidOnClass World Transitive φ) : Closed false true [neg φ] :=
  complete_list fun World W R V w _ htr hw hΓ =>
    hΓ _ (List.mem_cons_self ..) (h World W R V w (htr rfl) hw)

/-- And for S4, with both rules on.  The counterpart of the Isabelle theorem
`tab_complete_S4`. -/
theorem tab_complete_S4 {φ : Formula Atom}
    (h : ∀ World : Type v, ValidOnClass World (fun R => Reflexive R ∧ Transitive R) φ) :
    Closed true true [neg φ] :=
  complete_list fun World W R V w hrefl htr hw hΓ =>
    hΓ _ (List.mem_cons_self ..) (h World W R V w ⟨hrefl rfl, htr rfl⟩ hw)

/-- The tableau calculus with the rule 4 and the Hilbert calculus prove the
same formulas of K4, by the same two detours through the semantics as for K and
KT, with the frame condition that the rule 4 is sound for.  The counterpart of
the Isabelle theorem `tab_iff_hilbert_K4`. -/
theorem tab_iff_hilbert_K4 {φ : Formula Atom} : Closed false true [neg φ] ↔ ⊢[K4] φ :=
  ⟨fun h => K4_iff.mpr fun _ W R V w hR hw => Classical.byContradiction fun hφ =>
      h.sound W R V w (fun h => nomatch h) (fun _ => hR) hw fun χ hχ => by
        rcases List.mem_singleton.mp hχ with rfl; exact hφ,
   fun h => tab_complete_K4 fun _ => K4_valid h⟩

/-- And the same for S4.  The counterpart of the Isabelle theorem
`tab_iff_hilbert_S4`. -/
theorem tab_iff_hilbert_S4 {φ : Formula Atom} : Closed true true [neg φ] ↔ ⊢[S4] φ :=
  ⟨fun h => S4_iff.mpr fun _ W R V w hR hw => Classical.byContradiction fun hφ =>
      h.sound W R V w (fun _ => hR.1) (fun _ => hR.2) hw fun χ hχ => by
        rcases List.mem_singleton.mp hχ with rfl; exact hφ,
   fun h => tab_complete_S4 fun _ => S4_valid h⟩

/-- Admissibility of cut: if both the branch extended by `φ` and the branch
extended by `¬φ` close, then the branch itself closes, for the calculus with or
without the rules T and 4.  The argument is semantic — soundness of the two premises, a
case distinction in the *model*, and completeness — and that is the point of the
method: the calculus itself has no rule that could perform the case distinction.
The two corollaries below fix the flag. -/
theorem cut_admissible {u u4 : Bool} {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h₁ : Closed u u4 (φ :: Γ)) (h₂ : Closed u u4 (neg φ :: Γ)) : Closed u u4 Γ :=
  complete_list fun _ W R V w hrefl htr hw hΓ => by
    by_cases hφ : eval W R V w φ
    · exact h₁.sound W R V w hrefl htr hw fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · exact hΓ χ hχ
    · exact h₂.sound W R V w hrefl htr hw fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hφ
        · exact hΓ χ hχ

theorem cut_admissible_K {Γ : List (Formula Atom)} {φ : Formula Atom}
    (h₁ : Closed false false (φ :: Γ)) (h₂ : Closed false false (neg φ :: Γ)) :
    Closed false false Γ :=
  cut_admissible h₁ h₂

/-! ## Saturation, and the class with it -/

/-- The tableau-consistent sets form an abstract consistency class *with*
saturation: the identification of saturation with cut holds in both directions,
and this is the direction that cut admissibility buys.  Suppose neither
extension of `S` is tableau-consistent.  Then some branch over `S.insert φ` and
some branch over `S.insert (neg φ)` close; `closed_of_insert` turns them into
`Closed u u4 (φ :: Γ₁)` and `Closed u u4 (neg φ :: Γ₂)` with `Γ₁` and `Γ₂` over `S`;
`Closed.mono` weakens both to the common branch `Γ₁ ++ Γ₂`; and
`cut_admissible` closes that branch, contradicting `TabConsistent u u4 S`.  The
dependency runs `tab_acc → cut_admissible → complete_list → model_existence₀ →
tab_acc₀`, so `IsACC₀` is not made redundant by this: the saturation-free layer
is what the completeness proof is built *from*, and saturation is what the
finished proof gives *back*. -/
theorem tab_acc (u u4 : Bool) : IsACC Schema.none (TabConsistent (Atom := Atom) u u4) where
  toIsACC₀ := tab_acc₀ u u4
  sat := by
    intro S φ hS
    apply Classical.byContradiction
    intro hboth
    have h₁ : ¬ TabConsistent u u4 (S.insert φ) := fun h => hboth (Or.inl h)
    have h₂ : ¬ TabConsistent u u4 (S.insert (neg φ)) := fun h => hboth (Or.inr h)
    obtain ⟨L₁, hL₁, hc₁⟩ := Classical.not_not.mp h₁
    obtain ⟨L₂, hL₂, hc₂⟩ := Classical.not_not.mp h₂
    obtain ⟨Γ₁, hΓ₁, hd₁⟩ := closed_of_insert hL₁ hc₁
    obtain ⟨Γ₂, hΓ₂, hd₂⟩ := closed_of_insert hL₂ hc₂
    refine hS ⟨Γ₁ ++ Γ₂, ?_, cut_admissible (φ := φ)
      (hd₁.mono (cons_sub (fun _ h => List.mem_append_left _ h) _))
      (hd₂.mono (cons_sub (fun _ h => List.mem_append_right _ h) _))⟩
    intro χ hχ
    rcases List.mem_append.mp hχ with h | h
    · exact hΓ₁ χ h
    · exact hΓ₂ χ h

end Completeness

end PML.Deep.Tableau
