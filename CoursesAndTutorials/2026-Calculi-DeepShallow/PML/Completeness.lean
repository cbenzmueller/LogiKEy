-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.HilbertLemmas
import PML.ModelExistence

/-!
# Completeness of the deep Hilbert calculi

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_completeness.thy`.

The consistent sets of the Hilbert calculus axiomatized by `Ax` form an
abstract consistency class for `Ax` (the analogue of BBK Lemma 7.5).  Model
existence then yields completeness: a formula that is valid on the canonical
frame is derivable.  For each logic of the modal cube the canonical frame has
the corresponding frame property, so validity on that frame class implies
derivability.

Four forms are proved:

- *weak completeness* for theorems, `ValidOnClass … → ⊢[Ax] φ`;
- *strong completeness* for global consequence, matching the soundness theorem
  of `PML.Soundness`;
- *strong completeness* for local consequence, which yields a finite list of
  hypotheses rather than a derivation from global ones;
- proof-theoretic consequences, in particular that the two presentations of
  S5 have the same theorems.

Completeness is stated for the canonical world type.  Validity over all
world types trivially implies validity over the canonical one, so the
statements for arbitrary `World` follow by instantiation.

**The atom type.**  The Lindenbaum lemma of `PML.AbstractConsistency` runs
through `zorn` and never inspects the atoms, so every theorem here is
schematic in the atom type, as on the Isabelle side.

**The encoding.**  Everything here inherits the encoding fixed by
`PML.Calculus`, whose header gives the reason: inconsistency is witnessed by a
`List` of members, `local_strong_completeness_of_class` returns such a list,
and `Consistent Ax` is a predicate on predicates handed to the
abstract-consistency machinery with nothing in between.  Core Lean 4.35 has no
`Set` type and no `Finite` or `Fintype` class, Mathlib being excluded, so
finiteness is carried by `List` throughout.

**Reading the proofs.**  `consistent_acc` is a single `theorem ... where` giving
all nine fields at once — the eight of `IsACC₀`, flattened in by `extends`,
together with `sat` — each an `intro`/`obtain`/`refine` chain over the four
inconsistency lemmas above it.  Because `IsACC` is a structure and not a
`class`, `consistent_acc` is then passed explicitly at every use, as the
parallel theory instantiates its locale facts explicitly.
`completeness_full_of_class` and its relatives open with
`Classical.byContradiction` and apply `model_existence` to the singleton `¬φ`;
`deriv_iff_deriv_union` proves both directions in one `induction h with`, each
case offering the two alternatives with `first`.  `Canon Ax` and
`CanonHyps Ax Γ` are `abbrev`s producing *types*, so each logic has its own
canonical world type and the statements name it; and `∀ World : Type v` inside
a statement quantifies over the types of one universe, which HOL cannot write
and of which the canonical world type, living in `Type v`, is one.  `extract`
keeps its name here, where Isabelle must call it `extractP`, `extract` being
reserved outer syntax there.
-/

namespace PML.Deep.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Calculus.Deriv
open PML.Deep.AbstractConsistency
open PML.Deep.AbstractConsistency.FormulaSet
open PML.Deep.ModelExistence
open PML.Deep.Soundness
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## Consistent sets -/

/-- A set is inconsistent when a finite list of its members locally derives
some formula together with its negation. -/
def Inconsistent (Ax : Schema Atom) (S : FormulaSet Atom) : Prop :=
  ∃ (L : List (Formula Atom)) (φ : Formula Atom),
    (∀ χ ∈ L, S χ) ∧ (⊢[Ax] impList L φ) ∧ (⊢[Ax] impList L (neg φ))

/-- Consistency.  This predicate is what the abstract-consistency machinery
of `PML.AbstractConsistency` takes as its class `C`, with nothing in
between. -/
def Consistent (Ax : Schema Atom) (S : FormulaSet Atom) : Prop := ¬ Inconsistent Ax S

variable {Ax : Schema Atom}

/-- Two lists of members witnessing a formula and its negation make the set
inconsistent. -/
theorem inconsistent_of_lists {S : FormulaSet Atom} {L₁ L₂ : List (Formula Atom)}
    {φ : Formula Atom} (h₁ : ∀ χ ∈ L₁, S χ) (h₂ : ∀ χ ∈ L₂, S χ)
    (d₁ : ⊢[Ax] impList L₁ φ) (d₂ : ⊢[Ax] impList L₂ (neg φ)) : Inconsistent Ax S := by
  refine ⟨L₁ ++ L₂, φ, ?_, ?_, ?_⟩
  · intro χ hχ
    rcases List.mem_append.mp hχ with h | h
    · exact h₁ χ h
    · exact h₂ χ h
  · exact impList_mono (fun χ hχ => List.mem_append_left _ hχ) d₁
  · exact impList_mono (fun χ hχ => List.mem_append_right _ hχ) d₂

/-- Discharging an adjoined hypothesis: a list of members of `S ∪ {φ}` can be
replaced by a list of members of `S`, at the price of an antecedent `φ`.  The
replacement list is `L.filter (· ≠ φ)`. -/
theorem extract {S : FormulaSet Atom} {φ γ : Formula Atom} {L : List (Formula Atom)}
    (hL : ∀ χ ∈ L, (S.insert φ) χ) (h : ⊢[Ax] impList L γ) :
    ∃ L' : List (Formula Atom), (∀ χ ∈ L', S χ) ∧ (⊢[Ax] impList L' (imp φ γ)) := by
  classical
  refine ⟨L.filter (fun χ => χ ≠ φ), ?_, ?_⟩
  · intro χ hχ
    have hχ' := List.mem_filter.mp hχ
    have hne : χ ≠ φ := by simpa using hχ'.2
    rcases hL χ hχ'.1 with h | h
    · exact absurd h hne
    · exact h
  · show ⊢[Ax] impList (φ :: L.filter (fun χ => χ ≠ φ)) γ
    refine impList_mono ?_ h
    intro χ hχ
    by_cases hχφ : χ = φ
    · subst hχφ
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hχ, by simpa using hχφ⟩)

/-- If adjoining `φ` makes `S` inconsistent, then `S` locally derives `¬φ`. -/
theorem neg_of_inconsistent_insert {S : FormulaSet Atom} {φ : Formula Atom}
    (h : Inconsistent Ax (S.insert φ)) :
    ∃ L : List (Formula Atom), (∀ χ ∈ L, S χ) ∧ (⊢[Ax] impList L (neg φ)) := by
  obtain ⟨L, ψ, hL, d₁, d₂⟩ := h
  obtain ⟨L₁, hL₁, e₁⟩ := extract hL d₁
  obtain ⟨L₂, hL₂, e₂⟩ := extract hL d₂
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · intro χ hχ
    rcases List.mem_append.mp hχ with h | h
    · exact hL₁ χ h
    · exact hL₂ χ h
  · have e₁' : ⊢[Ax] impList (L₁ ++ L₂) (imp φ ψ) :=
      impList_mono (fun χ hχ => List.mem_append_left _ hχ) e₁
    have e₂' : ⊢[Ax] impList (L₁ ++ L₂) (imp φ (neg ψ)) :=
      impList_mono (fun χ hχ => List.mem_append_right _ hχ) e₂
    exact impList_mp _ (impList_apply _ (reductio φ ψ) e₁') e₂'

/-- If adjoining `¬φ` makes `S` inconsistent, then `S` locally derives `φ`. -/
theorem pos_of_inconsistent_insert_neg {S : FormulaSet Atom} {φ : Formula Atom}
    (h : Inconsistent Ax (S.insert (neg φ))) :
    ∃ L : List (Formula Atom), (∀ χ ∈ L, S χ) ∧ (⊢[Ax] impList L φ) := by
  obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert h
  exact ⟨L, hL, impList_apply _ (dne φ) d⟩

/-! ## Consistency is an abstract consistency class (BBK Lemma 7.5) -/

/-- The consistent sets of the calculus axiomatized by `Ax` form an abstract
consistency class for `Ax`.  The nine fields are discharged from the four
inconsistency lemmas above; `Consistent Ax` is the class itself, with no
wrapper between it and the model-existence machinery. -/
theorem consistent_acc : IsACC Ax (Consistent Ax) where
  subset := by
    intro S T hS hTS ⟨L, φ, hL, d₁, d₂⟩
    exact hS ⟨L, φ, fun χ hχ => hTS χ (hL χ hχ), d₁, d₂⟩
  compact := by
    intro S hfin ⟨L, φ, hL, d₁, d₂⟩
    exact hfin L hL ⟨L, φ, fun χ hχ => hχ, d₁, d₂⟩
  atom := by
    intro S a hS ⟨h₁, h₂⟩
    apply hS
    refine ⟨[atom a, neg (atom a)], atom a, ?_, ?_, ?_⟩
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact h₁
      · rcases List.mem_cons.mp hχ with rfl | hχ
        · exact h₂
        · exact absurd hχ List.not_mem_nil
    · exact impList_hyp _ (List.mem_cons_self ..)
    · exact impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  negneg := by
    intro S φ hS hnn hincons
    obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hincons
    apply hS
    exact inconsistent_of_lists hL
      (L₂ := [neg (neg φ)]) (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hnn
        · exact absurd hχ List.not_mem_nil)
      d (impList_hyp _ (List.mem_cons_self ..))
  imp := by
    intro S φ ψ hS himp
    apply Classical.byContradiction
    intro hboth
    have hnot : Inconsistent Ax (S.insert (neg φ)) ∧ Inconsistent Ax (S.insert ψ) := by
      constructor
      · exact Classical.byContradiction fun h => hboth (Or.inl h)
      · exact Classical.byContradiction fun h => hboth (Or.inr h)
    obtain ⟨L₁, hL₁, d₁⟩ := pos_of_inconsistent_insert_neg hnot.1
    obtain ⟨L₂, hL₂, d₂⟩ := neg_of_inconsistent_insert hnot.2
    apply hS
    refine inconsistent_of_lists (L₁ := imp φ ψ :: L₁) (L₂ := L₂) (φ := ψ) ?_ hL₂ ?_ d₂
    · intro χ hχ
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact himp
      · exact hL₁ χ hχ
    · show ⊢[Ax] impList L₁ (imp (imp φ ψ) ψ)
      exact impList_apply _ (imp_app φ ψ) d₁
  negimp := by
    intro S φ ψ hS hneg hincons
    obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hincons
    obtain ⟨L', hL', d'⟩ := extract hL d
    -- `d' : impList L' (φ → ¬¬ψ)`; weaken to `φ → ψ`.
    have dimp : ⊢[Ax] impList L' (imp φ ψ) :=
      impList_imp_trans _ d' (impList_of_theorem _ (dne ψ))
    apply hS
    exact inconsistent_of_lists hL'
      (L₂ := [neg (imp φ ψ)]) (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hneg
        · exact absurd hχ List.not_mem_nil)
      dimp (impList_hyp _ (List.mem_cons_self ..))
  box := by
    intro S φ hS hneg hincons
    obtain ⟨L, hL, d⟩ := pos_of_inconsistent_insert_neg hincons
    have dbox : ⊢[Ax] impList (L.map box) (box φ) := impList_box L d
    apply hS
    exact inconsistent_of_lists (L₁ := L.map box)
      (fun χ hχ => by
        obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ
        exact hL ψ hψ)
      (L₂ := [neg (box φ)]) (fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hχ
        · exact hneg
        · exact absurd hχ List.not_mem_nil)
      dbox (impList_hyp _ (List.mem_cons_self ..))
  sat := by
    intro S φ hS
    apply Classical.byContradiction
    intro hboth
    have hnot : Inconsistent Ax (S.insert φ) ∧ Inconsistent Ax (S.insert (neg φ)) := by
      constructor
      · exact Classical.byContradiction fun h => hboth (Or.inl h)
      · exact Classical.byContradiction fun h => hboth (Or.inr h)
    obtain ⟨L₁, hL₁, d₁⟩ := pos_of_inconsistent_insert_neg hnot.2
    obtain ⟨L₂, hL₂, d₂⟩ := neg_of_inconsistent_insert hnot.1
    exact hS (inconsistent_of_lists hL₁ hL₂ d₁ d₂)
  ax := by
    intro S φ hS hφ hincons
    obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hincons
    exact hS (inconsistent_of_lists hL hL (impList_of_theorem L (Deriv.ax hφ)) d)

/-- An underivable formula has a consistent negation. -/
theorem consistent_single_neg {φ : Formula Atom} (h : ¬ (⊢[Ax] φ)) :
    Consistent Ax (single (neg φ)) := by
  intro ⟨L, ψ, hL, d₁, d₂⟩
  have hsub : ∀ χ ∈ L, χ ∈ [neg φ] := fun χ hχ => by
    have := hL χ hχ
    simp only [mem_single_iff] at this
    subst this
    exact List.mem_cons_self ..
  have e₁ : ⊢[Ax] imp (neg φ) ψ := impList_mono hsub d₁
  have e₂ : ⊢[Ax] imp (neg φ) (neg ψ) := impList_mono hsub d₂
  have hnn : ⊢[Ax] neg (neg φ) := Deriv.mp (Deriv.mp (reductio (neg φ) ψ) e₁) e₂
  exact h (Deriv.mp (dne φ) hnn)

/-! ## Weak completeness -/

section Weak

/-- The canonical world type of the logic `Ax`. -/
abbrev Canon (Ax : Schema Atom) : Type v := CanonWorld (Consistent Ax)

/-! ### The canonical relations of the logics

Each lemma takes an inclusion of the schemata of a logic in `Ax`, so that it
applies to the logic itself and to its extension by global hypotheses. -/

section CanonicalRelations
variable {Ax : Schema Atom}

/-- The canonical relation is reflexive when `Ax` contains the T schema. Like
the other `canon_` lemmas, it takes an inclusion of schemata in `Ax`, so that it
applies to KT itself and to its extension by global hypotheses. -/
theorem canon_KT (h : ∀ χ, KT χ → Ax χ) : Reflexive (canonR (Consistent Ax)) :=
  canonR_reflexive consistent_acc.toIsACC₀ h
theorem canon_KB (h : ∀ χ, KB χ → Ax χ) : Symmetric (canonR (Consistent Ax)) :=
  canonR_symmetric consistent_acc h
theorem canon_K4 (h : ∀ χ, K4 χ → Ax χ) : Transitive (canonR (Consistent Ax)) :=
  canonR_transitive consistent_acc.toIsACC₀ h
theorem canon_KTB (h : ∀ χ, KTB χ → Ax χ) :
    Reflexive (canonR (Consistent Ax)) ∧ Symmetric (canonR (Consistent Ax)) :=
  ⟨canon_KT fun _ hχ => h _ (Or.inl hχ), canon_KB fun _ hχ => h _ (Or.inr hχ)⟩
theorem canon_KB4 (h : ∀ χ, KB4 χ → Ax χ) :
    Symmetric (canonR (Consistent Ax)) ∧ Transitive (canonR (Consistent Ax)) :=
  ⟨canon_KB fun _ hχ => h _ (Or.inl hχ), canon_K4 fun _ hχ => h _ (Or.inr hχ)⟩
theorem canon_S4 (h : ∀ χ, S4 χ → Ax χ) :
    Reflexive (canonR (Consistent Ax)) ∧ Transitive (canonR (Consistent Ax)) :=
  ⟨canon_KT fun _ hχ => h _ (Or.inl hχ), canon_K4 fun _ hχ => h _ (Or.inr hχ)⟩
theorem canon_S5 (h : ∀ χ, S5 χ → Ax χ) : EquivalenceFrame (canonR (Consistent Ax)) :=
  canonR_equivalence consistent_acc (fun _ hχ => h _ (Or.inl hχ)) (fun _ hχ => h _ (Or.inr hχ))
theorem canon_KTB4 (h : ∀ χ, KTB4 χ → Ax χ) : EquivalenceFrame (canonR (Consistent Ax)) :=
  ⟨canon_KT fun _ hχ => h _ (Or.inl (Or.inl hχ)), canon_KB fun _ hχ => h _ (Or.inl (Or.inr hχ)),
    canon_K4 fun _ hχ => h _ (Or.inr hχ)⟩

end CanonicalRelations

/-! ### Completeness on the canonical frame -/

/-- Completeness on the canonical frame, full-universe form: a formula true
at every world of every full-carrier model over a frame class containing the
canonical relation is derivable. -/
theorem completeness_full_of_class {Cls : Relation (Canon Ax) → Prop}
    (hCls : Cls (canonR (Consistent Ax))) {φ : Formula Atom}
    (hvalid : ∀ (R : Relation (Canon Ax)) (V : Valuation Atom (Canon Ax)) (w : Canon Ax),
      Cls R → eval (fullUniverse (Canon Ax)) R V w φ) : ⊢[Ax] φ := by
  apply Classical.byContradiction
  intro h
  obtain ⟨H, hH⟩ := model_existence consistent_acc (consistent_single_neg h)
  have hnφ : canonEval (Consistent Ax) H (neg φ) := hH _ rfl
  exact hnφ (hvalid _ _ H hCls)

/-- Completeness on the canonical frame: a formula valid on every model over
a frame class containing the canonical relation is derivable. -/
theorem completeness_of_class {Cls : Relation (Canon Ax) → Prop}
    (hCls : Cls (canonR (Consistent Ax))) {φ : Formula Atom}
    (hvalid : ValidOnClass (Canon Ax) Cls φ) : ⊢[Ax] φ :=
  completeness_full_of_class hCls (fun R V w hR => hvalid _ R V w hR True.intro)

/-- Weak completeness of K against the full universe of the canonical world
type. -/
theorem K_complete_full {φ : Formula Atom} (h : ValidFull (Canon (K (Atom := Atom))) φ) : ⊢[K] φ :=
  completeness_full_of_class (Cls := fun _ => True) True.intro (fun R V w _ => h R V w)

theorem K_complete {φ : Formula Atom} (h : Valid (Canon (K (Atom := Atom))) φ) : ⊢[K] φ :=
  completeness_of_class (Cls := fun _ => True) True.intro
    ((valid_iff_validOnClass_true φ).mp h)

/-- The semantic shortcut for Hilbert theorems: a formula valid over every
world type is a theorem of every logic, because it is a theorem of K. -/
theorem thm_of_valid {Ax : Schema Atom} {φ : Formula Atom}
    (h : ∀ World : Type v, Valid World φ) : ⊢[Ax] φ :=
  Deriv.weaken_logic (K_sub Ax) (K_complete (h _))

/-- Weak completeness of KT, the first of the eight logics above K. -/
theorem KT_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (KT (Atom := Atom))) Reflexive φ) : ⊢[KT] φ :=
  completeness_of_class (canon_KT fun _ hχ => hχ) h

theorem KB_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (KB (Atom := Atom))) Symmetric φ) : ⊢[KB] φ :=
  completeness_of_class (canon_KB fun _ hχ => hχ) h

theorem K4_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (K4 (Atom := Atom))) Transitive φ) : ⊢[K4] φ :=
  completeness_of_class (canon_K4 fun _ hχ => hχ) h

theorem KTB_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (KTB (Atom := Atom))) (fun R => Reflexive R ∧ Symmetric R) φ) :
    ⊢[KTB] φ :=
  completeness_of_class
    (canon_KTB fun _ hχ => hχ) h

theorem KB4_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (KB4 (Atom := Atom))) (fun R => Symmetric R ∧ Transitive R) φ) :
    ⊢[KB4] φ :=
  completeness_of_class
    (canon_KB4 fun _ hχ => hχ) h

theorem S4_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (S4 (Atom := Atom))) (fun R => Reflexive R ∧ Transitive R) φ) :
    ⊢[S4] φ :=
  completeness_of_class
    (canon_S4 fun _ hχ => hχ) h

theorem S5_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (S5 (Atom := Atom))) EquivalenceFrame φ) : ⊢[S5] φ :=
  completeness_of_class
    (canon_S5 fun _ hχ => hχ) h

theorem KTB4_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (KTB4 (Atom := Atom))) EquivalenceFrame φ) : ⊢[KTB4] φ :=
  completeness_of_class
    (canon_KTB4 fun _ hχ => hχ) h

/-- Completeness for classes of bounded frames.  The canonical model has the
full universe, so only the restriction of the class to the full universe
matters. -/
theorem completeness_of_frames {Cls : FrameClass (Canon Ax)}
    (hCls : Cls (fullUniverse (Canon Ax)) (canonR (Consistent Ax))) {φ : Formula Atom}
    (hvalid : ValidOnFrames (Canon Ax) Cls φ) : ⊢[Ax] φ :=
  completeness_full_of_class (Cls := fun R => Cls (fullUniverse (Canon Ax)) R) hCls
    (fun R V w hR => hvalid _ R V w hR True.intro)

/-! ## Soundness and completeness combined -/

/-- A formula is a theorem of K iff it is valid on every world type. -/
theorem K_iff {φ : Formula Atom} : (⊢[K] φ) ↔ ∀ World : Type v, Valid World φ :=
  ⟨fun h _ => K_valid h, fun h => K_complete_full fun R V w => h _ _ R V w True.intro⟩

theorem KT_iff {φ : Formula Atom} :
    (⊢[KT] φ) ↔ ∀ World : Type v, ValidOnClass World Reflexive φ :=
  ⟨fun h _ => KT_valid h,
    fun h => KT_complete (h _)⟩

theorem KB_iff {φ : Formula Atom} :
    (⊢[KB] φ) ↔ ∀ World : Type v, ValidOnClass World Symmetric φ :=
  ⟨fun h _ => KB_valid h,
    fun h => KB_complete (h _)⟩

theorem K4_iff {φ : Formula Atom} :
    (⊢[K4] φ) ↔ ∀ World : Type v, ValidOnClass World Transitive φ :=
  ⟨fun h _ => K4_valid h,
    fun h => K4_complete (h _)⟩

theorem KTB_iff {φ : Formula Atom} :
    (⊢[KTB] φ) ↔ ∀ World : Type v, ValidOnClass World (fun R => Reflexive R ∧ Symmetric R) φ :=
  ⟨fun h _ => KTB_valid h,
    fun h => KTB_complete (h _)⟩

theorem KB4_iff {φ : Formula Atom} :
    (⊢[KB4] φ) ↔ ∀ World : Type v, ValidOnClass World (fun R => Symmetric R ∧ Transitive R) φ :=
  ⟨fun h _ => KB4_valid h,
    fun h => KB4_complete (h _)⟩

theorem S4_iff {φ : Formula Atom} :
    (⊢[S4] φ) ↔ ∀ World : Type v, ValidOnClass World (fun R => Reflexive R ∧ Transitive R) φ :=
  ⟨fun h _ => S4_valid h,
    fun h => S4_complete (h _)⟩

theorem S5_iff {φ : Formula Atom} :
    (⊢[S5] φ) ↔ ∀ World : Type v, ValidOnClass World EquivalenceFrame φ :=
  ⟨fun h _ => S5_valid h,
    fun h => S5_complete (h _)⟩

theorem KTB4_iff {φ : Formula Atom} :
    (⊢[KTB4] φ) ↔ ∀ World : Type v, ValidOnClass World EquivalenceFrame φ :=
  ⟨fun h _ => KTB4_valid h,
    fun h => KTB4_complete (h _)⟩

/-- The two presentations of S5 have the same theorems.  This is obtained
semantically: both are sound and complete for the equivalence frames. -/
theorem S5_iff_KTB4 {φ : Formula Atom} : (⊢[S5] φ) ↔ (⊢[KTB4] φ) :=
  S5_iff.trans KTB4_iff.symm

end Weak

/-! ## Strong completeness for global consequence -/

/-- Global hypotheses behave exactly like additional axiom schemata. -/
theorem deriv_iff_deriv_union {Γ : Hyps Atom} {φ : Formula Atom} :
    (Γ ⊢[Ax] φ) ↔ (⊢[Ax ∪ Γ] φ) := by
  constructor <;> intro h <;> induction h with
  | hyp hφ => first | exact Deriv.ax (Or.inr hφ) | exact False.elim hφ
  | ax hφ => first | exact Deriv.ax (Or.inl hφ) | exact Or.elim hφ Deriv.ax Deriv.hyp
  | h1 φ ψ => exact Deriv.h1 φ ψ
  | h2 φ ψ γ => exact Deriv.h2 φ ψ γ
  | h3 φ ψ => exact Deriv.h3 φ ψ
  | k φ ψ => exact Deriv.k φ ψ
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec ih

section Strong

/-- The canonical world type of the logic `Ax` extended by the global
hypotheses `Γ`. -/
abbrev CanonHyps (Ax : Schema Atom) (Γ : Hyps Atom) : Type v := Canon (Ax ∪ Γ)

/-- In the canonical model of `Ax ∪ Γ`, every hypothesis is globally true. -/
theorem hyps_globalTrue {Γ : Hyps Atom} (γ : Formula Atom) (hγ : Γ γ) :
    GlobalTrue (fullUniverse (CanonHyps Ax Γ)) (canonR (Consistent (Ax ∪ Γ)))
      (canonV (Consistent (Ax ∪ Γ))) γ := by
  intro H _
  exact (truth_lemma consistent_acc γ H).1 (H.2.ax consistent_acc (Or.inr hγ))

/-- Strong completeness for classes of bounded frames; the version for classes
of relations below is its instance at the class that ignores the universe. -/
theorem strong_completeness_of_frames {Γ : Hyps Atom}
    {Cls : FrameClass (CanonHyps Ax Γ)}
    (hCls : Cls (fullUniverse _) (canonR (Consistent (Ax ∪ Γ)))) {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps Ax Γ)) (R : Relation (CanonHyps Ax Γ))
      (V : Valuation Atom (CanonHyps Ax Γ)),
      Cls W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[Ax] φ := by
  rw [deriv_iff_deriv_union]
  apply Classical.byContradiction
  intro hnot
  obtain ⟨H, hH⟩ := model_existence consistent_acc (consistent_single_neg hnot)
  have hnφ : canonEval (Consistent (Ax ∪ Γ)) H (neg φ) := hH _ rfl
  exact hnφ (h _ _ _ hCls (fun γ hγ => hyps_globalTrue γ hγ) H True.intro)

/-- Strong completeness: if `φ` is globally true in every model over a class
containing the canonical relation in which all hypotheses are globally true,
then `φ` is derivable from the hypotheses. -/
theorem strong_completeness_of_class {Γ : Hyps Atom}
    {Cls : Relation (CanonHyps Ax Γ) → Prop}
    (hCls : Cls (canonR (Consistent (Ax ∪ Γ)))) {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps Ax Γ)) (R : Relation (CanonHyps Ax Γ))
      (V : Valuation Atom (CanonHyps Ax Γ)),
      Cls R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[Ax] φ :=
  strong_completeness_of_frames (Cls := fun _ R => Cls R) hCls h

/-- Strong completeness of K: a formula globally true in every canonical model
of `Γ` is derivable from `Γ`. The canonical frame conditions are established for
the logic extended by `Γ`, which is why the `canon_` lemmas above take an
inclusion of schemata. -/
theorem K_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (K (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (K (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (K (Atom := Atom)) Γ)),
      (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[K] φ :=
  strong_completeness_of_class (Cls := fun _ => True) True.intro
    (fun W R V _ hΓ => h W R V hΓ)

theorem KT_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KT (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KT (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KT (Atom := Atom)) Γ)),
      Reflexive R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KT] φ :=
  strong_completeness_of_class
    (canon_KT fun _ hχ => Or.inl hχ) h

theorem KB_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KB (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KB (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KB (Atom := Atom)) Γ)),
      Symmetric R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KB] φ :=
  strong_completeness_of_class
    (canon_KB fun _ hχ => Or.inl hχ) h

theorem K4_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (K4 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (K4 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (K4 (Atom := Atom)) Γ)),
      Transitive R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[K4] φ :=
  strong_completeness_of_class
    (canon_K4 fun _ hχ => Or.inl hχ) h

theorem KTB_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KTB (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KTB (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KTB (Atom := Atom)) Γ)),
      (Reflexive R ∧ Symmetric R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KTB] φ :=
  strong_completeness_of_class
    (canon_KTB fun _ hχ => Or.inl hχ) h

theorem KB4_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KB4 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KB4 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KB4 (Atom := Atom)) Γ)),
      (Symmetric R ∧ Transitive R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KB4] φ :=
  strong_completeness_of_class
    (canon_KB4 fun _ hχ => Or.inl hχ) h

theorem S4_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (S4 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (S4 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (S4 (Atom := Atom)) Γ)),
      (Reflexive R ∧ Transitive R) → (∀ γ, Γ γ → GlobalTrue W R V γ) →
        GlobalTrue W R V φ) :
    Γ ⊢[S4] φ :=
  strong_completeness_of_class
    (canon_S4 fun _ hχ => Or.inl hχ) h

theorem S5_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (S5 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (S5 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (S5 (Atom := Atom)) Γ)),
      EquivalenceFrame R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[S5] φ :=
  strong_completeness_of_class
    (canon_S5 fun _ hχ => Or.inl hχ) h

theorem KTB4_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KTB4 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KTB4 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KTB4 (Atom := Atom)) Γ)),
      EquivalenceFrame R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KTB4] φ :=
  strong_completeness_of_class
    (canon_KTB4 fun _ hχ => Or.inl hχ) h

/-! ## Strong completeness for local consequence -/

/-- Strong completeness for local consequence: if `φ` holds at every world of
every model over a class containing the canonical relation at which all of `Γ`
holds, then `φ` follows from finitely many members of `Γ` by local
consequence.  The finite list is necessary: local consequence in the Hilbert
calculus is `⊢ γ₁ → … → γₙ → φ`, not derivability from global hypotheses. -/
theorem local_strong_completeness_of_class
    {Cls : Relation (Canon Ax) → Prop} (hCls : Cls (canonR (Consistent Ax)))
    {Γ : FormulaSet Atom} {φ : Formula Atom}
    (h : ∀ (R : Relation (Canon Ax)) (V : Valuation Atom (Canon Ax)) (w : Canon Ax), Cls R →
      (∀ γ, Γ γ → eval (fullUniverse _) R V w γ) → eval (fullUniverse _) R V w φ) :
    ∃ L : List (Formula Atom), (∀ χ ∈ L, Γ χ) ∧ (⊢[Ax] impList L φ) := by
  apply Classical.byContradiction
  intro hno
  have hcons : Consistent Ax (Γ.insert (neg φ)) := fun hinc =>
    hno (pos_of_inconsistent_insert_neg hinc)
  obtain ⟨H, hH⟩ := model_existence consistent_acc hcons
  exact hH _ (Or.inl rfl) (h _ _ H hCls (fun γ hγ => hH γ (Or.inr hγ)))

end Strong

end PML.Deep.Completeness
