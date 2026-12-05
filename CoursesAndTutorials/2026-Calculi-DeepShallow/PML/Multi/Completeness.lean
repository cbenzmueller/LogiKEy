-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Multi.Calculus

/-!
# Multimodal logic: model existence and completeness

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_multi_completeness.thy`.

The model-existence method of `PML.AbstractConsistency`, `PML.ModelExistence`
and `PML.Completeness`, with the box condition and the canonical relation
indexed by agents.  The frame-condition lemmas are per agent
(`canonR_reflexive i`, …), and the interaction axiom `□ᵢφ → □ⱼφ` makes the
canonical relation of `j` a subrelation of that of `i` (`canonR_incl`).

**The Lindenbaum lemma reuses `zorn`.**  `lindenbaum₀` applies
`Deep.AbstractConsistency.zorn` of `PML.Zorn` at the carrier of multimodal
formula sets: the
Bourbaki–Witt argument never inspects the predicates it orders, so the agent
type stays a plain type variable and no countability enters.  The parallel
theory does the same, reusing its `zornP` under the aliases `ChainN`, `UnionN`,
`InflN`, `ReachN`, `NormalN`, `zornN` and `SubsetN`; the two Lindenbaum lemmas
are the same argument on both sides.

**A structure, and a subtype.**  `IsACC₀` is a `structure ... : Prop` with
eight fields and `IsACC extends IsACC₀` adds saturation as a ninth, so a
condition is applied as a field projection, `hC.box` or `hC.compact`, and an
instance is built with `where` — which is how `consistent_acc` gives all nine
at once; Isabelle uses the locales `IsACCN0` and `IsACCN = IsACCN0 + sat` with
named locale assumptions.  The split is used: `lindenbaum₀`, `truth_lemma₀`
and `model_existence₀` take the smaller class, and their saturated forms are
one-liners along `hC.toIsACC₀`.  `CanonWorld C` is the *subtype*
`{H // Maximal C H}`, so `H.1` is the set, `H.2` its maximality proof,
`H.2.complete hC` is dot notation on that proof, every world of the model is
admitted, and the universe is simply `fullUniverse`.  Isabelle instead cuts
the admitted worlds out of the whole predicate type with `CanonWorldN`, which
is why it needs `canonEvalN_full_iff` and this module does not.

**Universe levels and names.**  `CanonWorld C`, `Canon Ax` and
`CanonHyps Ax Γ` live in `Type (max v w)`, the join of the atom and agent
universes, and the generic `iff_` theorems quantify over
`∀ World : Type (max v w)`, taking the frame class as a *family* indexed by
the world type; Isabelle cannot quantify over types inside a formula and
states them at the canonical world type.  `CanonHyps Ax Γ` is a reducible
`abbrev` for `Canon (Ax ∪ Γ)`, which is why `strong_complete_of_frames`
applies `model_existence` at it with no transport, and has no counterpart
there.  Sets of formulas are `MSet` here against the unimodal `FormulaSet` —
the one name of the row that is not the unimodal one — and `MSet.Subset` is
wrapped in a `HasSubset` instance, so inclusion is written `S ⊆ T`.
-/

namespace PML.Multi

universe u v w

open PML
open PML.Multi.Formula
open scoped PML.MultiModal

variable {Atom : Type v} {Agent : Type w}

/-! ## Sets of formulas -/

/-- Sets of multimodal formulas. -/
abbrev MSet (Atom : Type v) (Agent : Type w) := Formula Atom Agent → Prop

namespace MSet

/-- Adjoining one formula to a set. -/
def insert (S : MSet Atom Agent) (φ : Formula Atom Agent) : MSet Atom Agent :=
  fun χ => χ = φ ∨ S χ
/-- Set inclusion, which is pointwise implication; the `⊆` of the `HasSubset`
instance below. -/
def Subset (S T : MSet Atom Agent) : Prop := ∀ χ, S χ → T χ
instance : HasSubset (MSet Atom Agent) := ⟨Subset⟩
/-- The set of members of a list, which is how a finite subset is given. -/
def ofList (L : List (Formula Atom Agent)) : MSet Atom Agent := fun χ => χ ∈ L
/-- The singleton set of one formula. -/
def single (φ : Formula Atom Agent) : MSet Atom Agent := fun χ => χ = φ
/-- The box projection `{φ | □ᵢφ ∈ S}` of a set, for agent `i`. -/
def boxProj (i : Agent) (S : MSet Atom Agent) : MSet Atom Agent := fun χ => S (box i χ)

theorem subset_insert (S : MSet Atom Agent) (φ : Formula Atom Agent) : S ⊆ S.insert φ :=
  fun _ h => Or.inr h
theorem insert_mono {S T : MSet Atom Agent} (h : S ⊆ T) (φ : Formula Atom Agent) :
    S.insert φ ⊆ T.insert φ := by
  rintro χ (rfl | hχ)
  · exact Or.inl rfl
  · exact Or.inr (h χ hχ)

end MSet

open MSet

/-! ## Abstract consistency classes -/

/-- An abstract consistency class without saturation, as a structure whose
eight fields are the eight closure conditions.  The one difference from the
unimodal `IsACC₀` is that `box` is a condition *per agent*.  The Lindenbaum
lemma, the truth lemma and model existence need no more than this
(`lindenbaum₀`, `truth_lemma₀`, `model_existence₀`); saturation is exactly the
cut rule, and a cut-free calculus yields a class of this kind. -/
structure IsACC₀ (Ax : Schema Atom Agent) (C : MSet Atom Agent → Prop) : Prop where
  subset : ∀ {S T : MSet Atom Agent}, C S → T ⊆ S → C T
  compact : ∀ {S : MSet Atom Agent},
    (∀ L : List (Formula Atom Agent), (∀ χ ∈ L, S χ) → C (ofList L)) → C S
  atom : ∀ {S : MSet Atom Agent} (a : Atom), C S → ¬ (S (.atom a) ∧ S (.neg (.atom a)))
  negneg : ∀ {S : MSet Atom Agent} {φ : Formula Atom Agent},
    C S → S (.neg (.neg φ)) → C (S.insert φ)
  imp : ∀ {S : MSet Atom Agent} {φ ψ : Formula Atom Agent},
    C S → S (.imp φ ψ) → C (S.insert (.neg φ)) ∨ C (S.insert ψ)
  negimp : ∀ {S : MSet Atom Agent} {φ ψ : Formula Atom Agent},
    C S → S (.neg (.imp φ ψ)) → C ((S.insert φ).insert (.neg ψ))
  box : ∀ {S : MSet Atom Agent} {i : Agent} {φ : Formula Atom Agent},
    C S → S (.neg (.box i φ)) → C ((boxProj i S).insert (.neg φ))
  ax : ∀ {S : MSet Atom Agent} {φ : Formula Atom Agent}, C S → Ax φ → C (S.insert φ)

/-- An abstract consistency class for the multimodal logic axiomatized by
`Ax`: an `IsACC₀` that is saturated.  Structure extension is Isabelle's locale
import, so the facts of `IsACC₀` are reached here through `toIsACC₀`. -/
structure IsACC (Ax : Schema Atom Agent) (C : MSet Atom Agent → Prop) : Prop
    extends IsACC₀ Ax C where
  sat : ∀ {S : MSet Atom Agent} (φ : Formula Atom Agent),
    C S → C (S.insert φ) ∨ C (S.insert (.neg φ))

variable {Ax : Schema Atom Agent} {C : MSet Atom Agent → Prop}

/-- No member of an abstract consistency class contains a formula together
with its negation; the atom condition lifts to all formulas by induction. -/
theorem IsACC₀.not_both (hC : IsACC₀ Ax C) :
    ∀ (φ : Formula Atom Agent) {S : MSet Atom Agent}, C S → S φ → S (neg φ) → False := by
  intro φ
  induction φ with
  | atom a => intro S hS h₁ h₂; exact hC.atom a hS ⟨h₁, h₂⟩
  | neg φ ih => intro S hS h₁ h₂; exact ih (hC.negneg hS h₂) (Or.inl rfl) (Or.inr h₁)
  | imp φ ψ ihφ ihψ =>
      intro S hS h₁ h₂
      have hS' := hC.negimp hS h₂
      rcases hC.imp hS' (Or.inr (Or.inr h₁)) with h | h
      · exact ihφ h (Or.inr (Or.inr (Or.inl rfl))) (Or.inl rfl)
      · exact ihψ h (Or.inl rfl) (Or.inr (Or.inl rfl))
  | box i φ ih => intro S hS h₁ h₂; exact ih (hC.box hS h₂) (Or.inr h₁) (Or.inl rfl)

/-- The same for a saturated class: `IsACC₀.not_both` along the `toIsACC₀`
projection. -/
theorem IsACC.not_both (hC : IsACC Ax C) :
    ∀ (φ : Formula Atom Agent) {S : MSet Atom Agent}, C S → S φ → S (neg φ) → False :=
  hC.toIsACC₀.not_both

/-! ## Maximal members -/

/-- A member of `C` to which no formula can be added without leaving `C`. -/
def Maximal (C : MSet Atom Agent → Prop) (H : MSet Atom Agent) : Prop :=
  C H ∧ ∀ φ, C (H.insert φ) → H φ

namespace Maximal

variable {H : MSet Atom Agent}

/-! ### Without saturation -/

/-- The closure properties of maximal members that need no saturation: no
formula together with its negation, double negation, the two implication
conditions, the schemata, and modus ponens. -/
theorem not_both₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom Agent}
    (h₁ : H φ) (h₂ : H (neg φ)) : False := hC.not_both φ hH.1 h₁ h₂
theorem negneg₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom Agent}
    (h : H (neg (neg φ))) : H φ := hH.2 φ (hC.negneg hH.1 h)
theorem imp_elim₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ ψ : Formula Atom Agent}
    (h : H (imp φ ψ)) : H (neg φ) ∨ H ψ :=
  (hC.imp hH.1 h).elim (fun h' => Or.inl (hH.2 _ h')) (fun h' => Or.inr (hH.2 _ h'))
theorem negimp₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ ψ : Formula Atom Agent}
    (h : H (neg (imp φ ψ))) : H φ ∧ H (neg ψ) := by
  have h' := hC.negimp hH.1 h
  exact ⟨hH.2 φ (hC.subset h' (subset_insert _ _)),
    hH.2 _ (hC.subset h' (insert_mono (subset_insert H φ) _))⟩
theorem ax₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ : Formula Atom Agent} (h : Ax φ) : H φ :=
  hH.2 φ (hC.ax hH.1 h)
theorem mp₀ (hC : IsACC₀ Ax C) (hH : Maximal C H) {φ ψ : Formula Atom Agent}
    (himp : H (imp φ ψ)) (hφ : H φ) : H ψ :=
  (imp_elim₀ hC hH himp).elim (fun h => False.elim (not_both₀ hC hH hφ h)) id

/-! ### With saturation -/

/-- Maximal members are complete. -/
theorem complete (hC : IsACC Ax C) (hH : Maximal C H) (φ : Formula Atom Agent) :
    H φ ∨ H (neg φ) :=
  (hC.sat φ hH.1).elim (fun h => Or.inl (hH.2 φ h)) (fun h => Or.inr (hH.2 _ h))
/-- A formula is a member as soon as its negation is not. -/
theorem neg_of_not_mem (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom Agent}
    (h : ¬ H φ) : H (neg φ) := (complete hC hH φ).resolve_left h
/-- The saturated forms of the closure properties: re-exports of the
subscripted lemmas along the `toIsACC₀` projection. -/
theorem not_both (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom Agent}
    (h₁ : H φ) (h₂ : H (neg φ)) : False := not_both₀ hC.toIsACC₀ hH h₁ h₂
theorem negneg (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom Agent}
    (h : H (neg (neg φ))) : H φ := negneg₀ hC.toIsACC₀ hH h
theorem imp_elim (hC : IsACC Ax C) (hH : Maximal C H) {φ ψ : Formula Atom Agent}
    (h : H (imp φ ψ)) : H (neg φ) ∨ H ψ := imp_elim₀ hC.toIsACC₀ hH h
theorem negimp (hC : IsACC Ax C) (hH : Maximal C H) {φ ψ : Formula Atom Agent}
    (h : H (neg (imp φ ψ))) : H φ ∧ H (neg ψ) := negimp₀ hC.toIsACC₀ hH h
theorem ax (hC : IsACC Ax C) (hH : Maximal C H) {φ : Formula Atom Agent} (h : Ax φ) : H φ :=
  ax₀ hC.toIsACC₀ hH h
/-- Maximal members are closed under modus ponens. -/
theorem mp (hC : IsACC Ax C) (hH : Maximal C H) {φ ψ : Formula Atom Agent}
    (himp : H (imp φ ψ)) (hφ : H φ) : H ψ := mp₀ hC.toIsACC₀ hH himp hφ

end Maximal

/-! ## The Lindenbaum lemma -/

section Lindenbaum

/-- Finite character makes the family of members of `C` above a fixed `S`
closed under unions of nonempty chains.  The counterpart of `UnionN_mem`; it is
`Deep.AbstractConsistency.Union_mem` with the carrier instantiated at multimodal
formulas, the chain vocabulary being the same one. -/
theorem Union_mem (hC : IsACC₀ Ax C) {Ch : (Formula Atom Agent → Prop) → Prop}
    (ch : Deep.AbstractConsistency.Chain Ch) (ne : Ch T₀) (mem : ∀ T, Ch T → C T) :
    C (Deep.AbstractConsistency.Union Ch) := by
  apply hC.compact
  intro L hL
  obtain ⟨T, hT, hTL⟩ := Deep.AbstractConsistency.list_subset_chain ch ne L hL
  exact hC.subset (mem T hT) fun χ hχ => hTL χ hχ

/-- The Lindenbaum lemma without saturation: it uses only closure under
subsets and finite character.  The counterpart of `lindenbaum0`.

This is where the arbitrary carrier of `Deep.AbstractConsistency.zorn` pays: the
Bourbaki--Witt argument never inspects the predicates it orders, so the same
theorem serves multimodal formulas unchanged, exactly as Isabelle's `zornN` is
an abbreviation for `zornP`. -/
theorem lindenbaum₀ (hC : IsACC₀ Ax C) {S : MSet Atom Agent} (hS : C S) :
    ∃ H, Maximal C H ∧ S ⊆ H := by
  obtain ⟨M, ⟨hM, hSM⟩, _, max⟩ :=
    Deep.AbstractConsistency.zorn (A := fun T => C T ∧ S ⊆ T) (S₀ := S)
      ⟨hS, fun _ h => h⟩
      (by
        intro Ch T ch ne mem
        refine ⟨Union_mem hC ch ne fun T' hT' => (mem T' hT').1, ?_⟩
        exact fun χ hχ => ⟨T, ne, (mem T ne).2 χ hχ⟩)
  refine ⟨M, ⟨hM, fun φ hins => ?_⟩, hSM⟩
  have hSins : S ⊆ MSet.insert M φ := fun χ hχ => Or.inr (hSM χ hχ)
  exact max (MSet.insert M φ) ⟨hins, hSins⟩ (fun _ h => Or.inr h) φ (Or.inl rfl)

/-- The Lindenbaum lemma: every member of an abstract consistency class extends
to a maximal member. -/
theorem lindenbaum (hC : IsACC Ax C) {S : MSet Atom Agent} (hS : C S) :
    ∃ H, Maximal C H ∧ S ⊆ H :=
  lindenbaum₀ hC.toIsACC₀ hS

end Lindenbaum

/-! ## The canonical model -/

/-- Admitted worlds: the maximal members of `C`, as a subtype, which is the
universe of the canonical model. -/
def CanonWorld (C : MSet Atom Agent → Prop) : Type (max v w) := {H : MSet Atom Agent // Maximal C H}

/-- Canonical accessibility of agent `i`: `H` sees `H'` when the box projection
of `H` for `i` is contained in `H'`.  The worlds are the subtype of maximal
members, so no clause for a non-maximal set is needed. -/
def canonR (C : MSet Atom Agent → Prop) : Relations Agent (CanonWorld C) :=
  fun i H H' => ∀ φ, H.1 (box i φ) → H'.1 φ

/-- Canonical valuation: membership of the atom. -/
def canonV (C : MSet Atom Agent → Prop) : Valuation Atom (CanonWorld C) := fun a H => H.1 (atom a)

/-- Kripke truth in the canonical model.  Its universe is
`fullUniverse (CanonWorld C)` because the worlds are the subtype of maximal
members, so every world of the model is admitted. -/
abbrev canonEval (C : MSet Atom Agent → Prop) (H : CanonWorld C) (φ : Formula Atom Agent) : Prop :=
  eval (fullUniverse (CanonWorld C)) (canonR C) (canonV C) H φ

section TruthLemma

/-! ## The truth lemma -/

/-- Membership implies truth, and membership of the negation implies falsity,
simultaneously by induction on the formula.  Saturation is not used. -/
theorem truth_lemma₀ (hC : IsACC₀ Ax C) :
    ∀ (φ : Formula Atom Agent) (H : CanonWorld C),
      (H.1 φ → canonEval C H φ) ∧ (H.1 (neg φ) → ¬ canonEval C H φ) := by
  intro φ
  induction φ with
  | atom a => intro H; exact ⟨fun h => h, fun hn h => H.2.not_both₀ hC h hn⟩
  | neg φ ih =>
      intro H
      exact ⟨fun h => (ih H).2 h, fun hnn h => h ((ih H).1 (H.2.negneg₀ hC hnn))⟩
  | imp φ ψ ihφ ihψ =>
      intro H
      constructor
      · intro himp hφ
        rcases H.2.imp_elim₀ hC himp with h | h
        · exact False.elim ((ihφ H).2 h hφ)
        · exact (ihψ H).1 h
      · intro hneg h
        obtain ⟨hφ, hnψ⟩ := H.2.negimp₀ hC hneg
        exact (ihψ H).2 hnψ (h ((ihφ H).1 hφ))
  | box i φ ih =>
      intro H
      constructor
      · intro hbox H' _ hR
        exact (ih H').1 (hR φ hbox)
      · intro hneg h
        obtain ⟨H', hH', hsub⟩ := lindenbaum₀ hC (hC.box H.2.1 hneg)
        exact (ih ⟨H', hH'⟩).2 (hsub _ (Or.inl rfl))
          (h ⟨H', hH'⟩ True.intro fun ψ hψ => hsub ψ (Or.inr hψ))

/-- The truth lemma for abstract consistency classes: `truth_lemma₀` along the
`toIsACC₀` projection. -/
theorem truth_lemma (hC : IsACC Ax C) :
    ∀ (φ : Formula Atom Agent) (H : CanonWorld C),
      (H.1 φ → canonEval C H φ) ∧ (H.1 (neg φ) → ¬ canonEval C H φ) :=
  truth_lemma₀ hC.toIsACC₀

/-! ## The model existence theorem -/

/-- Model existence without saturation: every member of an `IsACC₀` class is
satisfied at some admitted world of the canonical model. -/
theorem model_existence₀ (hC : IsACC₀ Ax C) {S : MSet Atom Agent} (hS : C S) :
    ∃ H : CanonWorld C, ∀ φ, S φ → canonEval C H φ := by
  obtain ⟨H, hH, hsub⟩ := lindenbaum₀ hC hS
  exact ⟨⟨H, hH⟩, fun φ hφ => (truth_lemma₀ hC φ ⟨H, hH⟩).1 (hsub φ hφ)⟩

/-- Every member of an abstract consistency class is satisfied at some admitted
world of the canonical model. -/
theorem model_existence (hC : IsACC Ax C) {S : MSet Atom Agent} (hS : C S) :
    ∃ H : CanonWorld C, ∀ φ, S φ → canonEval C H φ :=
  model_existence₀ hC.toIsACC₀ hS

end TruthLemma

/-! ## Frame conditions of the canonical model, per agent -/

section FrameConditions

variable (hC : IsACC Ax C) (i : Agent)
include hC

/-- T for agent `i` makes the canonical relation of `i` reflexive. -/
theorem canonR_reflexive (hT : ∀ χ, Schema.T i χ → Ax χ) : Reflexive (canonR C i) :=
  fun H φ hbox => H.2.mp hC (H.2.ax hC (hT _ (Schema.T.intro i φ))) hbox

/-- 4 for agent `i` makes the canonical relation of `i` transitive. -/
theorem canonR_transitive (h4 : ∀ χ, Schema.Four i χ → Ax χ) : Transitive (canonR C i) :=
  fun H _ _ hHH' hH'H'' φ hbox =>
    hH'H'' φ (hHH' (box i φ) (H.2.mp hC (H.2.ax hC (h4 _ (Schema.Four.intro i φ))) hbox))

/-- The key step for B and 5: an admitted world containing `□ᵢφ` and `◇ᵢ¬φ`
is impossible. -/
theorem not_box_and_diamond_neg (H : CanonWorld C) (φ : Formula Atom Agent)
    (hbox : H.1 (box i φ)) (hdia : H.1 (diamond i (neg φ))) : False := by
  have hS := hC.negneg (hC.box H.2.1 hdia) (Or.inl rfl)
  exact hC.not_both φ hS (Or.inr (Or.inr hbox)) (Or.inl rfl)

/-- 5 for agent `i` makes the canonical relation of `i` Euclidean. -/
theorem canonR_euclidean (h5 : ∀ χ, Schema.Five i χ → Ax χ) : Euclidean (canonR C i) := by
  intro H H' H'' hHH' hHH'' φ hbox
  apply Classical.byContradiction
  intro hφ
  have hnφ : H''.1 (neg φ) := H''.2.neg_of_not_mem hC hφ
  have hdia : H.1 (diamond i (neg φ)) := by
    rcases H.2.complete hC (box i (neg (neg φ))) with h | h
    · exact False.elim (H''.2.not_both hC hnφ (hHH'' _ h))
    · exact h
  exact not_box_and_diamond_neg hC i H' φ hbox
    (hHH' _ (H.2.mp hC (H.2.ax hC (h5 _ (Schema.Five.intro i (neg φ)))) hdia))

/-- T and 5 for agent `i` make the canonical relation of `i` an
equivalence. -/
theorem canonR_equivalence (hT : ∀ χ, Schema.T i χ → Ax χ) (h5 : ∀ χ, Schema.Five i χ → Ax χ) :
    Deep.Soundness.EquivalenceFrame (canonR C i) :=
  (Deep.Soundness.equivalenceFrame_iff_reflexive_euclidean _).mpr
    ⟨canonR_reflexive hC i hT, canonR_euclidean hC i h5⟩

/-- Seriality: the D instances for `i`, on the subtype of admitted worlds. -/
theorem canonR_serial (hD : ∀ χ, Schema.D i χ → Ax χ) :
    Serial (canonR C i) := by
  intro H
  by_cases hne : Nonempty Atom
  case neg =>
    -- No atoms, hence no formulas: `H` sees itself, vacuously.
    exact ⟨H, fun ψ _ => (Formula.elim_empty (fun a => hne ⟨a⟩) ψ).elim⟩
  obtain ⟨a⟩ := hne
  let φ : Formula Atom Agent := atom a
  have hext : C ((boxProj i H.1).insert (neg (neg φ))) ∨ C ((boxProj i H.1).insert (neg φ)) := by
    rcases H.2.complete hC (box i φ) with hbox | hnbox
    · exact Or.inl (hC.box H.2.1 (H.2.mp hC (H.2.ax hC (hD _ (Schema.D.intro i φ))) hbox))
    · exact Or.inr (hC.box H.2.1 hnbox)
  rcases hext with hS | hS
  · obtain ⟨H', hH', hsub⟩ := lindenbaum hC hS
    exact ⟨⟨H', hH'⟩, fun ψ hψ => hsub ψ (Or.inr hψ)⟩
  · obtain ⟨H', hH', hsub⟩ := lindenbaum hC hS
    exact ⟨⟨H', hH'⟩, fun ψ hψ => hsub ψ (Or.inr hψ)⟩

omit hC in
/-- The interaction axiom `□ᵢφ → □ⱼφ`: the canonical relation of `j` is
contained in that of `i`. -/
theorem canonR_incl (hC : IsACC Ax C) (i j : Agent) (hI : ∀ χ, Schema.Incl i j χ → Ax χ) :
    ∀ H H', canonR C j H H' → canonR C i H H' :=
  fun H _ hR φ hbox => hR φ (H.2.mp hC (H.2.ax hC (hI _ (Schema.Incl.intro i j φ))) hbox)

end FrameConditions

/-! ## Consistent sets -/

/-- A set is inconsistent when a finite list of its members locally derives a
formula together with its negation. -/
def Inconsistent (Ax : Schema Atom Agent) (S : MSet Atom Agent) : Prop :=
  ∃ (L : List (Formula Atom Agent)) (φ : Formula Atom Agent),
    (∀ χ ∈ L, S χ) ∧ (⊢ₘ[Ax] impList L φ) ∧ (⊢ₘ[Ax] impList L (neg φ))

/-- Consistency.  This predicate is what the abstract-consistency machinery
takes as its class `C`, with nothing in between. -/
def Consistent (Ax : Schema Atom Agent) (S : MSet Atom Agent) : Prop := ¬ Inconsistent Ax S

open Deriv

/-- Two lists of members witnessing a formula and its negation make the set
inconsistent. -/
theorem inconsistent_of_lists {S : MSet Atom Agent} {L₁ L₂ : List (Formula Atom Agent)}
    {φ : Formula Atom Agent} (h₁ : ∀ χ ∈ L₁, S χ) (h₂ : ∀ χ ∈ L₂, S χ)
    (d₁ : ⊢ₘ[Ax] impList L₁ φ) (d₂ : ⊢ₘ[Ax] impList L₂ (neg φ)) : Inconsistent Ax S :=
  ⟨L₁ ++ L₂, φ, fun χ hχ => (List.mem_append.mp hχ).elim (h₁ χ) (h₂ χ),
    impList_mono (fun _ hχ => List.mem_append_left _ hχ) d₁,
    impList_mono (fun _ hχ => List.mem_append_right _ hχ) d₂⟩

/-- Discharging an adjoined hypothesis: a list of members of `S.insert φ` can
be replaced by a list of members of `S`, at the price of an antecedent `φ`. -/
theorem extract {S : MSet Atom Agent} {φ γ : Formula Atom Agent} {L : List (Formula Atom Agent)}
    (hL : ∀ χ ∈ L, (S.insert φ) χ) (h : ⊢ₘ[Ax] impList L γ) :
    ∃ L' : List (Formula Atom Agent), (∀ χ ∈ L', S χ) ∧ (⊢ₘ[Ax] impList L' (imp φ γ)) := by
  classical
  refine ⟨L.filter (fun χ => χ ≠ φ), fun χ hχ => ?_, ?_⟩
  · have hχ' := List.mem_filter.mp hχ
    have hne : χ ≠ φ := by simpa using hχ'.2
    exact (hL χ hχ'.1).resolve_left hne
  · show ⊢ₘ[Ax] impList (φ :: L.filter (fun χ => χ ≠ φ)) γ
    refine impList_mono (fun χ hχ => ?_) h
    by_cases hχφ : χ = φ
    · subst hχφ; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hχ, by simpa using hχφ⟩)

/-- If adjoining `φ` makes `S` inconsistent, then `S` locally derives `¬φ`. -/
theorem neg_of_inconsistent_insert {S : MSet Atom Agent} {φ : Formula Atom Agent}
    (h : Inconsistent Ax (S.insert φ)) :
    ∃ L : List (Formula Atom Agent), (∀ χ ∈ L, S χ) ∧ (⊢ₘ[Ax] impList L (neg φ)) := by
  obtain ⟨L, ψ, hL, d₁, d₂⟩ := h
  obtain ⟨L₁, hL₁, e₁⟩ := extract hL d₁
  obtain ⟨L₂, hL₂, e₂⟩ := extract hL d₂
  refine ⟨L₁ ++ L₂, fun χ hχ => (List.mem_append.mp hχ).elim (hL₁ χ) (hL₂ χ), ?_⟩
  exact impList_mp _ (impList_apply _ (reductio φ ψ)
      (impList_mono (fun χ hχ => List.mem_append_left _ hχ) e₁))
    (impList_mono (fun χ hχ => List.mem_append_right _ hχ) e₂)

/-- If adjoining `¬φ` makes `S` inconsistent, then `S` locally derives `φ`. -/
theorem pos_of_inconsistent_insert_neg {S : MSet Atom Agent} {φ : Formula Atom Agent}
    (h : Inconsistent Ax (S.insert (neg φ))) :
    ∃ L : List (Formula Atom Agent), (∀ χ ∈ L, S χ) ∧ (⊢ₘ[Ax] impList L φ) := by
  obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert h
  exact ⟨L, hL, impList_apply _ (dne φ) d⟩

/-! ## Consistency is an abstract consistency class -/

/-- The consistent sets form an abstract consistency class: the instance
`IsACC Ax (Consistent Ax)` is built field by field, in the order `subset`,
`compact`, `atom`, `negneg`, `imp`, `negimp`, `box`, `sat`, `ax`. -/
theorem consistent_acc : IsACC Ax (Consistent Ax) where
  subset := fun hS hTS ⟨L, φ, hL, d₁, d₂⟩ => hS ⟨L, φ, fun χ hχ => hTS χ (hL χ hχ), d₁, d₂⟩
  compact := fun hfin ⟨L, φ, hL, d₁, d₂⟩ => hfin L hL ⟨L, φ, fun _ hχ => hχ, d₁, d₂⟩
  atom := by
    intro S a hS ⟨h₁, h₂⟩
    refine hS ⟨[atom a, neg (atom a)], atom a, fun χ hχ => ?_,
      impList_hyp _ (List.mem_cons_self ..),
      impList_hyp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact h₁
    · rcases List.mem_singleton.mp hχ with rfl; exact h₂
  negneg := by
    intro S φ hS hnn hinc
    obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hinc
    exact hS (inconsistent_of_lists hL (L₂ := [neg (neg φ)])
      (fun χ hχ => by rcases List.mem_singleton.mp hχ with rfl; exact hnn)
      d (impList_hyp _ (List.mem_cons_self ..)))
  imp := by
    intro S φ ψ hS himp
    apply Classical.byContradiction
    intro hboth
    obtain ⟨L₁, hL₁, d₁⟩ := pos_of_inconsistent_insert_neg
      (Classical.byContradiction fun h => hboth (Or.inl h))
    obtain ⟨L₂, hL₂, d₂⟩ := neg_of_inconsistent_insert
      (Classical.byContradiction fun h => hboth (Or.inr h))
    refine hS (inconsistent_of_lists (L₁ := imp φ ψ :: L₁) (φ := ψ) (fun χ hχ => ?_) hL₂
      (impList_apply L₁ (imp_app φ ψ) d₁) d₂)
    rcases List.mem_cons.mp hχ with rfl | hχ
    · exact himp
    · exact hL₁ χ hχ
  negimp := by
    intro S φ ψ hS hneg hinc
    obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hinc
    obtain ⟨L', hL', d'⟩ := extract hL d
    exact hS (inconsistent_of_lists hL' (L₂ := [neg (imp φ ψ)])
      (fun χ hχ => by rcases List.mem_singleton.mp hχ with rfl; exact hneg)
      (impList_imp_trans _ d' (impList_of_theorem _ (dne ψ)))
      (impList_hyp _ (List.mem_cons_self ..)))
  box := by
    intro S i φ hS hneg hinc
    obtain ⟨L, hL, d⟩ := pos_of_inconsistent_insert_neg hinc
    exact hS (inconsistent_of_lists (L₁ := L.map (box i))
      (fun χ hχ => by obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hχ; exact hL ψ hψ)
      (L₂ := [neg (box i φ)])
      (fun χ hχ => by rcases List.mem_singleton.mp hχ with rfl; exact hneg)
      (impList_box i L d) (impList_hyp _ (List.mem_cons_self ..)))
  sat := by
    intro S φ hS
    apply Classical.byContradiction
    intro hboth
    obtain ⟨L₁, hL₁, d₁⟩ := pos_of_inconsistent_insert_neg
      (Classical.byContradiction fun h => hboth (Or.inr h))
    obtain ⟨L₂, hL₂, d₂⟩ := neg_of_inconsistent_insert
      (Classical.byContradiction fun h => hboth (Or.inl h))
    exact hS (inconsistent_of_lists hL₁ hL₂ d₁ d₂)
  ax := by
    intro S φ hS hφ hinc
    obtain ⟨L, hL, d⟩ := neg_of_inconsistent_insert hinc
    exact hS (inconsistent_of_lists hL hL (impList_of_theorem L (Deriv.ax hφ)) d)

/-- An underivable formula has a consistent negation. -/
theorem consistent_single_neg {φ : Formula Atom Agent} (h : ¬ (⊢ₘ[Ax] φ)) :
    Consistent Ax (single (neg φ)) := by
  intro ⟨L, ψ, hL, d₁, d₂⟩
  have hsub : ∀ χ ∈ L, χ ∈ [neg φ] := fun χ hχ => by
    rw [hL χ hχ]; exact List.mem_cons_self ..
  exact h (Deriv.mp (dne φ) (Deriv.mp (Deriv.mp (reductio (neg φ) ψ) (impList_mono hsub d₁))
    (impList_mono hsub d₂)))

/-! ## Completeness -/

section Completeness

/-- The canonical world type of the logic `Ax`. -/
abbrev Canon (Ax : Schema Atom Agent) : Type (max v w) := CanonWorld (Consistent Ax)

/-- Completeness for classes of bounded frames, full-universe form.  The
canonical worlds are a subtype, so the statement is already a full-universe one
and no passage from a bounded universe is needed. -/
theorem complete_full_of_frames {Cls : FrameClass Agent (Canon Ax)}
    (hCls : Cls (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom Agent}
    (h : ∀ (R : Relations Agent (Canon Ax)) (V : Valuation Atom (Canon Ax)) (w : Canon Ax),
      Cls (fullUniverse _) R → eval (fullUniverse _) R V w φ) : ⊢ₘ[Ax] φ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨H, hH⟩ := model_existence consistent_acc (consistent_single_neg hn)
  exact hH _ rfl (h _ _ H hCls)

/-- Completeness for classes of bounded frames. -/
theorem complete_of_frames {Cls : FrameClass Agent (Canon Ax)}
    (hCls : Cls (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom Agent}
    (h : ValidOnFrames (Canon Ax) Cls φ) : ⊢ₘ[Ax] φ :=
  complete_full_of_frames hCls fun R V w hR => h _ R V w hR True.intro

/-- Soundness and completeness, generically: derivability in `Ax` and validity
on the class coincide, with the right-hand side quantified over all world
types. -/
theorem iff_of_frames {Cls : ∀ World : Type (max v w), FrameClass Agent World}
    (hs : ∀ World : Type (max v w), SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom Agent} :
    (⊢ₘ[Ax] φ) ↔ ∀ World : Type (max v w), ValidOnFrames World (Cls World) φ :=
  ⟨fun h World => soundness_theorem_on (hs World) h, fun h => complete_of_frames hc (h _)⟩

/-! ### The canonical relations of the logics -/

section Canonical

variable {Ax : Schema Atom Agent}

/-- The canonical relation of every agent is reflexive when `Ax` contains the
T schemata of KTₙ.  Like the other `canon_` lemmas, it takes an inclusion of
schemata in `Ax`, so that it applies to KTₙ itself and to its extension by
global hypotheses. -/
theorem canon_KTn (h : ∀ χ, KTn χ → Ax χ) : ∀ i, Reflexive (canonR (Consistent Ax) i) :=
  fun i => canonR_reflexive consistent_acc i fun χ hχ => h χ ⟨i, hχ⟩

theorem canon_S4n (h : ∀ χ, S4n χ → Ax χ) :
    ∀ i, Reflexive (canonR (Consistent Ax) i) ∧ Transitive (canonR (Consistent Ax) i) :=
  fun i => ⟨canonR_reflexive consistent_acc i fun χ hχ => h χ (Or.inl ⟨i, hχ⟩),
    canonR_transitive consistent_acc i fun χ hχ => h χ (Or.inr ⟨i, hχ⟩)⟩

theorem canon_S5n (h : ∀ χ, S5n χ → Ax χ) :
    ∀ i, Deep.Soundness.EquivalenceFrame (canonR (Consistent Ax) i) :=
  fun i => canonR_equivalence consistent_acc i (fun χ hχ => h χ (Or.inl ⟨i, hχ⟩))
    (fun χ hχ => h χ (Or.inr ⟨i, hχ⟩))

/-- For KD45ₙ the canonical relation of every agent is serial on the full
universe, transitive and Euclidean.  Seriality is relative to the universe, and
this is the `fullUniverse` instance that weak completeness uses. -/
theorem canon_KD45n (h : ∀ χ, KD45n χ → Ax χ) :
    ∀ i, SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax) i) ∧
      Transitive (canonR (Consistent Ax) i) ∧ Euclidean (canonR (Consistent Ax) i) :=
  fun i => ⟨(serialOn_full_iff _).mpr
      (canonR_serial consistent_acc i fun χ hχ => h χ (Or.inl (Or.inl ⟨i, hχ⟩))),
    canonR_transitive consistent_acc i fun χ hχ => h χ (Or.inl (Or.inr ⟨i, hχ⟩)),
    canonR_euclidean consistent_acc i fun χ hχ => h χ (Or.inr ⟨i, hχ⟩)⟩

theorem canon_KIncl (i j : Agent) (h : ∀ χ, KIncl i j χ → Ax χ) :
    ∀ x y, canonR (Consistent Ax) j x y → canonR (Consistent Ax) i x y :=
  canonR_incl consistent_acc i j h

end Canonical

/-! ### Completeness of the logics -/

/-! ### Soundness and completeness of the logics -/

/-! Kₙ, KTₙ and S4ₙ are sound and complete for all bounded frames, for the
frames all of whose relations are reflexive, and for those all of whose
relations are reflexive and transitive. -/

theorem Kn_iff {φ : Formula Atom Agent} :
    (⊢ₘ[Kn] φ) ↔ ∀ World : Type (max v w), ValidOnFrames World (fun _ _ => True) φ :=
  iff_of_frames (fun _ => Kn_sound) True.intro

theorem KTn_iff {φ : Formula Atom Agent} :
    (⊢ₘ[KTn] φ) ↔ ∀ World : Type (max v w),
      ValidOnFrames World (fun _ R => ∀ i, Reflexive (R i)) φ :=
  iff_of_frames (fun _ => KTn_sound) (canon_KTn fun _ h => h)

theorem S4n_iff {φ : Formula Atom Agent} :
    (⊢ₘ[S4n] φ) ↔ ∀ World : Type (max v w),
      ValidOnFrames World (fun _ R => ∀ i, Reflexive (R i) ∧ Transitive (R i)) φ :=
  iff_of_frames (fun _ => S4n_sound) (canon_S4n fun _ h => h)

/-- S5ₙ, the logic of knowledge of `n` agents, is sound and complete for the
frames whose relations are all equivalences. -/
theorem S5n_iff {φ : Formula Atom Agent} :
    (⊢ₘ[S5n] φ) ↔ ∀ World : Type (max v w),
      ValidOnFrames World (fun _ R => ∀ i, Deep.Soundness.EquivalenceFrame (R i)) φ :=
  iff_of_frames (fun _ => S5n_sound) (canon_S5n fun _ h => h)

/-- KD45ₙ, the logic of belief of `n` agents. -/
theorem KD45n_iff {φ : Formula Atom Agent} :
    (⊢ₘ[KD45n] φ) ↔ ∀ World : Type (max v w),
      ValidOnFrames World
        (fun W R => ∀ i, SerialOn W (R i) ∧ Transitive (R i) ∧ Euclidean (R i)) φ :=
  iff_of_frames (fun _ => KD45n_sound) (canon_KD45n fun _ h => h)

theorem KIncl_iff (i j : Agent) {φ : Formula Atom Agent} :
    (⊢ₘ[KIncl i j] φ) ↔ ∀ World : Type (max v w),
      ValidOnFrames World (fun _ R => ∀ x y, R j x y → R i x y) φ :=
  iff_of_frames (fun _ => KIncl_sound i j) (canon_KIncl i j fun _ h => h)

/-! ### Strong completeness for global consequence -/

/-- Global hypotheses behave exactly like additional axiom schemata: a
derivation from `Γ` in `Ax` is a derivation without hypotheses in the union of
`Ax` and `Γ`. -/
theorem deriv_iff_deriv_union {Γ : Hyps Atom Agent} {φ : Formula Atom Agent} :
    (Γ ⊢ₘ[Ax] φ) ↔ (⊢ₘ[Ax ∪ Γ] φ) := by
  constructor <;> intro h <;> induction h with
  | hyp hφ => first | exact Deriv.ax (Or.inr hφ) | exact False.elim hφ
  | ax hφ => first | exact Deriv.ax (Or.inl hφ) | exact Or.elim hφ Deriv.ax Deriv.hyp
  | h1 φ ψ => exact Deriv.h1 φ ψ
  | h2 φ ψ γ => exact Deriv.h2 φ ψ γ
  | h3 φ ψ => exact Deriv.h3 φ ψ
  | k i φ ψ => exact Deriv.k i φ ψ
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec i _ ih => exact Deriv.nec i ih

/-- The canonical world type of `Ax` with the global hypotheses `Γ`. -/
abbrev CanonHyps (Ax : Schema Atom Agent) (Γ : Hyps Atom Agent) : Type (max v w) := Canon (Ax ∪ Γ)

/-- Strong completeness for classes of bounded frames: in the canonical model
of the union of `Ax` and `Γ` every hypothesis is globally true, so a formula
valid on the class in every model of `Γ` is derivable from `Γ`. -/
theorem strong_complete_of_frames {Γ : Hyps Atom Agent} {Cls : FrameClass Agent (CanonHyps Ax Γ)}
    (hCls : Cls (fullUniverse _) (canonR (Consistent (Ax ∪ Γ)))) {φ : Formula Atom Agent}
    (h : ∀ (W : Universe (CanonHyps Ax Γ)) (R : Relations Agent (CanonHyps Ax Γ))
      (V : Valuation Atom (CanonHyps Ax Γ)),
      Cls W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢ₘ[Ax] φ := by
  rw [deriv_iff_deriv_union]
  apply Classical.byContradiction
  intro hn
  obtain ⟨H, hH⟩ := model_existence consistent_acc (consistent_single_neg hn)
  exact hH _ rfl (h _ _ _ hCls (fun γ hγ K _ =>
    (truth_lemma consistent_acc γ K).1 (K.2.ax consistent_acc (Or.inr hγ))) H True.intro)

/-- Strong completeness of Kₙ.  Each canonical frame condition is established
for the logic extended by `Γ`, which is why the `canon_` lemmas take an
inclusion of schemata. -/
theorem Kn_strong_complete {Γ : Hyps Atom Agent} {φ : Formula Atom Agent}
    (h : ∀ (W : Universe (CanonHyps Kn Γ)) (R : Relations Agent (CanonHyps Kn Γ))
      (V : Valuation Atom (CanonHyps Kn Γ)),
      (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) : Γ ⊢ₘ[Kn] φ :=
  strong_complete_of_frames (Cls := fun _ _ => True) True.intro fun W R V _ hΓ => h W R V hΓ

theorem KTn_strong_complete {Γ : Hyps Atom Agent} {φ : Formula Atom Agent}
    (h : ∀ (W : Universe (CanonHyps KTn Γ)) (R : Relations Agent (CanonHyps KTn Γ))
      (V : Valuation Atom (CanonHyps KTn Γ)),
      (∀ i, Reflexive (R i)) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢ₘ[KTn] φ :=
  strong_complete_of_frames (canon_KTn fun _ hχ => Or.inl hχ) h

theorem S4n_strong_complete {Γ : Hyps Atom Agent} {φ : Formula Atom Agent}
    (h : ∀ (W : Universe (CanonHyps S4n Γ)) (R : Relations Agent (CanonHyps S4n Γ))
      (V : Valuation Atom (CanonHyps S4n Γ)),
      (∀ i, Reflexive (R i) ∧ Transitive (R i)) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢ₘ[S4n] φ :=
  strong_complete_of_frames (canon_S4n fun _ hχ => Or.inl hχ) h

theorem S5n_strong_complete {Γ : Hyps Atom Agent} {φ : Formula Atom Agent}
    (h : ∀ (W : Universe (CanonHyps S5n Γ)) (R : Relations Agent (CanonHyps S5n Γ))
      (V : Valuation Atom (CanonHyps S5n Γ)),
      (∀ i, Deep.Soundness.EquivalenceFrame (R i)) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢ₘ[S5n] φ :=
  strong_complete_of_frames (canon_S5n fun _ hχ => Or.inl hχ) h

theorem KD45n_strong_complete {Γ : Hyps Atom Agent} {φ : Formula Atom Agent}
    (h : ∀ (W : Universe (CanonHyps KD45n Γ)) (R : Relations Agent (CanonHyps KD45n Γ))
      (V : Valuation Atom (CanonHyps KD45n Γ)),
      (∀ i, SerialOn W (R i) ∧ Transitive (R i) ∧ Euclidean (R i)) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢ₘ[KD45n] φ :=
  strong_complete_of_frames (canon_KD45n fun _ hχ => Or.inl hχ) h

/-! ### Transfer to the shallow embeddings -/

/-- Shallow transfer, maximal embedding, generically. -/
theorem iff_maxValid_of_frames {Cls : ∀ World : Type (max v w), FrameClass Agent World}
    (hs : ∀ World : Type (max v w), SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom Agent} :
    (⊢ₘ[Ax] φ) ↔ ∀ (World : Type (max v w)) (W : Universe World) (R : Relations Agent World)
      (V : Valuation Atom World) (w : World), Cls World W R → W w → toMax World φ W R V w :=
  (iff_of_frames hs hc).trans
    ⟨fun h World W R V w hR hw => (eval_iff_toMax φ W R V w).mp (h World W R V w hR hw),
     fun h World W R V w hR hw => (eval_iff_toMax φ W R V w).mpr (h World W R V w hR hw)⟩

/-- Shallow transfer, minimal embedding, generically: only the full-universe
part of the class matters, because the minimal embedding has no universe. -/
theorem iff_minValid_of_frames {Cls : ∀ World : Type (max v w), FrameClass Agent World}
    (hs : ∀ World : Type (max v w), SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom Agent} :
    (⊢ₘ[Ax] φ) ↔ ∀ (World : Type (max v w)) (R : Relations Agent World) (V : Valuation Atom World),
      Cls World (fullUniverse World) R → MinShallow.Valid (toMin R V φ) :=
  ⟨fun h World R V hR w => (eval_full_iff_toMin R V φ w).mp
      (soundness_theorem_on (hs World) h _ R V w hR True.intro),
   fun h => complete_full_of_frames hc fun R V w hR =>
      (eval_full_iff_toMin R V φ w).mpr (h _ R V hR w)⟩

/-! The instances that this module states, for S5ₙ, Kₙ and KD45ₙ. -/

theorem S5n_iff_maxValid {φ : Formula Atom Agent} :
    (⊢ₘ[S5n] φ) ↔ ∀ (World : Type (max v w)) (W : Universe World) (R : Relations Agent World)
      (V : Valuation Atom World) (w : World),
      (∀ i, Deep.Soundness.EquivalenceFrame (R i)) → W w → toMax World φ W R V w :=
  iff_maxValid_of_frames (Cls := fun _ _ R => ∀ i, Deep.Soundness.EquivalenceFrame (R i))
    (fun _ => S5n_sound) (canon_S5n fun _ h => h)

theorem S5n_iff_minValid {φ : Formula Atom Agent} :
    (⊢ₘ[S5n] φ) ↔ ∀ (World : Type (max v w)) (R : Relations Agent World) (V : Valuation Atom World),
      (∀ i, Deep.Soundness.EquivalenceFrame (R i)) → MinShallow.Valid (toMin R V φ) :=
  iff_minValid_of_frames (Cls := fun _ _ R => ∀ i, Deep.Soundness.EquivalenceFrame (R i))
    (fun _ => S5n_sound) (canon_S5n fun _ h => h)

/-- Kₙ proves `φ` exactly when the maximal shallow translation of `φ` holds at
every admitted world of every model. -/
theorem Kn_iff_maxValid {φ : Formula Atom Agent} :
    (⊢ₘ[Kn] φ) ↔ ∀ (World : Type (max v w)) (W : Universe World) (R : Relations Agent World)
      (V : Valuation Atom World) (w : World), True → W w → toMax World φ W R V w :=
  iff_maxValid_of_frames (Cls := fun _ _ _ => True) (fun _ => Kn_sound) True.intro

theorem KD45n_iff_maxValid {φ : Formula Atom Agent} :
    (⊢ₘ[KD45n] φ) ↔ ∀ (World : Type (max v w)) (W : Universe World) (R : Relations Agent World)
      (V : Valuation Atom World) (w : World),
      (∀ i, SerialOn W (R i) ∧ Transitive (R i) ∧ Euclidean (R i)) → W w →
        toMax World φ W R V w :=
  iff_maxValid_of_frames
    (Cls := fun _ W R => ∀ i, SerialOn W (R i) ∧ Transitive (R i) ∧ Euclidean (R i))
    (fun _ => KD45n_sound) (canon_KD45n fun _ h => h)

end Completeness

end PML.Multi
