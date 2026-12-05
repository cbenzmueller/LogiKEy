-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.AbstractConsistency
import PML.Soundness

/-!
# Model existence

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_model_existence.thy`.

Every member of an abstract consistency class is satisfiable in a Kripke
model whose accessibility relation has the frame properties corresponding to
the schemata admitted by the class (BBK Theorem 6.34, here for propositional
modal logic).

The canonical model has the maximal members of the class as worlds, the box
projection as accessibility (`H R H'` iff `{φ | □φ ∈ H} ⊆ H'`), and
membership as valuation.  The truth lemma shows that membership and Kripke
truth coincide at every world.  The frame conditions are derived from the
schema conditions by the usual canonical-model arguments, which only need the
closure properties of maximal members established in
`PML.AbstractConsistency`.

The worlds are carved out as the subtype `CanonWorld C = {H // Maximal C H}`,
so the frame conditions are asserted of `canonR C` on the whole of that type
and `canonEval` evaluates over its full carrier.

**The two abstract consistency classes.**  `IsACC₀` is a `structure` in `Prop`
with eight fields, `IsACC extends IsACC₀` adds saturation as a ninth, and the
split is used: `truth_lemma₀` and `model_existence₀` take the smaller class,
and their saturated forms are one-liners along `hC.toIsACC₀`, the parent
projection that `extends` generates.  Isabelle mirrors the pair as
`locale IsACC0` and `locale IsACC = IsACC0 + sat`, where that projection is
locale import and the hypothesis `hC` is the locale context rather than an
argument.  Here it is an argument, `IsACC` being a structure and not a `class`:
there is no instance search, so `hC` travels explicitly to every use.  The
section `FrameConditions` declares it as `variable (hC : IsACC Ax C)` and then
`include hC`, which puts it into every theorem of that section — the nearest
Lean comes to a locale, and the dual of the `omit` of `PML.Completeness`.

**Reading the proofs.**  The subtype lives in `Type v`, the universe of the atom
type, so the `∀ World : Type v` statements of `PML.Completeness` instantiate at
it.  A world is used through projections: `H.1` is the formula predicate, `H.2`
its maximality, and `H.2.1`, `H.2.mp` and `H.2.complete` are fields of
`Maximal`, where the parallel theory carries that hypothesis by hand and needs
a `canonEval_full_iff` that pairs with nothing here.  The truth lemma is an
`induction φ with` over the four constructors, each case a term; its box case
builds a world `⟨H', hH'⟩` out of `lindenbaum₀`, and `Classical.byContradiction`
opens the arguments for B and 5.  No search tactic
appears in the module, where the parallel theory leaves these steps to `metis`
and `auto`.

The Lindenbaum lemma of `PML.AbstractConsistency` runs through `zorn`, so
nothing here constrains the atom type.  `canonR_reflexive_of_boxT` derives
reflexivity from Fitting's T condition without an abstract consistency class
at all.
-/

namespace PML.Deep.ModelExistence

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.AbstractConsistency
open PML.Deep.AbstractConsistency.FormulaSet

variable {Atom : Type v} {Ax : Schema Atom} {C : FormulaSet Atom → Prop}

/-! ## The canonical model -/

/-- Canonical worlds: the maximal members of `C`, carved out of the formula
predicates as a subtype. -/
def CanonWorld (C : FormulaSet Atom → Prop) : Type v := {H : FormulaSet Atom // Maximal C H}

/-- Canonical accessibility: `H` sees `H'` when the box projection of `H` is
contained in `H'`. -/
def canonR (C : FormulaSet Atom → Prop) : Relation (CanonWorld C) :=
  fun H H' => ∀ φ, H.1 (box φ) → H'.1 φ

/-- Canonical valuation: membership of the atom. -/
def canonV (C : FormulaSet Atom → Prop) : Valuation Atom (CanonWorld C) :=
  fun a H => H.1 (atom a)

/-- Kripke truth in the canonical model.  The universe is the full carrier of
`CanonWorld C`, the worlds having already been cut down to the maximal members
of `C` by the subtype. -/
abbrev canonEval (C : FormulaSet Atom → Prop) (H : CanonWorld C) (φ : Formula Atom) :
    Prop :=
  eval (fullUniverse (CanonWorld C)) (canonR C) (canonV C) H φ

/-! ## The truth lemma -/

section TruthLemma

/-- Membership implies truth, and membership of the negation implies falsity,
simultaneously by induction on the formula.  Saturation is not used. -/
theorem truth_lemma₀ (hC : IsACC₀ Ax C) :
    ∀ (φ : Formula Atom) (H : CanonWorld C),
      (H.1 φ → canonEval C H φ) ∧ (H.1 (neg φ) → ¬ canonEval C H φ) := by
  intro φ
  induction φ with
  | atom a =>
      intro H
      refine ⟨fun h => h, ?_⟩
      intro hneg h
      exact H.2.not_both₀ hC h hneg
  | neg φ ih =>
      intro H
      refine ⟨fun h => (ih H).2 h, ?_⟩
      intro hnn h
      exact h ((ih H).1 (H.2.negneg₀ hC hnn))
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
  | box φ ih =>
      intro H
      constructor
      · intro hbox H' _ hR
        exact (ih H').1 (hR φ hbox)
      · intro hneg h
        have hS : C ((boxProj H.1).insert (neg φ)) := hC.box H.2.1 hneg
        obtain ⟨H', hH', hsub⟩ := lindenbaum₀ hC hS
        let w : CanonWorld C := ⟨H', hH'⟩
        have hR : canonR C H w := fun ψ hψ => hsub ψ (Or.inr hψ)
        have hnφ : w.1 (neg φ) := hsub _ (Or.inl rfl)
        exact (ih w).2 hnφ (h w True.intro hR)

/-! ## The truth lemma with saturation -/

/-- The truth lemma for abstract consistency classes. -/
theorem truth_lemma (hC : IsACC Ax C) :
    ∀ (φ : Formula Atom) (H : CanonWorld C),
      (H.1 φ → canonEval C H φ) ∧ (H.1 (neg φ) → ¬ canonEval C H φ) :=
  truth_lemma₀ hC.toIsACC₀

/-- Membership and truth coincide at every canonical world. -/
theorem mem_iff_canonEval (hC : IsACC Ax C) (φ : Formula Atom) (H : CanonWorld C) :
    H.1 φ ↔ canonEval C H φ := by
  constructor
  · exact (truth_lemma hC φ H).1
  · intro h
    rcases H.2.complete hC φ with hφ | hnφ
    · exact hφ
    · exact False.elim ((truth_lemma hC φ H).2 hnφ h)

end TruthLemma

/-! ## Frame conditions of the canonical model -/

section FrameConditions₀

variable (hC : IsACC₀ Ax C)
include hC

/-- T makes the canonical relation reflexive. -/
theorem canonR_reflexive (hT : ∀ χ, Schema.T χ → Ax χ) : Reflexive (canonR C) := by
  intro H φ hbox
  exact H.2.mp₀ hC (H.2.ax₀ hC (hT _ (Schema.T.intro φ))) hbox

/-- 4 makes the canonical relation transitive. -/
theorem canonR_transitive (h4 : ∀ χ, Schema.Four χ → Ax χ) : Transitive (canonR C) := by
  intro H H' H'' hHH' hH'H'' φ hbox
  have hbb : H.1 (box (box φ)) :=
    H.2.mp₀ hC (H.2.ax₀ hC (h4 _ (Schema.Four.intro φ))) hbox
  exact hH'H'' φ (hHH' (box φ) hbb)

/-- The key step for B and 5: a world containing `□φ` and `◇¬φ` is
impossible. -/
theorem not_box_and_diamond_neg (H : CanonWorld C) (φ : Formula Atom)
    (hbox : H.1 (box φ)) (hdia : H.1 (diamond (neg φ))) : False := by
  have hS : C ((boxProj H.1).insert (neg (neg (neg φ)))) := hC.box H.2.1 hdia
  have hS' : C (((boxProj H.1).insert (neg (neg (neg φ)))).insert (neg φ)) :=
    hC.negneg hS (Or.inl rfl)
  exact hC.not_both φ hS' (Or.inr (Or.inr hbox)) (Or.inl rfl)

end FrameConditions₀

section FrameConditions

variable (hC : IsACC Ax C)
include hC

/-- B makes the canonical relation symmetric. -/
theorem canonR_symmetric (hB : ∀ χ, Schema.B χ → Ax χ) : Symmetric (canonR C) := by
  intro H H' hHH' φ hbox
  apply Classical.byContradiction
  intro hφ
  have hnφ : H.1 (neg φ) := H.2.neg_of_not_mem hC hφ
  have hbd : H.1 (box (diamond (neg φ))) :=
    H.2.mp hC (H.2.ax hC (hB _ (Schema.B.intro (neg φ)))) hnφ
  exact not_box_and_diamond_neg hC.toIsACC₀ H' φ hbox (hHH' _ hbd)

/-- 5 makes the canonical relation Euclidean.  The step that derives
`◇¬φ ∈ H` needs the completeness of maximal members. -/
theorem canonR_euclidean (h5 : ∀ χ, Schema.Five χ → Ax χ) : Euclidean (canonR C) := by
  intro H H' H'' hHH' hHH'' φ hbox
  apply Classical.byContradiction
  intro hφ
  have hnφ : H''.1 (neg φ) := H''.2.neg_of_not_mem hC hφ
  have hdia : H.1 (diamond (neg φ)) := by
    rcases H.2.complete hC (box (neg (neg φ))) with h | h
    · exact False.elim (H''.2.not_both hC hnφ (hHH'' _ h))
    · exact h
  have hbd : H.1 (box (diamond (neg φ))) :=
    H.2.mp hC (H.2.ax hC (h5 _ (Schema.Five.intro (neg φ)))) hdia
  exact not_box_and_diamond_neg hC.toIsACC₀ H' φ hbox (hHH' _ hbd)

/-- T and 5 make the canonical relation an equivalence. -/
theorem canonR_equivalence (hT : ∀ χ, Schema.T χ → Ax χ)
    (h5 : ∀ χ, Schema.Five χ → Ax χ) : Soundness.EquivalenceFrame (canonR C) :=
  (Soundness.equivalenceFrame_iff_reflexive_euclidean _).mpr
    ⟨canonR_reflexive hC.toIsACC₀ hT, canonR_euclidean hC h5⟩

end FrameConditions

/-! ## The model existence theorem without saturation -/

/-- Model existence without saturation: every member of an `IsACC₀` class is
satisfied at some world of the canonical model. -/
theorem model_existence₀ (hC : IsACC₀ Ax C) {S : FormulaSet Atom}
    (hS : C S) : ∃ H : CanonWorld C, ∀ φ, S φ → canonEval C H φ := by
  obtain ⟨H, hH, hsub⟩ := lindenbaum₀ hC hS
  refine ⟨⟨H, hH⟩, ?_⟩
  intro φ hφ
  exact (truth_lemma₀ hC φ ⟨H, hH⟩).1 (hsub φ hφ)

/-! ## The model existence theorem -/

/-- Model existence: every member of an abstract consistency class is
satisfied at some world of the canonical model. -/
theorem model_existence (hC : IsACC Ax C) {S : FormulaSet Atom}
    (hS : C S) : ∃ H : CanonWorld C, ∀ φ, S φ → canonEval C H φ :=
  model_existence₀ hC.toIsACC₀ hS

/-! ## Reflexivity from Fitting's T condition -/

/-- Fitting's T condition makes the canonical relation reflexive, without
saturation: `□φ ∈ H` allows adjoining `φ`, so `φ ∈ H` by maximality. -/
theorem canonR_reflexive_of_boxT (hT : BoxT C) : Reflexive (canonR C) :=
  fun H φ hbox => H.2.2 φ (hT H.2.1 hbox)

/-- And the condition `Box4` for the schema 4 makes it transitive, by the same step: `□φ ∈ H`
allows adjoining `□□φ`, so `□□φ ∈ H` by maximality, which puts `□φ` in every
successor of `H` and `φ` in every successor of that.  Like the T condition it
needs no abstract consistency class.  The counterpart of
`canonRP_transitive_of_box4`. -/
theorem canonR_transitive_of_box4 (h4 : Box4 C) : Transitive (canonR C) := by
  intro x _ _ h₁ h₂ φ hbox
  exact h₂ φ (h₁ (box φ) (x.2.2 (box (box φ)) (h4 x.2.1 hbox)))

end PML.Deep.ModelExistence
