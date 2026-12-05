-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Faithfulness
import PML.Simp

/-!
# Bisimulation invariance and the Hennessy–Milner theorem

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_bisimulation.thy`.

Bisimulations are the fundamental notion of model equivalence for modal logic.
This module proves, for the bounded Kripke semantics of the deep embedding:

* *bisimulation invariance*: bisimilar worlds satisfy the same formulas;
* through the faithfulness theorems, the same for the translated formulas of
  both shallow embeddings;
* the *Hennessy–Milner theorem*: on image-finite models, modal equivalence is
  itself a bisimulation, so that two worlds of such models are modally
  equivalent exactly when they are bisimilar.

The invariance theorem is a statement *about* formulas, by induction over the
formula datatype, and is therefore specific to the deep embedding.  The
shallow embeddings have no formula objects to quantify over; for them the
result is available only formula by formula, or through the translation.

Bisimulations relate two bounded models.  The admissibility predicates `W₁`
and `W₂` enter the forth and back conditions: only admitted successors need
matching, exactly as `□` only quantifies over admitted worlds.

**Image-finiteness is the existence of a list, not finiteness of a set.**
`ImageFinite W R` asks for a list of the admitted successors of every world.
The two formulations are interderivable, so neither `hennessy_milner` nor
`modEquiv_iff_bisim` is made weaker or stronger by the choice; what the list
buys is a *constructive* witness, an actual enumeration of the successors,
which is what the construction of the separating formula consumes.  That
formula is accordingly built by induction over the *list*, and the big
conjunction of the separating formulas is the explicit function `conjList`
rather than a fold over a finite set.

`exists_separating_list`, `modEquiv_forth`, `hennessy_milner` and
`modEquiv_iff_bisim` ask for `[Nonempty Atom]`, needed to build the base
formula `top a` of the empty conjunction for some atom `a`.  The hypothesis is
not an artefact: over an empty atom type there is no formula at all, so any
two worlds are modally equivalent while not every pair of them is bisimilar,
and the theorem fails.  `Nonempty` suffices because the atom is only needed
inside a proof, where `Nonempty.elim` costs no axiom.

**A structure, not an inductive predicate.**  `Bisim` is a `Prop`-valued
`structure` with the three fields `atoms`, `forth` and `back`, each taking
the two related worlds implicitly, so that `hZ.atoms hwv a`, `hZ.forth` and
`hZ.back` apply to a proof of `Z w v` without the worlds being named.  The
projections come with the declaration, and a bisimulation is built by a
`where` block or an anonymous constructor.  The Isabelle counterpart is an
`inductive` predicate whose one introduction rule has these three fields as
its premises.

**Two world types.**  `World₁ : Type u₁` and `World₂ : Type u₂` are
independent universe parameters, with `Atom : Type v` a third, so the models
a bisimulation relates need not have world types in the same universe.  And
`ModEquiv` is a `def` into `Prop`, hence a relation like any other, which is
what lets `hennessy_milner` hand it to `Bisim` as its `Z`.

**Names.**  Everything lives in `PML.Deep.Bisimulation`, so `Bisim`,
`ModEquiv`, `ImageFinite`, `conjList` and `invariance` need no suffix, and
`Bisim.symm` and `ModEquiv.symm` are reached by dot notation — `hwv.symm` is
what the `back` field of `hennessy_milner` uses.  Isabelle
flattens the same names to `Bisim_symm`, `conjListP` and `bisim_invariance`.

**Reading the proofs.**  `invariance` is an `induction φ with` after a single
`intro φ`, so that the worlds stay quantified in the induction hypothesis;
the box case is the only one with content, and it uses `hZ.back` in the
forward direction and `hZ.forth` in the backward one, the swap being the
whole point.  `exists_separating` is a `Classical.byContradiction` closed by
`grind [eval]`, and `exists_separating_list` an induction over the *list* of
worlds whose base case is the formula `top a`; `modEquiv_forth` is a
`Classical.byContradiction` that contradicts the absence of a matching
successor with the diamond of the separating formula, and `imageFinite_of_list` needs
`classical` as well, to decide `W v ∧ R w v` before `List.filter` applies.
The rewrites `eval_conj` and `eval_diamond` of `PML.ModalSimp.Deep` are used
throughout, which is why `PML.Simp` is among the imports.
-/

namespace PML.Deep.Bisimulation

universe u₁ u₂ v

open PML
open PML.Deep
open PML.Deep.Formula

variable {Atom : Type v} {World₁ : Type u₁} {World₂ : Type u₂}

/-! ## Bisimulations -/

/-- A bisimulation between two bounded models.  Its three fields are
definitional projections, so `hZ.forth` applies directly in a proof term; the
anonymous constructor builds the record from the three conditions. -/
structure Bisim (W₁ : Universe World₁) (R₁ : Relation World₁) (V₁ : Valuation Atom World₁)
    (W₂ : Universe World₂) (R₂ : Relation World₂) (V₂ : Valuation Atom World₂)
    (Z : World₁ → World₂ → Prop) : Prop where
  /-- Related worlds agree on all atoms. -/
  atoms : ∀ {w v}, Z w v → ∀ a, V₁ a w ↔ V₂ a v
  /-- Every admitted successor on the left is matched by one on the right. -/
  forth : ∀ {w v}, Z w v → ∀ w', W₁ w' → R₁ w w' → ∃ v', W₂ v' ∧ R₂ v v' ∧ Z w' v'
  /-- Every admitted successor on the right is matched by one on the left. -/
  back : ∀ {w v}, Z w v → ∀ v', W₂ v' → R₂ v v' → ∃ w', W₁ w' ∧ R₁ w w' ∧ Z w' v'

/-- Modal equivalence: two worlds satisfy the same deep formulas. -/
def ModEquiv (W₁ : Universe World₁) (R₁ : Relation World₁) (V₁ : Valuation Atom World₁)
    (W₂ : Universe World₂) (R₂ : Relation World₂) (V₂ : Valuation Atom World₂)
    (w : World₁) (v : World₂) : Prop :=
  ∀ φ : Formula Atom, eval W₁ R₁ V₁ w φ ↔ eval W₂ R₂ V₂ v φ

variable {W₁ : Universe World₁} {R₁ : Relation World₁} {V₁ : Valuation Atom World₁}
variable {W₂ : Universe World₂} {R₂ : Relation World₂} {V₂ : Valuation Atom World₂}

/-! ## Bisimulation invariance -/

/-- Bisimilar worlds satisfy the same formulas. -/
theorem invariance {Z : World₁ → World₂ → Prop} (hZ : Bisim W₁ R₁ V₁ W₂ R₂ V₂ Z) :
    ∀ (φ : Formula Atom) {w : World₁} {v : World₂}, Z w v →
      (eval W₁ R₁ V₁ w φ ↔ eval W₂ R₂ V₂ v φ) := by
  intro φ
  induction φ with
  | atom a => intro w v hwv; exact hZ.atoms hwv a
  | neg φ ih => intro w v hwv; exact not_congr (ih hwv)
  | imp φ ψ ihφ ihψ => intro w v hwv; exact imp_congr (ihφ hwv) (ihψ hwv)
  | box φ ih =>
      intro w v hwv
      constructor
      · intro h v' hv' hvv'
        obtain ⟨w', hw', hww', hZ'⟩ := hZ.back hwv v' hv' hvv'
        exact (ih hZ').mp (h w' hw' hww')
      · intro h w' hw' hww'
        obtain ⟨v', hv', hvv', hZ'⟩ := hZ.forth hwv w' hw' hww'
        exact (ih hZ').mpr (h v' hv' hvv')

/-- Bisimilar worlds are modally equivalent. -/
theorem modEquiv_of_bisim {Z : World₁ → World₂ → Prop} (hZ : Bisim W₁ R₁ V₁ W₂ R₂ V₂ Z)
    {w : World₁} {v : World₂} (hwv : Z w v) : ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w v :=
  fun φ => invariance hZ φ hwv

/-- Invariance for the maximal shallow embedding, through faithfulness. -/
theorem invariance_max {Z : World₁ → World₂ → Prop} (hZ : Bisim W₁ R₁ V₁ W₂ R₂ V₂ Z)
    (φ : Formula Atom) {w : World₁} {v : World₂} (hwv : Z w v) :
    Translation.toMax World₁ φ W₁ R₁ V₁ w ↔ Translation.toMax World₂ φ W₂ R₂ V₂ v :=
  ((PML.Faithfulness.deep_max_pointwise φ W₁ R₁ V₁ w).symm.trans (invariance hZ φ hwv)).trans
    (PML.Faithfulness.deep_max_pointwise φ W₂ R₂ V₂ v)

/-- Invariance for the minimal shallow embedding, through faithfulness: the
minimal embedding has the full universe, so the bisimulation is one between
the full models. -/
theorem invariance_min {Z : World₁ → World₂ → Prop}
    (hZ : Bisim (fullUniverse World₁) R₁ V₁ (fullUniverse World₂) R₂ V₂ Z)
    (φ : Formula Atom) {w : World₁} {v : World₂} (hwv : Z w v) :
    Translation.toMin R₁ V₁ φ w ↔ Translation.toMin R₂ V₂ φ v :=
  ((PML.Faithfulness.deep_min_pointwise R₁ V₁ φ w).symm.trans (invariance hZ φ hwv)).trans
    (PML.Faithfulness.deep_min_pointwise R₂ V₂ φ v)

/-! ## Elementary bisimulations -/

/-- Equality is a bisimulation of a model with itself. -/
theorem Bisim.refl (W : Universe World₁) (R : Relation World₁) (V : Valuation Atom World₁) :
    Bisim W R V W R V (fun w v => w = v) where
  atoms := by rintro w v rfl a; exact Iff.rfl
  forth := by rintro w v rfl w' hw' hww'; exact ⟨w', hw', hww', rfl⟩
  back := by rintro w v rfl v' hv' hvv'; exact ⟨v', hv', hvv', rfl⟩

/-- The converse of a bisimulation is a bisimulation. -/
theorem Bisim.symm {Z : World₁ → World₂ → Prop} (hZ : Bisim W₁ R₁ V₁ W₂ R₂ V₂ Z) :
    Bisim W₂ R₂ V₂ W₁ R₁ V₁ (fun v w => Z w v) where
  atoms := fun hvw a => (hZ.atoms hvw a).symm
  forth := fun hvw v' hv' hvv' => hZ.back hvw v' hv' hvv'
  back := fun hvw w' hw' hww' => hZ.forth hvw w' hw' hww'

/-- Modal equivalence is symmetric. -/
theorem ModEquiv.symm {w : World₁} {v : World₂} (h : ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w v) :
    ModEquiv W₂ R₂ V₂ W₁ R₁ V₁ v w :=
  fun φ => (h φ).symm

/-! ## Image-finiteness -/

/-- A bounded model is image-finite when the admitted successors of every
world are given by a list.  Stated this way the condition hands its user an
enumeration of the successors, which is what the proofs below need. -/
def ImageFinite (W : Universe World₁) (R : Relation World₁) : Prop :=
  ∀ w, ∃ L : List World₁, ∀ v, (W v ∧ R w v) ↔ v ∈ L

/-- A model whose world type is exhausted by a list is image-finite; the
successor list is obtained by filtering. -/
theorem imageFinite_of_list (L : List World₁) (hL : ∀ w, w ∈ L)
    (W : Universe World₁) (R : Relation World₁) : ImageFinite W R := by
  classical
  intro w
  refine ⟨L.filter (fun v => decide (W v ∧ R w v)), ?_⟩
  intro v
  simp [List.mem_filter, hL]

/-! ## The Hennessy–Milner theorem -/

/-- Two worlds that are not modally equivalent are separated by a formula true
at the first and false at the second. -/
theorem exists_separating {w : World₁} {v : World₂}
    (h : ¬ ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w v) :
    ∃ ψ : Formula Atom, eval W₁ R₁ V₁ w ψ ∧ ¬ eval W₂ R₂ V₂ v ψ :=
  Classical.byContradiction fun hno => h fun φ => by
    have h₁ := not_exists.mp hno φ
    have h₂ := not_exists.mp hno (neg φ)
    grind [eval]

/-- A world that is modally inequivalent to each member of a list of worlds
is separated from all of them by a single formula, the conjunction of the
separating formulas.  The base formula of the empty conjunction is `top a`
for an atom `a`, which is where `[Nonempty Atom]` is used: over an empty atom
type any two worlds would be modally equivalent without being bisimilar. -/
theorem exists_separating_list [Nonempty Atom] (w : World₁) :
    ∀ L : List World₂, (∀ v ∈ L, ¬ ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w v) →
      ∃ χ : Formula Atom, eval W₁ R₁ V₁ w χ ∧ ∀ v ∈ L, ¬ eval W₂ R₂ V₂ v χ := by
  intro L
  induction L with
  | nil =>
      intro _
      obtain ⟨a⟩ := ‹Nonempty Atom›
      exact ⟨top a, fun h => h, fun _ h => absurd h List.not_mem_nil⟩
  | cons v L ih =>
      intro hL
      obtain ⟨χ, hwχ, hLχ⟩ := ih (fun v' hv' => hL v' (List.mem_cons_of_mem v hv'))
      obtain ⟨ψ, hwψ, hvψ⟩ := exists_separating (hL v (List.mem_cons_self ..))
      refine ⟨conj ψ χ, ?_, ?_⟩
      · exact (PML.ModalSimp.Deep.eval_conj _ _ _ _ _ _).mpr ⟨hwψ, hwχ⟩
      · intro v' hv' hconj
        rw [PML.ModalSimp.Deep.eval_conj] at hconj
        rcases List.mem_cons.mp hv' with rfl | hv'
        · exact hvψ hconj.1
        · exact hLχ v' hv' hconj.2

/-- The forth condition for modal equivalence on an image-finite target. -/
theorem modEquiv_forth [Nonempty Atom] (h₂ : ImageFinite W₂ R₂) {w : World₁} {v : World₂}
    (hwv : ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w v) (w' : World₁) (hw' : W₁ w') (hww' : R₁ w w') :
    ∃ v', W₂ v' ∧ R₂ v v' ∧ ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w' v' := by
  obtain ⟨L, hL⟩ := h₂ v
  apply Classical.byContradiction
  intro hno
  have hsep : ∀ v' ∈ L, ¬ ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w' v' := by
    intro v' hv' heq
    obtain ⟨hW, hR⟩ := (hL v').mpr hv'
    exact hno ⟨v', hW, hR, heq⟩
  obtain ⟨χ, hw'χ, hLχ⟩ := exists_separating_list w' L hsep
  have hdia : eval W₁ R₁ V₁ w (diamond χ) :=
    (PML.ModalSimp.Deep.eval_diamond _ _ _ _ _).mpr ⟨w', hw', hww', hw'χ⟩
  have hdia' := (PML.ModalSimp.Deep.eval_diamond _ _ _ _ _).mp ((hwv (diamond χ)).mp hdia)
  obtain ⟨v', hv', hvv', hv'χ⟩ := hdia'
  exact hLχ v' ((hL v').mp ⟨hv', hvv'⟩) hv'χ

/-- The Hennessy–Milner theorem: on image-finite models, modal equivalence is
a bisimulation. -/
theorem hennessy_milner [Nonempty Atom] (h₁ : ImageFinite W₁ R₁) (h₂ : ImageFinite W₂ R₂) :
    Bisim W₁ R₁ V₁ W₂ R₂ V₂ (ModEquiv W₁ R₁ V₁ W₂ R₂ V₂) where
  atoms := fun hwv a => hwv (atom a)
  forth := fun hwv w' hw' hww' => modEquiv_forth h₂ hwv w' hw' hww'
  back := fun hwv v' hv' hvv' => by
    obtain ⟨w', hw', hww', h⟩ := modEquiv_forth h₁ hwv.symm v' hv' hvv'
    exact ⟨w', hw', hww', h.symm⟩

/-- On image-finite models, two worlds are modally equivalent exactly when
some bisimulation relates them. -/
theorem modEquiv_iff_bisim [Nonempty Atom] (h₁ : ImageFinite W₁ R₁) (h₂ : ImageFinite W₂ R₂)
    (w : World₁) (v : World₂) :
    ModEquiv W₁ R₁ V₁ W₂ R₂ V₂ w v ↔ ∃ Z, Bisim W₁ R₁ V₁ W₂ R₂ V₂ Z ∧ Z w v :=
  ⟨fun h => ⟨_, hennessy_milner h₁ h₂, h⟩, fun ⟨_, hZ, hwv⟩ => modEquiv_of_bisim hZ hwv⟩

end PML.Deep.Bisimulation
