-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Subformulas
import PML.Soundness
import PML.Cube

/-!
# Filtration

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_filtration.thy`.
The finite model property built on it is in `PML.FiniteModelProperty`.

A model `(W, R, V)` is filtered through a subformula-closed list `S` of
formulas.  A filtered world *is* the `S`-theory of an admitted world, so no
quotient is needed: two filtered worlds are equal when they have the same
theory.  There are at most `2 ^ S.length` of them (`fworld_finite`), a bound
that for the duplicate-free list `S = subformulas φ` of `PML.Subformulas`
counts the distinct subformulas, and every relation satisfying the two
filtration conditions (`IsFiltration`) preserves truth of the members of `S`
(`filtration_lemma`).

Three filtrations are given, after Chellas, *Modal Logic*, Sects. 3.5 and 3.6:

* the smallest one, which preserves reflexivity, symmetry and seriality;
* Lemmon's transitive one, which preserves reflexivity and seriality of a
  transitive source;
* the equivalence one, for equivalence relations.

**The filtered worlds are a type.**  `FWorld W R V S` is the subtype
`{T : Formula Atom → Prop // ∃ w, W w ∧ T = theory W R V S w}` of the formula
predicates, so a filtered world carries its own admissibility: `T.1` is the
theory and `T.2` the proof that some admitted world has it, which is how the
box case of `filtration_lemma` recovers the world behind a filtered world it
was handed.  Neither projection needs a lemma, and `Subtype.ext` turns equality
of filtered worlds into equality of theories, which is the one step
`T = fw W R V S w hw` of that proof.  The filtered model is evaluated on
`fullUniverse (FWorld W R V S)`, the universe being the whole type, so the
frame conditions of `PML.Semantics` say of the filtered relation exactly what
is wanted and nothing is relativised: `smallest_serial` concludes the
unrelativised `Serial` from the source's `SerialOn W R`, `lemmon_serial` does
the same, and `eqv_equivalence` is an `EquivalenceFrame` outright.

Isabelle has no `typedef` that may depend on the term parameters `W`, `R`, `V`
and `S`, and renders the same construction as a *universe predicate* `FWorldP`
inside the type of formula predicates, where the canonical worlds of
`PMLinHOL_poly_completeness` already live.  What this module reads off a type
is stated there: `FWorldP_theoryP`, `FWorldP_obtain` and `FWorldP_mem` do the
work of `T.1` and `T.2`, the `back` condition and the two seriality theorems
are relativised to `FWorldP`, and the eight declarations around `extIdP` —
which extends a filtration by the identity outside the filtered universe so
that the global frame conditions hold of it — have no counterpart here at all.
Only `fw` goes the other way, splitting over there into the term `theoryP` and
the lemma `FWorldP_theoryP`.

**The universe of the filtered type.**  The source worlds are an arbitrary
`World : Type u`, but `FWorld` is a subtype of `Formula Atom → Prop` and
therefore lies in `Type v`, the universe of the atoms.  Filtration thus brings
a model down from `u` to `v`, which is what lets the filtered model instantiate
the `∃ World : Type v` of `FiniteCountermodel` in `PML.FiniteModelProperty`.
HOL has neither universes nor quantification over types, so the Isabelle
statements are schematic in one world type variable instead.

**`IsFiltration` is a structure** with the two fields `forth` and `back`.  A
hypothesis is used as `hf.forth` and `hf.back`, definitional projections both,
and the three `isFiltration_*` theorems are proved by `where` syntax, field by
field.  Its counterpart `IsFiltrationP` is an `inductive` predicate: the
introduction rule is free there too and the case rule comes with the
declaration, but `IsFiltrationP_forth` and `IsFiltrationP_back` are stated by
hand, the Isabelle proofs chaining them forward through `[OF ...]`
compositions.

**Counting without finite sets.**  `fworld_finite` produces a list of filtered
worlds containing all of them, with `L.length ≤ 2 ^ S.length`: the sublists
`powerList S` of `PML.Subformulas` are run through a partial map that keeps a
sublist exactly when its membership predicate is the theory of an admitted
world.  Finiteness is the existence of this enumerating list, there being
neither `Finite` nor `Fintype` without Mathlib — a restriction of this
development, not of either language: the Isabelle theory could use `finite`
and `card` and bounds the length of a list instead.

**Axioms, by the audit in `Check.lean`.**  `filtration_lemma` depends on no
axioms whatever: its induction uses the four projections of `SubClosed`, the
two fields of `IsFiltration`, and nothing else of this development.
`fworld_finite` depends on `propext`, `Classical.choice` and `Quot.sound`,
through the step that identifies a sublist with a theory and the classical
decision inside the partial map.

**Closure under subformulas, and how much of it.**  `filtration_lemma` needs
all four projections of `SubClosed`, one per case of its induction.  The four
construction lemmas `isFiltration_smallest`, `isFiltration_lemmon`,
`lemmon_reflexive` and `isFiltration_eqv` need only closure under the argument
of a box, and that one clause is what they assume; the callers in
`PML.FiniteModelProperty` have `SubClosed S` in hand and pass `SubClosed.box`
of it.

**Reading the statements.**  `variable (W R V S)` precedes the definitions and
`variable {W R V S}` the theorems: the four parameters are explicit where they
are data and implicit where the type of a hypothesis determines them.  `fV` and
`lemmon` take all four although their bodies mention at most one: the rest
occur in `FWorld W R V S`, their type, and `fVP` takes none.  The namespace is
`PML.Deep.Filtration`, which is what keeps the names `theory`, `fw`, `fV`,
`smallest`, `lemmon` and `eqv` short; Isabelle flattens them and adds the
suffix `P`, and `theoryP` carries it for the further reason that `theory` is an
outer-syntax keyword there.  The theorem names are shared verbatim.
-/

namespace PML.Deep.Filtration

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Soundness

variable {Atom : Type v} {World : Type u}
variable (W : Universe World) (R : Relation World) (V : Valuation Atom World)
  (S : List (Formula Atom))

/-! ## The filtered model -/

/-- The `S`-theory of a world: the members of `S` that are true there. -/
def theory (w : World) : Formula Atom → Prop := fun χ => χ ∈ S ∧ eval W R V w χ

/-- Filtered worlds: the `S`-theories of admitted worlds.  A filtered world
*is* a theory, so two of them are equal exactly when they contain the same
formulas. -/
def FWorld : Type v := {T : Formula Atom → Prop // ∃ w, W w ∧ T = theory W R V S w}

/-- The filtered world of an admitted world. -/
def fw (w : World) (hw : W w) : FWorld W R V S := ⟨theory W R V S w, w, hw, rfl⟩

/-- The filtered valuation: an atom holds where it belongs to the theory. -/
def fV : Valuation Atom (FWorld W R V S) := fun a T => T.1 (atom a)

/-- The two filtration conditions: `forth`, related admitted worlds have
related theories, and `back`, a boxed member of `S` in `T` passes to `T'`
unboxed.  Both are definitional projections of the `structure`, so `hf.back`
chains into a proof term where Isabelle's parallel theory writes the
projection out as a lemma of its own. -/
structure IsFiltration (Rf : Relation (FWorld W R V S)) : Prop where
  forth : ∀ w v (hw : W w) (hv : W v), R w v → Rf (fw W R V S w hw) (fw W R V S v hv)
  back : ∀ T T', Rf T T' → ∀ χ, box χ ∈ S → T.1 (box χ) → T'.1 χ

variable {W R V S}

/-! ## The filtration lemma -/

/-- The filtration lemma: a filtration preserves the truth of the members of
`S`.  It is stated for any filtered world with the theory of `w`.  The proof is
a structural induction on the formula that uses only the four projections of
`SubClosed` and the two fields of `IsFiltration`, and no choice, no enumeration
and no earlier construction of this development, which is why it depends on no
axioms. -/
theorem filtration_lemma (hS : SubClosed S) {Rf : Relation (FWorld W R V S)}
    (hf : IsFiltration W R V S Rf) :
    ∀ χ, χ ∈ S → ∀ (T : FWorld W R V S) (w : World), W w → T.1 = theory W R V S w →
      (eval (fullUniverse _) Rf (fV W R V S) T χ ↔ eval W R V w χ) := by
  intro χ
  induction χ with
  | atom a =>
      intro hχ T w _ hT
      show T.1 (atom a) ↔ _
      rw [hT]
      exact ⟨And.right, fun h => ⟨hχ, h⟩⟩
  | neg φ ih =>
      intro hχ T w hw hT
      exact not_congr (ih (hS.neg hχ) T w hw hT)
  | imp φ ψ ihφ ihψ =>
      intro hχ T w hw hT
      exact imp_congr (ihφ (hS.imp_left hχ) T w hw hT) (ihψ (hS.imp_right hχ) T w hw hT)
  | box φ ih =>
      intro hχ T w hw hT
      have hTw : T = fw W R V S w hw := Subtype.ext hT
      constructor
      · intro h v hv hwv
        have hR := hf.forth w v hw hv hwv
        rw [← hTw] at hR
        exact (ih (hS.box hχ) _ v hv rfl).mp (h _ True.intro hR)
      · intro h T' _ hTT'
        obtain ⟨v, hv, hT'⟩ := T'.2
        have hb : T.1 (box φ) := by rw [hT]; exact ⟨hχ, h⟩
        have hφ := hf.back T T' hTT' φ hχ hb
        rw [hT'] at hφ
        exact (ih (hS.box hχ) T' v hv hT').mpr hφ.2

/-- Truth at the filtered world of `w`. -/
theorem eval_fw (hS : SubClosed S) {Rf : Relation (FWorld W R V S)}
    (hf : IsFiltration W R V S Rf) {χ : Formula Atom} (hχ : χ ∈ S) (w : World) (hw : W w) :
    eval (fullUniverse _) Rf (fV W R V S) (fw W R V S w hw) χ ↔ eval W R V w χ :=
  filtration_lemma hS hf χ hχ _ w hw rfl

/-! ## The number of filtered worlds -/

/-- There are at most `2 ^ S.length` filtered worlds: a filtered world is a
theory, hence a predicate that holds only on members of `S`, so this is one
application of `finite_preds`. -/
theorem fworld_finite :
    ∃ L : List (FWorld W R V S), (∀ T, T ∈ L) ∧ L.length ≤ 2 ^ S.length :=
  finite_preds S fun _ ⟨_, _, hT⟩ _ hχ => by subst hT; exact hχ.1

/-! ## The smallest filtration -/

variable (W R V S)

/-- The smallest filtration: `T` sees `T'` when some admitted worlds with these
theories are related. -/
def smallest : Relation (FWorld W R V S) := fun T T' =>
  ∃ w v, W w ∧ W v ∧ T.1 = theory W R V S w ∧ T'.1 = theory W R V S v ∧ R w v

variable {W R V S}

/-- The smallest relation is a filtration.  Of `SubClosed S` the proof uses the
box clause and nothing else, and that clause alone is the hypothesis. -/
theorem isFiltration_smallest (hS : ∀ {φ : Formula Atom}, box φ ∈ S → φ ∈ S) :
    IsFiltration W R V S (smallest W R V S) where
  forth w v hw hv h := ⟨w, v, hw, hv, rfl, rfl, h⟩
  back T T' := by
    rintro ⟨w, v, _, hv, hT, hT', hwv⟩ χ hχ hb
    rw [hT] at hb
    rw [hT']
    exact ⟨hS hχ, hb.2 v hv hwv⟩

/-- The smallest filtration preserves reflexivity. -/
theorem smallest_reflexive (h : Reflexive R) : Reflexive (smallest W R V S) := by
  rintro ⟨T, w, hw, hT⟩
  exact ⟨w, w, hw, hw, hT, hT, h w⟩

/-- The smallest filtration preserves symmetry. -/
theorem smallest_symmetric (h : Symmetric R) : Symmetric (smallest W R V S) := by
  rintro _ _ ⟨w, v, hw, hv, hT, hT', hwv⟩
  exact ⟨v, w, hv, hw, hT', hT, h hwv⟩

/-- The smallest filtration preserves seriality: relative seriality of the
source becomes seriality on the subtype of filtered worlds. -/
theorem smallest_serial (h : SerialOn W R) : Serial (smallest W R V S) := by
  rintro ⟨T, w, hw, hT⟩
  obtain ⟨v, hv, hwv⟩ := h w hw
  exact ⟨fw W R V S v hv, w, v, hw, hv, hT, rfl, hwv⟩

/-! ## Lemmon's transitive filtration -/

variable (W R V S)

/-- Lemmon's filtration: `T` sees `T'` when every boxed member of `T` in `S`
passes to `T'` together with its box.  The relation itself depends on `S` only;
the other three parameters occur in its type. -/
def lemmon : Relation (FWorld W R V S) := fun T T' =>
  ∀ χ, box χ ∈ S → T.1 (box χ) → T'.1 χ ∧ T'.1 (box χ)

variable {W R V S}

/-- Lemmon's relation is a filtration of a transitive model.  Of `SubClosed S`
the proof uses the box clause and nothing else, and that clause alone is the
hypothesis. -/
theorem isFiltration_lemmon (hS : ∀ {φ : Formula Atom}, box φ ∈ S → φ ∈ S)
    (htr : Transitive R) : IsFiltration W R V S (lemmon W R V S) where
  forth _ v _ hv hwv _ hχ hb :=
    ⟨⟨hS hχ, hb.2 v hv hwv⟩, ⟨hχ, fun u hu hvu => hb.2 u hu (htr hwv hvu)⟩⟩
  back _ _ h χ hχ hb := (h χ hχ hb).1

/-- Lemmon's relation is transitive, with no hypothesis on the source. -/
theorem lemmon_transitive : Transitive (lemmon W R V S) :=
  fun _ _ _ h₁ h₂ χ hχ hb => h₂ χ hχ (h₁ χ hχ hb).2

/-- Lemmon's filtration preserves reflexivity.  Of `SubClosed S` the proof uses
the box clause and nothing else, and that clause alone is the hypothesis. -/
theorem lemmon_reflexive (hS : ∀ {φ : Formula Atom}, box φ ∈ S → φ ∈ S)
    (h : Reflexive R) : Reflexive (lemmon W R V S) := by
  rintro ⟨T, w, hw, rfl⟩ χ hχ hb
  exact ⟨⟨hS hχ, hb.2 w hw (h w)⟩, hb⟩

/-- Lemmon's filtration preserves seriality of a transitive model. -/
theorem lemmon_serial (hS : ∀ {φ : Formula Atom}, box φ ∈ S → φ ∈ S) (htr : Transitive R)
    (h : SerialOn W R) : Serial (lemmon W R V S) := by
  rintro ⟨T, w, hw, rfl⟩
  obtain ⟨v, hv, hwv⟩ := h w hw
  exact ⟨fw W R V S v hv, (isFiltration_lemmon hS htr).forth w v hw hv hwv⟩

/-! ## The equivalence filtration -/

variable (W R V S)

/-- The equivalence filtration: `T` sees `T'` when they agree on the boxed
members of `S`. -/
def eqv : Relation (FWorld W R V S) := fun T T' =>
  ∀ χ, box χ ∈ S → (T.1 (box χ) ↔ T'.1 (box χ))

variable {W R V S}

/-- Agreement on the boxed members of `S` is a filtration of an equivalence
frame.  Of `SubClosed S` the proof uses the box clause and nothing else, and
that clause alone is the hypothesis. -/
theorem isFiltration_eqv (hS : ∀ {φ : Formula Atom}, box φ ∈ S → φ ∈ S)
    (h : EquivalenceFrame R) : IsFiltration W R V S (eqv W R V S) where
  forth w v hw hv hwv χ hχ :=
    ⟨fun hb => ⟨hχ, fun u hu hvu => hb.2 u hu (h.2.2 hwv hvu)⟩,
     fun hb => ⟨hχ, fun u hu hwu => hb.2 u hu (h.2.2 (h.2.1 hwv) hwu)⟩⟩
  back := by
    rintro T ⟨T', v, hv, rfl⟩ hTT' χ hχ hb
    exact ⟨hS hχ, ((hTT' χ hχ).mp hb).2 v hv (h.1 v)⟩

/-- Agreement on the boxed members of `S` is an equivalence relation. -/
theorem eqv_equivalence : EquivalenceFrame (eqv W R V S) :=
  ⟨fun _ _ _ => Iff.rfl, fun _ _ h χ hχ => (h χ hχ).symm,
   fun _ _ _ h₁ h₂ χ hχ => (h₁ χ hχ).trans (h₂ χ hχ)⟩

/-! ## Point-generated submodels, and the smallest filtration of a generated model

The smallest filtration of an arbitrary Euclidean model need not be Euclidean:
two roots with the same theory may have successors that are unrelated.  Of a
point-generated model it is, because in a Euclidean frame any two worlds
reachable from the root in one step or more are related to each other
(`euclid_reach_related`); in a transitive Euclidean frame the same fact gives
transitivity (`gen_trans_euclid`), and in a symmetric transitive frame every
reachable world is related to every other (`gen_symtrans`).  Restricting the
universe to the worlds reachable from a point preserves truth at those worlds
(`eval_gen`).  `PML.FiniteModelProperty` turns this into the finite model
property of K5, KD5, K45, KD45 and KB4.  Parallel Isabelle/HOL declarations of
the same names, with `genP` for `gen`, in `PMLinHOL_poly_filtration.thy`. -/

section Generated

variable {W : Universe World} {R : Relation World}

/-- Reachability from `r` through admitted worlds, in zero or more steps. -/
inductive ReachG (W : Universe World) (R : Relation World) (r : World) : World → Prop
  | refl : ReachG W R r r
  | step {x y : World} : ReachG W R r x → W y → R x y → ReachG W R r y

/-- The point-generated universe: the admitted worlds reachable from `r`. -/
def gen (W : Universe World) (R : Relation World) (r : World) : Universe World :=
  fun x => W x ∧ ReachG W R r x

theorem gen_root {r : World} (hr : W r) : gen W R r r := ⟨hr, .refl⟩

theorem gen_step {r x y : World} (hx : gen W R r x) (hy : W y) (hxy : R x y) : gen W R r y :=
  ⟨hy, .step hx.2 hy hxy⟩

/-- Truth at a reachable world is the same in the generated and in the full
model. -/
theorem eval_gen {V : Valuation Atom World} {r : World} :
    ∀ (χ : Formula Atom) {x : World}, gen W R r x →
      (eval (gen W R r) R V x χ ↔ eval W R V x χ)
  | .atom _, _, _ => Iff.rfl
  | .neg χ, _, hx => not_congr (eval_gen χ hx)
  | .imp χ ψ, _, hx => imp_congr (eval_gen χ hx) (eval_gen ψ hx)
  | .box χ, _, hx =>
    ⟨fun h v hv hxv => (eval_gen χ (gen_step hx hv hxv)).mp (h v (gen_step hx hv hxv) hxv),
     fun h v hv hxv => (eval_gen χ hv).mpr (h v hv.1 hxv)⟩

theorem reach_has_succ {r x : World} (h : ReachG W R r x) : (∃ y, R x y) → ∃ c, R r c := by
  induction h with
  | refl => exact id
  | step _ _ hxy ih => exact fun _ => ih ⟨_, hxy⟩

theorem euclid_reach_succ {r : World} (he : Euclidean R) {x : World} (hx : ReachG W R r x) :
    ∀ {y c : World}, R x y → R r c → R c y ∧ R y c := by
  induction hx with
  | refl => intro _ _ hry hrc; exact ⟨he hrc hry, he hry hrc⟩
  | step _ _ hxy' ih =>
    intro _ _ hy'y hrc
    obtain ⟨_, hy'c⟩ := ih hxy' hrc
    exact ⟨he hy'c hy'y, he hy'y hy'c⟩

theorem euclid_reach_related {r : World} (he : Euclidean R) {x y x' y' : World}
    (hx : ReachG W R r x) (hxy : R x y) (hx' : ReachG W R r x') (hx'y' : R x' y') : R y y' := by
  obtain ⟨c, hrc⟩ := reach_has_succ hx ⟨y, hxy⟩
  exact he (euclid_reach_succ he hx hxy hrc).1 (euclid_reach_succ he hx' hx'y' hrc).1

theorem trans_reach_root {r : World} (ht : Transitive R) {x : World} (hx : ReachG W R r x) :
    x = r ∨ R r x := by
  induction hx with
  | refl => exact Or.inl rfl
  | step _ _ hxy ih => exact Or.inr (ih.elim (fun h => by subst h; exact hxy) (fun h => ht h hxy))

theorem gen_trans_euclid {r : World} (ht : Transitive R) (he : Euclidean R) {x y' z : World}
    (hx : ReachG W R r x) (hy' : ReachG W R r y') (hy'z : R y' z) : R x z := by
  have rz : R r z :=
    (trans_reach_root ht hy').elim (fun h => by subst h; exact hy'z) (fun h => ht h hy'z)
  exact (trans_reach_root ht hx).elim (fun h => by subst h; exact rz)
    (fun h => (euclid_reach_succ he hy' hy'z h).1)

theorem symtrans_reach {r : World} (hs : Symmetric R) (ht : Transitive R) {c : World} (hrc : R r c)
    {z : World} (hz : ReachG W R r z) : R r z := by
  induction hz with
  | refl => exact ht hrc (hs hrc)
  | step _ _ hxy ih => exact ht ih hxy

theorem gen_symtrans {r : World} (hs : Symmetric R) (ht : Transitive R) {x y' z : World}
    (hx : ReachG W R r x) (hy' : ReachG W R r y') (hy'z : R y' z) : R x z := by
  obtain ⟨c, hrc⟩ := reach_has_succ hy' ⟨z, hy'z⟩
  exact ht (ht (hs (symtrans_reach hs ht hrc hx)) (symtrans_reach hs ht hrc hy')) hy'z

theorem serialOn_gen {r : World} (h : SerialOn W R) : SerialOn (gen W R r) R :=
  fun _ hx => let ⟨y, hy, hxy⟩ := h _ hx.1; ⟨y, gen_step hx hy hxy, hxy⟩

variable {V : Valuation Atom World} {S : List (Formula Atom)} {r : World}

/-- The smallest filtration of a generated Euclidean model is Euclidean. -/
theorem smallest_euclidean_gen (he : Euclidean R) : Euclidean (smallest (gen W R r) R V S) := by
  rintro _ _ _ ⟨x, y, hx, hy, -, hT1, hxy⟩ ⟨x', y', hx', hy', -, hT2, hx'y'⟩
  exact ⟨y, y', hy, hy', hT1, hT2, euclid_reach_related he hx.2 hxy hx'.2 hx'y'⟩

/-- The smallest filtration of a generated transitive Euclidean model is
transitive. -/
theorem smallest_transitive_gen_euclid (ht : Transitive R) (he : Euclidean R) :
    Transitive (smallest (gen W R r) R V S) := by
  rintro _ _ _ ⟨x, _, hx, -, hT1, -, -⟩ ⟨y', z, hy', hz, -, hT3, hy'z⟩
  exact ⟨x, z, hx, hz, hT1, hT3, gen_trans_euclid ht he hx.2 hy'.2 hy'z⟩

/-- The smallest filtration of a generated symmetric transitive model is
transitive. -/
theorem smallest_transitive_gen_symtrans (hs : Symmetric R) (ht : Transitive R) :
    Transitive (smallest (gen W R r) R V S) := by
  rintro _ _ _ ⟨x, _, hx, -, hT1, -, -⟩ ⟨y', z, hy', hz, -, hT3, hy'z⟩
  exact ⟨x, z, hx, hz, hT1, hT3, gen_symtrans hs ht hx.2 hy'.2 hy'z⟩

end Generated

end PML.Deep.Filtration
