-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Cube

/-!
# Beyond the modal cube: the schemata G and Alt1

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_extensions.thy`.

The Geach schema G (also called .2), `◇□φ → □◇φ`, corresponds to confluence,
and the schema Alt1, `◇φ → □φ`, to functionality (at most one successor).
This module adds the two logics beyond the cube that they generate, S4.2, S4
with G over the reflexive transitive confluent frames, and KD!, KD with Alt1
over the total functional frames, with their soundness, completeness and
transfer results, in the namespaces of the modules they extend, so that every
name is where its counterpart for D is.

**The bounded universe.**  Confluence is, like seriality, an *existential*
condition: the common successor that G needs must itself be admitted by the
`Universe World` predicate over which the box of `eval` ranges, so it is
relativised, as `ConfluentOn`.  Functionality is universal, and could have
been stated of the relation alone like the `Reflexive`, `Symmetric`,
`Transitive` and `Euclidean` of T, B, 4 and 5; it is relativised anyway, as
`FunctionalOn`, because only the admitted successors are visible to the box,
and a condition asked of those alone is weaker, so soundness against it is the
stronger theorem.  Both frame classes therefore constrain the universe, both
logics are given soundness as `SchemaSoundOn` over a
`FrameClass World = Universe World → Relation World → Prop`, and both
conditions collapse at `fullUniverse`, which is what `confluentOn_full_iff`
and `functionalOn_full_iff` say and what the shallow embeddings of
`PML.Transfer`, having no universe, see.

**The two canonical-model arguments.**  The canonical relation is functional
by the closure properties of maximal members alone, so `canonR_functional` is
proved in `PML.Deep.ModelExistence` from `IsACC Ax C` and holds for every
abstract consistency class admitting Alt1.  Confluence is the one case that
does not: it needs, in addition, that the union of the box projections of two
successors is consistent, which is an argument about the calculus, through
`impList`, and no abstract consistency class mentions the calculus.  So
`canonR_confluent` is stated for `Consistent Ax` and lives in
`PML.Deep.Completeness`, together with the local-consequence toolbox it
needs, which the density argument of `PML.Sahlqvist` then reuses.  The
consistency step splits a list with `List.filter (fun χ => decide …)` under
`classical`: Lean's `List.filter` takes a `Bool`-valued predicate, so an
undecidable proposition reaches it through `decide` and a local classical
instance, where Isabelle's `filter` takes the HOL predicate directly.

**Reading the proofs.**  Each logic is a `Logic` value with an `instance` of
`Logic.Canonical`, so its completeness, transfer and shallow-validity theorems
are applications of the generic theorems of `PML.Logic`, exactly as in
`PML.Cube`.  `Logic.Canonical` carries one assumption
where the Isabelle locale `CanonicalLogicP` carries two, because `Canon Ax'`
is the subtype of the maximal consistent sets and its full universe already
*is* the universe of admitted worlds.  Every theorem is schematic in the atom
type: the Lindenbaum lemma of `PML.AbstractConsistency` runs through `zorn`
and never inspects the atoms.

**Names.**  An ordinary Lean identifier admits neither `.` nor `!`, so the
logic of G is `S4_2`, the logic of Alt1 is `KDAlt1`, and the schema that the
literature writes `.3` is `Dot3` in `PML.Sahlqvist`.  The Isabelle names are
the same, the dot being no part of an Isabelle identifier either.  Lean's
`Schema` is a namespace where the
Isabelle names are flat: `Schema.G` and `Schema.Alt1` are `SchemaG` and
`SchemaAlt1` there, beside `SchemaT` and `SchemaD`, and `Schema.G.intro` and
`Schema.Alt1.intro` are `SchemaG_intro` and `SchemaAlt1_intro`, the dot before
a member of a schema becoming an underscore.  The two logics take the suffix
`P` of the polymorphic Isabelle chain, becoming `S4_2P` and `KDAlt1P`, while
`Confluent`, `ConfluentOn`, `Functional` and `FunctionalOn` keep their
capitalised Lean names; `impList_append` becomes `impListP_append` with the
rest of the calculus vocabulary.  The two bundles become interpretations
qualified by the schema name, so `Logic.S4_2.complete` is `S4_2P.complete`,
and `canonR_functional` and `canonR_confluent` each become a pair there, one
for the plain condition and one for the relativised one.
-/

/-! ## Confluence and functionality -/

namespace PML

universe u

variable {World : Type u}

/-- Confluence (the Church–Rosser property): two successors of a world have a
common successor. -/
def Confluent (R : Relation World) : Prop :=
  ∀ x y z, R x y → R x z → ∃ w, R y w ∧ R z w

/-- Confluence relative to a universe: the common successor must be admitted.
This is the frame condition of G under the bounded quantification of the
embeddings. -/
def ConfluentOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x y z, W x → W y → W z → R x y → R x z → ∃ w, W w ∧ R y w ∧ R z w

/-- Functionality: a world has at most one successor. -/
def Functional (R : Relation World) : Prop :=
  ∀ x y z, R x y → R x z → y = z

/-- Functionality relative to a universe: at most one admitted successor. -/
def FunctionalOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x y z, W x → W y → W z → R x y → R x z → y = z

/-- On the full universe the relative condition is the plain one: `ConfluentOn`
is `Confluent`. -/
theorem confluentOn_full_iff (R : Relation World) :
    ConfluentOn (fullUniverse World) R ↔ Confluent R := by
  constructor
  · intro h x y z hxy hxz
    obtain ⟨w, _, hyw, hzw⟩ := h x y z True.intro True.intro True.intro hxy hxz
    exact ⟨w, hyw, hzw⟩
  · intro h x y z _ _ _ hxy hxz
    obtain ⟨w, hyw, hzw⟩ := h x y z hxy hxz
    exact ⟨w, True.intro, hyw, hzw⟩

theorem functionalOn_full_iff (R : Relation World) :
    FunctionalOn (fullUniverse World) R ↔ Functional R :=
  ⟨fun h x y z hxy hxz => h x y z True.intro True.intro True.intro hxy hxz,
   fun h x y z _ _ _ hxy hxz => h x y z hxy hxz⟩

/-- Symmetry and transitivity alone make a relation confluent on every
universe: of two successors `y` and `z` of `x`, symmetry and transitivity give
`R y z` and `R z z`, so `z` is a common successor of the two.  Reflexivity is
not needed; the same two conditions suffice for weak connectedness
(`weaklyConnectedOn_of_symmetric_transitive` of `PML.Sahlqvist`). -/
theorem confluentOn_of_symmetric_transitive {R : Relation World}
    (hsym : Symmetric R) (htrans : Transitive R) (W : Universe World) :
    ConfluentOn W R :=
  fun _ _ z _ _ hz hxy hxz => ⟨z, hz, htrans (hsym hxy) hxz, htrans (hsym hxz) hxz⟩

/-- The equivalence-frame form, which is how the **S4.2** and **S5** bundles
use it. -/
theorem confluentOn_of_equivalence {R : Relation World}
    (h : Deep.Soundness.EquivalenceFrame R) (W : Universe World) : ConfluentOn W R :=
  confluentOn_of_symmetric_transitive h.2.1 h.2.2 W

end PML

/-! ## The schemata G and Alt1 and the logics S4.2 and KD! -/

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v}

namespace Schema

/-- The Geach schema G, also called .2: `◇□φ → □◇φ`. -/
def G : Schema Atom := fun χ => ∃ φ, χ = imp (diamond (box φ)) (box (diamond φ))

/-- The schema Alt1: `◇φ → □φ`. -/
def Alt1 : Schema Atom := fun χ => ∃ φ, χ = imp (diamond φ) (box φ)

theorem G.intro (φ : Formula Atom) : G (imp (diamond (box φ)) (box (diamond φ))) := ⟨φ, rfl⟩
theorem Alt1.intro (φ : Formula Atom) : Alt1 (imp (diamond φ) (box φ)) := ⟨φ, rfl⟩

end Schema

/-- S4.2: S4 with the Geach schema, the logic of the reflexive transitive
confluent frames. -/
def S4_2 : Schema Atom := Schema.T ∪ Schema.Four ∪ Schema.G

/-- KD!: KD with Alt1, the logic of the total functional frames. -/
def KDAlt1 : Schema Atom := Schema.D ∪ Schema.Alt1


theorem S4_sub_S4_2 : ∀ χ : Formula Atom, S4 χ → S4_2 χ := fun _ h => Or.inl h
theorem KD_sub_KDAlt1 : ∀ χ : Formula Atom, KD χ → KDAlt1 χ := fun _ h => Or.inl h

end PML.Deep.Calculus

/-! ## Soundness of G and Alt1 and of the logics S4.2 and KD! -/

namespace PML.Deep.Soundness

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-- G is valid on frames that are confluent within the admitted worlds. -/
theorem G_sound : SchemaSoundOn World ConfluentOn (Schema.G (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w hconf hw
  simp only [diamond, eval]
  intro hdb v hv hwv hbn
  apply hdb
  intro y hy hwy hboxy
  obtain ⟨u, hu, hyu, hvu⟩ := hconf w y v hw hy hv hwy hwv
  exact hbn u hu hvu (hboxy u hu hyu)

/-- Alt1 is valid on frames that are functional within the admitted worlds. -/
theorem Alt1_sound : SchemaSoundOn World FunctionalOn (Schema.Alt1 (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w hfun hw
  simp only [diamond, eval]
  intro hdia v hv hwv
  apply Classical.byContradiction
  intro hnv
  apply hdia
  intro y hy hwy hy'
  exact hnv (hfun w y v hw hy hv hwy hwv ▸ hy')

/-- S4.2 is sound for the reflexive transitive frames that are confluent within
the admitted worlds. -/
theorem S4_2_sound :
    SchemaSoundOn World (fun W R => Reflexive R ∧ Transitive R ∧ ConfluentOn W R)
      (S4_2 (Atom := Atom)) :=
  SchemaSoundOn.union
    (SchemaSoundOn.union (T_sound.toFrames.mono fun _ _ h => h.1)
      (Four_sound.toFrames.mono fun _ _ h => h.2.1))
    (G_sound.mono fun _ _ h => h.2.2)

theorem KDAlt1_sound :
    SchemaSoundOn World (fun W R => SerialOn W R ∧ FunctionalOn W R) (KDAlt1 (Atom := Atom)) :=
  SchemaSoundOn.union (D_sound.mono fun _ _ h => h.1) (Alt1_sound.mono fun _ _ h => h.2)

/-! ## Frame correspondence for G and Alt1 -/

/-- `ConfluentOn` is the exact correspondent of G, in the sense of
`ValidOnFrame` of `PML.Cube`.  Soundness is one half.  For the other, let `x`,
`y` and `z` be admitted with `R x y` and `R x z` and no admitted common
successor, and let the atom hold exactly at the admitted successors of `y`.
Then `□φ` holds at `y`, so `◇□φ` holds at `x`, while `◇φ` fails at `z` for want
of such a successor, so `□◇φ` fails at `x`. -/
theorem G_correspondence [Nonempty Atom] (W : Universe World) (R : Relation World) :
    ValidOnFrame W R (Schema.G (Atom := Atom)) ↔ ConfluentOn W R := by
  constructor
  · intro h x y z hx hy hz hxy hxz
    obtain ⟨a⟩ := ‹Nonempty Atom›
    apply Classical.byContradiction
    intro hno
    have hG := h _ (Schema.G.intro (Formula.atom a)) (fun _ v => W v ∧ R y v) x hx
    simp only [diamond, eval] at hG
    exact hG (fun hall => hall y hy hxy fun u hu hyu => ⟨hu, hyu⟩) z hz hxz
      fun u hu hzu hwu => hno ⟨u, hu, hwu.2, hzu⟩
  · intro h
    exact validOnFrame_of_schemaSoundOn G_sound h

/-- `FunctionalOn` is the exact correspondent of Alt1.  For the converse half,
let `y` and `z` be two admitted successors of an admitted `x`, and let the atom
hold at `y` alone.  Then `◇φ` holds at `x`, so Alt1 gives `□φ` there, and
reading that at `z` gives `z = y`. -/
theorem Alt1_correspondence [Nonempty Atom] (W : Universe World) (R : Relation World) :
    ValidOnFrame W R (Schema.Alt1 (Atom := Atom)) ↔ FunctionalOn W R := by
  constructor
  · intro h x y z hx hy hz hxy hxz
    obtain ⟨a⟩ := ‹Nonempty Atom›
    have hA := h _ (Schema.Alt1.intro (Formula.atom a)) (fun _ v => v = y) x hx
    simp only [diamond, eval] at hA
    exact (hA (fun hall => hall y hy hxy rfl) z hz hxz).symm
  · intro h
    exact validOnFrame_of_schemaSoundOn Alt1_sound h

/-! ## The two logics as bundles -/

/-- S4.2 as a bundle (`PML.Logic`). -/
def _root_.PML.Deep.Logic.S4_2 : Logic.{u, v} Atom :=
  ⟨Calculus.S4_2, fun _ W R => Reflexive R ∧ Transitive R ∧ ConfluentOn W R, fun _ => S4_2_sound⟩
/-- KD! as a bundle (`PML.Logic`). -/
def _root_.PML.Deep.Logic.KDAlt1 : Logic.{u, v} Atom :=
  ⟨Calculus.KDAlt1, fun _ W R => SerialOn W R ∧ FunctionalOn W R, fun _ => KDAlt1_sound⟩

end PML.Deep.Soundness

/-! ## Functionality of the canonical model -/

namespace PML.Deep.ModelExistence

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.AbstractConsistency
open PML.Deep.AbstractConsistency.FormulaSet

variable {Atom : Type v} {Ax : Schema Atom} {C : FormulaSet Atom → Prop}

section
variable (hC : IsACC Ax C)
include hC

/-- The canonical relation is functional when the class admits Alt1: two
successors of a maximal set contain the same formulas, since `φ` in one of
them gives `◇φ`, hence `□φ`, in the predecessor, hence `φ` in the other. -/
theorem canonR_functional (hA : ∀ χ, Schema.Alt1 χ → Ax χ) : Functional (canonR C) := by
  intro H H' H'' hHH' hHH''
  have key : ∀ (H₁ H₂ : CanonWorld C), canonR C H H₁ → canonR C H H₂ →
      ∀ φ, H₁.1 φ → H₂.1 φ := by
    intro H₁ H₂ h₁ h₂ φ hφ
    have hdia : H.1 (diamond φ) := by
      rcases H.2.complete hC (diamond φ) with h | h
      · exact h
      · exact False.elim (H₁.2.not_both hC hφ (h₁ _ (H.2.negneg hC h)))
    exact h₂ φ (H.2.mp hC (H.2.ax hC (hA _ (Schema.Alt1.intro φ))) hdia)
  exact Subtype.ext (funext fun φ =>
    propext ⟨key H' H'' hHH' hHH'' φ, key H'' H' hHH'' hHH' φ⟩)

end

end PML.Deep.ModelExistence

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

/-! ## Local consequences in maximal consistent sets -/

section Confluence
variable {Ax : Schema Atom}

/-- Appending hypothesis lists nests the two implications. -/
theorem impList_append (L₁ L₂ : List (Formula Atom)) (φ : Formula Atom) :
    impList (L₁ ++ L₂) φ = impList L₂ (impList L₁ φ) := by
  induction L₁ generalizing φ with
  | nil => rfl
  | cons χ L ih =>
      simp only [List.cons_append, impList_cons]
      exact ih _

/-- A theorem of the calculus belongs to every maximal consistent set. -/
theorem maximal_mem_of_theorem {H : FormulaSet Atom} (hH : Maximal (Consistent Ax) H)
    {φ : Formula Atom} (h : ⊢[Ax] φ) : H φ := by
  apply Classical.byContradiction
  intro hφ
  have hn : H (neg φ) := hH.neg_of_not_mem consistent_acc hφ
  exact hH.1 ⟨[neg φ], φ,
    fun χ hχ => by rw [List.mem_singleton] at hχ; rw [hχ]; exact hn,
    impList_of_theorem _ h, impList_hyp _ (List.mem_singleton.mpr rfl)⟩

/-- Local consequences of members of a maximal consistent set belong to it. -/
theorem maximal_mem_of_impList {H : FormulaSet Atom} (hH : Maximal (Consistent Ax) H)
    {L : List (Formula Atom)} (hL : ∀ χ ∈ L, H χ) {φ : Formula Atom}
    (h : ⊢[Ax] impList L φ) : H φ := by
  induction L generalizing φ with
  | nil => exact maximal_mem_of_theorem hH h
  | cons χ L ih =>
      simp only [impList_cons] at h
      exact hH.mp consistent_acc (ih (fun ψ hψ => hL ψ (List.mem_cons_of_mem _ hψ)) h)
        (hL χ (List.mem_cons_self ..))

/-- `□χ → (◇(χ → ψ) → ◇ψ)` is a theorem of every logic. -/
theorem box_dia_mp (χ ψ : Formula Atom) :
    ⊢[Ax] imp (box χ) (imp (diamond (imp χ ψ)) (diamond ψ)) := by
  have a₁ : ⊢[Ax] impList [neg ψ, χ] (imp (imp χ ψ) ψ) :=
    impList_apply _ (imp_app χ ψ) (impList_hyp _ (by simp))
  have a₂ : ⊢[Ax] impList [neg ψ, χ] (imp (imp χ ψ) (neg ψ)) :=
    impList_apply _ (Deriv.h1 (neg ψ) (imp χ ψ)) (impList_hyp _ (by simp))
  have core : ⊢[Ax] impList [neg ψ, χ] (neg (imp χ ψ)) :=
    impList_mp _ (impList_apply _ (reductio (imp χ ψ) ψ) a₁) a₂
  have hbox : ⊢[Ax] impList [box (neg ψ), box χ] (box (neg (imp χ ψ))) :=
    impList_box _ core
  exact impList_apply [box χ] (contrapos (box (neg ψ)) (box (neg (imp χ ψ)))) hbox

/-- Under boxed hypotheses `□χ`, `χ ∈ L`, a maximal consistent set that
contains `◇(impList L ψ)` contains `◇ψ`. -/
theorem maximal_dia_of_dia_impList {H : FormulaSet Atom} (hH : Maximal (Consistent Ax) H)
    {L : List (Formula Atom)} (hL : ∀ χ ∈ L, H (box χ)) {ψ : Formula Atom}
    (h : H (diamond (impList L ψ))) : H (diamond ψ) := by
  induction L generalizing ψ with
  | nil => exact h
  | cons χ L ih =>
      simp only [impList_cons] at h
      have h' : H (diamond (imp χ ψ)) :=
        ih (fun φ hφ => hL φ (List.mem_cons_of_mem _ hφ)) h
      exact hH.mp consistent_acc
        (hH.mp consistent_acc (maximal_mem_of_theorem hH (box_dia_mp χ ψ))
          (hL χ (List.mem_cons_self ..))) h'

/-- A successor containing `□θ` witnesses `◇□θ` in its predecessor. -/
theorem dia_box_of_succ {H H' : Canon Ax} (hR : canonR (Consistent Ax) H H')
    {θ : Formula Atom} (hb : H'.1 (box θ)) : H.1 (diamond (box θ)) := by
  rcases H.2.complete consistent_acc (diamond (box θ)) with h | h
  · exact h
  · exact False.elim (H'.2.not_both consistent_acc hb (hR _ (H.2.negneg consistent_acc h)))

/-! ## Confluence of the canonical model -/

/-- The canonical relation of the consistent sets is confluent when the logic
contains G.  Two successors `H₁` and `H₂` of `H` have a common successor
because the union of their box projections is consistent: an inconsistency
would box into `H₁` a formula `□θ`, so `◇□θ` and by G `□◇θ` are in `H`, so
`◇θ` is in `H₂`, where the boxed hypotheses of `θ` turn it into `◇⊥`. -/
theorem canonR_confluent (hG : ∀ χ, Schema.G χ → Ax χ) :
    Confluent (canonR (Consistent Ax)) := by
  intro H H₁ H₂ h₁ h₂
  have hcons : Consistent Ax (fun χ => H₁.1 (box χ) ∨ H₂.1 (box χ)) := by
    rintro ⟨L, φ, hL, d₁, d₂⟩
    classical
    let L₁ := L.filter (fun χ => decide (H₁.1 (box χ)))
    let L₂ := L.filter (fun χ => decide (¬ H₁.1 (box χ)))
    have hL₁ : ∀ χ ∈ L₁, H₁.1 (box χ) := fun χ hχ => by
      simpa using (List.mem_filter.mp hχ).2
    have hL₂ : ∀ χ ∈ L₂, H₂.1 (box χ) := fun χ hχ => by
      have hm := List.mem_filter.mp hχ
      have hn : ¬ H₁.1 (box χ) := by simpa using hm.2
      exact (hL χ hm.1).resolve_left hn
    have hsub : ∀ χ ∈ L, χ ∈ L₂ ++ L₁ := fun χ hχ => by
      by_cases hb : H₁.1 (box χ)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hχ, by simpa using hb⟩)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hχ, by simpa using hb⟩)
    let ψ : Formula Atom := neg (imp φ φ)
    have dψ : ⊢[Ax] impList (L₂ ++ L₁) ψ :=
      impList_mp _ (impList_apply _ (explosion φ ψ) (impList_mono hsub d₂))
        (impList_mono hsub d₁)
    rw [impList_append] at dψ
    have hb₁ : H₁.1 (box (impList L₂ ψ)) :=
      maximal_mem_of_impList H₁.2 (L := L₁.map box)
        (fun χ hχ => by
          obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
          exact hL₁ χ' hχ')
        (impList_box _ dψ)
    have hdb : H.1 (diamond (box (impList L₂ ψ))) := dia_box_of_succ h₁ hb₁
    have hbd : H.1 (box (diamond (impList L₂ ψ))) :=
      H.2.mp consistent_acc (H.2.ax consistent_acc (hG _ (Schema.G.intro (impList L₂ ψ)))) hdb
    have hdψ : H₂.1 (diamond ψ) := maximal_dia_of_dia_impList H₂.2 hL₂ (h₂ _ hbd)
    have hthm : ⊢[Ax] box (neg ψ) := Deriv.nec (Deriv.mp (dni (imp φ φ)) (imp_self φ))
    exact H₂.2.not_both consistent_acc (maximal_mem_of_theorem H₂.2 hthm) hdψ
  obtain ⟨W, hW, hsub⟩ := lindenbaum consistent_acc hcons
  exact ⟨⟨W, hW⟩, fun χ hχ => hsub χ (Or.inl hχ), fun χ hχ => hsub χ (Or.inr hχ)⟩

end Confluence

/-! ## The canonical relations of S4.2 and KD! -/

section CanonicalRelations
variable {Ax : Schema Atom}

/-- The canonical relation is reflexive, transitive and confluent when `Ax`
contains the schemata of S4.2. The hypothesis is an inclusion of schemata, so
the lemma applies to S4.2 itself and to its extension by global hypotheses. -/
theorem canon_S4_2 (h : ∀ χ, S4_2 χ → Ax χ) :
    Reflexive (canonR (Consistent Ax)) ∧ Transitive (canonR (Consistent Ax)) ∧
      ConfluentOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) :=
  ⟨canon_KT fun _ hχ => h _ (Or.inl (Or.inl hχ)), canon_K4 fun _ hχ => h _ (Or.inl (Or.inr hχ)),
    (confluentOn_full_iff _).mpr (canonR_confluent fun _ hχ => h _ (Or.inr hχ))⟩

theorem canon_KDAlt1 (h : ∀ χ, KDAlt1 χ → Ax χ) :
    SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) ∧
      FunctionalOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) :=
  ⟨canon_KD fun _ hχ => h _ (Or.inl hχ),
    (functionalOn_full_iff _).mpr (canonR_functional consistent_acc fun _ hχ => h _ (Or.inr hχ))⟩

end CanonicalRelations

instance : (Logic.S4_2 (Atom := Atom)).Canonical := ⟨canon_S4_2⟩
instance : (Logic.KDAlt1 (Atom := Atom)).Canonical := ⟨canon_KDAlt1⟩


/-! ## Weak completeness -/

/-- Weak completeness of the two logics, each one application of
`Logic.complete` to the bundle of the logic concerned. -/
theorem S4_2_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (S4_2 (Atom := Atom)))
      (fun W R => Reflexive R ∧ Transitive R ∧ ConfluentOn W R) φ) : ⊢[S4_2] φ :=
  Logic.S4_2.complete h

theorem KDAlt1_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KDAlt1 (Atom := Atom)))
      (fun W R => SerialOn W R ∧ FunctionalOn W R) φ) : ⊢[KDAlt1] φ :=
  Logic.KDAlt1.complete h

/-! ## Soundness and completeness combined -/

/-- S4.2 proves `φ` exactly when `φ` is valid on its frame class, at every
world type. -/
theorem S4_2_iff {φ : Formula Atom} :
    (⊢[S4_2] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => Reflexive R ∧ Transitive R ∧ ConfluentOn W R) φ :=
  Logic.S4_2.iff

theorem KDAlt1_iff {φ : Formula Atom} :
    (⊢[KDAlt1] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => SerialOn W R ∧ FunctionalOn W R) φ :=
  Logic.KDAlt1.iff

/-- Every theorem of S4.2 is a theorem of S5, obtained semantically: equivalence
relations are confluent on every universe. -/
theorem S5_of_S4_2 {φ : Formula Atom} (h : ⊢[S4_2] φ) : ⊢[S5] φ :=
  Logic.le_of_frames Logic.S4_2 Logic.S5
    (fun _ W _ hR => ⟨hR.1, hR.2.2, confluentOn_of_equivalence hR W⟩) h

/-! ## Strong completeness for global consequence -/

/-- Strong completeness for global consequence, one application of
`Logic.strong_complete` to the bundle of each logic. -/
theorem S4_2_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (S4_2 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (S4_2 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (S4_2 (Atom := Atom)) Γ)),
      (Reflexive R ∧ Transitive R ∧ ConfluentOn W R) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[S4_2] φ :=
  Logic.S4_2.strong_complete h

theorem KDAlt1_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KDAlt1 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KDAlt1 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KDAlt1 (Atom := Atom)) Γ)),
      (SerialOn W R ∧ FunctionalOn W R) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KDAlt1] φ :=
  Logic.KDAlt1.strong_complete h

/-! ## Soundness and completeness with respect to the shallow embeddings -/

/-- The maximal shallow embedding, which carries the universe, is characterised
by the class of bounded frames: S4.2 proves `φ` exactly when the maximal shallow
translation of `φ` holds at every admitted world of every reflexive transitive
frame confluent within the admitted worlds. -/
theorem S4_2_iff_maxValid {φ : Formula Atom} :
    (⊢[S4_2] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Reflexive R ∧ Transitive R ∧ ConfluentOn W R) → W w →
        Translation.toMax World φ W R V w :=
  Logic.S4_2.iff_maxValid

theorem S4_2_iff_minValid {φ : Formula Atom} :
    (⊢[S4_2] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Reflexive R ∧ Transitive R ∧ Confluent R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.S4_2.iff_minValid_of_full
    (fun _ R => and_congr Iff.rfl (and_congr Iff.rfl (confluentOn_full_iff R)))

theorem KDAlt1_iff_maxValid {φ : Formula Atom} :
    (⊢[KDAlt1] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (SerialOn W R ∧ FunctionalOn W R) → W w → Translation.toMax World φ W R V w :=
  Logic.KDAlt1.iff_maxValid

theorem KDAlt1_iff_minValid {φ : Formula Atom} :
    (⊢[KDAlt1] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Serial R ∧ Functional R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KDAlt1.iff_minValid_of_full
    (fun _ R => and_congr (serialOn_full_iff R) (functionalOn_full_iff R))

end PML.Deep.Completeness
