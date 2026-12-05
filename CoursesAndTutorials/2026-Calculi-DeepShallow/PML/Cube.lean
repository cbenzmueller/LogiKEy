-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Transfer

/-!
# The full modal cube: the schema D

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_cube.thy`.

The schema D, `□φ → ◇φ`, completes the modal cube: together with T, B, 4 and 5
it generates fifteen distinct normal modal logics, of which `PML.Calculus`
covers eight.  This module adds the logics KD, K5, K45, KD4, KD5, KD45, KDB
and KB5 with their soundness, completeness and transfer results, in the
namespaces of the modules they extend, so that every name is where its
counterpart for T, B, 4 and 5 is.

**The bounded universe.**  D is the one schema of the cube whose frame
condition is *existential*, and that is where the bounded universe of the
embeddings becomes visible.  A `Universe World` is the predicate
`World → Prop` of `PML.Semantics`, and the box of `eval` ranges only over the
worlds that predicate admits; seriality of the relation is then not enough,
since a world may have `R`-successors none of which is admitted, and `□φ → ◇φ`
fails at it on a serial relation.  The frame condition of D is therefore
*relativised*, as `SerialOn W R`; its soundness is `SchemaSoundOn` rather than
`SchemaSound`; and the five logics containing D are given classes of bounded
frames, that is values of
`FrameClass World = Universe World → Relation World → Prop`, where the logics
without it are given classes of relations.  T, B, 4 and 5 keep the plain
`Reflexive`, `Symmetric`, `Transitive` and `Euclidean` of `PML.Semantics`
because each of them is a *universal* condition, which holds of the admitted
part of a frame as soon as it holds of the frame; an existential condition
does not, because its witness may lie outside.  `serialOn_full_iff` is the
collapse at `fullUniverse`, which is what the shallow embeddings of
`PML.Transfer`, having no universe at all, see; `serialOn_full_and_iff` is
that collapse beside a further condition, which is what the `_iff_minValid`
theorems of KD4, KD5, KD45 and KDB hand to the generic `iff_minValid_of_full`,
their frame classes being conjunctions.  The Isabelle theory relativises
exactly the same conditions, its `'w Universe` being the same predicate.

**Instances where Isabelle has interpretations.**  Each logic is a `Logic`
value — a schema set, a frame class for every world type, and the soundness
proof — together with an `instance` of `Logic.Canonical`, and its weak
completeness, strong completeness, transfer and shallow-validity theorems are
applications of the generic theorems of `PML.Logic` to that value.  Lean's
`instance` plays the part of Isabelle's `interpretation`, with the difference
that instance resolution finds it, so that `KD45_complete` is literally
`Logic.KD45.complete h`.  The eight bundles are declared as
`_root_.PML.Deep.Logic.KD` and so on from inside `PML.Deep.Soundness`, where
their soundness fields are proved, so that the names land in `Logic` while the
proofs keep the soundness lemmas of this module in scope.

`Logic.Canonical` carries a single assumption, `canon`, placing the canonical
relation of every extension of the logic in the class at the full universe of
`Canon Ax'`.  One assumption serves both weak and strong completeness because
`Canon Ax'` is the subtype of the maximal consistent sets of that extension:
its full universe already *is* the universe of admitted worlds, so there is no
second, relativised assumption to discharge.  The Isabelle locale
`CanonicalLogicP`, whose canonical worlds are a type with a universe predicate
beside it, needs two, one at the full universe and one at the universe of
admitted worlds, and the header of `PMLinHOL_poly_logic` records the split.

**Reading the proofs.**  Of the canonicity lemmas, the five containing D go
through the Lindenbaum lemma, `canonR_serial` taking the formula `atom a` for
an atom `a` and extending a box projection, with a separate case for an empty
atom type; `canon_K5`, `canon_K45` and `canon_KB5` do not, Euclideanness of
the canonical relation being a closure property of maximal sets alone.  There
is no automation to learn here:
the derivations of `Examples` are terms built from `Deriv.imp_trans`,
`Deriv.contrapos` and `Deriv.weaken_axioms`, the frame arguments are
`intro`/`obtain`/`exact` chains, and the two `simp only` of the module
unfold `diamond` and `eval`, in the soundness proof of D and in its
correspondence proof.

**Correspondence, not only soundness.**  A soundness theorem says that a
schema holds on every frame of a class.  The converse — that the class is
*exactly* what validating the schema requires — is `D_correspondence` here, and
its five companions are in `PML.Extensions` and `PML.Sahlqvist`.  All six are
stated with `ValidOnFrame`, validity of a schema on one bounded frame, which is
soundness for the class whose only member is that frame.  The six relativised
conditions are exact; the four unrelativised ones are not.  `Reflexive`,
`Symmetric`, `Transitive` and `Euclidean` are strictly stronger than what T, B,
4 and 5 ask of a *given* bounded frame, as the universe `fun x => x = w` over a
relation that loops at `w` and misbehaves away from it shows; this is why
soundness survives for them where exactness does not, and why the reverse
direction of `cM_reverse` in `PML.Tests.Correspondence` has to choose the full
universe.  The six here differ from their Isabelle counterparts in one respect:
`Nonempty Atom`, which a HOL type variable carries for free;
`Dot3_correspondence` needs two distinct atoms on both sides.

**Names.**  Lean's `Schema` is a namespace where the Isabelle names are flat,
so `Schema.D` is `SchemaD` there and `Schema.D.intro` is `SchemaD_intro`, the
dot before a member of a schema becoming an underscore throughout.  The logics
take the suffix `P` of the polymorphic Isabelle chain, `KD` to `KB5` becoming
`KDP` to `KB5P`, while `Serial` and `SerialOn` keep their capitalised Lean
names.  The eight bundles become interpretations qualified by the schema name,
so that `Logic.KD45.complete` is `KD45P.complete`, and `canonR_serial`
becomes the pair `canonRP_serialOn` and `canonRP_serial`, one for each of the
two canonicity assumptions of the locale.
-/

/-! ## Seriality -/

namespace PML

universe u

variable {World : Type u}

/-- Seriality: every world has an `R`-successor. -/
def Serial (R : Relation World) : Prop := ∀ x, ∃ y, R x y

/-- Seriality relative to a universe: every admitted world has an admitted
`R`-successor.  This is the frame condition that the schema D needs under the
bounded quantification of the embeddings, where `□` only ranges over the
admitted worlds. -/
def SerialOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x, W x → ∃ y, W y ∧ R x y

/-- On the full universe, relative seriality is seriality. -/
theorem serialOn_full_iff (R : Relation World) :
    SerialOn (fullUniverse World) R ↔ Serial R := by
  constructor
  · intro h x
    obtain ⟨y, _, hy⟩ := h x True.intro
    exact ⟨y, hy⟩
  · intro h x _
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, True.intro, hy⟩

/-- Reflexive relations are serial on every universe. -/
theorem serialOn_of_reflexive {R : Relation World} (h : Reflexive R)
    (W : Universe World) : SerialOn W R :=
  fun x hx => ⟨x, hx, h x⟩

end PML

/-! ## The schema D and the remaining logics -/

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v}

namespace Schema

/-- The D schema `□φ → ◇φ` of deontic logic. -/
def D : Schema Atom := fun χ => ∃ φ, χ = imp (box φ) (diamond φ)

theorem D.intro (φ : Formula Atom) : D (imp (box φ) (diamond φ)) := ⟨φ, rfl⟩

end Schema

/-! ### The remaining logics of the modal cube

Together with the eight logics above (and the second presentation of S5), the
following complete the fifteen distinct normal modal logics generated by the
schemata D, T, B, 4, and 5, which form the modal cube of Garson's survey. -/

/-- KD, the minimal deontic logic: K with the D schema. -/
def KD : Schema Atom := Schema.D
/-- K5: K with the 5 schema. -/
def K5 : Schema Atom := Schema.Five
/-- K45: K with the 4 and 5 schemata. -/
def K45 : Schema Atom := Schema.Four ∪ Schema.Five
/-- KD4: K with the D and 4 schemata. -/
def KD4 : Schema Atom := Schema.D ∪ Schema.Four
/-- KD5: K with the D and 5 schemata. -/
def KD5 : Schema Atom := Schema.D ∪ Schema.Five
/-- KD45, the logic of belief: K with the D, 4, and 5 schemata. -/
def KD45 : Schema Atom := Schema.D ∪ Schema.Four ∪ Schema.Five
/-- KDB: K with the D and B schemata. -/
def KDB : Schema Atom := Schema.D ∪ Schema.B
/-- KB5: K with the B and 5 schemata.  It has the same theorems as KB4; see
`PML.Deep.Completeness.KB5_iff_KB4`. -/
def KB5 : Schema Atom := Schema.B ∪ Schema.Five



/-! ### Inclusions between the logics -/

theorem KD_sub_KD4 : ∀ χ : Formula Atom, KD χ → KD4 χ := fun _ h => Or.inl h
theorem KD_sub_KD5 : ∀ χ : Formula Atom, KD χ → KD5 χ := fun _ h => Or.inl h
theorem KD_sub_KDB : ∀ χ : Formula Atom, KD χ → KDB χ := fun _ h => Or.inl h
theorem KD_sub_KD45 : ∀ χ : Formula Atom, KD χ → KD45 χ := fun _ h => Or.inl (Or.inl h)
theorem K4_sub_KD4 : ∀ χ : Formula Atom, K4 χ → KD4 χ := fun _ h => Or.inr h
theorem K4_sub_K45 : ∀ χ : Formula Atom, K4 χ → K45 χ := fun _ h => Or.inl h
theorem K5_sub_K45 : ∀ χ : Formula Atom, K5 χ → K45 χ := fun _ h => Or.inr h
theorem K5_sub_KD5 : ∀ χ : Formula Atom, K5 χ → KD5 χ := fun _ h => Or.inr h
theorem KB_sub_KDB : ∀ χ : Formula Atom, KB χ → KDB χ := fun _ h => Or.inr h
theorem KD4_sub_KD45 : ∀ χ : Formula Atom, KD4 χ → KD45 χ := fun _ h => Or.inl h
theorem KD5_sub_KD45 : ∀ χ : Formula Atom, KD5 χ → KD45 χ := fun _ h =>
  h.elim (fun hD => Or.inl (Or.inl hD)) (fun h5 => Or.inr h5)
theorem K45_sub_KD45 : ∀ χ : Formula Atom, K45 χ → KD45 χ := fun _ h =>
  h.elim (fun h4 => Or.inl (Or.inr h4)) (fun h5 => Or.inr h5)

/-! ## The schema D in KT

The D schema `□φ → ◇φ` is a theorem of every logic containing T: from the
T instance `□¬φ → ¬φ` one obtains `φ → ◇φ` by contraposition, and `□φ → φ`
is T itself.  Hence KD is contained in KT at the level of theorems, although
the schema set `KD` is not contained in the schema set `KT`. -/

namespace Examples

variable {Γ : Hyps Atom}

/-- `φ → ◇φ` is a theorem of KT. -/
theorem KT_imp_diamond (φ : Formula Atom) : Γ ⊢[KT] imp φ (diamond φ) :=
  Deriv.imp_trans (Deriv.dni φ)
    (Deriv.mp (Deriv.contrapos (box (neg φ)) (neg φ)) (Deriv.ax (Schema.T.intro (neg φ))))

/-- The D schema is a theorem of KT. -/
theorem KT_D (φ : Formula Atom) : Γ ⊢[KT] imp (box φ) (diamond φ) :=
  Deriv.imp_trans (Deriv.ax (Schema.T.intro φ)) (KT_imp_diamond φ)

/-- Every theorem of KD is a theorem of KT, by `Deriv.weaken_axioms` with
`KT_D`. -/
theorem KT_of_KD {φ : Formula Atom} (h : Γ ⊢[KD] φ) : Γ ⊢[KT] φ :=
  Deriv.weaken_axioms (fun _ hχ => by obtain ⟨ψ, rfl⟩ := hχ; exact KT_D ψ) h

/-- Every theorem of KDB is a theorem of KTB: the D instances are theorems
of KT, the B instances are axioms of KTB. -/
theorem KTB_of_KDB {φ : Formula Atom} (h : Γ ⊢[KDB] φ) : Γ ⊢[KTB] φ :=
  Deriv.weaken_axioms (fun _ hχ => by
    rcases hχ with ⟨ψ, rfl⟩ | hB
    · exact Deriv.weaken_logic KT_sub_KTB (KT_D ψ)
    · exact Deriv.ax (Or.inr hB)) h

/-- `Schema.T ∪ Schema.D` is one of the combinations of the five schemata that
is not among the fifteen logics of the cube, and it collapses to KT: the T
instances are the axioms of KT and the D instances are theorems of it by
`KT_D`, so neither direction needs the semantics.  This is the example the
paper gives for a combination that defines the theorems of one of the fifteen;
`S5_iff_KTB4` and `KB5_iff_KB4` are the two collapses that need completeness.
The counterpart of the Isabelle theorem `KT_iff_KT_union_KD`. -/
theorem KT_iff_KT_union_KD {φ : Formula Atom} :
    Γ ⊢[Schema.T ∪ Schema.D] φ ↔ Γ ⊢[KT] φ := by
  constructor
  · exact Deriv.weaken_axioms (fun _ hχ => by
      rcases hχ with hT | ⟨ψ, rfl⟩
      · exact Deriv.ax hT
      · exact KT_D ψ)
  · exact Deriv.weaken_logic (fun _ hχ => Or.inl hχ)

end Examples

end PML.Deep.Calculus

/-! ## Soundness of D and of the remaining logics -/

namespace PML.Deep.Soundness

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-- D is valid on frames that are serial within the admitted worlds. -/
theorem D_sound : SchemaSoundOn World SerialOn (Schema.D (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w hser hw hbox
  simp only [diamond, eval]
  intro hboxneg
  obtain ⟨v, hv, hwv⟩ := hser w hw
  exact hboxneg v hv hwv (hbox v hv hwv)

/-- Symmetric Euclidean frames are transitive. -/
theorem transitive_of_symmetric_euclidean {R : Relation World}
    (hsym : Symmetric R) (heucl : Euclidean R) : Transitive R :=
  fun _ _ _ hxy hyz => heucl (hsym hxy) hyz

/-! ### The remaining logics of the modal cube

The logics containing D are sound for classes of bounded frames; the others
for classes of relations as before. -/

theorem K5_sound : SchemaSound World Euclidean (K5 (Atom := Atom)) := Five_sound

theorem K45_sound :
    SchemaSound World (fun R => Transitive R ∧ Euclidean R) (K45 (Atom := Atom)) :=
  SchemaSound.union (Four_sound.mono fun _ h => h.1) (Five_sound.mono fun _ h => h.2)

/-- KB5 is sound for the symmetric transitive frames, the class of KB4. -/
theorem KB5_sound :
    SchemaSound World (fun R => Symmetric R ∧ Transitive R) (KB5 (Atom := Atom)) :=
  SchemaSound.union (B_sound.mono fun _ h => h.1)
    (Five_sound.mono fun _ h => euclidean_of_symmetric_transitive h.1 h.2)

theorem KD_sound : SchemaSoundOn World SerialOn (KD (Atom := Atom)) := D_sound

theorem KD4_sound :
    SchemaSoundOn World (fun W R => SerialOn W R ∧ Transitive R) (KD4 (Atom := Atom)) :=
  SchemaSoundOn.union (D_sound.mono fun _ _ h => h.1)
    (Four_sound.toFrames.mono fun _ _ h => h.2)

theorem KD5_sound :
    SchemaSoundOn World (fun W R => SerialOn W R ∧ Euclidean R) (KD5 (Atom := Atom)) :=
  SchemaSoundOn.union (D_sound.mono fun _ _ h => h.1)
    (Five_sound.toFrames.mono fun _ _ h => h.2)

theorem KD45_sound :
    SchemaSoundOn World (fun W R => SerialOn W R ∧ Transitive R ∧ Euclidean R)
      (KD45 (Atom := Atom)) :=
  SchemaSoundOn.union
    (SchemaSoundOn.union (D_sound.mono fun _ _ h => h.1)
      (Four_sound.toFrames.mono fun _ _ h => h.2.1))
    (Five_sound.toFrames.mono fun _ _ h => h.2.2)

theorem KDB_sound :
    SchemaSoundOn World (fun W R => SerialOn W R ∧ Symmetric R) (KDB (Atom := Atom)) :=
  SchemaSoundOn.union (D_sound.mono fun _ _ h => h.1)
    (B_sound.toFrames.mono fun _ _ h => h.2)

/-! ### The remaining logics as bundles -/

/-- K5: Euclidean frames. -/
def _root_.PML.Deep.Logic.K5 : Logic.{u, v} Atom :=
  ⟨Calculus.K5, fun _ _ R => Euclidean R, fun _ => K5_sound⟩
/-- K45: transitive Euclidean frames. -/
def _root_.PML.Deep.Logic.K45 : Logic.{u, v} Atom :=
  ⟨Calculus.K45, fun _ _ R => Transitive R ∧ Euclidean R, fun _ => K45_sound⟩
/-- KB5: symmetric transitive frames, the class of KB4. -/
def _root_.PML.Deep.Logic.KB5 : Logic.{u, v} Atom :=
  ⟨Calculus.KB5, fun _ _ R => Symmetric R ∧ Transitive R, fun _ => KB5_sound⟩
/-- KD: frames serial within the admitted worlds. -/
def _root_.PML.Deep.Logic.KD : Logic.{u, v} Atom :=
  ⟨Calculus.KD, fun _ W R => SerialOn W R, fun _ => KD_sound⟩
/-- KD4: frames serial within the admitted worlds and transitive. -/
def _root_.PML.Deep.Logic.KD4 : Logic.{u, v} Atom :=
  ⟨Calculus.KD4, fun _ W R => SerialOn W R ∧ Transitive R, fun _ => KD4_sound⟩
/-- KD5: frames serial within the admitted worlds and Euclidean. -/
def _root_.PML.Deep.Logic.KD5 : Logic.{u, v} Atom :=
  ⟨Calculus.KD5, fun _ W R => SerialOn W R ∧ Euclidean R, fun _ => KD5_sound⟩
/-- KD45: frames serial within the admitted worlds, transitive and Euclidean. -/
def _root_.PML.Deep.Logic.KD45 : Logic.{u, v} Atom :=
  ⟨Calculus.KD45, fun _ W R => SerialOn W R ∧ Transitive R ∧ Euclidean R, fun _ => KD45_sound⟩
/-- KDB: frames serial within the admitted worlds and symmetric. -/
def _root_.PML.Deep.Logic.KDB : Logic.{u, v} Atom :=
  ⟨Calculus.KDB, fun _ W R => SerialOn W R ∧ Symmetric R, fun _ => KDB_sound⟩

/-! ### Theorem-level corollaries -/

theorem KD_valid {φ : Formula Atom} (h : ⊢[KD] φ) :
    ValidOnFrames World SerialOn φ :=
  soundness_theorem_on KD_sound h

theorem KD45_valid {φ : Formula Atom} (h : ⊢[KD45] φ) :
    ValidOnFrames World (fun W R => SerialOn W R ∧ Transitive R ∧ Euclidean R) φ :=
  soundness_theorem_on KD45_sound h

/-! ## Frame correspondence for D -/

/-- Validity of every instance of a schema on one bounded frame `(W, R)`: each
instance holds at every admitted world under every valuation.  This is what a
correspondence theorem is stated about, and it is soundness for the class whose
one member is that frame.  Soundness quantifies over a class of frames; a
correspondence fixes one of them and asks what it takes to validate. -/
def ValidOnFrame (W : Universe World) (R : Relation World) (Ax : Schema Atom) : Prop :=
  ∀ χ, Ax χ → ∀ (V : Valuation Atom World) (w : World), W w → eval W R V w χ

theorem validOnFrame_of_schemaSoundOn {C : FrameClass World} {Ax : Schema Atom}
    (h : SchemaSoundOn World C Ax) {W : Universe World} {R : Relation World}
    (hC : C W R) : ValidOnFrame W R Ax :=
  fun χ hχ V w hw => h χ hχ W R V w hC hw

/-- `SerialOn` is the exact correspondent of D: a bounded frame validates D if
and only if it is serial within its admitted worlds.  Soundness is one half.
For the other, let `x` be admitted with no admitted successor; then `□φ` holds
vacuously at `x` while `◇φ` fails there, whatever `φ` and `V` are, so no D
instance holds at `x`.  One formula is all the refutation needs, and `Atom` may
be empty here where the Isabelle counterpart has a type that cannot be, so this
is the one place where the two statements differ: `Nonempty Atom` is assumed.
The unrelativised `Reflexive`, `Symmetric`, `Transitive` and `Euclidean` admit
no such converse: each is strictly stronger than what T, B, 4 and 5 ask of a
bounded frame, which is why soundness survives for them where exactness does
not. -/
theorem D_correspondence [Nonempty Atom] (W : Universe World) (R : Relation World) :
    ValidOnFrame W R (Schema.D (Atom := Atom)) ↔ SerialOn W R := by
  constructor
  · intro h x hx
    obtain ⟨a⟩ := ‹Nonempty Atom›
    apply Classical.byContradiction
    intro hno
    have hD := h _ (Schema.D.intro (Formula.atom a)) (fun _ _ => True) x hx
    simp only [diamond, eval] at hD
    exact hD (fun v hv hxv => absurd ⟨v, hv, hxv⟩ hno)
      (fun v hv hxv => absurd ⟨v, hv, hxv⟩ hno)
  · intro h
    exact validOnFrame_of_schemaSoundOn D_sound h

end PML.Deep.Soundness

/-! ## Seriality of the canonical model -/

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

/-- The canonical relation is serial when the class admits the D schema.
For any formula `φ`, a maximal member contains `¬□φ` or, via D, `¬□¬φ`; in
either case the box condition extends the box projection to a maximal member,
which is the required successor.

The argument needs a formula, and a formula needs an atom.  Isabelle takes an
arbitrary one, every HOL type being non-empty; here the atom type may be
empty, and then there is no formula at all, so the box projection of a world
is the world and each world sees itself.  Splitting on that keeps the theorem
free of any assumption on the atoms, where the Isabelle statement relies on a
property of its host logic. -/
theorem canonR_serial (hD : ∀ χ, Schema.D χ → Ax χ) :
    Serial (canonR C) := by
  intro H
  by_cases hne : Nonempty Atom
  case neg =>
    -- No atoms, hence no formulas: `H` sees itself, vacuously.
    exact ⟨H, fun ψ _ => (Formula.elim_empty (fun a => hne ⟨a⟩) ψ).elim⟩
  obtain ⟨a⟩ := hne
  let φ : Formula Atom := atom a
  have hext : C ((boxProj H.1).insert (neg (neg φ))) ∨ C ((boxProj H.1).insert (neg φ)) := by
    rcases H.2.complete hC (box φ) with hbox | hnbox
    · have hdia : H.1 (diamond φ) :=
        H.2.mp hC (H.2.ax hC (hD _ (Schema.D.intro φ))) hbox
      exact Or.inl (hC.box H.2.1 hdia)
    · exact Or.inr (hC.box H.2.1 hnbox)
  rcases hext with hS | hS
  · obtain ⟨H', hH', hsub⟩ := lindenbaum hC hS
    exact ⟨⟨H', hH'⟩, fun ψ hψ => hsub ψ (Or.inr hψ)⟩
  · obtain ⟨H', hH', hsub⟩ := lindenbaum hC hS
    exact ⟨⟨H', hH'⟩, fun ψ hψ => hsub ψ (Or.inr hψ)⟩

end

end PML.Deep.ModelExistence

namespace PML.Deep.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.AbstractConsistency
open PML.Deep.ModelExistence
open PML.Deep.Soundness
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## The canonical relations of the remaining logics -/

section CanonicalRelations
variable {Ax : Schema Atom}

/-- The canonical relation is Euclidean when `Ax` contains the 5 schema. Like
the other `canon_` lemmas, it takes an inclusion of schemata in `Ax`, so that it
applies to K5 itself and to its extension by global hypotheses. -/
theorem canon_K5 (h : ∀ χ, K5 χ → Ax χ) : Euclidean (canonR (Consistent Ax)) :=
  canonR_euclidean consistent_acc h
theorem canon_KD (h : ∀ χ, KD χ → Ax χ) :
    SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) :=
  (serialOn_full_iff _).mpr (canonR_serial consistent_acc h)
theorem canon_K45 (h : ∀ χ, K45 χ → Ax χ) :
    Transitive (canonR (Consistent Ax)) ∧ Euclidean (canonR (Consistent Ax)) :=
  ⟨canon_K4 fun _ hχ => h _ (Or.inl hχ), canon_K5 fun _ hχ => h _ (Or.inr hχ)⟩
/-- The canonical relation of KB5 is symmetric and Euclidean, hence transitive. -/
theorem canon_KB5 (h : ∀ χ, KB5 χ → Ax χ) :
    Symmetric (canonR (Consistent Ax)) ∧ Transitive (canonR (Consistent Ax)) :=
  ⟨canon_KB fun _ hχ => h _ (Or.inl hχ),
    transitive_of_symmetric_euclidean (canon_KB fun _ hχ => h _ (Or.inl hχ))
      (canon_K5 fun _ hχ => h _ (Or.inr hχ))⟩
theorem canon_KD4 (h : ∀ χ, KD4 χ → Ax χ) :
    SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax))
      ∧ Transitive (canonR (Consistent Ax)) :=
  ⟨canon_KD fun _ hχ => h _ (Or.inl hχ), canon_K4 fun _ hχ => h _ (Or.inr hχ)⟩
theorem canon_KD5 (h : ∀ χ, KD5 χ → Ax χ) :
    SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax))
      ∧ Euclidean (canonR (Consistent Ax)) :=
  ⟨canon_KD fun _ hχ => h _ (Or.inl hχ), canon_K5 fun _ hχ => h _ (Or.inr hχ)⟩
theorem canon_KD45 (h : ∀ χ, KD45 χ → Ax χ) :
    SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) ∧
      Transitive (canonR (Consistent Ax)) ∧ Euclidean (canonR (Consistent Ax)) :=
  ⟨canon_KD fun _ hχ => h _ (Or.inl (Or.inl hχ)), canon_K4 fun _ hχ => h _ (Or.inl (Or.inr hχ)),
    canon_K5 fun _ hχ => h _ (Or.inr hχ)⟩
theorem canon_KDB (h : ∀ χ, KDB χ → Ax χ) :
    SerialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax))
      ∧ Symmetric (canonR (Consistent Ax)) :=
  ⟨canon_KD fun _ hχ => h _ (Or.inl hχ), canon_KB fun _ hχ => h _ (Or.inr hχ)⟩

end CanonicalRelations

instance : (Logic.K5 (Atom := Atom)).Canonical := ⟨canon_K5⟩
instance : (Logic.K45 (Atom := Atom)).Canonical := ⟨canon_K45⟩
instance : (Logic.KB5 (Atom := Atom)).Canonical := ⟨canon_KB5⟩
instance : (Logic.KD (Atom := Atom)).Canonical := ⟨canon_KD⟩
instance : (Logic.KD4 (Atom := Atom)).Canonical := ⟨canon_KD4⟩
instance : (Logic.KD5 (Atom := Atom)).Canonical := ⟨canon_KD5⟩
instance : (Logic.KD45 (Atom := Atom)).Canonical := ⟨canon_KD45⟩
instance : (Logic.KDB (Atom := Atom)).Canonical := ⟨canon_KDB⟩


/-- Relative seriality on the full universe, next to a further condition. -/
theorem serialOn_full_and_iff {World : Type v} (R : Relation World) (P : Prop) :
    (SerialOn (fullUniverse World) R ∧ P) ↔ (Serial R ∧ P) :=
  and_congr (serialOn_full_iff R) Iff.rfl

/-! ## Weak completeness -/

/-- Weak completeness of the eight logics, each one application of
`Logic.complete` to the bundle of the logic concerned. -/
theorem K5_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (K5 (Atom := Atom))) Euclidean φ) : ⊢[K5] φ :=
  Logic.K5.complete h

theorem K45_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (K45 (Atom := Atom))) (fun R => Transitive R ∧ Euclidean R) φ) :
    ⊢[K45] φ :=
  Logic.K45.complete h

/-- KB5 is complete for the symmetric transitive frames: the canonical
relation is symmetric and Euclidean, hence transitive. -/
theorem KB5_complete {φ : Formula Atom}
    (h : ValidOnClass (Canon (KB5 (Atom := Atom))) (fun R => Symmetric R ∧ Transitive R) φ) :
    ⊢[KB5] φ :=
  Logic.KB5.complete h

theorem KD_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KD (Atom := Atom))) SerialOn φ) : ⊢[KD] φ :=
  Logic.KD.complete h

theorem KD4_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KD4 (Atom := Atom)))
      (fun W R => SerialOn W R ∧ Transitive R) φ) : ⊢[KD4] φ :=
  Logic.KD4.complete h

theorem KD5_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KD5 (Atom := Atom)))
      (fun W R => SerialOn W R ∧ Euclidean R) φ) : ⊢[KD5] φ :=
  Logic.KD5.complete h

theorem KD45_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KD45 (Atom := Atom)))
      (fun W R => SerialOn W R ∧ Transitive R ∧ Euclidean R) φ) : ⊢[KD45] φ :=
  Logic.KD45.complete h

theorem KDB_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KDB (Atom := Atom)))
      (fun W R => SerialOn W R ∧ Symmetric R) φ) : ⊢[KDB] φ :=
  Logic.KDB.complete h

/-! ## Soundness and completeness combined -/

/-- K5 proves `φ` exactly when `φ` is valid on the Euclidean frames, at every
world type. -/
theorem K5_iff {φ : Formula Atom} :
    (⊢[K5] φ) ↔ ∀ World : Type v, ValidOnClass World Euclidean φ :=
  Logic.K5.iff

theorem K45_iff {φ : Formula Atom} :
    (⊢[K45] φ) ↔ ∀ World : Type v, ValidOnClass World (fun R => Transitive R ∧ Euclidean R) φ :=
  Logic.K45.iff

theorem KB5_iff {φ : Formula Atom} :
    (⊢[KB5] φ) ↔ ∀ World : Type v, ValidOnClass World (fun R => Symmetric R ∧ Transitive R) φ :=
  Logic.KB5.iff

/-- KB5 and KB4 have the same theorems: both are sound and complete for the
symmetric transitive frames. -/
theorem KB5_iff_KB4 {φ : Formula Atom} : (⊢[KB5] φ) ↔ (⊢[KB4] φ) :=
  Logic.KB5.iff_of_frames Logic.KB4 fun _ _ _ => Iff.rfl

theorem KD_iff {φ : Formula Atom} :
    (⊢[KD] φ) ↔ ∀ World : Type v, ValidOnFrames World SerialOn φ :=
  Logic.KD.iff

theorem KD4_iff {φ : Formula Atom} :
    (⊢[KD4] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => SerialOn W R ∧ Transitive R) φ :=
  Logic.KD4.iff

theorem KD5_iff {φ : Formula Atom} :
    (⊢[KD5] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => SerialOn W R ∧ Euclidean R) φ :=
  Logic.KD5.iff

theorem KD45_iff {φ : Formula Atom} :
    (⊢[KD45] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => SerialOn W R ∧ Transitive R ∧ Euclidean R) φ :=
  Logic.KD45.iff

theorem KDB_iff {φ : Formula Atom} :
    (⊢[KDB] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => SerialOn W R ∧ Symmetric R) φ :=
  Logic.KDB.iff

/-! ## The thirty-two unions of the five schemata

The 32 unions of the five schema sets define the fifteen logics of the cube.
Seventeen unions are the presentations named above, and `KT_iff_KT_union_KD`
shows that `Schema.T ∪ Schema.D` presents KT.  The remaining fourteen unions
are shown here to present one of the fifteen, each by `iff_of_axioms`: every
axiom of either presentation is a theorem of the other.  The schema-level
facts this needs are that D is a theorem wherever T is (`D_thm`, from `KT_D`),
that B and 4 are theorems wherever T and 5 are (`B_thm_T5`, `Four_thm_T5`,
from `S5_iff_KTB4`), that 5 is a theorem wherever B and 4 are and 4 wherever
B and 5 are (`Five_thm_B4`, `Four_thm_B5`, from `KB5_iff_KB4`), and that T is
a theorem wherever D, B and 4 are (`T_thm_DB4`), by a Hilbert derivation:
`φ → □◇φ` by B, `□◇φ → ◇◇φ` by D and `◇◇φ → ◇φ` by 4 give `φ → ◇φ`, and T is
its contrapositive at `¬φ`.  The premises of these lemmas are theorem-level,
so that they chain: in KDB5 the 4 instances are theorems by `Four_thm_B5`
and T then follows by `T_thm_DB4`.  The counterparts of the Isabelle theorems
of the same names. -/

theorem iff_of_axioms {Ax Ax' : Schema Atom} (h₁ : ∀ χ, Ax χ → ⊢[Ax'] χ)
    (h₂ : ∀ χ, Ax' χ → ⊢[Ax] χ) {φ : Formula Atom} : (⊢[Ax] φ) ↔ (⊢[Ax'] φ) :=
  ⟨Deriv.weaken_axioms h₁, Deriv.weaken_axioms h₂⟩

theorem thm_of_sub {S Ax : Schema Atom} (h : ∀ χ, S χ → Ax χ) : ∀ ψ, S ψ → ⊢[Ax] ψ :=
  fun ψ hψ => Deriv.ax (h ψ hψ)

theorem D_thm {Ax : Schema Atom} {χ : Formula Atom} (hχ : Schema.D χ)
    (hT : ∀ ψ, Schema.T ψ → ⊢[Ax] ψ) : ⊢[Ax] χ := by
  obtain ⟨φ, rfl⟩ := hχ
  exact Deriv.weaken_axioms hT (Calculus.Examples.KT_D φ)

theorem B_thm_T5 {Ax : Schema Atom} {χ : Formula Atom} (hχ : Schema.B χ)
    (hT : ∀ ψ, Schema.T ψ → ⊢[Ax] ψ) (h5 : ∀ ψ, Schema.Five ψ → ⊢[Ax] ψ) : ⊢[Ax] χ :=
  Deriv.weaken_axioms (fun ψ h => h.elim (hT ψ) (h5 ψ))
    (S5_iff_KTB4.mpr (Deriv.ax (Or.inl (Or.inr hχ))))

theorem Four_thm_T5 {Ax : Schema Atom} {χ : Formula Atom} (hχ : Schema.Four χ)
    (hT : ∀ ψ, Schema.T ψ → ⊢[Ax] ψ) (h5 : ∀ ψ, Schema.Five ψ → ⊢[Ax] ψ) : ⊢[Ax] χ :=
  Deriv.weaken_axioms (fun ψ h => h.elim (hT ψ) (h5 ψ))
    (S5_iff_KTB4.mpr (Deriv.ax (Or.inr hχ)))

theorem Five_thm_B4 {Ax : Schema Atom} {χ : Formula Atom} (hχ : Schema.Five χ)
    (hB : ∀ ψ, Schema.B ψ → ⊢[Ax] ψ) (h4 : ∀ ψ, Schema.Four ψ → ⊢[Ax] ψ) : ⊢[Ax] χ :=
  Deriv.weaken_axioms (fun ψ h => h.elim (hB ψ) (h4 ψ))
    (KB5_iff_KB4.mp (Deriv.ax (Or.inr hχ)))

theorem Four_thm_B5 {Ax : Schema Atom} {χ : Formula Atom} (hχ : Schema.Four χ)
    (hB : ∀ ψ, Schema.B ψ → ⊢[Ax] ψ) (h5 : ∀ ψ, Schema.Five ψ → ⊢[Ax] ψ) : ⊢[Ax] χ :=
  Deriv.weaken_axioms (fun ψ h => h.elim (hB ψ) (h5 ψ))
    (KB5_iff_KB4.mpr (Deriv.ax (Or.inr hχ)))

theorem T_thm_DB4 {Ax : Schema Atom} {χ : Formula Atom} (hχ : Schema.T χ)
    (hD : ∀ ψ, Schema.D ψ → ⊢[Ax] ψ) (hB : ∀ ψ, Schema.B ψ → ⊢[Ax] ψ)
    (h4 : ∀ ψ, Schema.Four ψ → ⊢[Ax] ψ) : ⊢[Ax] χ := by
  obtain ⟨φ, rfl⟩ := hχ
  -- `ψ → ◇ψ` for every `ψ`: B, then D at `◇ψ`, then `◇◇ψ → ◇ψ` from 4.
  have dia : ∀ ψ : Formula Atom, ⊢[Ax] imp ψ (diamond ψ) := fun ψ =>
    have four : ⊢[Ax] imp (box (neg ψ)) (box (neg (neg (box (neg ψ))))) :=
      Deriv.imp_trans (h4 _ (Schema.Four.intro (neg ψ)))
        (Deriv.box_mono (Deriv.dni (box (neg ψ))))
    have dd : ⊢[Ax] imp (diamond (diamond ψ)) (diamond ψ) :=
      Deriv.mp (Deriv.contrapos _ _) four
    Deriv.imp_trans (hB _ (Schema.B.intro ψ))
      (Deriv.imp_trans (hD _ (Schema.D.intro (diamond ψ))) dd)
  -- T at `φ` is the contrapositive of `¬φ → ◇¬φ`, with double negations removed.
  have h₂ : ⊢[Ax] imp (neg (neg (box (neg (neg φ))))) (neg (neg φ)) :=
    Deriv.mp (Deriv.contrapos _ _) (dia (neg φ))
  exact Deriv.imp_trans (Deriv.box_mono (Deriv.dni φ))
    (Deriv.imp_trans (Deriv.dni _) (Deriv.imp_trans h₂ (Deriv.dne φ)))

theorem KDTB_iff_KTB {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.B] φ) ↔ (⊢[KTB] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[KTB] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      rcases h with (h0 | h1) | h2
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact Deriv.ax (Or.inr h2))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inr h0))
      · exact Deriv.ax (Or.inr h1))

theorem KDT4_iff_S4 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.Four] φ) ↔ (⊢[S4] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S4] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      rcases h with (h0 | h1) | h2
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact Deriv.ax (Or.inr h2))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inr h0))
      · exact Deriv.ax (Or.inr h1))

theorem KDT5_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      rcases h with (h0 | h1) | h2
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact Deriv.ax (Or.inr h2))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inr h0))
      · exact Deriv.ax (Or.inr h1))

theorem KDB4_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.B ∪ Schema.Four] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with (h0 | h1) | h2
      · exact D_thm h0 T
      · exact B_thm_T5 h1 T Five
      · exact Four_thm_T5 h2 T Five)
    (fun χ h => by
      have D : ∀ ψ : Formula Atom, Schema.D ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Four] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inl h))
      have B : ∀ ψ : Formula Atom, Schema.B ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Four] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inr h))
      have Four : ∀ ψ : Formula Atom, Schema.Four ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Four] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with h0 | h1
      · exact T_thm_DB4 h0 D B Four
      · exact Five_thm_B4 h1 B Four)

theorem KDB5_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.B ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with (h0 | h1) | h2
      · exact D_thm h0 T
      · exact B_thm_T5 h1 T Five
      · exact Deriv.ax (Or.inr h2))
    (fun χ h => by
      have D : ∀ ψ : Formula Atom, Schema.D ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Five] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inl h))
      have B : ∀ ψ : Formula Atom, Schema.B ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Five] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inr h))
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Five] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      have Four : ∀ ψ : Formula Atom, Schema.Four ψ → ⊢[Schema.D ∪ Schema.B ∪ Schema.Five] ψ :=
        fun _ h => Four_thm_B5 h B Five
      rcases h with h0 | h1
      · exact T_thm_DB4 h0 D B Four
      · exact Deriv.ax (Or.inr h1))

theorem KTB5_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.T ∪ Schema.B ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with (h0 | h1) | h2
      · exact Deriv.ax (Or.inl h0)
      · exact B_thm_T5 h1 T Five
      · exact Deriv.ax (Or.inr h2))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl h0))
      · exact Deriv.ax (Or.inr h1))

theorem KT45_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.T ∪ Schema.Four ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with (h0 | h1) | h2
      · exact Deriv.ax (Or.inl h0)
      · exact Four_thm_T5 h1 T Five
      · exact Deriv.ax (Or.inr h2))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl h0))
      · exact Deriv.ax (Or.inr h1))

theorem KB45_iff_KB4 {φ : Formula Atom} :
    (⊢[Schema.B ∪ Schema.Four ∪ Schema.Five] φ) ↔ (⊢[KB4] φ) :=
  iff_of_axioms
    (fun χ h => by
      have B : ∀ ψ : Formula Atom, Schema.B ψ → ⊢[KB4] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Four : ∀ ψ : Formula Atom, Schema.Four ψ → ⊢[KB4] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with (h0 | h1) | h2
      · exact Deriv.ax (Or.inl h0)
      · exact Deriv.ax (Or.inr h1)
      · exact Five_thm_B4 h2 B Four)
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl h0))
      · exact Deriv.ax (Or.inl (Or.inr h1)))

theorem KDTB4_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.B ∪ Schema.Four] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with ((h0 | h1) | h2) | h3
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact B_thm_T5 h2 T Five
      · exact Four_thm_T5 h3 T Five)
    (fun χ h => by
      have B : ∀ ψ : Formula Atom, Schema.B ψ → ⊢[Schema.D ∪ Schema.T ∪ Schema.B ∪ Schema.Four] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inr h))
      have Four : ∀ ψ : Formula Atom, Schema.Four ψ →
          ⊢[Schema.D ∪ Schema.T ∪ Schema.B ∪ Schema.Four] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl (Or.inr h0)))
      · exact Five_thm_B4 h1 B Four)

theorem KDTB5_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.B ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with ((h0 | h1) | h2) | h3
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact B_thm_T5 h2 T Five
      · exact Deriv.ax (Or.inr h3))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl (Or.inr h0)))
      · exact Deriv.ax (Or.inr h1))

theorem KDT45_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.Four ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with ((h0 | h1) | h2) | h3
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact Four_thm_T5 h2 T Five
      · exact Deriv.ax (Or.inr h3))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl (Or.inr h0)))
      · exact Deriv.ax (Or.inr h1))

theorem KDB45_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.B ∪ Schema.Four ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with ((h0 | h1) | h2) | h3
      · exact D_thm h0 T
      · exact B_thm_T5 h1 T Five
      · exact Four_thm_T5 h2 T Five
      · exact Deriv.ax (Or.inr h3))
    (fun χ h => by
      have D : ∀ ψ : Formula Atom, Schema.D ψ →
          ⊢[Schema.D ∪ Schema.B ∪ Schema.Four ∪ Schema.Five] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inl (Or.inl h)))
      have B : ∀ ψ : Formula Atom, Schema.B ψ →
          ⊢[Schema.D ∪ Schema.B ∪ Schema.Four ∪ Schema.Five] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inl (Or.inr h)))
      have Four : ∀ ψ : Formula Atom, Schema.Four ψ →
          ⊢[Schema.D ∪ Schema.B ∪ Schema.Four ∪ Schema.Five] ψ :=
        fun _ h => Deriv.ax (Or.inl (Or.inr h))
      rcases h with h0 | h1
      · exact T_thm_DB4 h0 D B Four
      · exact Deriv.ax (Or.inr h1))

theorem KTB45_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.T ∪ Schema.B ∪ Schema.Four ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with ((h0 | h1) | h2) | h3
      · exact Deriv.ax (Or.inl h0)
      · exact B_thm_T5 h1 T Five
      · exact Four_thm_T5 h2 T Five
      · exact Deriv.ax (Or.inr h3))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl (Or.inl h0)))
      · exact Deriv.ax (Or.inr h1))

theorem KDTB45_iff_S5 {φ : Formula Atom} :
    (⊢[Schema.D ∪ Schema.T ∪ Schema.B ∪ Schema.Four ∪ Schema.Five] φ) ↔ (⊢[S5] φ) :=
  iff_of_axioms
    (fun χ h => by
      have T : ∀ ψ : Formula Atom, Schema.T ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inl h)
      have Five : ∀ ψ : Formula Atom, Schema.Five ψ → ⊢[S5] ψ :=
        fun _ h => Deriv.ax (Or.inr h)
      rcases h with (((h0 | h1) | h2) | h3) | h4
      · exact D_thm h0 T
      · exact Deriv.ax (Or.inl h1)
      · exact B_thm_T5 h2 T Five
      · exact Four_thm_T5 h3 T Five
      · exact Deriv.ax (Or.inr h4))
    (fun χ h => by
      rcases h with h0 | h1
      · exact Deriv.ax (Or.inl (Or.inl (Or.inl (Or.inr h0))))
      · exact Deriv.ax (Or.inr h1))

/-! ## Strong completeness for global consequence -/

/-- Strong completeness for global consequence, one application of
`Logic.strong_complete` to the bundle of each logic. -/
theorem K5_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (K5 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (K5 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (K5 (Atom := Atom)) Γ)),
      Euclidean R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[K5] φ :=
  Logic.K5.strong_complete h

theorem K45_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (K45 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (K45 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (K45 (Atom := Atom)) Γ)),
      (Transitive R ∧ Euclidean R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[K45] φ :=
  Logic.K45.strong_complete h

theorem KB5_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KB5 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KB5 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KB5 (Atom := Atom)) Γ)),
      (Symmetric R ∧ Transitive R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KB5] φ :=
  Logic.KB5.strong_complete h

theorem KD_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KD (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KD (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KD (Atom := Atom)) Γ)),
      SerialOn W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KD] φ :=
  Logic.KD.strong_complete h

theorem KD4_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KD4 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KD4 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KD4 (Atom := Atom)) Γ)),
      (SerialOn W R ∧ Transitive R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KD4] φ :=
  Logic.KD4.strong_complete h

theorem KD5_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KD5 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KD5 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KD5 (Atom := Atom)) Γ)),
      (SerialOn W R ∧ Euclidean R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KD5] φ :=
  Logic.KD5.strong_complete h

theorem KD45_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KD45 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KD45 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KD45 (Atom := Atom)) Γ)),
      (SerialOn W R ∧ Transitive R ∧ Euclidean R) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KD45] φ :=
  Logic.KD45.strong_complete h

theorem KDB_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KDB (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KDB (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KDB (Atom := Atom)) Γ)),
      (SerialOn W R ∧ Symmetric R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KDB] φ :=
  Logic.KDB.strong_complete h

/-! ## Soundness and completeness with respect to the shallow embeddings -/

/-- K5 proves `φ` exactly when the maximal shallow translation of `φ` holds at
every admitted world of every Euclidean frame. -/
theorem K5_iff_maxValid {φ : Formula Atom} :
    (⊢[K5] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      Euclidean R → W w → Translation.toMax World φ W R V w :=
  Logic.K5.iff_maxValid

theorem K5_iff_minValid {φ : Formula Atom} :
    (⊢[K5] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Euclidean R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.K5.iff_minValid

theorem K45_iff_maxValid {φ : Formula Atom} :
    (⊢[K45] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Transitive R ∧ Euclidean R) → W w → Translation.toMax World φ W R V w :=
  Logic.K45.iff_maxValid

theorem K45_iff_minValid {φ : Formula Atom} :
    (⊢[K45] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Transitive R ∧ Euclidean R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.K45.iff_minValid

theorem KB5_iff_maxValid {φ : Formula Atom} :
    (⊢[KB5] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Symmetric R ∧ Transitive R) → W w → Translation.toMax World φ W R V w :=
  Logic.KB5.iff_maxValid

theorem KB5_iff_minValid {φ : Formula Atom} :
    (⊢[KB5] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Symmetric R ∧ Transitive R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KB5.iff_minValid

theorem KD_iff_maxValid {φ : Formula Atom} :
    (⊢[KD] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      SerialOn W R → W w → Translation.toMax World φ W R V w :=
  Logic.KD.iff_maxValid

theorem KD_iff_minValid {φ : Formula Atom} :
    (⊢[KD] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Serial R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KD.iff_minValid_of_full (fun _ R => serialOn_full_iff R)

theorem KD4_iff_maxValid {φ : Formula Atom} :
    (⊢[KD4] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (SerialOn W R ∧ Transitive R) → W w → Translation.toMax World φ W R V w :=
  Logic.KD4.iff_maxValid

theorem KD4_iff_minValid {φ : Formula Atom} :
    (⊢[KD4] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Serial R ∧ Transitive R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KD4.iff_minValid_of_full (fun _ R => serialOn_full_and_iff R _)

theorem KD5_iff_maxValid {φ : Formula Atom} :
    (⊢[KD5] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (SerialOn W R ∧ Euclidean R) → W w → Translation.toMax World φ W R V w :=
  Logic.KD5.iff_maxValid

theorem KD5_iff_minValid {φ : Formula Atom} :
    (⊢[KD5] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Serial R ∧ Euclidean R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KD5.iff_minValid_of_full (fun _ R => serialOn_full_and_iff R _)

theorem KD45_iff_maxValid {φ : Formula Atom} :
    (⊢[KD45] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (SerialOn W R ∧ Transitive R ∧ Euclidean R) → W w →
        Translation.toMax World φ W R V w :=
  Logic.KD45.iff_maxValid

theorem KD45_iff_minValid {φ : Formula Atom} :
    (⊢[KD45] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Serial R ∧ Transitive R ∧ Euclidean R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KD45.iff_minValid_of_full (fun _ R => serialOn_full_and_iff R _)

theorem KDB_iff_maxValid {φ : Formula Atom} :
    (⊢[KDB] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (SerialOn W R ∧ Symmetric R) → W w → Translation.toMax World φ W R V w :=
  Logic.KDB.iff_maxValid

theorem KDB_iff_minValid {φ : Formula Atom} :
    (⊢[KDB] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Serial R ∧ Symmetric R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KDB.iff_minValid_of_full (fun _ R => serialOn_full_and_iff R _)

end PML.Deep.Completeness
