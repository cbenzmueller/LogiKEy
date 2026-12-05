-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Completeness

/-!
# Normal modal logics as bundles

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_logic.thy`.

Every logic of the development is given by a schema set, a class of bounded
frames, and a soundness proof, and every completeness result rests on one
further fact: the canonical relation of each extension of the logic lies in
the class.  This module packages the first three as a structure `Logic` and
the fourth as a class `Logic.Canonical`, and proves soundness, soundness for
global consequence, weak completeness, the soundness-and-completeness
equivalence, strong completeness for global consequence, shallow transfer and
semantic inclusion once, for every logic.  Generic compactness is in
`PML.Compactness`.

The named per-logic theorems (`KT_iff`, `KD45_strong_complete`, …) keep their
statements; from `PML.Transfer` on, their proofs are applications of the
generic theorems to the instances defined here and in the modules that add
logics.  A new logic needs one `Logic` value and one `Canonical` instance.

**The three fields.**  `ax : Schema Atom` is the schema set, a predicate on
formulas under the encoding of `PML.Calculus` rather than a set.
`frames : ∀ World : Type u', FrameClass World` is a *family* of frame classes
indexed by the world type, which is what a dependent structure field may be:
a `FrameClass World` constrains a universe and a relation over that one world
type, and a logic has to fix one at every world type at once.  The third
field, `sound : ∀ World, SchemaSoundOn World (frames World) ax`, is a proof
obligation on the other two, and nothing marks it off from them — a field
whose type is a `Prop` depending on the earlier fields is an ordinary field.
Each of the nine bundles below is therefore one anonymous constructor,
`⟨Calculus.KT, fun _ _ R => Reflexive R, fun _ => KT_sound⟩`.

**Why a class, and why an instance per logic.**  Canonicity is not a fourth
field: its statement mentions `Canon L.ax`, the canonical world type built
from the bundle, whose universe the field `frames` does not range over.  It is
a separate `Prop`-valued `class` with one `instance` per logic — nine here,
thirteen more in `PML.Cube`, `PML.Extensions` and `PML.Sahlqvist`,
twenty-two in all — each the canonicity lemma of `PML.ModelExistence` for the
logic concerned, wrapped in `⟨_⟩`.

What instance search gives, and an `interpretation` does not, is resolution
at the point of use instead of copies in the environment.  There is one
`Logic.complete`, with a `[L.Canonical]` instance argument;
`Logic.KT.complete h` elaborates `L := KT` from the dot notation, resolves
the instance, and is a finished proof.  No per-logic name is deposited —
there is no `KT.complete` to be found — which is why the per-logic theorems
of `PML.Completeness` and `PML.Transfer` are stated explicitly, and why a new
logic adds one instance and no theorems.  In exchange `le_of_frames` and
`iff_of_frames` take *two* bundles as ordinary arguments with both instances
found by search, where two locales would have to be imported into a third
context to be spoken of together.

**One canonicity assumption, not two.**  `Canonical.canon` evaluates the
frame class at `fullUniverse _` and nowhere else, because `CanonWorld` is a
*subtype*: the canonical worlds are the maximal consistent members of
`Formula Atom → Prop`, so the full universe of that subtype already is the
universe of admitted worlds.  Where the worlds are the formula predicates
themselves and admissibility is a universe predicate, as in the Isabelle
theory, the one assumption splits in two.

**Universes.**  `Logic.{u', v'}` binds universe variables of its own; the
module-level `universe u v` are the ones at which it is used.  Soundness is
stated for `Logic.{u, v} Atom`, at every world type in `Type u`.  The
canonical worlds live in the universe of the atoms, which forces `Canonical`
and all that depends on it to `Logic.{v, v} Atom`, the same universe in both
positions.  With the world type a bound variable and not a parameter of the
ambient theory, `iff`, `iff_maxValid` and `iff_minValid` quantify over world
types *inside* the statement — the form Isabelle/HOL cannot write.

**The bundle as an argument.**  `section Completeness` fixes
`(L : Logic.{v, v} Atom)` and `[L.Canonical]`, so its seven theorems take the
bundle as an explicit argument and are used by dot notation on the structure,
`L.complete` and `L.iff_minValid_of_full`.  `valid` and `sound_global` stand
before the section and need no `Canonical` instance, soundness needing no
canonical model.  Every theorem is schematic in the atom type, the Lindenbaum
lemma of `PML.AbstractConsistency` running through `zorn`; a HOL theorem is
schematic in its type variables in the same way, so `CanonicalLogicP.iff` of
`PMLinHOL_poly_logic` is the counterpart of `iff` with nothing in between.

**Names.**  The structure is `PML.Deep.Logic` and everything else lives in
the namespace `Logic` beneath it: `Logic.valid`, `Logic.sound_global`,
`Logic.canon_self`, `Logic.complete`, `Logic.iff`, `Logic.strong_complete`,
`Logic.iff_maxValid`, `Logic.iff_minValid`, `Logic.iff_minValid_of_full`,
`Logic.le_of_frames`, `Logic.iff_of_frames`.  The bundles `Logic.K` to
`Logic.KTB4` share their short names with the schema sets `Calculus.K` to
`Calculus.KTB4` without a clash.  Isabelle flattens all of this by hand into
`LogicP`, `CanonicalLogicP` and `KTP.complete`.

**Reading the proofs.**  Every proof here is a term; no tactic occurs in the
module.
-/

namespace PML.Deep

universe u v

open PML
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.ModelExistence
open PML.Deep.Completeness
open scoped PML.DeepModal

/-! ## The bundle -/

/-- A normal modal logic: a schema set, a class of bounded frames for every
world type, and soundness of the schemata on the class. -/
structure Logic.{u', v'} (Atom : Type v') where
  /-- The schemata. -/
  ax : Schema Atom
  /-- The class of bounded frames, for every world type. -/
  frames : ∀ World : Type u', FrameClass World
  /-- Every schema instance is valid on the class. -/
  sound : ∀ World : Type u', SchemaSoundOn World (frames World) ax

namespace Logic

variable {Atom : Type v}

/-- Soundness: theorems are valid on the frame class. -/
theorem valid (L : Logic.{u, v} Atom) {World : Type u} {φ : Formula Atom}
    (h : ⊢[L.ax] φ) : ValidOnFrames World (L.frames World) φ :=
  soundness_theorem_on (L.sound World) h

/-- Soundness for global consequence. -/
theorem sound_global (L : Logic.{u, v} Atom) {World : Type u} {Γ : Hyps Atom}
    {φ : Formula Atom} (h : Γ ⊢[L.ax] φ) :
    ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World),
      L.frames World W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ :=
  soundness_on (L.sound World) h

/-! ## Canonicity -/

/-- The canonical relation of every extension of the logic lies in its frame
class.  The inclusion premise is what strong completeness needs, which works
in the canonical model of `ax ∪ Γ`. -/
class Canonical (L : Logic.{v, v} Atom) : Prop where
  canon : ∀ {Ax' : Schema Atom}, (∀ χ, L.ax χ → Ax' χ) →
    L.frames (Canon Ax') (fullUniverse _) (canonR (Consistent Ax'))

section Completeness

variable (L : Logic.{v, v} Atom) [L.Canonical]

/-- The canonical relation of the logic itself lies in its class. -/
theorem canon_self :
    L.frames (Canon L.ax) (fullUniverse _) (canonR (Consistent L.ax)) :=
  Canonical.canon fun _ hχ => hχ

/-! ## The generic completeness theorems -/

/-- Weak completeness on the canonical world type. -/
theorem complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon L.ax) (L.frames (Canon L.ax)) φ) : ⊢[L.ax] φ :=
  completeness_of_frames L.canon_self h

/-- Soundness and completeness: the theorems are the formulas valid on the
class over every world type. -/
theorem iff {φ : Formula Atom} :
    (⊢[L.ax] φ) ↔ ∀ World : Type v, ValidOnFrames World (L.frames World) φ :=
  ⟨fun h _ => L.valid h, fun h => L.complete (h _)⟩

/-- Strong completeness for global consequence, in the canonical model of
`ax ∪ Γ`. -/
theorem strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps L.ax Γ)) (R : Relation (CanonHyps L.ax Γ))
      (V : Valuation Atom (CanonHyps L.ax Γ)),
      L.frames _ W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[L.ax] φ :=
  strong_completeness_of_frames (Canonical.canon fun _ hχ => Or.inl hχ) h

/-! ## The generic shallow-transfer theorems -/

/-- Shallow transfer, maximal shallow embedding: the theorems are the formulas
whose maximal-shallow translation holds at every admitted world of every
model over the class. -/
theorem iff_maxValid {φ : Formula Atom} :
    (⊢[L.ax] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      L.frames World W R → W w → Translation.toMax World φ W R V w :=
  L.iff.trans
    ⟨fun h World W R V w hR hw =>
      (PML.Faithfulness.deep_max_pointwise φ W R V w).mp (h World W R V w hR hw),
     fun h World W R V w hR hw =>
      (PML.Faithfulness.deep_max_pointwise φ W R V w).mpr (h World W R V w hR hw)⟩

/-- Shallow transfer, minimal shallow embedding: only the full-universe part
of the class matters, because the minimal embedding has no universe. -/
theorem iff_minValid {φ : Formula Atom} :
    (⊢[L.ax] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      L.frames World (fullUniverse World) R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  ⟨fun h World R V hR w => (PML.Faithfulness.deep_min_pointwise R V φ w).mp
      (L.valid h (fullUniverse World) R V w hR True.intro),
   fun h => completeness_full_of_class (Cls := fun R => L.frames _ (fullUniverse _) R)
      L.canon_self fun R V w hR => (PML.Faithfulness.deep_min_pointwise R V φ w).mpr (h _ R V hR w)⟩

/-- The minimal-shallow form with the full-universe restriction of the class
rewritten, for instance `SerialOn (fullUniverse _) R` as `Serial R`. -/
theorem iff_minValid_of_full {P : ∀ World : Type v, Relation World → Prop}
    (hP : ∀ (World : Type v) (R : Relation World),
      L.frames World (fullUniverse World) R ↔ P World R)
    {φ : Formula Atom} :
    (⊢[L.ax] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      P World R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  L.iff_minValid.trans
    ⟨fun h World R V hR => h World R V ((hP World R).mpr hR),
     fun h World R V hR => h World R V ((hP World R).mp hR)⟩

end Completeness

/-! ## Semantic inclusion -/

/-- If every frame of `L₂` is a frame of `L₁`, every theorem of `L₁` is a
theorem of `L₂`. -/
theorem le_of_frames (L₁ L₂ : Logic.{v, v} Atom) [L₂.Canonical]
    (h : ∀ (World : Type v) (W : Universe World) (R : Relation World),
      L₂.frames World W R → L₁.frames World W R)
    {φ : Formula Atom} (hφ : ⊢[L₁.ax] φ) : ⊢[L₂.ax] φ :=
  L₂.complete fun W R V w hR hw => L₁.valid hφ W R V w (h _ W R hR) hw

/-- Two logics with the same frames have the same theorems.  Both of them
must be canonical. -/
theorem iff_of_frames (L₁ L₂ : Logic.{v, v} Atom)
    [L₁.Canonical] [L₂.Canonical]
    (h : ∀ (World : Type v) (W : Universe World) (R : Relation World),
      L₁.frames World W R ↔ L₂.frames World W R)
    {φ : Formula Atom} : (⊢[L₁.ax] φ) ↔ (⊢[L₂.ax] φ) :=
  ⟨le_of_frames L₁ L₂ (fun World W R hR => (h World W R).mpr hR),
   le_of_frames L₂ L₁ (fun World W R hR => (h World W R).mp hR)⟩

/-! ## The nine bundles of the modal cube -/

/-- K: all frames. -/
def K : Logic.{u, v} Atom := ⟨Calculus.K, fun _ _ _ => True, fun _ => K_sound.toFrames⟩
/-- KT: reflexive frames. -/
def KT : Logic.{u, v} Atom := ⟨Calculus.KT, fun _ _ R => Reflexive R, fun _ => KT_sound⟩
/-- KB: symmetric frames. -/
def KB : Logic.{u, v} Atom := ⟨Calculus.KB, fun _ _ R => Symmetric R, fun _ => KB_sound⟩
/-- K4: transitive frames. -/
def K4 : Logic.{u, v} Atom := ⟨Calculus.K4, fun _ _ R => Transitive R, fun _ => K4_sound⟩
/-- KTB: reflexive symmetric frames. -/
def KTB : Logic.{u, v} Atom :=
  ⟨Calculus.KTB, fun _ _ R => Reflexive R ∧ Symmetric R, fun _ => KTB_sound⟩
/-- KB4: symmetric transitive frames. -/
def KB4 : Logic.{u, v} Atom :=
  ⟨Calculus.KB4, fun _ _ R => Symmetric R ∧ Transitive R, fun _ => KB4_sound⟩
/-- S4: reflexive transitive frames. -/
def S4 : Logic.{u, v} Atom :=
  ⟨Calculus.S4, fun _ _ R => Reflexive R ∧ Transitive R, fun _ => S4_sound⟩
/-- S5 (T and 5): equivalence frames. -/
def S5 : Logic.{u, v} Atom := ⟨Calculus.S5, fun _ _ R => EquivalenceFrame R, fun _ => S5_sound⟩
/-- KTB4, the second presentation of S5: equivalence frames. -/
def KTB4 : Logic.{u, v} Atom :=
  ⟨Calculus.KTB4, fun _ _ R => EquivalenceFrame R, fun _ => KTB4_sound⟩

section Instances

instance : (K (Atom := Atom)).Canonical := ⟨fun _ => True.intro⟩
instance : (KT (Atom := Atom)).Canonical := ⟨canon_KT⟩
instance : (KB (Atom := Atom)).Canonical := ⟨canon_KB⟩
instance : (K4 (Atom := Atom)).Canonical := ⟨canon_K4⟩
instance : (KTB (Atom := Atom)).Canonical := ⟨canon_KTB⟩
instance : (KB4 (Atom := Atom)).Canonical := ⟨canon_KB4⟩
instance : (S4 (Atom := Atom)).Canonical := ⟨canon_S4⟩
instance : (S5 (Atom := Atom)).Canonical := ⟨canon_S5⟩
instance : (KTB4 (Atom := Atom)).Canonical := ⟨canon_KTB4⟩

end Instances

/-! ## The per-logic theorems keep their statements

The named per-logic theorems -- `K_complete` to `KTB4_complete`, then `K_iff`
to `KTB4_iff`, then `KT_strong_complete` and the rest -- are the ones of
`PML.Completeness` and `PML.Transfer`, with the statements they had before
this module existed.  From `PML.Transfer` on, each is one application of a
generic theorem above to the bundle and the `Canonical` instance of the logic
concerned, which is what one generic proof for all nine means. -/

end Logic

end PML.Deep
