-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Logic

/-!
# Transfer between the calculi and the shallow embeddings

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_transfer.thy`.

Through the faithfulness theorems, derivability in a deep calculus yields
validity of the translated formula in both shallow embeddings (soundness),
and, combined with completeness, every logic of the cube is sound and complete
with respect to validity of the translated formulas in the maximal and in the
minimal shallow embedding.  The deep calculi, the deep semantics and the two
shallow embeddings are thereby connected in both directions.

**Constants against parameters.**  These results are about the embeddings of
`PML.MaximalShallow` and `PML.MinimalShallow`, whose universe, accessibility
relation, valuation and world type are all parameters.  The minimal shallow
embedding of the AFP entry declares `R` and `V` as HOL constants and fixes
the world type to the `typedecl` `𝗐`.  A completeness statement about those
embeddings is a well-formed term, but it is not provable: `𝗐` carries no
cardinality assumption, so nothing rules out a one-world interpretation of
it, at which `◇φ ⊃ □φ` is valid while its deep original is not derivable.
The class-based form cannot be *stated* at all, since `BoxM` is defined
*from* the constant `R` and no quantifier of a statement reaches inside that
definition: a `∀ R, Reflexive R → …` in front of it would bind a different
`R` from the one the box uses.  That is why the Isabelle development restates
both shallow embeddings polymorphically, and why the Lean side has nothing to
restate.

**What is proved where.**  The soundness half uses the per-logic corollaries
`K_valid` and `S5_valid` of `PML.Soundness` and holds at an arbitrary world
type.  The four generic equivalences are proved from `soundness_theorem` or
`soundness_theorem_on` and one of `completeness_of_class`,
`completeness_of_frames` and `completeness_full_of_class`; they are tactic
proofs, each a `constructor` and then an `intro` and an `exact` per direction,
with `iff_minValid_of_frames` naming its class argument explicitly, and so are
`K_minValid` and `S5_minValid`, which pass through the faithfulness theorems of
`PML.Faithfulness`.  The per-logic equivalences `K_iff_maxValid` to
`KTB4_iff_minValid` are one application each of `Logic.X.iff_maxValid` or `Logic.X.iff_minValid`
to the bundle of the logic concerned; `K_iff_maxValid` needs a `.trans` on top, the class
of `K` being
`fun _ _ _ => True` and its statement dropping that premise as vacuous.

**Names.**  Those the Isabelle theory takes over.  The module introduces no
namespace of its own but reopens `PML.Deep.Soundness` and
`PML.Deep.Completeness`, which are the two subsections of that theory, so the
results join `K_valid` and `K_iff` where a reader looks for them.
-/

namespace PML.Deep.Soundness

universe u v

open PML
open PML.Deep
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-! ## Soundness at every world type

Through the faithfulness theorems, derivability in a deep calculus yields
validity of the translated formula in both shallow embeddings, at every world
type. -/

/-- Theorems of K are valid in the maximal shallow embedding. -/
theorem K_maxValid {φ : Formula Atom} (h : ⊢[K] φ) :
    MaximalShallow.Valid (Translation.toMax World φ) :=
  (PML.Faithfulness.deepValid_iff_maxValid φ).mp (K_valid h)

/-- Theorems of K are valid in the minimal shallow embedding for every fixed
relation and valuation. -/
theorem K_minValid {φ : Formula Atom} (h : ⊢[K] φ)
    (R : Relation World) (V : Valuation Atom World) :
    MinimalShallow.Valid (Translation.toMin R V φ) := by
  have hfull : ValidFull World φ := fun R V w =>
    K_valid h (fullUniverse World) R V w True.intro
  exact (PML.Faithfulness.deepFullValid_iff_minValidAllModels φ).mp hfull R V

/-- Theorems of S5 are valid in the minimal shallow embedding over every fixed
equivalence relation. -/
theorem S5_minValid {φ : Formula Atom} (h : ⊢[S5] φ)
    (R : Relation World) (hR : EquivalenceFrame R) (V : Valuation Atom World) :
    MinimalShallow.Valid (Translation.toMin R V φ) := by
  intro w
  exact (PML.Faithfulness.deep_min_pointwise R V φ w).mp
    (S5_valid h (fullUniverse World) R V w hR True.intro)

end PML.Deep.Soundness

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

/-! ## Completeness with respect to the shallow embeddings -/

section Shallow

/-- A deep formula whose minimal-shallow translation is valid for every
relation and valuation over every world type is a theorem of K. -/
theorem K_of_minValid {φ : Formula Atom}
    (h : ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      MinimalShallow.Valid (Translation.toMin R V φ)) :
    ⊢[K] φ :=
  Logic.K.iff_minValid.mpr fun World R V _ => h World R V

end Shallow

/-! ## The generic soundness-and-completeness theorems

The four theorems below combine soundness and completeness into one
equivalence, for an arbitrary schema and an arbitrary class of relations or of
frames. -/

section ShallowSoundComplete

/-! ### Classes of bounded frames

For the logics containing D (`PML.Cube`) the maximal shallow embedding, which
carries the universe, is characterized by a class of bounded frames; the
minimal shallow embedding, which has the full universe, by its restriction to
the full universe. -/

/-- Generic form for classes of bounded frames, maximal shallow embedding. -/
theorem iff_maxValid_of_frames {Ax : Schema Atom}
    {Cls : ∀ World : Type v, FrameClass World}
    (hs : ∀ World : Type v, SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom} :
    (⊢[Ax] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      Cls World W R → W w → Translation.toMax World φ W R V w := by
  constructor
  · intro h World W R V w hR hw
    exact (PML.Faithfulness.deep_max_pointwise φ W R V w).mp
      (soundness_theorem_on (hs World) h W R V w hR hw)
  · intro h
    exact completeness_of_frames hc (fun W R V w hR hw =>
      (PML.Faithfulness.deep_max_pointwise φ W R V w).mpr (h _ W R V w hR hw))

/-- Generic form for classes of bounded frames, minimal shallow embedding:
only the full-universe part of the class matters. -/
theorem iff_minValid_of_frames {Ax : Schema Atom}
    {Cls : ∀ World : Type v, FrameClass World}
    (hs : ∀ World : Type v, SchemaSoundOn World (Cls World) Ax)
    (hc : Cls (Canon Ax) (fullUniverse _) (canonR (Consistent Ax))) {φ : Formula Atom} :
    (⊢[Ax] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Cls World (fullUniverse World) R → MinimalShallow.Valid (Translation.toMin R V φ) := by
  constructor
  · intro h World R V hR w
    exact (PML.Faithfulness.deep_min_pointwise R V φ w).mp
      (soundness_theorem_on (hs World) h (fullUniverse World) R V w hR True.intro)
  · intro h
    exact completeness_full_of_class (Cls := fun R => Cls (Canon Ax) (fullUniverse _) R) hc
      (fun R V w hR => (PML.Faithfulness.deep_min_pointwise R V φ w).mpr (h _ R V hR w))

/-- Generic form, maximal shallow embedding: derivability in `Ax` is equivalent
to validity of the maximal-shallow translation on every model over the class
`Cls`, provided `Ax` is sound for `Cls` and the canonical relation lies in
`Cls`. -/
theorem iff_maxValid_of_class {Ax : Schema Atom}
    {Cls : ∀ World : Type v, Relation World → Prop}
    (hs : ∀ World : Type v, SchemaSound World (Cls World) Ax)
    (hc : Cls (Canon Ax) (canonR (Consistent Ax))) {φ : Formula Atom} :
    (⊢[Ax] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      Cls World R → W w → Translation.toMax World φ W R V w :=
  iff_maxValid_of_frames (Cls := fun World _ R => Cls World R) hs hc

/-- Generic form, minimal shallow embedding: derivability in `Ax` is equivalent
to validity of the minimal-shallow translation for every relation in the class
and every valuation, over every world type. -/
theorem iff_minValid_of_class {Ax : Schema Atom}
    {Cls : ∀ World : Type v, Relation World → Prop}
    (hs : ∀ World : Type v, SchemaSound World (Cls World) Ax)
    (hc : Cls (Canon Ax) (canonR (Consistent Ax))) {φ : Formula Atom} :
    (⊢[Ax] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Cls World R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  iff_minValid_of_frames (Cls := fun World _ R => Cls World R) hs hc


/-! ## The nine logics of the cube -/

/-!
Each of the following is one application of `Logic.iff_maxValid` or
`Logic.iff_minValid` to the bundle of the logic concerned, over every world
type.
-/

theorem K_iff_maxValid {φ : Formula Atom} :
    (⊢[K] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World), W w → Translation.toMax World φ W R V w :=
  Logic.K.iff_maxValid.trans
    ⟨fun h World W R V w hw => h World W R V w True.intro hw,
     fun h World W R V w _ hw => h World W R V w hw⟩

theorem KT_iff_maxValid {φ : Formula Atom} :
    (⊢[KT] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      Reflexive R → W w → Translation.toMax World φ W R V w :=
  Logic.KT.iff_maxValid

theorem KT_iff_minValid {φ : Formula Atom} :
    (⊢[KT] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Reflexive R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KT.iff_minValid

theorem KB_iff_maxValid {φ : Formula Atom} :
    (⊢[KB] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      Symmetric R → W w → Translation.toMax World φ W R V w :=
  Logic.KB.iff_maxValid

theorem KB_iff_minValid {φ : Formula Atom} :
    (⊢[KB] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Symmetric R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KB.iff_minValid

theorem K4_iff_maxValid {φ : Formula Atom} :
    (⊢[K4] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      Transitive R → W w → Translation.toMax World φ W R V w :=
  Logic.K4.iff_maxValid

theorem K4_iff_minValid {φ : Formula Atom} :
    (⊢[K4] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Transitive R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.K4.iff_minValid

theorem KTB_iff_maxValid {φ : Formula Atom} :
    (⊢[KTB] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Reflexive R ∧ Symmetric R) → W w → Translation.toMax World φ W R V w :=
  Logic.KTB.iff_maxValid

theorem KTB_iff_minValid {φ : Formula Atom} :
    (⊢[KTB] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Reflexive R ∧ Symmetric R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KTB.iff_minValid

theorem KB4_iff_maxValid {φ : Formula Atom} :
    (⊢[KB4] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Symmetric R ∧ Transitive R) → W w → Translation.toMax World φ W R V w :=
  Logic.KB4.iff_maxValid

theorem KB4_iff_minValid {φ : Formula Atom} :
    (⊢[KB4] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Symmetric R ∧ Transitive R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KB4.iff_minValid

theorem S4_iff_maxValid {φ : Formula Atom} :
    (⊢[S4] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Reflexive R ∧ Transitive R) → W w → Translation.toMax World φ W R V w :=
  Logic.S4.iff_maxValid

theorem S5_iff_maxValid {φ : Formula Atom} :
    (⊢[S5] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      EquivalenceFrame R → W w → Translation.toMax World φ W R V w :=
  Logic.S5.iff_maxValid

theorem S4_iff_minValid {φ : Formula Atom} :
    (⊢[S4] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Reflexive R ∧ Transitive R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.S4.iff_minValid

theorem S5_iff_minValid {φ : Formula Atom} :
    (⊢[S5] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      EquivalenceFrame R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.S5.iff_minValid

theorem KTB4_iff_maxValid {φ : Formula Atom} :
    (⊢[KTB4] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      EquivalenceFrame R → W w → Translation.toMax World φ W R V w :=
  Logic.KTB4.iff_maxValid

theorem KTB4_iff_minValid {φ : Formula Atom} :
    (⊢[KTB4] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      EquivalenceFrame R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KTB4.iff_minValid

end ShallowSoundComplete

end PML.Deep.Completeness
