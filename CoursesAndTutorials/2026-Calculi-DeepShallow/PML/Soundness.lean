-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Calculus
import PML.Faithfulness

/-!
# Soundness of the deep Hilbert calculi

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_soundness.thy`.

This module relates the proof calculi of `PML.Calculus` to the Kripke
semantics of `PML.Deep`.

The central notion is *global truth* in a bounded model: a formula is globally
true when it holds at every admitted world.  Necessitation preserves global
truth but not truth at a single world, which is why the soundness induction is
carried out for global truth and why hypotheses are read as global
assumptions.

The main theorem, `soundness_on`, is parametric in a class `C` of bounded
frames and in a proof that every chosen schema instance is valid on `C`.  The
version for a class of relations, `soundness`, is its special case; the
distinction is needed because the box of the embeddings quantifies over the
admitted worlds only, so that a condition on the relation alone does not
suffice for the schema D.  The remaining results instantiate the theorem to
the logics of the modal cube.  The schema cases reuse the frame conditions of
`PML.Semantics`; the correspondence theorems of the test suite show that these
conditions are also necessary.

**Reading the proofs.**  The world type and the atom type are independent
parameters, `{World : Type u}` and `{Atom : Type v}`.  The soundness induction
is `induction h with` over the eight constructors: the three propositional
axioms fall to `modal_grind`, a `grind` wrapper carrying the embedding
definitions, while `k` and `nec` are terms over the admitted successors.  A
frame condition is used by applying it, `htrans hwv hvu`, so there is no
simplifier set to keep it out of, as there is in the parallel theory; and a
schema proof opens by splitting the schema's existential, `rintro χ ⟨φ, rfl⟩`.  The three
implications between frame conditions are λ-terms.
-/

namespace PML.Deep.Soundness

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-! ## Global truth and validity on a frame class -/

/-- Global truth of a formula in one bounded model. -/
def GlobalTrue (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (φ : Formula Atom) : Prop :=
  ∀ w, W w → eval W R V w φ

/-- Validity of a formula on every model whose accessibility relation lies in
the frame class `C`. -/
def ValidOnClass (World : Type u) (C : Relation World → Prop)
    (φ : Formula Atom) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), C R → W w → eval W R V w φ

/-- Validity on all frames is validity on the trivial class. -/
theorem valid_iff_validOnClass_true (φ : Formula Atom) :
    Valid World φ ↔ ValidOnClass World (fun _ => True) φ := by
  constructor
  · intro h W R V w _ hw
    exact h W R V w hw
  · intro h W R V w hw
    exact h W R V w True.intro hw

/-- A schema set is sound for a frame class when each of its instances is
valid on that class. -/
def SchemaSound (World : Type u) (C : Relation World → Prop)
    (Ax : Schema Atom) : Prop :=
  ∀ χ, Ax χ → ValidOnClass World C χ

theorem SchemaSound.union {C : Relation World → Prop} {S₁ S₂ : Schema Atom}
    (h₁ : SchemaSound World C S₁) (h₂ : SchemaSound World C S₂) :
    SchemaSound World C (S₁ ∪ S₂) := by
  intro χ hχ
  cases hχ with
  | inl h => exact h₁ χ h
  | inr h => exact h₂ χ h

theorem SchemaSound.none (C : Relation World → Prop) :
    SchemaSound World C (Schema.none (Atom := Atom)) :=
  fun _ h => False.elim h

/-- Soundness may be transferred along inclusions of frame classes. -/
theorem SchemaSound.mono {C C' : Relation World → Prop}
    (hC : ∀ R, C' R → C R) {Ax : Schema Atom}
    (h : SchemaSound World C Ax) : SchemaSound World C' Ax :=
  fun χ hχ W R V w hR hw => h χ hχ W R V w (hC R hR) hw

/-! ## Classes of bounded frames

The classes above constrain the accessibility relation only.  Under the
bounded quantification of the embeddings, where `□` ranges over the admitted
worlds `W`, this is not enough for the schema D: a world may have
`R`-successors none of which is admitted, and then `□φ → ◇φ` fails even on a
serial relation.  The following generalization lets a class constrain the
universe and the relation together.  `ValidOnClass` is the special case of a
class that ignores the universe. -/

/-- A class of bounded frames `(W, R)`. -/
abbrev FrameClass (World : Type u) := Universe World → Relation World → Prop

/-- Validity on every model whose bounded frame lies in `C`. -/
def ValidOnFrames (World : Type u) (C : FrameClass World) (φ : Formula Atom) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), C W R → W w → eval W R V w φ

/-- A relation class is a frame class that ignores the universe. -/
theorem validOnClass_iff_validOnFrames (C : Relation World → Prop) (φ : Formula Atom) :
    ValidOnClass World C φ ↔ ValidOnFrames World (fun _ R => C R) φ :=
  Iff.rfl

/-- A schema set is sound for a class of bounded frames when each of its
instances is valid on that class. -/
def SchemaSoundOn (World : Type u) (C : FrameClass World) (Ax : Schema Atom) : Prop :=
  ∀ χ, Ax χ → ValidOnFrames World C χ

theorem SchemaSoundOn.union {C : FrameClass World} {S₁ S₂ : Schema Atom}
    (h₁ : SchemaSoundOn World C S₁) (h₂ : SchemaSoundOn World C S₂) :
    SchemaSoundOn World C (S₁ ∪ S₂) := by
  intro χ hχ
  cases hχ with
  | inl h => exact h₁ χ h
  | inr h => exact h₂ χ h

theorem SchemaSoundOn.mono {C C' : FrameClass World}
    (hC : ∀ W R, C' W R → C W R) {Ax : Schema Atom}
    (h : SchemaSoundOn World C Ax) : SchemaSoundOn World C' Ax :=
  fun χ hχ W R V w hR hw => h χ hχ W R V w (hC W R hR) hw

/-- Soundness for a relation class is soundness for the corresponding class
of bounded frames. -/
theorem SchemaSound.toFrames {C : Relation World → Prop} {Ax : Schema Atom}
    (h : SchemaSound World C Ax) : SchemaSoundOn World (fun _ R => C R) Ax :=
  h

/-! ## The main soundness theorem -/

/-- Soundness for global consequence over a class of bounded frames: if every
chosen schema is valid on the class, then every derivation from global
hypotheses `Γ` yields a formula that is globally true in each model over the
class in which all members of `Γ` are globally true.  The version for a class
of relations, `soundness`, is the special case of a class that ignores the
universe. -/
theorem soundness_on {C : FrameClass World} {Ax : Schema Atom}
    (hAx : SchemaSoundOn World C Ax) {Γ : Hyps Atom} {φ : Formula Atom}
    (h : Γ ⊢[Ax] φ) :
    ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World),
      C W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ := by
  intro W R V hR hΓ
  induction h with
  | hyp hγ => exact hΓ _ hγ
  | ax hχ => exact fun w hw => hAx _ hχ W R V w hR hw
  | h1 φ ψ => intro w _; modal_grind
  | h2 φ ψ γ => intro w _; modal_grind
  | h3 φ ψ => intro w _; modal_grind
  | k φ ψ =>
      intro w _ hboxImp hboxφ v hv hwv
      exact hboxImp v hv hwv (hboxφ v hv hwv)
  | mp _ _ ih₁ ih₂ => exact fun w hw => ih₁ w hw (ih₂ w hw)
  | nec _ ih => exact fun w _ v hv _ => ih v hv

/-- Soundness for theorems: a formula derivable without hypotheses is valid on
the frame class. -/
theorem soundness_theorem_on {C : FrameClass World} {Ax : Schema Atom}
    (hAx : SchemaSoundOn World C Ax) {φ : Formula Atom} (h : ⊢[Ax] φ) :
    ValidOnFrames World C φ := by
  intro W R V w hR hw
  exact soundness_on hAx h W R V hR (fun _ hγ => False.elim hγ) w hw

/-- Contrapositive form: a formula that fails somewhere on the frame class is
not derivable. -/
theorem not_deriv_of_counterexample_on {C : FrameClass World}
    {Ax : Schema Atom} (hAx : SchemaSoundOn World C Ax) {φ : Formula Atom}
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (hR : C W R) (hw : W w) (hfail : ¬ eval W R V w φ) :
    ¬ (⊢[Ax] φ) :=
  fun h => hfail (soundness_theorem_on hAx h W R V w hR hw)

/-- Soundness for global consequence over a class of relations. -/
theorem soundness {C : Relation World → Prop} {Ax : Schema Atom}
    (hAx : SchemaSound World C Ax) {Γ : Hyps Atom} {φ : Formula Atom}
    (h : Γ ⊢[Ax] φ) :
    ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World),
      C R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ :=
  soundness_on hAx.toFrames h

/-- Soundness for theorems: a formula derivable without hypotheses is valid on
the class of relations. -/
theorem soundness_theorem {C : Relation World → Prop} {Ax : Schema Atom}
    (hAx : SchemaSound World C Ax) {φ : Formula Atom} (h : ⊢[Ax] φ) :
    ValidOnClass World C φ := by
  intro W R V w hR hw
  exact soundness hAx h W R V hR (fun _ hγ => False.elim hγ) w hw

/-- Contrapositive form: a formula that fails on a frame of the class is not
derivable. -/
theorem not_deriv_of_counterexample {C : Relation World → Prop}
    {Ax : Schema Atom} (hAx : SchemaSound World C Ax) {φ : Formula Atom}
    (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) (hR : C R) (hw : W w) (hfail : ¬ eval W R V w φ) :
    ¬ (⊢[Ax] φ) :=
  fun h => hfail (soundness_theorem hAx h W R V w hR hw)

/-! ## Soundness of the individual schemata -/

/-- T is valid on reflexive frames. -/
theorem T_sound : SchemaSound World Reflexive (Schema.T (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w hrefl hw hbox
  exact hbox w hw (hrefl w)

/-- B is valid on symmetric frames. -/
theorem B_sound : SchemaSound World Symmetric (Schema.B (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w hsym hw hφ v hv hwv
  simp only [diamond, eval]
  intro hneg
  exact hneg w hw (hsym hwv) hφ

/-- 4 is valid on transitive frames. -/
theorem Four_sound :
    SchemaSound World Transitive (Schema.Four (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w htrans hw hbox v hv hwv u hu hvu
  exact hbox u hu (htrans hwv hvu)

/-- 5 is valid on Euclidean frames. -/
theorem Five_sound :
    SchemaSound World Euclidean (Schema.Five (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w heucl hw hdia v hv hwv
  simp only [diamond, eval] at hdia ⊢
  intro hbox
  apply hdia
  intro u hu hwu hφu
  exact hbox u hu (heucl hwv hwu) hφu

/-! ## Frame classes of the modal cube -/

/-- Reflexive, symmetric, and transitive frames (the S5 frames). -/
def EquivalenceFrame (R : Relation World) : Prop :=
  Reflexive R ∧ Symmetric R ∧ Transitive R

/-- Symmetric transitive frames are Euclidean. -/
theorem euclidean_of_symmetric_transitive {R : Relation World}
    (hsym : Symmetric R) (htrans : Transitive R) : Euclidean R :=
  fun _ _ _ hxy hxz => htrans (hsym hxy) hxz

/-- Reflexive Euclidean frames are symmetric. -/
theorem symmetric_of_reflexive_euclidean {R : Relation World}
    (hrefl : Reflexive R) (heucl : Euclidean R) : Symmetric R :=
  fun x _ hxy => heucl hxy (hrefl x)

/-- Reflexive Euclidean frames are transitive. -/
theorem transitive_of_reflexive_euclidean {R : Relation World}
    (hrefl : Reflexive R) (heucl : Euclidean R) : Transitive R :=
  fun _ _ _ hxy hyz => heucl (symmetric_of_reflexive_euclidean hrefl heucl hxy) hyz

/-- The S5 frames are exactly the reflexive Euclidean frames. -/
theorem equivalenceFrame_iff_reflexive_euclidean (R : Relation World) :
    EquivalenceFrame R ↔ (Reflexive R ∧ Euclidean R) := by
  constructor
  · rintro ⟨hrefl, hsym, htrans⟩
    exact ⟨hrefl, euclidean_of_symmetric_transitive hsym htrans⟩
  · rintro ⟨hrefl, heucl⟩
    exact ⟨hrefl, symmetric_of_reflexive_euclidean hrefl heucl,
      transitive_of_reflexive_euclidean hrefl heucl⟩

/-! ## Soundness of the logics -/

theorem K_sound : SchemaSound World (fun _ => True) (K (Atom := Atom)) :=
  SchemaSound.none _

theorem KT_sound : SchemaSound World Reflexive (KT (Atom := Atom)) := T_sound

theorem KB_sound : SchemaSound World Symmetric (KB (Atom := Atom)) := B_sound

theorem K4_sound : SchemaSound World Transitive (K4 (Atom := Atom)) := Four_sound

theorem KTB_sound :
    SchemaSound World (fun R => Reflexive R ∧ Symmetric R) (KTB (Atom := Atom)) :=
  SchemaSound.union (T_sound.mono fun _ h => h.1) (B_sound.mono fun _ h => h.2)

theorem KB4_sound :
    SchemaSound World (fun R => Symmetric R ∧ Transitive R) (KB4 (Atom := Atom)) :=
  SchemaSound.union (B_sound.mono fun _ h => h.1) (Four_sound.mono fun _ h => h.2)

theorem S4_sound :
    SchemaSound World (fun R => Reflexive R ∧ Transitive R) (S4 (Atom := Atom)) :=
  SchemaSound.union (T_sound.mono fun _ h => h.1) (Four_sound.mono fun _ h => h.2)

theorem S5_sound :
    SchemaSound World EquivalenceFrame (S5 (Atom := Atom)) :=
  SchemaSound.union (T_sound.mono fun _ h => h.1)
    (Five_sound.mono fun _ h => euclidean_of_symmetric_transitive h.2.1 h.2.2)

/-- The alternative presentation of S5 is sound for the same frame class. -/
theorem KTB4_sound :
    SchemaSound World EquivalenceFrame (KTB4 (Atom := Atom)) :=
  SchemaSound.union
    (SchemaSound.union (T_sound.mono fun _ h => h.1) (B_sound.mono fun _ h => h.2.1))
    (Four_sound.mono fun _ h => h.2.2)

/-! ## Theorem-level corollaries -/

theorem K_valid {φ : Formula Atom} (h : ⊢[K] φ) : Valid World φ :=
  (valid_iff_validOnClass_true φ).mpr (soundness_theorem K_sound h)

theorem KT_valid {φ : Formula Atom} (h : ⊢[KT] φ) :
    ValidOnClass World Reflexive φ :=
  soundness_theorem KT_sound h

theorem KB_valid {φ : Formula Atom} (h : ⊢[KB] φ) :
    ValidOnClass World Symmetric φ :=
  soundness_theorem KB_sound h

theorem K4_valid {φ : Formula Atom} (h : ⊢[K4] φ) :
    ValidOnClass World Transitive φ :=
  soundness_theorem K4_sound h

theorem KTB_valid {φ : Formula Atom} (h : ⊢[KTB] φ) :
    ValidOnClass World (fun R => Reflexive R ∧ Symmetric R) φ :=
  soundness_theorem KTB_sound h

theorem KB4_valid {φ : Formula Atom} (h : ⊢[KB4] φ) :
    ValidOnClass World (fun R => Symmetric R ∧ Transitive R) φ :=
  soundness_theorem KB4_sound h

theorem S4_valid {φ : Formula Atom} (h : ⊢[S4] φ) :
    ValidOnClass World (fun R => Reflexive R ∧ Transitive R) φ :=
  soundness_theorem S4_sound h

theorem S5_valid {φ : Formula Atom} (h : ⊢[S5] φ) :
    ValidOnClass World EquivalenceFrame φ :=
  soundness_theorem S5_sound h

theorem KTB4_valid {φ : Formula Atom} (h : ⊢[KTB4] φ) :
    ValidOnClass World EquivalenceFrame φ :=
  soundness_theorem KTB4_sound h

end PML.Deep.Soundness
