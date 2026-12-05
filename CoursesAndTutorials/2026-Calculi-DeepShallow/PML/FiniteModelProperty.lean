-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Filtration

/-!
# The finite model property

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_finite_model_property.thy`.

A formula that is not a theorem fails in a finite model with at most `2 ^ n`
worlds, `n` the number of its distinct subformulas, whose relation has the
frame property of the logic.  The proof filters the refuting model given by
completeness through the subformulas of the formula (`PML.Filtration`).  That
list is duplicate-free (`PML.Deep.Formula.nodup_subformulas`), so `n` is the
cardinality of the set of subformulas, as in the Isabelle/HOL development.
Conversely every theorem holds on those finite frames by soundness, so each
logic is characterised by its finite frames (`X_iff_finite`).

The results are proved once (`fmp_of_filtration_gen`,
`iff_finite_of_filtration_gen`) for every logic bundle with a `Canonical`
instance (`PML.Logic`) whose point-generated frames have a filtration with a
given property, and instantiated for all seventeen presentations.  The three
textbook filtrations — the smallest filtration for K, KT, KB, KTB, KD, KDB,
Lemmon's for K4, S4, KD4, and the equivalence filtration for S5 and KTB4 —
enter this one route through `filtrableGen_of_filtrable`, every frame class
being closed under generated subframes; the smallest filtration of the
generated subframe serves K5, KD5, K45, KD45 and KB4 with KB5 directly.

**The world type is quantified.**  `FiniteCountermodel P φ` opens with
`∃ World : Type v`, an ordinary existential over a type; the witness
`fmp_of_filtration_gen` supplies is `FWorld (gen W R w) R V (subformulas φ)`,
which lies in `Type v` as a subtype of a predicate type over the atoms.  `Filtrable`
quantifies `∀ World : Type v` inside the predicate, so one proof of it serves
every world type.  HOL has no
quantification over types: the Isabelle counterparts are stated at the world
type of formula predicates, where the filtered worlds live, and are schematic
in a world type variable.  One consequence is visible in the statements.
Because `Filtrable` takes the logic bundle, `ax` field and all,
`filtrable_S5` and `filtrable_KTB4` are two propositions although S5 and KTB4
have the same frames; over there they are one statement, and the second is
proved by the first.

**A finite model is a type with an enumerating list.**  `FiniteCountermodel`
carries an `L : List World` with `∀ x, x ∈ L` and
`L.length ≤ 2 ^ (subformulas φ).length`; `ValidOnFinite` quantifies over the
same data.  There is no `Fintype` and no cardinality, those belonging to
Mathlib, so the arithmetic is `Nat`; the Isabelle theory could count with
`card` and bounds a list length instead.  Where the worlds are collected does
differ: a model is bounded over there, so `∀ x, x ∈ L` becomes a condition on
the admitted worlds, while the models here have `fullUniverse World` and the
quantifier runs over the type.

**The atom type.**  Every theorem is schematic in the atom type on both sides.
`fmp_of_filtration_gen` uses `L.iff` in the `mpr` direction; the Isabelle generic
theorems take weak completeness for the source class as a hypothesis, which the
instantiations discharge with `K_complete` to `KTB4_complete` and `K5_complete`
to `KB5_complete`.

**Reading the proofs.**  `fmp_of_filtration_gen` is a double
`Classical.byContradiction`, the outer one assuming that no finite countermodel
exists and the inner producing one at the point-generated subframe of an
arbitrary frame of the class.  Each `filtrable_X` is one anonymous-constructor
term whose five leading underscores are the parameters the proof does not name,
and each `X_fmp` hands it to `filtrableGen_of_filtrable` together with the
closure of the frame class under generated subframes, `serialOn_gen` where the
class mentions the universe and the identity otherwise.  The soundness
direction of `iff_finite_of_filtration_gen` is the `valid` field of the logic
bundle, which for the three serial logics must first move between
`SerialOn (fullUniverse _)` and `Serial` by `serialOn_full_iff` of `PML.Cube` —
the only respect in which the `_iff_finite` theorems of the serial logics
differ from the others.  By the audit in `Check.lean`, `fmp_of_filtration_gen`
and the `X_fmp` depend on `propext`, `Classical.choice` and `Quot.sound`, the
choice entering with the Lindenbaum construction.

**Names.**  The generic part is in the namespace `PML.Deep.FiniteModelProperty`
and the seventeen instantiations in `PML.Deep.Completeness`, so that `K_fmp` and
`K_iff_finite` stand beside `K_iff` and the other completeness theorems;
Isabelle has one flat theory and adds the suffix `P` to `FiniteCountermodelP`
and `ValidOnFiniteP`, the theorem names being shared verbatim.  Four
declarations there have no counterpart here: `Filtrable_intro` and
`FiltrableD`, free here since `Filtrable` is a `def` applied directly, and
`ValidOnFiniteP_of_ValidOnFrames` and `iff_finite_of_fmp`, steps that the two
generic proofs inline.
-/

namespace PML.Deep.FiniteModelProperty

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.Filtration
open scoped PML.DeepModal

variable {Atom : Type v}

/-! ## Finite countermodels and validity on finite frames -/

/-- A finite countermodel to `φ` with at most `2 ^ n` worlds, `n` the number of
distinct subformulas of `φ`, whose relation has the property `P`.  The worlds
are enumerated by a list of length at most `2 ^ (subformulas φ).length`. -/
def FiniteCountermodel (P : ∀ World : Type v, Relation World → Prop) (φ : Formula Atom) : Prop :=
  ∃ (World : Type v) (L : List World) (R : Relation World) (V : Valuation Atom World) (w : World),
    (∀ x, x ∈ L) ∧ L.length ≤ 2 ^ (subformulas φ).length ∧ P World R ∧
      ¬ eval (fullUniverse World) R V w φ

/-- Validity on every model over a frame with at most `n` worlds whose relation
has the property `P`. -/
def ValidOnFinite (P : ∀ World : Type v, Relation World → Prop) (n : Nat) (φ : Formula Atom) :
    Prop :=
  ∀ (World : Type v) (L : List World), (∀ x, x ∈ L) → L.length ≤ n →
    ∀ (R : Relation World) (V : Valuation Atom World) (w : World),
      P World R → eval (fullUniverse World) R V w φ

/-! ## Frames that admit a filtration -/

/-- Every frame of the logic admits a filtration with the property `P`.  The
statement quantifies over the world type inside the predicate, so one instance
serves every world type. -/
def Filtrable (L : Logic.{v, v} Atom) (P : ∀ World : Type v, Relation World → Prop) :
    Prop :=
  ∀ (World : Type v) (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (S : List (Formula Atom)), SubClosed S → L.frames World W R →
      ∃ Rf : Relation (FWorld W R V S), IsFiltration W R V S Rf ∧ P _ Rf

/-! ## The three filtrations, for eleven presentations -/

/-- The smallest filtration serves the logics without 4: `K`, `KT`, `KB`,
`KTB`, `KD` and `KDB`, the frame property being carried over by
`smallest_reflexive`, `smallest_symmetric` and `smallest_serial`. -/
theorem filtrable_K : Filtrable (Logic.K (Atom := Atom)) (fun _ _ => True) :=
  fun _ _ _ _ _ hS _ => ⟨_, isFiltration_smallest hS.box, trivial⟩
theorem filtrable_KT : Filtrable (Logic.KT (Atom := Atom)) (fun _ R => Reflexive R) :=
  fun _ _ _ _ _ hS hC => ⟨_, isFiltration_smallest hS.box, smallest_reflexive hC⟩
theorem filtrable_KB : Filtrable (Logic.KB (Atom := Atom)) (fun _ R => Symmetric R) :=
  fun _ _ _ _ _ hS hC => ⟨_, isFiltration_smallest hS.box, smallest_symmetric hC⟩
theorem filtrable_KTB :
    Filtrable (Logic.KTB (Atom := Atom)) (fun _ R => Reflexive R ∧ Symmetric R) :=
  fun _ _ _ _ _ hS hC =>
    ⟨_, isFiltration_smallest hS.box, smallest_reflexive hC.1, smallest_symmetric hC.2⟩
theorem filtrable_KD : Filtrable (Logic.KD (Atom := Atom)) (fun _ R => Serial R) :=
  fun _ _ _ _ _ hS hC => ⟨_, isFiltration_smallest hS.box, smallest_serial hC⟩
theorem filtrable_KDB :
    Filtrable (Logic.KDB (Atom := Atom)) (fun _ R => Serial R ∧ Symmetric R) :=
  fun _ _ _ _ _ hS hC =>
    ⟨_, isFiltration_smallest hS.box, smallest_serial hC.1, smallest_symmetric hC.2⟩
/-- Lemmon's filtration serves the logics with 4, whose source relation is
transitive: `K4`, `S4` and `KD4`. For `K4` and `KD4` the relation itself has the
required properties, so no extension by the identity is needed. -/
theorem filtrable_K4 : Filtrable (Logic.K4 (Atom := Atom)) (fun _ R => Transitive R) :=
  fun _ _ _ _ _ hS hC => ⟨_, isFiltration_lemmon hS.box hC, lemmon_transitive⟩
theorem filtrable_S4 :
    Filtrable (Logic.S4 (Atom := Atom)) (fun _ R => Reflexive R ∧ Transitive R) :=
  fun _ _ _ _ _ hS hC =>
    ⟨_, isFiltration_lemmon hS.box hC.2, lemmon_reflexive hS.box hC.1, lemmon_transitive⟩
theorem filtrable_KD4 :
    Filtrable (Logic.KD4 (Atom := Atom)) (fun _ R => Serial R ∧ Transitive R) :=
  fun _ _ _ _ _ hS hC =>
    ⟨_, isFiltration_lemmon hS.box hC.2, lemmon_serial hS.box hC.2 hC.1, lemmon_transitive⟩
/-- The equivalence filtration serves the two presentations of S5, `S5` and
`KTB4`; the two statements differ only in the `ax` field of the logic. -/
theorem filtrable_S5 : Filtrable (Logic.S5 (Atom := Atom)) (fun _ R => EquivalenceFrame R) :=
  fun _ _ _ _ _ hS hC => ⟨_, isFiltration_eqv hS.box hC, eqv_equivalence⟩
theorem filtrable_KTB4 :
    Filtrable (Logic.KTB4 (Atom := Atom)) (fun _ R => EquivalenceFrame R) :=
  fun _ _ _ _ _ hS hC => ⟨_, isFiltration_eqv hS.box hC, eqv_equivalence⟩

/-! ## Frames whose point-generated subframes admit a filtration

For K5, KD5, K45, KD45 and KB4 no filtration of an arbitrary frame of the
class is given; instead the frame is first restricted to the worlds reachable
from the refuting world (`gen` of `PML.Filtration`), which preserves truth
there (`eval_gen`), and the smallest filtration of that generated frame has the
required properties.  `FiltrableGen` asks for a filtration of the generated
frame only, and `fmp_of_filtration_gen` filters that generated frame with the
restriction inserted. -/

/-- Every point-generated frame of the logic admits a filtration with the
property `P`. -/
def FiltrableGen (L : Logic.{v, v} Atom) (P : ∀ World : Type v, Relation World → Prop) :
    Prop :=
  ∀ (World : Type v) (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (S : List (Formula Atom)) (r : World), SubClosed S → L.frames World W R → W r →
      ∃ Rf : Relation (FWorld (gen W R r) R V S), IsFiltration (gen W R r) R V S Rf ∧ P _ Rf

/-- A filtration of every frame of the logic is in particular one of its
point-generated subframes, provided the frame class is closed under that
restriction, as every class of this development is: the three textbook
filtrations are instances of the generated route. -/
theorem filtrableGen_of_filtrable (L : Logic.{v, v} Atom)
    {P : ∀ World : Type v, Relation World → Prop}
    (hgen : ∀ (World : Type v) (W : Universe World) (R : Relation World) (r : World),
      W r → L.frames World W R → L.frames World (gen W R r) R)
    (h : Filtrable L P) : FiltrableGen L P :=
  fun World W R V S r hS hC hr => h World (gen W R r) R V S hS (hgen World W R r hr hC)

theorem fmp_of_filtration_gen (L : Logic.{v, v} Atom) [L.Canonical]
    {P : ∀ World : Type v, Relation World → Prop} (hfilt : FiltrableGen L P)
    {φ : Formula Atom} (h : ¬ (⊢[L.ax] φ)) : FiniteCountermodel P φ := by
  apply Classical.byContradiction
  intro hno
  apply h
  refine L.iff.mpr fun World W R V w hC hw => Classical.byContradiction fun hφ => hno ?_
  have hgw : gen W R w w := gen_root hw
  have hφ' : ¬ eval (gen W R w) R V w φ := fun h' => hφ ((eval_gen φ hgw).mp h')
  obtain ⟨Rf, hf, hP⟩ := hfilt World W R V (subformulas φ) w (subClosed_subformulas φ) hC hw
  obtain ⟨Lst, hL, hlen⟩ :=
    fworld_finite (W := gen W R w) (R := R) (V := V) (S := subformulas φ)
  exact ⟨_, Lst, Rf, fV _ R V _, fw _ R V _ w hgw, hL, hlen, hP, fun h' =>
    hφ' ((eval_fw (subClosed_subformulas φ) hf (mem_subformulas_self φ) w hgw).mp h')⟩

theorem iff_finite_of_filtration_gen (L : Logic.{v, v} Atom) [L.Canonical]
    {P : ∀ World : Type v, Relation World → Prop} (hfilt : FiltrableGen L P)
    (hP : ∀ (World : Type v) (R : Relation World),
      P World R → L.frames World (fullUniverse World) R)
    {φ : Formula Atom} :
    (⊢[L.ax] φ) ↔ ValidOnFinite P (2 ^ (subformulas φ).length) φ :=
  ⟨fun h World _ _ _ R V w hR => L.valid h (fullUniverse World) R V w (hP World R hR) True.intro,
   fun h => Classical.byContradiction fun hn => by
     obtain ⟨World, Lst, R, V, w, hL, hlen, hPR, hφ⟩ := fmp_of_filtration_gen L hfilt hn
     exact hφ (h World Lst hL hlen R V w hPR)⟩

/-! ## The fourth construction: the five logics with 5, or with B and 4 together

K5, KD5, K45, KD45 and KB4 (with its second presentation KB5) have the finite
model property through the point-generated subframe and its smallest
filtration: Euclideanness, transitivity in the presence of Euclideanness or of
symmetry, symmetry and seriality are carried over by the lemmas of
`PML.Filtration`.  With them every logic of the cube has the finite model
property and is characterised by its finite frames. -/

theorem filtrableGen_K5 : FiltrableGen (Logic.K5 (Atom := Atom)) (fun _ R => Euclidean R) :=
  fun _ _ _ _ _ _ hS hC _ => ⟨_, isFiltration_smallest hS.box, smallest_euclidean_gen hC⟩
theorem filtrableGen_KD5 :
    FiltrableGen (Logic.KD5 (Atom := Atom)) (fun _ R => Serial R ∧ Euclidean R) :=
  fun _ _ _ _ _ _ hS hC _ =>
    ⟨_, isFiltration_smallest hS.box, smallest_serial (serialOn_gen hC.1),
      smallest_euclidean_gen hC.2⟩
theorem filtrableGen_K45 :
    FiltrableGen (Logic.K45 (Atom := Atom)) (fun _ R => Transitive R ∧ Euclidean R) :=
  fun _ _ _ _ _ _ hS hC _ =>
    ⟨_, isFiltration_smallest hS.box, smallest_transitive_gen_euclid hC.1 hC.2,
      smallest_euclidean_gen hC.2⟩
theorem filtrableGen_KD45 :
    FiltrableGen (Logic.KD45 (Atom := Atom))
      (fun _ R => Serial R ∧ Transitive R ∧ Euclidean R) :=
  fun _ _ _ _ _ _ hS hC _ =>
    ⟨_, isFiltration_smallest hS.box, smallest_serial (serialOn_gen hC.1),
      smallest_transitive_gen_euclid hC.2.1 hC.2.2, smallest_euclidean_gen hC.2.2⟩
theorem filtrableGen_KB4 :
    FiltrableGen (Logic.KB4 (Atom := Atom)) (fun _ R => Symmetric R ∧ Transitive R) :=
  fun _ _ _ _ _ _ hS hC _ =>
    ⟨_, isFiltration_smallest hS.box, smallest_symmetric hC.1,
      smallest_transitive_gen_symtrans hC.1 hC.2⟩
theorem filtrableGen_KB5 :
    FiltrableGen (Logic.KB5 (Atom := Atom)) (fun _ R => Symmetric R ∧ Transitive R) :=
  fun _ _ _ _ _ _ hS hC _ =>
    ⟨_, isFiltration_smallest hS.box, smallest_symmetric hC.1,
      smallest_transitive_gen_symtrans hC.1 hC.2⟩

end PML.Deep.FiniteModelProperty

namespace PML.Deep.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.FiniteModelProperty
open scoped PML.DeepModal

variable {Atom : Type v} {φ : Formula Atom}

/-! ## The finite model property of these eleven presentations -/

/-- The finite model property of the eleven presentations, each one application of
`fmp_of_filtration_gen` to the uniformity of the logic (`PML.Logic`) and to the
matching `filtrable_X`, carried to the generated route by
`filtrableGen_of_filtrable`; the closure of the frame class under generated
subframes is `serialOn_gen` where the class mentions the universe and the
identity otherwise. -/
theorem K_fmp (h : ¬ (⊢[K] φ)) : FiniteCountermodel (fun _ _ => True) φ :=
  fmp_of_filtration_gen Logic.K
    (filtrableGen_of_filtrable Logic.K (fun _ _ _ _ _ h => h) filtrable_K) h
theorem KT_fmp (h : ¬ (⊢[KT] φ)) : FiniteCountermodel (fun _ R => Reflexive R) φ :=
  fmp_of_filtration_gen Logic.KT
    (filtrableGen_of_filtrable Logic.KT (fun _ _ _ _ _ h => h) filtrable_KT) h
theorem KB_fmp (h : ¬ (⊢[KB] φ)) : FiniteCountermodel (fun _ R => Symmetric R) φ :=
  fmp_of_filtration_gen Logic.KB
    (filtrableGen_of_filtrable Logic.KB (fun _ _ _ _ _ h => h) filtrable_KB) h
theorem KTB_fmp (h : ¬ (⊢[KTB] φ)) :
    FiniteCountermodel (fun _ R => Reflexive R ∧ Symmetric R) φ :=
  fmp_of_filtration_gen Logic.KTB
    (filtrableGen_of_filtrable Logic.KTB (fun _ _ _ _ _ h => h) filtrable_KTB) h
theorem KD_fmp (h : ¬ (⊢[KD] φ)) : FiniteCountermodel (fun _ R => Serial R) φ :=
  fmp_of_filtration_gen Logic.KD
    (filtrableGen_of_filtrable Logic.KD (fun _ _ _ _ _ h => Filtration.serialOn_gen h)
      filtrable_KD) h
theorem KDB_fmp (h : ¬ (⊢[KDB] φ)) : FiniteCountermodel (fun _ R => Serial R ∧ Symmetric R) φ :=
  fmp_of_filtration_gen Logic.KDB
    (filtrableGen_of_filtrable Logic.KDB (fun _ _ _ _ _ h => ⟨Filtration.serialOn_gen h.1, h.2⟩)
      filtrable_KDB) h
theorem K4_fmp (h : ¬ (⊢[K4] φ)) : FiniteCountermodel (fun _ R => Transitive R) φ :=
  fmp_of_filtration_gen Logic.K4
    (filtrableGen_of_filtrable Logic.K4 (fun _ _ _ _ _ h => h) filtrable_K4) h
theorem S4_fmp (h : ¬ (⊢[S4] φ)) :
    FiniteCountermodel (fun _ R => Reflexive R ∧ Transitive R) φ :=
  fmp_of_filtration_gen Logic.S4
    (filtrableGen_of_filtrable Logic.S4 (fun _ _ _ _ _ h => h) filtrable_S4) h
theorem KD4_fmp (h : ¬ (⊢[KD4] φ)) : FiniteCountermodel (fun _ R => Serial R ∧ Transitive R) φ :=
  fmp_of_filtration_gen Logic.KD4
    (filtrableGen_of_filtrable Logic.KD4 (fun _ _ _ _ _ h => ⟨Filtration.serialOn_gen h.1, h.2⟩)
      filtrable_KD4) h
theorem S5_fmp (h : ¬ (⊢[S5] φ)) : FiniteCountermodel (fun _ R => EquivalenceFrame R) φ :=
  fmp_of_filtration_gen Logic.S5
    (filtrableGen_of_filtrable Logic.S5 (fun _ _ _ _ _ h => h) filtrable_S5) h
theorem KTB4_fmp (h : ¬ (⊢[KTB4] φ)) : FiniteCountermodel (fun _ R => EquivalenceFrame R) φ :=
  fmp_of_filtration_gen Logic.KTB4
    (filtrableGen_of_filtrable Logic.KTB4 (fun _ _ _ _ _ h => h) filtrable_KTB4) h

/-! ## Characterisation by finite frames -/

/-- Each of the eleven presentations is characterised by its finite frames, by one
application of `iff_finite_of_filtration_gen` to the uniformity of the logic,
the matching `filtrable_X` carried to the generated route, and the soundness of
the frame property, which for the serial logics goes through
`serialOn_full_iff`. -/
theorem K_iff_finite : (⊢[K] φ) ↔ ValidOnFinite (fun _ _ => True) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.K
    (filtrableGen_of_filtrable Logic.K (fun _ _ _ _ _ h => h) filtrable_K) fun _ _ h => h
theorem KT_iff_finite :
    (⊢[KT] φ) ↔ ValidOnFinite (fun _ R => Reflexive R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KT
    (filtrableGen_of_filtrable Logic.KT (fun _ _ _ _ _ h => h) filtrable_KT) fun _ _ h => h
theorem KB_iff_finite :
    (⊢[KB] φ) ↔ ValidOnFinite (fun _ R => Symmetric R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KB
    (filtrableGen_of_filtrable Logic.KB (fun _ _ _ _ _ h => h) filtrable_KB) fun _ _ h => h
theorem KTB_iff_finite :
    (⊢[KTB] φ) ↔
      ValidOnFinite (fun _ R => Reflexive R ∧ Symmetric R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KTB
    (filtrableGen_of_filtrable Logic.KTB (fun _ _ _ _ _ h => h) filtrable_KTB) fun _ _ h => h
theorem KD_iff_finite :
    (⊢[KD] φ) ↔ ValidOnFinite (fun _ R => Serial R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KD
    (filtrableGen_of_filtrable Logic.KD (fun _ _ _ _ _ h => Filtration.serialOn_gen h) filtrable_KD)
    fun _ R h => (serialOn_full_iff R).mpr h
theorem KDB_iff_finite :
    (⊢[KDB] φ) ↔
      ValidOnFinite (fun _ R => Serial R ∧ Symmetric R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KDB
    (filtrableGen_of_filtrable Logic.KDB (fun _ _ _ _ _ h => ⟨Filtration.serialOn_gen h.1, h.2⟩)
      filtrable_KDB)
    fun _ R h => ⟨(serialOn_full_iff R).mpr h.1, h.2⟩
theorem K4_iff_finite :
    (⊢[K4] φ) ↔ ValidOnFinite (fun _ R => Transitive R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.K4
    (filtrableGen_of_filtrable Logic.K4 (fun _ _ _ _ _ h => h) filtrable_K4) fun _ _ h => h
theorem S4_iff_finite :
    (⊢[S4] φ) ↔
      ValidOnFinite (fun _ R => Reflexive R ∧ Transitive R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.S4
    (filtrableGen_of_filtrable Logic.S4 (fun _ _ _ _ _ h => h) filtrable_S4) fun _ _ h => h
theorem KD4_iff_finite :
    (⊢[KD4] φ) ↔
      ValidOnFinite (fun _ R => Serial R ∧ Transitive R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KD4
    (filtrableGen_of_filtrable Logic.KD4 (fun _ _ _ _ _ h => ⟨Filtration.serialOn_gen h.1, h.2⟩)
      filtrable_KD4)
    fun _ R h => ⟨(serialOn_full_iff R).mpr h.1, h.2⟩
theorem S5_iff_finite :
    (⊢[S5] φ) ↔ ValidOnFinite (fun _ R => EquivalenceFrame R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.S5
    (filtrableGen_of_filtrable Logic.S5 (fun _ _ _ _ _ h => h) filtrable_S5) fun _ _ h => h
theorem KTB4_iff_finite :
    (⊢[KTB4] φ) ↔ ValidOnFinite (fun _ R => EquivalenceFrame R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KTB4
    (filtrableGen_of_filtrable Logic.KTB4 (fun _ _ _ _ _ h => h) filtrable_KTB4) fun _ _ h => h

/-! ## The finite model property of the remaining six presentations -/

theorem K5_fmp (h : ¬ (⊢[K5] φ)) : FiniteCountermodel (fun _ R => Euclidean R) φ :=
  fmp_of_filtration_gen Logic.K5 filtrableGen_K5 h
theorem KD5_fmp (h : ¬ (⊢[KD5] φ)) : FiniteCountermodel (fun _ R => Serial R ∧ Euclidean R) φ :=
  fmp_of_filtration_gen Logic.KD5 filtrableGen_KD5 h
theorem K45_fmp (h : ¬ (⊢[K45] φ)) :
    FiniteCountermodel (fun _ R => Transitive R ∧ Euclidean R) φ :=
  fmp_of_filtration_gen Logic.K45 filtrableGen_K45 h
theorem KD45_fmp (h : ¬ (⊢[KD45] φ)) :
    FiniteCountermodel (fun _ R => Serial R ∧ Transitive R ∧ Euclidean R) φ :=
  fmp_of_filtration_gen Logic.KD45 filtrableGen_KD45 h
theorem KB4_fmp (h : ¬ (⊢[KB4] φ)) :
    FiniteCountermodel (fun _ R => Symmetric R ∧ Transitive R) φ :=
  fmp_of_filtration_gen Logic.KB4 filtrableGen_KB4 h
theorem KB5_fmp (h : ¬ (⊢[KB5] φ)) :
    FiniteCountermodel (fun _ R => Symmetric R ∧ Transitive R) φ :=
  fmp_of_filtration_gen Logic.KB5 filtrableGen_KB5 h

theorem K5_iff_finite :
    (⊢[K5] φ) ↔ ValidOnFinite (fun _ R => Euclidean R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.K5 filtrableGen_K5 fun _ _ h => h
theorem KD5_iff_finite :
    (⊢[KD5] φ) ↔
      ValidOnFinite (fun _ R => Serial R ∧ Euclidean R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KD5 filtrableGen_KD5 fun _ R h =>
    ⟨(serialOn_full_iff R).mpr h.1, h.2⟩
theorem K45_iff_finite :
    (⊢[K45] φ) ↔
      ValidOnFinite (fun _ R => Transitive R ∧ Euclidean R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.K45 filtrableGen_K45 fun _ _ h => h
theorem KD45_iff_finite :
    (⊢[KD45] φ) ↔
      ValidOnFinite (fun _ R => Serial R ∧ Transitive R ∧ Euclidean R)
        (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KD45 filtrableGen_KD45 fun _ R h =>
    ⟨(serialOn_full_iff R).mpr h.1, h.2.1, h.2.2⟩
theorem KB4_iff_finite :
    (⊢[KB4] φ) ↔
      ValidOnFinite (fun _ R => Symmetric R ∧ Transitive R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KB4 filtrableGen_KB4 fun _ _ h => h
theorem KB5_iff_finite :
    (⊢[KB5] φ) ↔
      ValidOnFinite (fun _ R => Symmetric R ∧ Transitive R) (2 ^ (subformulas φ).length) φ :=
  iff_finite_of_filtration_gen Logic.KB5 filtrableGen_KB5 fun _ _ h => h

end PML.Deep.Completeness

namespace PML.Deep.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.FiniteModelProperty
open scoped PML.DeepModal

variable {Atom : Type v} {φ : Formula Atom}

/-! ## Completeness on every infinite type of worlds

Completeness at the canonical type does not extend to an arbitrary type of
worlds: on a type with one element the schemata 4, B and 5 are valid
(`PML.Tests.Cube.oneWorld_valid_4B5`).  It does extend to every type into which
the natural numbers inject, for the presentations with the finite model
property.  A finite countermodel is copied into such a type along an injection;
the copy has the image as its universe, the relation and the valuation carried
along the injection, and a self-loop at every element outside the image, so that
conditions on the whole type such as reflexivity survive.  The counterparts of
the Isabelle declarations of the same names, where the hypothesis on the type is
`inj e`; Isabelle adds `K_iff_infinite` for a type class of infinite types. -/

section Embedding

universe w u

variable {World : Type w} {World' : Type u}

/-- The image of a universe. -/
def imgU (f : World → World') (W : Universe World) : Universe World' :=
  fun a => ∃ x, W x ∧ a = f x

/-- The relation carried along `f`, with a self-loop outside the image. -/
def liftR (f : World → World') (W : Universe World) (R : Relation World) : Relation World' :=
  fun a b => (∃ x y, W x ∧ W y ∧ a = f x ∧ b = f y ∧ R x y) ∨ (a = b ∧ ¬ imgU f W a)

/-- The valuation carried along `f`. -/
def liftV (f : World → World') (W : Universe World) (V : Valuation Atom World) :
    Valuation Atom World' :=
  fun p a => ∃ x, W x ∧ a = f x ∧ V p x

/-- Truth is preserved by the copy. -/
theorem eval_embed {f : World → World'} {W : Universe World} (R : Relation World)
    (V : Valuation Atom World) (hinj : ∀ x y, W x → W y → f x = f y → x = y)
    (φ : Formula Atom) {x : World} (hx : W x) :
    eval (imgU f W) (liftR f W R) (liftV f W V) (f x) φ ↔ eval W R V x φ := by
  induction φ generalizing x with
  | atom a =>
    constructor
    · rintro ⟨y, hy, hxy, hv⟩
      rw [hinj x y hx hy hxy]; exact hv
    · intro h; exact ⟨x, hx, rfl, h⟩
  | neg φ ih => exact not_congr (ih hx)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hx) (ihψ hx)
  | box φ ih =>
    have succ : ∀ y, W y → (liftR f W R (f x) (f y) ↔ R x y) := by
      intro y hy
      constructor
      · rintro (⟨x', y', hx', hy', hxx, hyy, hr⟩ | ⟨_, hn⟩)
        · rw [hinj x x' hx hx' hxx, hinj y y' hy hy' hyy]; exact hr
        · exact absurd ⟨x, hx, rfl⟩ hn
      · intro hr; exact Or.inl ⟨x, y, hx, hy, rfl, rfl, hr⟩
    constructor
    · intro h v hv hr
      exact (ih hv).mp (h (f v) ⟨v, hv, rfl⟩ ((succ v hv).mpr hr))
    · rintro h a ⟨v, hv, rfl⟩ hr
      exact (ih hv).mpr (h v hv ((succ v hv).mp hr))

theorem liftR_reflexive {f : World → World'} {W : Universe World} {R : Relation World}
    (h : Reflexive R) : Reflexive (liftR f W R) := by
  intro a
  by_cases ha : imgU f W a
  · obtain ⟨x, hx, rfl⟩ := ha; exact Or.inl ⟨x, x, hx, hx, rfl, rfl, h x⟩
  · exact Or.inr ⟨rfl, ha⟩

theorem liftR_symmetric {f : World → World'} {W : Universe World} {R : Relation World}
    (h : Symmetric R) : Symmetric (liftR f W R) := by
  intro a b hab
  rcases hab with ⟨x, y, hx, hy, rfl, rfl, hr⟩ | ⟨rfl, ha⟩
  · exact Or.inl ⟨y, x, hy, hx, rfl, rfl, h hr⟩
  · exact Or.inr ⟨rfl, ha⟩

theorem liftR_transitive {f : World → World'} {W : Universe World} {R : Relation World}
    (h : Transitive R) (hinj : ∀ x y, W x → W y → f x = f y → x = y) :
    Transitive (liftR f W R) := by
  intro a b c hab hbc
  rcases hab with ⟨x, y, hx, hy, rfl, rfl, hxy⟩ | ⟨rfl, _⟩
  · rcases hbc with ⟨y', z, hy', hz, hyy, rfl, hyz⟩ | ⟨rfl, hb⟩
    · rw [← hinj y y' hy hy' hyy] at hyz
      exact Or.inl ⟨x, z, hx, hz, rfl, rfl, h hxy hyz⟩
    · exact absurd ⟨y, hy, rfl⟩ hb
  · exact hbc

theorem liftR_euclidean {f : World → World'} {W : Universe World} {R : Relation World}
    (h : Euclidean R) (hinj : ∀ x y, W x → W y → f x = f y → x = y) :
    Euclidean (liftR f W R) := by
  intro a b c hab hac
  rcases hab with ⟨x, y, hx, hy, rfl, rfl, hxy⟩ | ⟨rfl, ha⟩
  · rcases hac with ⟨x', z, hx', hz, hxx, rfl, hxz⟩ | ⟨rfl, ha'⟩
    · rw [← hinj x x' hx hx' hxx] at hxz
      exact Or.inl ⟨y, z, hy, hz, rfl, rfl, h hxy hxz⟩
    · exact absurd ⟨x, hx, rfl⟩ ha'
  · rcases hac with ⟨x', z, hx', hz, hxx, rfl, _⟩ | ⟨rfl, _⟩
    · exact absurd ⟨x', hx', hxx⟩ ha
    · exact Or.inr ⟨rfl, ha⟩

theorem liftR_serialOn {f : World → World'} {W : Universe World} {R : Relation World}
    (h : SerialOn W R) : SerialOn (imgU f W) (liftR f W R) := by
  rintro a ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h x hx
  exact ⟨f y, ⟨y, hy, rfl⟩, Or.inl ⟨x, y, hx, hy, rfl, rfl, hxy⟩⟩

theorem liftR_equivalence {f : World → World'} {W : Universe World} {R : Relation World}
    (h : EquivalenceFrame R) (hinj : ∀ x y, W x → W y → f x = f y → x = y) :
    EquivalenceFrame (liftR f W R) :=
  ⟨liftR_reflexive h.1, liftR_symmetric h.2.1, liftR_transitive h.2.2 hinj⟩

end Embedding

universe u

/-- The generic theorem: a presentation with the finite model property whose
class of finite frames is preserved by the copy is complete for its class on
every type into which the natural numbers inject. -/
theorem complete_of_injection {World' : Type u} {C : FrameClass World'} {Ax : Schema Atom}
    {P : ∀ World : Type v, Relation World → Prop}
    (e : Nat → World') (he : ∀ m n, e m = e n → m = n)
    (fmp : ¬ (⊢[Ax] φ) → FiniteCountermodel P φ)
    (pres : ∀ (World : Type v) (R : Relation World) (f : World → World'), P World R →
      (∀ x y, f x = f y → x = y) →
        C (imgU f (fullUniverse World)) (liftR f (fullUniverse World) R))
    (h : ValidOnFrames World' C φ) : ⊢[Ax] φ := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨World, L, R, V, w, hL, _, hP, hfalse⟩ := fmp hn
  classical
  let f : World → World' := fun x => e (L.idxOf x)
  have get : ∀ i j (hi : i < L.length) (hj : j < L.length), i = j → L[i] = L[j] := by
    intro i j _ _ hij; subst hij; rfl
  have hinj : ∀ x y, f x = f y → x = y := by
    intro x y hxy
    have hx := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hL x))
    have hy := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hL y))
    rw [← hx, ← hy]
    exact get _ _ _ _ (he _ _ hxy)
  have hv := h _ _ (liftV f (fullUniverse World) V) (f w) (pres World R f hP hinj)
    ⟨w, trivial, rfl⟩
  exact hfalse ((eval_embed R V (fun x y _ _ => hinj x y) φ trivial).mp hv)

theorem iff_of_injection {World' : Type u} {C : FrameClass World'} {Ax : Schema Atom}
    {P : ∀ World : Type v, Relation World → Prop}
    (e : Nat → World') (he : ∀ m n, e m = e n → m = n)
    (fmp : ¬ (⊢[Ax] φ) → FiniteCountermodel P φ)
    (pres : ∀ (World : Type v) (R : Relation World) (f : World → World'), P World R →
      (∀ x y, f x = f y → x = y) →
        C (imgU f (fullUniverse World)) (liftR f (fullUniverse World) R))
    (sound : SchemaSoundOn World' C Ax) : (⊢[Ax] φ) ↔ ValidOnFrames World' C φ :=
  ⟨soundness_theorem_on sound, complete_of_injection e he fmp pres⟩

/-! The seventeen presentations. -/

theorem K_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[K] φ) ↔ ValidOnFrames World' (fun _ _ => True) φ :=
  iff_of_injection e he K_fmp
    (fun _ _ _ _ _ =>
      trivial)
    (Logic.K.sound World')

theorem KT_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KT] φ) ↔ ValidOnFrames World' (fun _ R => Reflexive R) φ :=
  iff_of_injection e he KT_fmp
    (fun _ _ _ hP _ =>
      liftR_reflexive hP)
    (Logic.KT.sound World')

theorem KB_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KB] φ) ↔ ValidOnFrames World' (fun _ R => Symmetric R) φ :=
  iff_of_injection e he KB_fmp
    (fun _ _ _ hP _ =>
      liftR_symmetric hP)
    (Logic.KB.sound World')

theorem KTB_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KTB] φ) ↔ ValidOnFrames World' (fun _ R => Reflexive R ∧ Symmetric R) φ :=
  iff_of_injection e he KTB_fmp
    (fun _ _ _ hP _ =>
      ⟨liftR_reflexive hP.1, liftR_symmetric hP.2⟩)
    (Logic.KTB.sound World')

theorem KD_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KD] φ) ↔ ValidOnFrames World' (fun W R => SerialOn W R) φ :=
  iff_of_injection e he KD_fmp
    (fun _ _ _ hP _ =>
      liftR_serialOn ((serialOn_full_iff _).mpr hP))
    (Logic.KD.sound World')

theorem KDB_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KDB] φ) ↔ ValidOnFrames World' (fun W R => SerialOn W R ∧ Symmetric R) φ :=
  iff_of_injection e he KDB_fmp
    (fun _ _ _ hP _ =>
      ⟨liftR_serialOn ((serialOn_full_iff _).mpr hP.1), liftR_symmetric hP.2⟩)
    (Logic.KDB.sound World')

theorem K4_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[K4] φ) ↔ ValidOnFrames World' (fun _ R => Transitive R) φ :=
  iff_of_injection e he K4_fmp
    (fun _ _ _ hP hinj =>
      liftR_transitive hP (fun x y _ _ => hinj x y))
    (Logic.K4.sound World')

theorem S4_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[S4] φ) ↔ ValidOnFrames World' (fun _ R => Reflexive R ∧ Transitive R) φ :=
  iff_of_injection e he S4_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_reflexive hP.1, liftR_transitive hP.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.S4.sound World')

theorem KD4_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KD4] φ) ↔ ValidOnFrames World' (fun W R => SerialOn W R ∧ Transitive R) φ :=
  iff_of_injection e he KD4_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_serialOn ((serialOn_full_iff _).mpr hP.1), liftR_transitive hP.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.KD4.sound World')

theorem S5_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[S5] φ) ↔ ValidOnFrames World' (fun _ R => EquivalenceFrame R) φ :=
  iff_of_injection e he S5_fmp
    (fun _ _ _ hP hinj =>
      liftR_equivalence hP (fun x y _ _ => hinj x y))
    (Logic.S5.sound World')

theorem KTB4_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KTB4] φ) ↔ ValidOnFrames World' (fun _ R => EquivalenceFrame R) φ :=
  iff_of_injection e he KTB4_fmp
    (fun _ _ _ hP hinj =>
      liftR_equivalence hP (fun x y _ _ => hinj x y))
    (Logic.KTB4.sound World')

theorem K5_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[K5] φ) ↔ ValidOnFrames World' (fun _ R => Euclidean R) φ :=
  iff_of_injection e he K5_fmp
    (fun _ _ _ hP hinj =>
      liftR_euclidean hP (fun x y _ _ => hinj x y))
    (Logic.K5.sound World')

theorem KD5_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KD5] φ) ↔ ValidOnFrames World' (fun W R => SerialOn W R ∧ Euclidean R) φ :=
  iff_of_injection e he KD5_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_serialOn ((serialOn_full_iff _).mpr hP.1), liftR_euclidean hP.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.KD5.sound World')

theorem K45_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[K45] φ) ↔ ValidOnFrames World' (fun _ R => Transitive R ∧ Euclidean R) φ :=
  iff_of_injection e he K45_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_transitive hP.1 (fun x y _ _ => hinj x y), liftR_euclidean hP.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.K45.sound World')

theorem KD45_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KD45] φ) ↔ ValidOnFrames World' (fun W R => SerialOn W R ∧ Transitive R ∧ Euclidean R) φ :=
  iff_of_injection e he KD45_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_serialOn ((serialOn_full_iff _).mpr hP.1), liftR_transitive hP.2.1 (fun x y _ _ => hinj x y), liftR_euclidean hP.2.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.KD45.sound World')

theorem KB4_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KB4] φ) ↔ ValidOnFrames World' (fun _ R => Symmetric R ∧ Transitive R) φ :=
  iff_of_injection e he KB4_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_symmetric hP.1, liftR_transitive hP.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.KB4.sound World')

theorem KB5_iff_of_injection {World' : Type u} (e : Nat → World')
    (he : ∀ m n, e m = e n → m = n) :
    (⊢[KB5] φ) ↔ ValidOnFrames World' (fun _ R => Symmetric R ∧ Transitive R) φ :=
  iff_of_injection e he KB5_fmp
    (fun _ _ _ hP hinj =>
      ⟨liftR_symmetric hP.1, liftR_transitive hP.2 (fun x y _ _ => hinj x y)⟩)
    (Logic.KB5.sound World')

end PML.Deep.Completeness
