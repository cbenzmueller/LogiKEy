-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tactics

/-!
Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_faithfulness.thy`.
-/

namespace PML.Faithfulness

universe u v

open PML

/-- Pointwise faithfulness of the deep-to-maximal-shallow translation. -/
theorem deep_max_pointwise
    {Atom : Type v} {World : Type u}
    (φ : Deep.Formula Atom) :
    ∀ (W : Universe World)
      (R : Relation World)
      (V : Valuation Atom World)
      (w : World),
      Deep.eval W R V w φ ↔ Translation.toMax World φ W R V w := by
  induction φ <;> modal_simp

/-- Validity is preserved and reflected by the maximal shallow embedding. -/
theorem deepValid_iff_maxValid
    {Atom : Type v} {World : Type u}
    (φ : Deep.Formula Atom) :
    Deep.Valid World φ ↔ MaximalShallow.Valid (Translation.toMax World φ) := by
  constructor
  · intro h W R V w hw
    exact (deep_max_pointwise φ W R V w).mp (h W R V w hw)
  · intro h W R V w hw
    exact (deep_max_pointwise φ W R V w).mpr (h W R V w hw)

/-- Pointwise faithfulness of the deep-to-minimal-shallow translation. -/
theorem deep_min_pointwise
    {Atom : Type v} {World : Type u}
    (R : Relation World)
    (V : Valuation Atom World)
    (φ : Deep.Formula Atom) :
    ∀ w : World,
      Deep.eval (fullUniverse World) R V w φ ↔ Translation.toMin R V φ w := by
  induction φ <;> modal_simp

/-- The maximal and minimal shallow translations agree on the full universe. -/
theorem max_min_pointwise
    {Atom : Type v} {World : Type u}
    (R : Relation World)
    (V : Valuation Atom World)
    (φ : Deep.Formula Atom)
    (w : World) :
    Translation.toMax World φ (fullUniverse World) R V w ↔
      Translation.toMin R V φ w :=
  (deep_max_pointwise φ (fullUniverse World) R V w).symm.trans
    (deep_min_pointwise R V φ w)

/-- Full-universe deep validity is equivalent to minimal-shallow validity
for every fixed relation and valuation. -/
theorem deepFullValid_iff_minValidAllModels
    {Atom : Type v} {World : Type u}
    (φ : Deep.Formula Atom) :
    Deep.ValidFull World φ ↔
      ∀ (R : Relation World) (V : Valuation Atom World),
        MinimalShallow.Valid (Translation.toMin R V φ) := by
  constructor
  · intro h R V w
    exact (deep_min_pointwise R V φ w).mp (h R V w)
  · intro h R V w
    exact (deep_min_pointwise R V φ w).mpr (h R V w)

end PML.Faithfulness
