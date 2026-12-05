-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Semantics

/-!
Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_shallow.thy`, which carries
both shallow embeddings.
-/

namespace PML.MaximalShallow

universe u v

/--
A maximally explicit shallow formula.  Its denotation carries the universe,
accessibility relation, valuation, and current world as arguments.
-/
abbrev Formula (Atom : Type v) (World : Type u) :=
  PML.Universe World →
  PML.Relation World →
  PML.Valuation Atom World →
  World → Prop

/-- A shallow propositional atom. -/
def atom (a : Atom) : Formula Atom World :=
  fun _W _R V w => V a w

/-- Shallow negation. -/
def neg (φ : Formula Atom World) : Formula Atom World :=
  fun W R V w => ¬ φ W R V w

/-- Shallow implication. -/
def imp (φ ψ : Formula Atom World) : Formula Atom World :=
  fun W R V w => φ W R V w → ψ W R V w

/-- Shallow necessity with quantification bounded by `W`. -/
def box (φ : Formula Atom World) : Formula Atom World :=
  fun W R V w => ∀ v, W v → R w v → φ W R V v

/-- Disjunction, defined from negation and implication. -/
def disj (φ ψ : Formula Atom World) : Formula Atom World := imp (neg φ) ψ

/-- Conjunction, defined from negation and implication. -/
def conj (φ ψ : Formula Atom World) : Formula Atom World := neg (imp φ (neg ψ))

/-- Possibility, defined by modal duality. -/
def diamond (φ : Formula Atom World) : Formula Atom World := neg (box (neg φ))

/-- Truth, using an arbitrary atom. -/
def top (p : Atom) : Formula Atom World := imp (atom p) (atom p)

/-- Falsity, using an arbitrary atom. -/
def bottom (p : Atom) : Formula Atom World := neg (top p)

/-- Relative truth is simply application of the shallow denotation. -/
def Holds
    (W : PML.Universe World)
    (R : PML.Relation World)
    (V : PML.Valuation Atom World)
    (w : World)
    (φ : Formula Atom World) : Prop :=
  φ W R V w

/-- Validity of a maximally explicit shallow formula. -/
def Valid (φ : Formula Atom World) : Prop :=
  ∀ (W : PML.Universe World)
    (R : PML.Relation World)
    (V : PML.Valuation Atom World)
    (w : World),
    W w → Holds W R V w φ

end PML.MaximalShallow
