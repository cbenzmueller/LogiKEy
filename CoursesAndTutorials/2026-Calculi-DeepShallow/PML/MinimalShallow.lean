-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Semantics

/-!
Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_shallow.thy`, which carries
both shallow embeddings.
-/

namespace PML.MinimalShallow

universe u v

/-- A minimally explicit shallow modal formula is a predicate on worlds. -/
abbrev Formula (World : Type u) := World → Prop

/-- A shallow atom under a fixed valuation. -/
def atom (V : PML.Valuation Atom World) (a : Atom) : Formula World :=
  fun w => V a w

/-- Shallow negation. -/
def neg (φ : Formula World) : Formula World :=
  fun w => ¬ φ w

/-- Shallow implication. -/
def imp (φ ψ : Formula World) : Formula World :=
  fun w => φ w → ψ w

/-- Shallow necessity under a fixed accessibility relation. -/
def box (R : PML.Relation World) (φ : Formula World) : Formula World :=
  fun w => ∀ v, R w v → φ v

/-- Disjunction, defined from negation and implication. -/
def disj (φ ψ : Formula World) : Formula World := imp (neg φ) ψ

/-- Conjunction, defined from negation and implication. -/
def conj (φ ψ : Formula World) : Formula World := neg (imp φ (neg ψ))

/-- Possibility, defined by modal duality. -/
def diamond (R : PML.Relation World) (φ : Formula World) : Formula World :=
  neg (box R (neg φ))

/-- Truth, using an arbitrary atom and the fixed valuation. -/
def top (V : PML.Valuation Atom World) (p : Atom) : Formula World :=
  imp (atom V p) (atom V p)

/-- Falsity, using an arbitrary atom and the fixed valuation. -/
def bottom (V : PML.Valuation Atom World) (p : Atom) : Formula World :=
  neg (top V p)

/-- Relative truth is application at a world. -/
def Holds (w : World) (φ : Formula World) : Prop := φ w

/-- Validity for the fixed relation and valuation built into a formula. -/
def Valid (φ : Formula World) : Prop := ∀ w, Holds w φ

end PML.MinimalShallow
