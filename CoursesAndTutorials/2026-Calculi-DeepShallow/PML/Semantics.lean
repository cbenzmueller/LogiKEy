-- Christoph Benzmüller and Luca Pasetto, 2026
/-!
Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_semantics.thy`.
-/

namespace PML

universe u v

/-- A set of admissible possible worlds. -/
abbrev Universe (World : Type u) := World → Prop

/-- A Kripke accessibility relation. -/
abbrev Relation (World : Type u) := World → World → Prop

/-- A valuation of propositional atoms at possible worlds. -/
abbrev Valuation (Atom : Type v) (World : Type u) := Atom → World → Prop

/-- The universe containing every possible world. -/
def fullUniverse (World : Type u) : Universe World := fun _ => True

/-- The frame conditions of the modal cube. -/
def Reflexive (R : Relation World) : Prop := ∀ x, R x x

def Symmetric (R : Relation World) : Prop := ∀ ⦃x y⦄, R x y → R y x

def Transitive (R : Relation World) : Prop := ∀ ⦃x y z⦄, R x y → R y z → R x z

def Irreflexive (R : Relation World) : Prop := ∀ x, ¬ R x x

def Euclidean (R : Relation World) : Prop := ∀ ⦃x y z⦄, R x y → R x z → R y z

/-- Well-foundedness of the converse relation: there is no infinite ascending
`R`-chain.  The orientation is chosen so that induction hypotheses are
available at all `R`-successors. -/
def ConverseWellFounded (R : Relation World) : Prop :=
  WellFounded (fun x y => R y x)

end PML
