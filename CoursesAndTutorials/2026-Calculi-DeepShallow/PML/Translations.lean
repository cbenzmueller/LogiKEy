-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Deep
import PML.MaximalShallow
import PML.MinimalShallow

/-!
# The two compositional translations

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_translations.thy`.

Both translations are defined by recursion on the deeply embedded formula and are
compositional: every object-level connective is mapped to the corresponding shallow one.
The translation `toMax` into the maximal shallow embedding needs no parameters; the
translation `toMin` into the minimal one takes the accessibility relation and the
valuation as explicit parameters.
-/

namespace PML.Translation

universe u v

/-- Compositional translation from deep syntax to the maximal shallow embedding. -/
def toMax (World : Type u) : PML.Deep.Formula Atom → PML.MaximalShallow.Formula Atom World
  | .atom a  => PML.MaximalShallow.atom a
  | .neg φ   => PML.MaximalShallow.neg (toMax World φ)
  | .imp φ ψ => PML.MaximalShallow.imp (toMax World φ) (toMax World ψ)
  | .box φ   => PML.MaximalShallow.box (toMax World φ)

/--
Compositional translation from deep syntax to the minimal shallow embedding.
The relation and valuation are explicit Lean parameters; fixing them gives the
same role as declaring them as HOL constants in the Isabelle development.
-/
def toMin
    (R : PML.Relation World)
    (V : PML.Valuation Atom World) :
    PML.Deep.Formula Atom → PML.MinimalShallow.Formula World
  | .atom a  => PML.MinimalShallow.atom V a
  | .neg φ   => PML.MinimalShallow.neg (toMin R V φ)
  | .imp φ ψ => PML.MinimalShallow.imp (toMin R V φ) (toMin R V ψ)
  | .box φ   => PML.MinimalShallow.box R (toMin R V φ)

end PML.Translation
