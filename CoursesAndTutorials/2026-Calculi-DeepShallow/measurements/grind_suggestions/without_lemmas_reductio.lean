-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Calculus
import Lean.LibrarySuggestions.Default
namespace PML.Deep.Calculus
open PML.Deep PML.Deep.Formula
open scoped PML.DeepModal
universe v
variable {Atom : Type v} {Ax : Schema Atom} {Γ : Hyps Atom}
theorem t_reductio (φ ψ : Formula Atom) :
    Γ ⊢[Ax] imp (imp φ ψ) (imp (imp φ (neg ψ)) (neg φ)) := by
  grind +suggestions
end PML.Deep.Calculus
