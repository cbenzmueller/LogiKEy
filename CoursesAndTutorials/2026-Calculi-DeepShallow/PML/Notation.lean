-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Translations

/-!
Parallel Isabelle/HOL theory: none.  The notation, the simp set and the tactics are
Lean-only; Isabelle declares its notation with the constants in `PMLinHOL_poly_deep.thy`
and `PMLinHOL_poly_shallow.thy`, and `auto`, `blast` and `metis` do the work of the tactics.

Scoped modal notation for the deep, maximal-shallow, and minimal-shallow
embeddings.  The scopes keep the three families of connectives distinct and
avoid changing notation globally for clients of the library.

The relative precedences follow the Isabelle/HOL sources, where `∨` is declared
at 92, `⊃` at 93, and `∧` at 95 (all right-associative): implication binds
tighter than disjunction, and conjunction binds tightest.  Hence
`φ ∨ᵈ ψ ⟶ᵈ χ` reads as `φ ∨ᵈ (ψ ⟶ᵈ χ)` and `φ ⟶ᵈ ψ ∧ᵈ χ` as
`φ ⟶ᵈ (ψ ∧ᵈ χ)`, exactly as in the source theories.
-/

namespace PML

namespace DeepModal

scoped prefix:max "¬ᵈ " => Deep.Formula.neg
scoped infixr:55 " ⟶ᵈ " => Deep.Formula.imp
scoped infixr:54 " ∨ᵈ " => Deep.Formula.disj
scoped infixr:65 " ∧ᵈ " => Deep.Formula.conj
scoped prefix:max "□ᵈ " => Deep.Formula.box
scoped prefix:max "◇ᵈ " => Deep.Formula.diamond

end DeepModal

namespace MaxModal

scoped prefix:max "¬ˢ " => MaximalShallow.neg
scoped infixr:55 " ⟶ˢ " => MaximalShallow.imp
scoped infixr:54 " ∨ˢ " => MaximalShallow.disj
scoped infixr:65 " ∧ˢ " => MaximalShallow.conj
scoped prefix:max "□ˢ " => MaximalShallow.box
scoped prefix:max "◇ˢ " => MaximalShallow.diamond

end MaxModal

namespace MinModal

scoped prefix:max "¬ᵐ " => MinimalShallow.neg
scoped infixr:55 " ⟶ᵐ " => MinimalShallow.imp
scoped infixr:54 " ∨ᵐ " => MinimalShallow.disj
scoped infixr:65 " ∧ᵐ " => MinimalShallow.conj
scoped notation:max "□[" R "] " φ:max => MinimalShallow.box R φ
scoped notation:max "◇[" R "] " φ:max => MinimalShallow.diamond R φ

end MinModal

end PML
