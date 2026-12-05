-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tableau
import PML.Tests.Calculus

/-!
# Tests: the cut-free tableau calculus

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_tableau_tests.thy`.

Closed tableaux are built by hand for small formulas, obtained from Hilbert
derivations through `tab_iff_hilbert_K` and `tab_iff_hilbert_KT`, and refuted
through the separation results of the Hilbert calculi: T has no closed tableau
without the rule T, and 4 has none even with it.

**A tableau by hand is a term.**  Each closed tableau below is one nest of
`Closed` constructors: `Closed.negimp`, `Closed.box` or `Closed.t` for the
rule applied and `Closed.ax` for the contradiction that closes the branch.
The membership side conditions are `List.mem_cons_self ..` where the formula
heads the branch and `by simp` where the branch is a literal list, `p` being
an `abbrev` that `simp` sees through, and the implicit formula arguments are
supplied by name wherever the branch does not determine them.  The flag
hypothesis of `Closed.t` is discharged by `rfl`.  `closed_K_axiom` is
`tab_iff_hilbert_K.mpr (Deriv.k p q)`, and each refutation is a function,
`fun h => T_not_in_K (tab_iff_hilbert_K.mp h)`, rather than a proof script.

**Names and imports.**  The separation results `T_not_in_K` and
`Four_not_in_KT`, the single atom and the frames come from
`PML.Tests.Calculus` and, through it, from `PML.Tests.Countermodels`; the
parallel theory imports the counterparts of both, where the two facts carry
the suffix `P` of its unimodal row and are `T_not_in_KP` and
`Four_not_in_KTP`.  The final cut test is an anonymous `example`,
which the parallel theory has to name `closed_imp_self_by_cut`, Isabelle
having no anonymous theorems.  Every countermodel below is a proved theorem.
-/

namespace PML.Tests.Tableau

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Tableau
open scoped PML.DeepModal

/-- The single atom of the examples. -/
abbrev p : Formula Unit := atom ()

/-! ## Closed tableaux built by hand -/

/-! The separation results `T_not_in_K` and `Four_not_in_KT` that the
refutations below consume, the single atom `p` and the finite frames they are
proved on all come from `PML.Tests.Calculus` and, through it, from
`PML.Tests.Countermodels`; see the header. -/

/-- `p → p` has a closed tableau: the rule for `¬(φ → ψ)` puts `p` and `¬p` on
the branch. -/
theorem closed_imp_self : Closed false false [neg (imp p p)] :=
  Closed.negimp (List.mem_cons_self ..) (Closed.ax (φ := p) (by simp) (by simp))

/-- `□p → □p` has a closed tableau without any modal rule. -/
theorem closed_box_imp_self : Closed false false [neg (imp (box p) (box p))] :=
  Closed.negimp (List.mem_cons_self ..) (Closed.ax (φ := box p) (by simp) (by simp))

/-- `□(p → p)` closes by the modal rule, which moves `¬(p → p)` to a new
branch. -/
theorem closed_box_imp : Closed false false [neg (box (imp p p))] :=
  Closed.box (List.mem_cons_self ..)
    (Closed.negimp (List.mem_cons_self ..) (Closed.ax (φ := p) (by simp) (by simp)))

/-- T closes with the rule T, by hand. -/
theorem closed_T : Closed true false [neg (imp (box p) p)] :=
  Closed.negimp (List.mem_cons_self ..)
    (Closed.t rfl (φ := p) (by simp) (Closed.ax (φ := p) (by simp) (by simp)))

/-! ## Closed tableaux obtained from Hilbert derivations -/

/-- The K axiom has a closed tableau, obtained from its Hilbert derivation
through the equivalence of the two calculi. -/
theorem closed_K_axiom (q : Formula Unit) :
    Closed false false [neg (imp (box (imp p q)) (imp (box p) (box q)))] :=
  tab_iff_hilbert_K.mpr (Deriv.k p q)

/-! ## Formulas without a closed tableau -/

/-- Without the rule T, T has no closed tableau: a closed tableau would give a
Hilbert derivation in K, which the arrow frame refutes. -/
theorem not_closed_T : ¬ Closed false false [neg (imp (box p) p)] :=
  fun h => PML.Tests.Calculus.T_not_in_K (tab_iff_hilbert_K.mp h)

/-- With the rule T, 4 still has no closed tableau. -/
theorem not_closed_Four_KT : ¬ Closed true false [neg (imp (box p) (box (box p)))] :=
  fun h => PML.Tests.Calculus.Four_not_in_KT (tab_iff_hilbert_KT.mp h)

/-! ## Cut, admissibly -/

/-- Cut is admissible: the two premises of a cut on `p` close, hence so does the
conclusion, although the calculus has no cut rule. -/
example : Closed false false [neg (imp p p)] :=
  cut_admissible_K (φ := p)
    (Closed.negimp (φ := p) (ψ := p) (by simp) (Closed.ax (φ := p) (by simp) (by simp)))
    (Closed.negimp (φ := p) (ψ := p) (by simp) (Closed.ax (φ := p) (by simp) (by simp)))

end PML.Tests.Tableau
