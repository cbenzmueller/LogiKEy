-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.FiniteModelProperty
import PML.Tests.Calculus

/-!
# Tests: subformulas, filtration and the finite model property

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_filtration_tests.thy`.

The subformula and sublist machinery is evaluated on small inputs, an infinite
model (the successor relation on `Nat`) is filtered into a model with at most
`2 ^ n` worlds, `n` the number of distinct subformulas, and the
non-derivability results of `PML.Tests.Calculus` are turned into finite
countermodels of bounded size with the frame property of the logic.

**Evaluating a noncomputable definition.**  `subformulas` is `noncomputable`,
its insert-if-absent step being classical, so no test of it can be closed by
`decide`; the two subformula lists are asserted and proved by
`simp [subformulas, unionNew, insertNew]`.  `(powerList [1, 2, 3]).length = 8`
is `rfl` on the other hand, `powerList` being an ordinary recursive definition
that the kernel evaluates; and `[1, 2, 3].filter (· ≠ 2) ∈ powerList [1, 2, 3]`
is `filter_mem_powerList`, the step by which `fworld_finite` places a theory
among the sublists of `S`.  The `16` of `succ_filtered` is reached in the same
spirit, by `simpa [subformulas_Four] using hlen`: it rewrites the generic bound
`2 ^ (subformulas (□p → □□p)).length` of `fworld_finite` by the four-element
list computed above, so the test asserts the number and not merely the bound.

**Where the two seriality conditions meet.**  `succ_serial` states the
seriality of the successor relation on `Nat` as the relativised
`SerialOn (fullUniverse Nat) succ` of `PML.Cube`, and `smallest_serial` turns
it into the unrelativised `Serial` of the filtered type.  Inside
`namespace PML.Tests.Filtration` the name `succ` needs no suffix, where the
Isabelle theory writes `succP` to keep clear of the library's `Suc`.

**Names.**  The `example`s stand for unnamed Isabelle `lemma`s;
`subformulas_Four`, `subClosed_example`, `succ_serial`, `succ_filtered`,
`succ_filtration_preserves` and `T_on_finite_reflexive` are shared verbatim.
The atom `p : Formula Unit` is declared here, where Isabelle keeps it with the
shared carriers in `PMLinHOL_poly_countermodels`.  The three countermodel
examples are `KT_fmp`, `K4_fmp` and `S4_fmp` applied to the non-derivability
theorems of `PML.Tests.Calculus`, named in full since that namespace is not
opened; `T_on_finite_reflexive` goes the other way, `KT_iff_finite.mp` applied
to `Deriv.ax (Schema.T.intro p)`.
-/

namespace PML.Tests.Filtration

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Soundness
open PML.Deep.Completeness
open PML.Deep.Filtration
open PML.Deep.FiniteModelProperty
open scoped PML.DeepModal

abbrev p : Formula Unit := atom ()

/-! ## Subformulas and sublists -/

/-- The subformula list has no repetitions: `p → □p` has three subformulas,
not four. -/
example : subformulas (imp p (box p)) = [imp p (box p), box p, p] := by
  simp [subformulas, unionNew, insertNew]

/-- `□p → □□p` has four distinct subformulas, where the list with repetitions
had six. -/
theorem subformulas_Four : subformulas (imp (box p) (box (box p)))
    = [imp (box p) (box (box p)), box (box p), box p, p] := by
  simp [subformulas, unionNew, insertNew]

example : (subformulas (imp (box p) (box (box p)))).Nodup := nodup_subformulas _

example : (powerList [1, 2, 3]).length = 8 := rfl

example : [1, 2, 3].filter (· ≠ 2) ∈ powerList [1, 2, 3] := filter_mem_powerList _ _

/-- The subformulas of `□p → □□p` are subformula-closed. -/
theorem subClosed_example : SubClosed (subformulas (imp (box p) (box (box p)))) :=
  subClosed_subformulas _

/-! ## Filtering an infinite model -/

/-- The successor relation on `Nat`, an infinite, irreflexive, serial frame. -/
def succ : Relation Nat := fun n m => m = n + 1

/-- The successor relation is serial on the full universe of `Nat`. -/
theorem succ_serial : SerialOn (fullUniverse Nat) succ := fun n _ => ⟨n + 1, trivial, rfl⟩

/-- Filtered through the four distinct subformulas of `□p → □□p`, the successor
model has at most `2 ^ 4 = 16` worlds, and the smallest filtration of it is
serial.  The `16` is the evaluated bound of `fworld_finite`. -/
theorem succ_filtered (V : Valuation Unit Nat) :
    (∃ L : List (FWorld (fullUniverse Nat) succ V (subformulas (imp (box p) (box (box p))))),
      (∀ T, T ∈ L) ∧ L.length ≤ 16) ∧
    Serial (smallest (fullUniverse Nat) succ V (subformulas (imp (box p) (box (box p))))) :=
  ⟨let ⟨L, hL, hlen⟩ := fworld_finite; ⟨L, hL, by simpa [subformulas_Four] using hlen⟩,
   smallest_serial succ_serial⟩

/-- Truth of the subformulas is preserved by the smallest filtration. -/
theorem succ_filtration_preserves (V : Valuation Unit Nat) (n : Nat) :
    eval (fullUniverse _) (smallest (fullUniverse Nat) succ V (subformulas (box (box p))))
        (fV (fullUniverse Nat) succ V _) (fw (fullUniverse Nat) succ V _ n trivial) (box (box p)) ↔
      eval (fullUniverse Nat) succ V n (box (box p)) :=
  eval_fw (subClosed_subformulas _) (isFiltration_smallest (subClosed_subformulas _).box)
    (mem_subformulas_self _) n trivial

/-! ## Finite countermodels from non-derivability -/

/-- 4 fails in a finite reflexive model with at most `2 ^ 4` worlds. -/
example : FiniteCountermodel (fun _ R => Reflexive R) (imp (box p) (box (box p))) :=
  KT_fmp PML.Tests.Calculus.Four_not_in_KT

/-- T fails in a finite transitive model. -/
example : FiniteCountermodel (fun _ R => Transitive R) (imp (box p) p) :=
  K4_fmp PML.Tests.Calculus.T_not_in_K4

/-- B fails in a finite reflexive transitive model. -/
example : FiniteCountermodel (fun _ R => Reflexive R ∧ Transitive R) (imp p (box (diamond p))) :=
  S4_fmp PML.Tests.Calculus.B_not_in_S4

/-- Theorems hold on every finite frame of the class, by `X_iff_finite`. -/
theorem T_on_finite_reflexive :
    ValidOnFinite (fun _ R => Reflexive R) (2 ^ (subformulas (imp (box p) p)).length)
      (imp (box p) p) :=
  KT_iff_finite.mp (Deriv.ax (Schema.T.intro p))

end PML.Tests.Filtration
