-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Notation
import PML.Simp
import Lean.Elab.Tactic.Grind

/-! Parallel Isabelle/HOL theory: none.  The notation, the simp set and the tactics are
Lean-only; Isabelle declares its notation with the constants in `PMLinHOL_poly_deep.thy`
and `PMLinHOL_poly_shallow.thy`, and `auto`, `blast` and `metis` do the work of the tactics.

Lightweight automation for routine modal-embedding proofs.  The `grind`
elaborator is imported here, where `modal_grind` is defined, rather than in
`PML.Simp`. -/

/-- Normalize all hypotheses and goals with the modal embedding definitions. -/
macro "modal_simp" : tactic =>
  `(tactic| (classical simp_all [
    PML.fullUniverse,
    PML.Deep.eval, PML.Deep.Valid, PML.Deep.ValidFull,
    PML.Deep.Formula.disj, PML.Deep.Formula.conj,
    PML.Deep.Formula.diamond, PML.Deep.Formula.top,
    PML.Deep.Formula.bottom,
    PML.MaximalShallow.atom, PML.MaximalShallow.neg,
    PML.MaximalShallow.imp, PML.MaximalShallow.box,
    PML.MaximalShallow.disj, PML.MaximalShallow.conj,
    PML.MaximalShallow.diamond, PML.MaximalShallow.top,
    PML.MaximalShallow.bottom, PML.MaximalShallow.Holds,
    PML.MaximalShallow.Valid,
    PML.MinimalShallow.atom, PML.MinimalShallow.neg,
    PML.MinimalShallow.imp, PML.MinimalShallow.box,
    PML.MinimalShallow.disj, PML.MinimalShallow.conj,
    PML.MinimalShallow.diamond, PML.MinimalShallow.top,
    PML.MinimalShallow.bottom, PML.MinimalShallow.Holds,
    PML.MinimalShallow.Valid,
    PML.Translation.toMax, PML.Translation.toMin]))

/-- Normalize modal definitions and invoke Lean's first-order `grind` tactic. -/
macro "modal_grind" : tactic =>
  `(tactic| (classical grind [
    PML.fullUniverse,
    PML.Deep.eval, PML.Deep.Valid, PML.Deep.ValidFull,
    PML.Deep.Formula.disj, PML.Deep.Formula.conj,
    PML.Deep.Formula.diamond, PML.Deep.Formula.top,
    PML.Deep.Formula.bottom,
    PML.MaximalShallow.atom, PML.MaximalShallow.neg,
    PML.MaximalShallow.imp, PML.MaximalShallow.box,
    PML.MaximalShallow.disj, PML.MaximalShallow.conj,
    PML.MaximalShallow.diamond, PML.MaximalShallow.top,
    PML.MaximalShallow.bottom, PML.MaximalShallow.Holds,
    PML.MaximalShallow.Valid,
    PML.MinimalShallow.atom, PML.MinimalShallow.neg,
    PML.MinimalShallow.imp, PML.MinimalShallow.box,
    PML.MinimalShallow.disj, PML.MinimalShallow.conj,
    PML.MinimalShallow.diamond, PML.MinimalShallow.top,
    PML.MinimalShallow.bottom, PML.MinimalShallow.Holds,
    PML.MinimalShallow.Valid,
    PML.Translation.toMax, PML.Translation.toMin]))
