-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.PAL.Semantics
import PML.Completeness

/-!
# Public announcement logic: calculus, soundness and completeness

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_pal.thy`.

The calculus has the rules of `PML.Calculus` on formulas with announcements,
the instances of a static schema set `Ax`, the four reduction axioms (atom,
negation, implication, box), each split into two implications, and two rules
for announcements: monotonicity in the formula after the announcement and
replacement
of the announcement by an equivalent one.

Propositional and modal reasoning inside the calculus is borrowed from the
unimodal development: a unimodal formula over the atom type
`PAL.Formula Atom` is interpreted in PAL (`interp`), K-derivations transfer
(`ofDeep`), and every K-tautology needed is proved semantically by
`PML.Deep.Completeness.K_iff`, which holds over every atom type, here at
`PAL.Formula Atom`.

Every formula is provably equivalent to its reduction (`deriv_reduce`).
Completeness then follows from the static completeness theorem
(`completeness_of_class`).  Soundness is stated for **classes of relations
only**: an announcement restricts `W`, which preserves conditions on `R`
alone but not the relativised existential ones (`SerialOn`, `ConfluentOn`,
`DenseOn`), so PAL is given here for K, KT, S4 and S5.
`PML.Tests.PAL` shows that announcements do not preserve the validity of D on
serial bounded frames.

**Names.**  The separation of the two layers costs nothing in names here,
because `PML.PAL` is a namespace: `Deriv`, `soundness`,
`completeness_of_class`, `K_iff`, `KT_iff`, `S4_iff` and `S5_iff` are spelled
exactly as the static results that their own proofs invoke.  The Isabelle
theory, where a theory and its imports share one flat name space, gives those
seven names up and suffixes them `AP`.  `Deriv.A`, which wraps a PAL formula
as a unimodal atom, has no Isabelle counterpart.

**Reading the proofs.**  `Deriv` is a single `inductive` of seventeen
constructors, the eight reduction axioms being four equivalences split into
pairs because the language has no biconditional, and `soundness` is therefore
one `induction h with` of seventeen cases, each an `intro` of the model data
and an `exact`.  `ann_congr` is the only case in which the universe itself
has to be rewritten, by `funext` and `propext` and then `hW ▸`.
`deriv_annStatic` and `deriv_reduce` prove both directions at once, as
conjunctions, the steps for negation and for the box consuming the converse
direction of the induction hypothesis.  In `ofDeep` the `hyp` and `ax` cases
are `False.elim`, `Hyps.none` and the schema set of K being empty.  The
derived rules are one `ofValid` call each, except `box_congr`.
-/
namespace PML.PAL

universe u v

open PML
open PML.PAL.Formula
open PML.Deep.Soundness

variable {Atom : Type v}

/-! ## The Hilbert calculus of public announcement logic -/

/-- The calculus of public announcement logic over the static schemata `Ax`. -/
inductive Deriv (Ax : Deep.Calculus.Schema Atom) : Formula Atom → Prop
  | ax {χ : Deep.Formula Atom} : Ax χ → Deriv Ax (embed χ)
  | h1 (φ ψ : Formula Atom) : Deriv Ax (imp φ (imp ψ φ))
  | h2 (φ ψ γ : Formula Atom) : Deriv Ax (imp (imp φ (imp ψ γ)) (imp (imp φ ψ) (imp φ γ)))
  | h3 (φ ψ : Formula Atom) : Deriv Ax (imp (imp (neg φ) (neg ψ)) (imp ψ φ))
  | k (φ ψ : Formula Atom) : Deriv Ax (imp (box (imp φ ψ)) (imp (box φ) (box ψ)))
  | mp {φ ψ : Formula Atom} : Deriv Ax (imp φ ψ) → Deriv Ax φ → Deriv Ax ψ
  | nec {φ : Formula Atom} : Deriv Ax φ → Deriv Ax (box φ)
  | red_atom₁ (ψ : Formula Atom) (a : Atom) : Deriv Ax (imp (ann ψ (atom a)) (imp ψ (atom a)))
  | red_atom₂ (ψ : Formula Atom) (a : Atom) : Deriv Ax (imp (imp ψ (atom a)) (ann ψ (atom a)))
  | red_neg₁ (ψ φ : Formula Atom) : Deriv Ax (imp (ann ψ (neg φ)) (imp ψ (neg (ann ψ φ))))
  | red_neg₂ (ψ φ : Formula Atom) : Deriv Ax (imp (imp ψ (neg (ann ψ φ))) (ann ψ (neg φ)))
  | red_imp₁ (ψ φ χ : Formula Atom) :
      Deriv Ax (imp (ann ψ (imp φ χ)) (imp (ann ψ φ) (ann ψ χ)))
  | red_imp₂ (ψ φ χ : Formula Atom) :
      Deriv Ax (imp (imp (ann ψ φ) (ann ψ χ)) (ann ψ (imp φ χ)))
  | red_box₁ (ψ φ : Formula Atom) : Deriv Ax (imp (ann ψ (box φ)) (imp ψ (box (ann ψ φ))))
  | red_box₂ (ψ φ : Formula Atom) : Deriv Ax (imp (imp ψ (box (ann ψ φ))) (ann ψ (box φ)))
  /-- Monotonicity of `[ψ]`. -/
  | ann_mono {ψ φ φ' : Formula Atom} : Deriv Ax (imp φ φ') → Deriv Ax (imp (ann ψ φ) (ann ψ φ'))
  /-- Replacement of the announcement by an equivalent one. -/
  | ann_congr {ψ ψ' φ : Formula Atom} :
      Deriv Ax (imp ψ ψ') → Deriv Ax (imp ψ' ψ) → Deriv Ax (imp (ann ψ φ) (ann ψ' φ))

/-! ## Borrowing the unimodal toolbox

Here the polymorphic atom type does the work: a K-theorem needs no Hilbert
derivation at all, since completeness provides one from validity. -/

/-- A unimodal formula whose atoms are PAL formulas is a term of type
`Deep.Formula (Formula Atom)`, and `interp` reads it back as a PAL formula. -/
def interp : Deep.Formula (Formula Atom) → Formula Atom
  | .atom φ => φ
  | .neg χ => neg (interp χ)
  | .imp χ θ => imp (interp χ) (interp θ)
  | .box χ => box (interp χ)

/-- K-derivations transfer through `interp`. -/
theorem ofDeep {Ax : Deep.Calculus.Schema Atom} {χ : Deep.Formula (Formula Atom)}
    (h : Deep.Calculus.Deriv Deep.Calculus.K Deep.Calculus.Hyps.none χ) : Deriv Ax (interp χ) := by
  induction h with
  | hyp h => exact False.elim h
  | ax h => exact False.elim h
  | h1 φ ψ => exact Deriv.h1 _ _
  | h2 φ ψ γ => exact Deriv.h2 _ _ _
  | h3 φ ψ => exact Deriv.h3 _ _
  | k φ ψ => exact Deriv.k _ _
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec ih

/-- A unimodal formula over PAL atoms that is valid over every world type is a
PAL theorem of every logic. -/
theorem ofValid {Ax : Deep.Calculus.Schema Atom} {χ : Deep.Formula (Formula Atom)}
    (h : ∀ World : Type v, Deep.Valid World χ) : Deriv Ax (interp χ) :=
  ofDeep (Deep.Completeness.K_iff.mpr h)

namespace Deriv

variable {Ax : Deep.Calculus.Schema Atom}

/-- A PAL formula read as a unimodal atom. -/
abbrev A (φ : Formula Atom) : Deep.Formula (Formula Atom) := .atom φ

/-- The identity law `φ → φ`, one instance of `ofValid`. -/
theorem imp_self (φ : Formula Atom) : Deriv Ax (imp φ φ) :=
  ofValid (χ := .imp (A φ) (A φ)) fun _ _ _ _ _ _ h => h

/-- Hypothetical syllogism: implication is transitive. -/
theorem imp_trans {φ ψ χ : Formula Atom} (h₁ : Deriv Ax (imp φ ψ)) (h₂ : Deriv Ax (imp ψ χ)) :
    Deriv Ax (imp φ χ) :=
  mp (mp (ofValid (χ := .imp (.imp (A φ) (A ψ)) (.imp (.imp (A ψ) (A χ)) (.imp (A φ) (A χ))))
    fun _ _ _ _ _ _ h₁ h₂ h => h₂ (h₁ h)) h₁) h₂

/-- Contraposition, one instance of `ofValid`. -/
theorem neg_congr {φ ψ : Formula Atom} (h : Deriv Ax (imp φ ψ)) : Deriv Ax (imp (neg ψ) (neg φ)) :=
  mp (ofValid (χ := .imp (.imp (A φ) (A ψ)) (.imp (.neg (A ψ)) (.neg (A φ))))
    fun _ _ _ _ _ _ h hn hφ => hn (h hφ)) h

/-- Congruence for implication, covariant in the conclusion and
contravariant in the premiss. -/
theorem imp_congr {φ φ' ψ ψ' : Formula Atom} (h₁ : Deriv Ax (imp φ' φ)) (h₂ : Deriv Ax (imp ψ ψ')) :
    Deriv Ax (imp (imp φ ψ) (imp φ' ψ')) :=
  mp (mp (ofValid (χ := .imp (.imp (A φ') (A φ)) (.imp (.imp (A ψ) (A ψ'))
      (.imp (.imp (A φ) (A ψ)) (.imp (A φ') (A ψ')))))
    fun _ _ _ _ _ _ h₁ h₂ h h' => h₂ (h (h₁ h'))) h₁) h₂

/-- Regularity of the box: `□` is monotone with respect to derivable
implications. Unlike the other facts of `Deriv`, this one is derived from the
rules `k` and `nec` rather than borrowed through `ofValid`. -/
theorem box_congr {φ ψ : Formula Atom} (h : Deriv Ax (imp φ ψ)) : Deriv Ax (imp (box φ) (box ψ)) :=
  mp (Deriv.k φ ψ) (Deriv.nec h)

end Deriv

open Deriv

/-! ## Provable reduction -/

/-- For static formulas, `[σ]θ` is provably equivalent to `annStatic σ θ`.
The two directions are proved simultaneously, because the induction steps for
negation and for the box use the converse direction of the induction
hypothesis. -/
theorem deriv_annStatic {Ax : Deep.Calculus.Schema Atom} (σ θ : Deep.Formula Atom) :
    Deriv Ax (imp (ann (embed σ) (embed θ)) (embed (annStatic σ θ))) ∧
      Deriv Ax (imp (embed (annStatic σ θ)) (ann (embed σ) (embed θ))) := by
  induction θ with
  | atom a => exact ⟨red_atom₁ _ _, red_atom₂ _ _⟩
  | neg θ ih =>
      exact ⟨imp_trans (red_neg₁ _ _) (imp_congr (imp_self _) (neg_congr ih.2)),
        imp_trans (imp_congr (imp_self _) (neg_congr ih.1)) (red_neg₂ _ _)⟩
  | imp θ χ ihθ ihχ =>
      exact ⟨imp_trans (red_imp₁ _ _ _) (imp_congr ihθ.2 ihχ.1),
        imp_trans (imp_congr ihθ.1 ihχ.2) (red_imp₂ _ _ _)⟩
  | box θ ih =>
      exact ⟨imp_trans (red_box₁ _ _) (imp_congr (imp_self _) (box_congr ih.1)),
        imp_trans (imp_congr (imp_self _) (box_congr ih.2)) (red_box₂ _ _)⟩

/-- Every formula is provably equivalent to its reduction. -/
theorem deriv_reduce {Ax : Deep.Calculus.Schema Atom} (φ : Formula Atom) :
    Deriv Ax (imp φ (embed (reduce φ))) ∧ Deriv Ax (imp (embed (reduce φ)) φ) := by
  induction φ with
  | atom a => exact ⟨imp_self _, imp_self _⟩
  | neg φ ih => exact ⟨neg_congr ih.2, neg_congr ih.1⟩
  | imp φ χ ihφ ihχ => exact ⟨imp_congr ihφ.2 ihχ.1, imp_congr ihφ.1 ihχ.2⟩
  | box φ ih => exact ⟨box_congr ih.1, box_congr ih.2⟩
  | ann ψ φ ihψ ihφ =>
      have hs := deriv_annStatic (Ax := Ax) (reduce ψ) (reduce φ)
      exact ⟨imp_trans (ann_mono ihφ.1) (imp_trans (ann_congr ihψ.1 ihψ.2) hs.1),
        imp_trans hs.2 (imp_trans (ann_congr ihψ.2 ihψ.1) (ann_mono ihφ.2))⟩

/-- Static derivations are PAL derivations. -/
theorem deriv_of_static {Ax : Deep.Calculus.Schema Atom} {χ : Deep.Formula Atom}
    (h : Deep.Calculus.Deriv Ax Deep.Calculus.Hyps.none χ) : Deriv Ax (embed χ) := by
  induction h with
  | hyp h => exact False.elim h
  | ax h => exact Deriv.ax h
  | h1 φ ψ => exact Deriv.h1 _ _
  | h2 φ ψ γ => exact Deriv.h2 _ _ _
  | h3 φ ψ => exact Deriv.h3 _ _
  | k φ ψ => exact Deriv.k _ _
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | nec _ ih => exact Deriv.nec ih

/-! ## Soundness -/

/-- Soundness for a class of relations and a static schema set sound for it:
announcements restrict `W`, and the class ignores `W`. -/
theorem soundness {World : Type u} {Ax : Deep.Calculus.Schema Atom} {C : Relation World → Prop}
    (hAx : SchemaSound World C Ax) {φ : Formula Atom} (h : Deriv Ax φ) :
    ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World) (w : World),
      C R → W w → eval R V φ W w := by
  induction h with
  | ax hχ => intro W R V w hR hw; exact (eval_embed R V _ W w).mpr (hAx _ hχ W R V w hR hw)
  | h1 φ ψ => intro _ _ _ _ _ _ hφ _; exact hφ
  | h2 φ ψ γ => intro _ _ _ _ _ _ h₁ h₂ hφ; exact h₁ hφ (h₂ hφ)
  | h3 φ ψ => intro _ _ _ _ _ _ h hψ; exact Classical.byContradiction fun hφ => h hφ hψ
  | k φ ψ => intro _ _ _ _ _ _ hi hφ v hv hwv; exact hi v hv hwv (hφ v hv hwv)
  | mp _ _ ih₁ ih₂ => intro W R V w hR hw; exact ih₁ W R V w hR hw (ih₂ W R V w hR hw)
  | nec _ ih => intro W R V _ hR _ v hv _; exact ih W R V v hR hv
  | red_atom₁ ψ a => intro _ _ _ _ _ _ h; exact h
  | red_atom₂ ψ a => intro _ _ _ _ _ _ h; exact h
  | red_neg₁ ψ φ => intro _ _ _ _ _ _ h hψ h'; exact h hψ (h' hψ)
  | red_neg₂ ψ φ => intro _ _ _ _ _ _ h hψ hφ; exact h hψ fun _ => hφ
  | red_imp₁ ψ φ χ => intro _ _ _ _ _ _ h h₁ hψ; exact h hψ (h₁ hψ)
  | red_imp₂ ψ φ χ => intro _ _ _ _ _ _ h hψ hφ; exact h (fun _ => hφ) hψ
  | red_box₁ ψ φ => intro _ _ _ _ _ _ h hψ v hv hwv hψv; exact h hψ v ⟨hv, hψv⟩ hwv
  | red_box₂ ψ φ => intro _ _ _ _ _ _ h hψ v hv hwv; exact h hψ v hv.1 hwv hv.2
  | ann_mono _ ih =>
      intro W R V w hR hw h hψ
      exact ih _ R V w hR ⟨hw, hψ⟩ (h hψ)
  | @ann_congr ψ ψ' φ _ _ ih₁ ih₂ =>
      intro W R V w hR hw h hψ'
      have hW : (fun x => W x ∧ eval R V ψ W x) = (fun x => W x ∧ eval R V ψ' W x) :=
        funext fun x => propext ⟨fun ⟨hx, h⟩ => ⟨hx, ih₁ W R V x hR hx h⟩,
          fun ⟨hx, h⟩ => ⟨hx, ih₂ W R V x hR hx h⟩⟩
      exact hW ▸ h (ih₂ W R V w hR hw hψ')

/-! ## Completeness, by reduction -/

/-- Completeness over a static logic complete for a class of relations:
a valid formula has a valid reduction, which is a static theorem, which is
provably equivalent to the formula. -/
theorem completeness_of_class {Ax : Deep.Calculus.Schema Atom}
    {C : ∀ World : Type v, Relation World → Prop}
    (hcomp : ∀ χ : Deep.Formula Atom, (∀ World : Type v, ValidOnClass World (C World) χ) →
      Deep.Calculus.Deriv Ax Deep.Calculus.Hyps.none χ)
    {φ : Formula Atom}
    (h : ∀ (World : Type v) (W : Universe World) (R : Relation World) (V : Valuation Atom World)
      (w : World), C World R → W w → eval R V φ W w) : Deriv Ax φ :=
  mp (deriv_reduce φ).2 (deriv_of_static (hcomp _ fun World W R V w hR hw =>
    (eval_reduce R V φ W w).mp (h World W R V w hR hw)))

/-- Public announcement logic over K. -/
theorem K_iff {φ : Formula Atom} :
    Deriv Deep.Calculus.K φ ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World), W w → eval R V φ W w :=
  ⟨fun h _ W R V w hw => soundness (C := fun _ => True) K_sound h W R V w True.intro hw,
   fun h => completeness_of_class (C := fun _ _ => True)
     (fun _ hχ => Deep.Completeness.K_iff.mpr fun World W R V w hw =>
       hχ World W R V w True.intro hw)
     fun World W R V w _ hw => h World W R V w hw⟩

/-- Public announcement logic over KT. -/
theorem KT_iff {φ : Formula Atom} :
    Deriv Deep.Calculus.KT φ ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World), Reflexive R → W w → eval R V φ W w :=
  ⟨fun h _ => soundness KT_sound h,
   completeness_of_class (C := fun _ => Reflexive) fun _ hχ => Deep.Completeness.KT_iff.mpr hχ⟩

/-- Public announcement logic over S4. -/
theorem S4_iff {φ : Formula Atom} :
    Deriv Deep.Calculus.S4 φ ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Reflexive R ∧ Transitive R) → W w → eval R V φ W w :=
  ⟨fun h _ => soundness S4_sound h,
   completeness_of_class (C := fun _ R => Reflexive R ∧ Transitive R)
     fun _ hχ => Deep.Completeness.S4_iff.mpr hχ⟩

/-- Public announcement logic over S5, the logic of public announcements in
epistemic logic. -/
theorem S5_iff {φ : Formula Atom} :
    Deriv Deep.Calculus.S5 φ ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World), EquivalenceFrame R → W w → eval R V φ W w :=
  ⟨fun h _ => soundness S5_sound h,
   completeness_of_class (C := fun _ => EquivalenceFrame)
     fun _ hχ => Deep.Completeness.S5_iff.mpr hχ⟩

/-! ## Announcement necessitation and the composition axiom, derived

The usual axiomatisations of public announcement logic have two further
principles: announcement necessitation, from `φ` infer `[ψ]φ`, as a rule,
and the composition schema `[ψ][χ]φ ↔ [ψ ∧ [ψ]χ]φ`, as an axiom or as a
derived schema.  Neither is among the
rules of `Deriv`, and both are derived here from completeness (necessitation
is also derivable from `ann_mono` and the reduction axiom for implication
alone, which is how the Isabelle theory proves it): a derivable
`φ` is valid, hence so is `[ψ]φ`, since the restricted universe is a
universe; and the two sides of the composition axiom have the same truth
value in every model (`eval_ann_comp`), because announcing `ψ` and then `χ`
restricts the universe to the same worlds as announcing `ψ ∧ [ψ]χ`.  Both
are stated for any static logic complete for a class of relations and then
instantiated to K, KT, S4 and S5.  Parallel Isabelle/HOL theorems of the same
names in `PMLinHOL_poly_pal.thy`, with `ann_comp1` and `ann_comp2` for the two
directions of the composition axiom. -/

theorem eval_conj_ann (R : Relation World) (V : Valuation Atom World) (ψ χ : Formula Atom)
    (W : Universe World) (x : World) :
    eval R V (conj ψ (ann ψ χ)) W x ↔
      eval R V ψ W x ∧ eval R V χ (fun y => W y ∧ eval R V ψ W y) x := by
  constructor
  · intro h
    have hψ : eval R V ψ W x := Classical.byContradiction fun hn => h fun hψ => absurd hψ hn
    exact ⟨hψ, Classical.byContradiction fun hn => h fun _ f => hn (f hψ)⟩
  · rintro ⟨hψ, hχ⟩ g
    exact g hψ fun _ => hχ

theorem eval_ann_comp (R : Relation World) (V : Valuation Atom World) (ψ χ φ : Formula Atom)
    (W : Universe World) (w : World) :
    eval R V (ann ψ (ann χ φ)) W w ↔ eval R V (ann (conj ψ (ann ψ χ)) φ) W w := by
  have hW : (fun x => W x ∧ eval R V (conj ψ (ann ψ χ)) W x)
      = (fun x => (W x ∧ eval R V ψ W x) ∧ eval R V χ (fun y => W y ∧ eval R V ψ W y) x) :=
    funext fun x => propext (by rw [eval_conj_ann]; exact and_assoc.symm)
  show (eval R V ψ W w → eval R V χ _ w → eval R V φ _ w) ↔
    (eval R V (conj ψ (ann ψ χ)) W w →
      eval R V φ (fun x => W x ∧ eval R V (conj ψ (ann ψ χ)) W x) w)
  rw [hW]
  constructor
  · intro h hc
    obtain ⟨hψ, hχ⟩ := (eval_conj_ann R V ψ χ W w).mp hc
    exact h hψ hχ
  · intro h hψ hχ
    exact h ((eval_conj_ann R V ψ χ W w).mpr ⟨hψ, hχ⟩)

theorem ann_nec {Ax : Deep.Calculus.Schema Atom} {C : ∀ World : Type v, Relation World → Prop}
    (hs : ∀ World : Type v, SchemaSound World (C World) Ax)
    (hcomp : ∀ χ : Deep.Formula Atom, (∀ World : Type v, ValidOnClass World (C World) χ) →
      Deep.Calculus.Deriv Ax Deep.Calculus.Hyps.none χ)
    {φ ψ : Formula Atom} (h : Deriv Ax φ) : Deriv Ax (ann ψ φ) :=
  completeness_of_class hcomp fun World W R V w hR hw hψ =>
    soundness (hs World) h (fun x => W x ∧ eval R V ψ W x) R V w hR ⟨hw, hψ⟩

theorem ann_comp₁ {Ax : Deep.Calculus.Schema Atom} {C : ∀ World : Type v, Relation World → Prop}
    (hcomp : ∀ χ : Deep.Formula Atom, (∀ World : Type v, ValidOnClass World (C World) χ) →
      Deep.Calculus.Deriv Ax Deep.Calculus.Hyps.none χ) (ψ χ φ : Formula Atom) :
    Deriv Ax (imp (ann ψ (ann χ φ)) (ann (conj ψ (ann ψ χ)) φ)) :=
  completeness_of_class hcomp fun _ W R V w _ _ => (eval_ann_comp R V ψ χ φ W w).mp

theorem ann_comp₂ {Ax : Deep.Calculus.Schema Atom} {C : ∀ World : Type v, Relation World → Prop}
    (hcomp : ∀ χ : Deep.Formula Atom, (∀ World : Type v, ValidOnClass World (C World) χ) →
      Deep.Calculus.Deriv Ax Deep.Calculus.Hyps.none χ) (ψ χ φ : Formula Atom) :
    Deriv Ax (imp (ann (conj ψ (ann ψ χ)) φ) (ann ψ (ann χ φ))) :=
  completeness_of_class hcomp fun _ W R V w _ _ => (eval_ann_comp R V ψ χ φ W w).mpr

/-- The completeness hypothesis of `ann_nec` and `ann_comp` for each of the four logics. -/
theorem K_hcomp (χ : Deep.Formula Atom)
    (h : ∀ World : Type v, ValidOnClass World (fun _ => True) χ) :
    Deep.Calculus.Deriv Deep.Calculus.K Deep.Calculus.Hyps.none χ :=
  Deep.Completeness.K_iff.mpr fun World W R V w hw => h World W R V w True.intro hw

theorem K_ann_nec {φ ψ : Formula Atom} (h : Deriv Deep.Calculus.K φ) :
    Deriv Deep.Calculus.K (ann ψ φ) :=
  ann_nec (C := fun _ _ => True) (fun _ => K_sound) K_hcomp h
theorem KT_ann_nec {φ ψ : Formula Atom} (h : Deriv Deep.Calculus.KT φ) :
    Deriv Deep.Calculus.KT (ann ψ φ) :=
  ann_nec (C := fun _ => Reflexive) (fun _ => KT_sound)
    (fun _ hχ => Deep.Completeness.KT_iff.mpr hχ) h
theorem S4_ann_nec {φ ψ : Formula Atom} (h : Deriv Deep.Calculus.S4 φ) :
    Deriv Deep.Calculus.S4 (ann ψ φ) :=
  ann_nec (C := fun _ R => Reflexive R ∧ Transitive R) (fun _ => S4_sound)
    (fun _ hχ => Deep.Completeness.S4_iff.mpr hχ) h
theorem S5_ann_nec {φ ψ : Formula Atom} (h : Deriv Deep.Calculus.S5 φ) :
    Deriv Deep.Calculus.S5 (ann ψ φ) :=
  ann_nec (C := fun _ => EquivalenceFrame) (fun _ => S5_sound)
    (fun _ hχ => Deep.Completeness.S5_iff.mpr hχ) h

theorem K_ann_comp₁ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.K (imp (ann ψ (ann χ φ)) (ann (conj ψ (ann ψ χ)) φ)) :=
  ann_comp₁ (C := fun _ _ => True) K_hcomp ψ χ φ
theorem K_ann_comp₂ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.K (imp (ann (conj ψ (ann ψ χ)) φ) (ann ψ (ann χ φ))) :=
  ann_comp₂ (C := fun _ _ => True) K_hcomp ψ χ φ
theorem KT_ann_comp₁ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.KT (imp (ann ψ (ann χ φ)) (ann (conj ψ (ann ψ χ)) φ)) :=
  ann_comp₁ (C := fun _ => Reflexive) (fun _ hχ => Deep.Completeness.KT_iff.mpr hχ) ψ χ φ
theorem KT_ann_comp₂ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.KT (imp (ann (conj ψ (ann ψ χ)) φ) (ann ψ (ann χ φ))) :=
  ann_comp₂ (C := fun _ => Reflexive) (fun _ hχ => Deep.Completeness.KT_iff.mpr hχ) ψ χ φ
theorem S4_ann_comp₁ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.S4 (imp (ann ψ (ann χ φ)) (ann (conj ψ (ann ψ χ)) φ)) :=
  ann_comp₁ (C := fun _ R => Reflexive R ∧ Transitive R)
    (fun _ hχ => Deep.Completeness.S4_iff.mpr hχ) ψ χ φ
theorem S4_ann_comp₂ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.S4 (imp (ann (conj ψ (ann ψ χ)) φ) (ann ψ (ann χ φ))) :=
  ann_comp₂ (C := fun _ R => Reflexive R ∧ Transitive R)
    (fun _ hχ => Deep.Completeness.S4_iff.mpr hχ) ψ χ φ
theorem S5_ann_comp₁ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.S5 (imp (ann ψ (ann χ φ)) (ann (conj ψ (ann ψ χ)) φ)) :=
  ann_comp₁ (C := fun _ => EquivalenceFrame) (fun _ hχ => Deep.Completeness.S5_iff.mpr hχ) ψ χ φ
theorem S5_ann_comp₂ (ψ χ φ : Formula Atom) :
    Deriv Deep.Calculus.S5 (imp (ann (conj ψ (ann ψ χ)) φ) (ann ψ (ann χ φ))) :=
  ann_comp₂ (C := fun _ => EquivalenceFrame) (fun _ hχ => Deep.Completeness.S5_iff.mpr hχ) ψ χ φ

end PML.PAL
