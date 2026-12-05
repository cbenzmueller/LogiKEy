-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.SemanticBridge

/-!
# Correspondence at the predicate level

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_calculi_tests.thy`.

A frame is reflexive exactly when it validates T, symmetric exactly when it
validates B, and transitive exactly when it validates 4.  The equivalences are
proved at the predicate level and then for each of the three embeddings, whose
schemata are stated with the relation fixed.  The global schemata of the
source joint tests, which quantify over the relation as well, are refuted
where they occur.

**Names.**  The frame classes `K`, …, `S5` are `def`s of this namespace, kept
from the logics of `PML.Deep.Calculus` by qualification alone; Isabelle calls
them `FrameK`, `FrameKT`, ….
-/

namespace PML.Tests.Correspondence

universe u v

open PML
open PML.Kripke

/-- Predicate-level T schema on a fixed full-carrier frame. -/
def AxT (R : Relation World) : Prop :=
  ∀ (φ : World → Prop) (w : World), Box (fullUniverse World) R φ w → φ w

/-- Predicate-level B schema on a fixed full-carrier frame. -/
def AxB (R : Relation World) : Prop :=
  ∀ (φ : World → Prop) (w : World),
    φ w → Box (fullUniverse World) R (Dia (fullUniverse World) R φ) w

/-- Predicate-level 4 schema on a fixed full-carrier frame. -/
def Ax4 (R : Relation World) : Prop :=
  ∀ (φ : World → Prop) (w : World),
    Box (fullUniverse World) R φ w →
      Box (fullUniverse World) R (Box (fullUniverse World) R φ) w

/-- A frame is reflexive exactly when it validates T. -/
theorem reflexive_iff_axT (R : Relation World) : Reflexive R ↔ AxT R := by
  constructor
  · intro hrefl φ w hbox
    exact hbox w True.intro (hrefl w)
  · intro h x
    have hbox : Box (fullUniverse World) R (fun y => R x y) x := by
      intro y _ hxy
      exact hxy
    exact h (fun y => R x y) x hbox

/-- A frame is symmetric exactly when it validates B. -/
theorem symmetric_iff_axB (R : Relation World) : Symmetric R ↔ AxB R := by
  constructor
  · intro hsym φ w hφ v _ hwv
    exact ⟨w, True.intro, hsym hwv, hφ⟩
  · intro h x y hxy
    have hbox := h (fun z => z = x) x rfl
    rcases hbox y True.intro hxy with ⟨z, _hz, hyz, hzx⟩
    cases hzx
    exact hyz

/-- A frame is transitive exactly when it validates 4. -/
theorem transitive_iff_ax4 (R : Relation World) : Transitive R ↔ Ax4 R := by
  constructor
  · intro htrans φ w hbox v _ hwv u _ hvu
    exact hbox u True.intro (htrans hwv hvu)
  · intro h x y z hxy hyz
    have hbox : Box (fullUniverse World) R (fun t => R x t) x := by
      intro t _ hxt
      exact hxt
    exact h (fun t => R x t) x hbox y True.intro hxy z True.intro hyz

/-! ## The frame classes of the modal cube -/

/-- Standard modal-cube frame classes used in the source experiments. -/
def K (_R : Relation World) : Prop := True
/-- KT: reflexive frames. -/
def KT (R : Relation World) : Prop := Reflexive R
/-- KB: symmetric frames. -/
def KB (R : Relation World) : Prop := Symmetric R
/-- K4: transitive frames. -/
def K4 (R : Relation World) : Prop := Transitive R
/-- KTB: reflexive symmetric frames. -/
def KTB (R : Relation World) : Prop := Reflexive R ∧ Symmetric R
/-- S4: reflexive transitive frames. -/
def S4 (R : Relation World) : Prop := Reflexive R ∧ Transitive R
/-- KB4: symmetric transitive frames. -/
def KB4 (R : Relation World) : Prop := Symmetric R ∧ Transitive R
/-- S5: equivalence frames, spelled out as reflexive, symmetric and
transitive. -/
def S5 (R : Relation World) : Prop := Reflexive R ∧ Symmetric R ∧ Transitive R

/-! ## Correspondence for the minimal shallow embedding -/

namespace Minimal

open PML.MinimalShallow

/-- The exact minimal-shallow T, B, and 4 schemata. -/
def AxTm (R : Relation World) : Prop :=
  ∀ φ : Formula World, Valid (imp (box R φ) φ)

def AxBm (R : Relation World) : Prop :=
  ∀ φ : Formula World, Valid (imp φ (box R (diamond R φ)))

def Ax4m (R : Relation World) : Prop :=
  ∀ φ : Formula World, Valid (imp (box R φ) (box R (box R φ)))

theorem axTm_iff (R : Relation World) : AxTm R ↔ AxT R := by
  constructor
  · intro h φ w hbox
    exact h φ w (fun v hwv => hbox v True.intro hwv)
  · intro h φ w hbox
    exact h φ w (fun v _hv hwv => hbox v hwv)

theorem axBm_iff (R : Relation World) : AxBm R ↔ AxB R := by
  constructor
  · intro h φ w hφ v _ hwv
    have hb := h φ w hφ
    exact (PML.Tests.SemanticBridge.Minimal.holds_diamond R v φ).mp (hb v hwv)
  · intro h φ w hφ v hwv
    exact (PML.Tests.SemanticBridge.Minimal.holds_diamond R v φ).mpr
      (h φ w hφ v True.intro hwv)

theorem ax4m_iff (R : Relation World) : Ax4m R ↔ Ax4 R := by
  constructor
  · intro h φ w hbox v _hv hwv u _hu hvu
    exact h φ w (fun x hwx => hbox x True.intro hwx) v hwv u hvu
  · intro h φ w hbox v hwv u hvu
    exact h φ w (fun x _hx hwx => hbox x hwx)
      v True.intro hwv u True.intro hvu

theorem cM (R : Relation World) : Reflexive R ↔ AxTm R := by
  exact (reflexive_iff_axT R).trans (axTm_iff R).symm

theorem cB (R : Relation World) : Symmetric R ↔ AxBm R := by
  exact (symmetric_iff_axB R).trans (axBm_iff R).symm

theorem c4 (R : Relation World) : Transitive R ↔ Ax4m R := by
  exact (transitive_iff_ax4 R).trans (ax4m_iff R).symm

end Minimal

/-! ## Correspondence for the maximal shallow embedding -/

namespace Maximal

open PML.MaximalShallow

variable {Atom : Type v} {World : Type u}

/-- Fixed-frame variants of the maximal-shallow T, B, and 4 schemata.

These are the notions used in the correspondence lemmas of
`PMLinHOL_shallow_tests.thy` (`∀φ W V. ∀w:W. ⟨W,R,V⟩,w ⊨ˢ …` with `R` free,
i.e. fixed).  They are *not* the abbreviations `AxTs`, `AxBs`, `Ax4s` of
`PMLinHOL_joint_tests.thy`, which are written `∀φ. ⊨ˢ …` and therefore also
quantify over `R`; those global notions are `AxTs`, `AxBs`, `Ax4s` below and
are false on every nonempty (resp. two-element) world type. -/
def AxTsOn (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom World) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → imp (box φ) φ W R V w

def AxBsOn (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom World) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → imp φ (box (diamond φ)) W R V w

def Ax4sOn (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom World) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → imp (box φ) (box (box φ)) W R V w

theorem cM (R : Relation World) : Reflexive R ↔ AxTsOn (Atom := Atom) R := by
  constructor
  · intro hrefl φ W V w hw hbox
    exact hbox w hw (hrefl w)
  · intro h x
    let φ : Formula Atom World := fun _W _R _V y => R x y
    have hbox : box φ (fullUniverse World) R (fun _ _ => True) x := by
      intro y _ hxy
      exact hxy
    exact h φ (fullUniverse World) (fun _ _ => True) x True.intro hbox

theorem cB (R : Relation World) : Symmetric R ↔ AxBsOn (Atom := Atom) R := by
  constructor
  · intro hsym φ W V w hw hφ v hv hwv
    classical
    simp only [diamond, neg, box]
    intro hneg
    exact hneg w hw (hsym hwv) hφ
  · intro h x y hxy
    let φ : Formula Atom World := fun _W _R _V z => z = x
    have hb := h φ (fullUniverse World) (fun _ _ => True) x True.intro rfl
    classical
    have hdia := hb y True.intro hxy
    have hex : ∃ z, R y z ∧ z = x := by
      apply Classical.byContradiction
      intro hn
      apply hdia
      intro z _ hyz hzx
      apply hn
      exact ⟨z, hyz, hzx⟩
    rcases hex with ⟨z, hyz, hzx⟩
    cases hzx
    exact hyz

theorem c4 (R : Relation World) : Transitive R ↔ Ax4sOn (Atom := Atom) R := by
  constructor
  · intro htrans φ W V w hw hbox v hv hwv u hu hvu
    exact hbox u hu (htrans hwv hvu)
  · intro h x y z hxy hyz
    let φ : Formula Atom World := fun _W _R _V t => R x t
    have hbox : box φ (fullUniverse World) R (fun _ _ => True) x := by
      intro t _ hxt
      exact hxt
    exact h φ (fullUniverse World) (fun _ _ => True) x True.intro hbox
      y True.intro hxy z True.intro hyz

/-! ### The global schemata of the source joint tests, maximal shallow

`PMLinHOL_joint_tests.thy` abbreviates `AxTs ≡ ∀φ. ⊨ˢ □ˢφ ⊃ˢ φ`.  Since `⊨ˢ`
quantifies over all `W R V`, these schemata quantify over every accessibility
relation and are refutable; every source lemma assuming them is vacuous. -/

/-- Global maximal-shallow T schema, as in `PMLinHOL_joint_tests.thy`. -/
def AxTs : Prop := ∀ φ : Formula Atom World, Valid (imp (box φ) φ)

/-- Global maximal-shallow B schema, as in `PMLinHOL_joint_tests.thy`. -/
def AxBs : Prop := ∀ φ : Formula Atom World, Valid (imp φ (box (diamond φ)))

/-- Global maximal-shallow 4 schema, as in `PMLinHOL_joint_tests.thy`. -/
def Ax4s : Prop := ∀ φ : Formula Atom World, Valid (imp (box φ) (box (box φ)))

theorem AxTs_on (h : AxTs (Atom := Atom) (World := World)) (R : Relation World) :
    AxTsOn (Atom := Atom) R :=
  fun φ W V w hw => h φ W R V w hw

theorem AxBs_on (h : AxBs (Atom := Atom) (World := World)) (R : Relation World) :
    AxBsOn (Atom := Atom) R :=
  fun φ W V w hw => h φ W R V w hw

theorem Ax4s_on (h : Ax4s (Atom := Atom) (World := World)) (R : Relation World) :
    Ax4sOn (Atom := Atom) R :=
  fun φ W V w hw => h φ W R V w hw

/-- The global T schema is false on every nonempty world type (empty `R`). -/
theorem not_AxTs [Nonempty World] : ¬ AxTs (Atom := Atom) (World := World) := by
  intro h
  exact ((cM (Atom := Atom) (fun _ _ : World => False)).mpr (AxTs_on h _))
    (Classical.choice inferInstance : World)

/-- The global B schema is false as soon as there are two distinct worlds. -/
theorem not_AxBs {a b : World} (hab : a ≠ b) :
    ¬ AxBs (Atom := Atom) (World := World) := by
  intro h
  have hs := (cB (Atom := Atom) (fun x y : World => x = a ∧ y = b)).mpr (AxBs_on h _)
  exact hab (hs ⟨rfl, rfl⟩).2

/-- The global 4 schema is false as soon as there are two distinct worlds. -/
theorem not_Ax4s {a b : World} (hab : a ≠ b) :
    ¬ Ax4s (Atom := Atom) (World := World) := by
  intro h
  have ht := (c4 (Atom := Atom)
    (fun x y : World => (x = a ∧ y = b) ∨ (x = b ∧ y = a))).mpr (Ax4s_on h _)
  rcases ht (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with h' | h'
  · exact hab h'.2
  · exact hab h'.1

/-- Hence every source lemma `assumes KTs shows …` is vacuously true. -/
theorem AxTs_vacuous [Nonempty World] (P : Prop) :
    AxTs (Atom := Atom) (World := World) → P :=
  fun h => absurd h not_AxTs

end Maximal

/-! ## Correspondence for the deep embedding -/

namespace Deep

open PML.Deep
open PML.Deep.Formula

variable {Atom : Type v} {World : Type u}

/-- Fixed-frame variants of the deep T, B, and 4 schemata.

These are the notions used in the correspondence lemmas of
`PMLinHOL_deep_tests.thy` (`∀φ W V. ∀w:W. ⟨W,R,V⟩,w ⊨ᵈ …` with `R` fixed).
They are *not* the abbreviations `AxTd`, `AxBd`, `Ax4d` of
`PMLinHOL_joint_tests.thy` and `PMLinHOL_deep_further_tests_1_alt.thy`, which
are written `∀φ. ⊨ᵈ …` and therefore also quantify over `R`; those global
notions are `AxTd`, `AxBd`, `Ax4d` below and are false as soon as there is an
atom and a world (resp. two distinct worlds). -/
def AxTdOn (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → eval W R V w (imp (box φ) φ)

def AxBdOn (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → eval W R V w (imp φ (box (diamond φ)))

def Ax4dOn (R : Relation World) : Prop :=
  ∀ (φ : Formula Atom) (W : Universe World) (V : Valuation Atom World)
    (w : World), W w → eval W R V w (imp (box φ) (box (box φ)))

theorem cM_forward (R : Relation World) : Reflexive R → AxTdOn (Atom := Atom) R := by
  intro hrefl φ W V w hw hbox
  exact hbox w hw (hrefl w)

theorem cM_reverse (a : Atom) (R : Relation World) :
    AxTdOn (Atom := Atom) R → Reflexive R := by
  intro h x
  let V : Valuation Atom World := fun b y => b = a ∧ R x y
  have hbox : eval (fullUniverse World) R V x (box (atom a)) := by
    intro y _ hxy
    exact ⟨rfl, hxy⟩
  exact (h (atom a) (fullUniverse World) V x True.intro hbox).2

theorem cB_forward (R : Relation World) : Symmetric R → AxBdOn (Atom := Atom) R := by
  intro hsym φ W V w hw hφ v hv hwv
  classical
  simp only [diamond, eval]
  intro hneg
  exact hneg w hw (hsym hwv) hφ

theorem cB_reverse (a : Atom) (R : Relation World) :
    AxBdOn (Atom := Atom) R → Symmetric R := by
  intro h x y hxy
  let V : Valuation Atom World := fun b z => b = a ∧ z = x
  have hφ : eval (fullUniverse World) R V x (atom a) := ⟨rfl, rfl⟩
  have hb := h (atom a) (fullUniverse World) V x True.intro hφ
  classical
  have hdia := hb y True.intro hxy
  have hex : ∃ z, R y z ∧ z = x := by
    apply Classical.byContradiction
    intro hn
    apply hdia
    intro z _ hyz hz
    apply hn
    exact ⟨z, hyz, hz.2⟩
  rcases hex with ⟨z, hyz, hzx⟩
  cases hzx
  exact hyz

theorem c4_forward (R : Relation World) : Transitive R → Ax4dOn (Atom := Atom) R := by
  intro htrans φ W V w hw hbox v hv hwv u hu hvu
  exact hbox u hu (htrans hwv hvu)

theorem c4_reverse (a : Atom) (R : Relation World) :
    Ax4dOn (Atom := Atom) R → Transitive R := by
  intro h x y z hxy hyz
  let V : Valuation Atom World := fun b t => b = a ∧ R x t
  have hbox : eval (fullUniverse World) R V x (box (atom a)) := by
    intro t _ hxt
    exact ⟨rfl, hxt⟩
  exact (h (atom a) (fullUniverse World) V x True.intro hbox
    y True.intro hxy z True.intro hyz).2

/-! ### The global schemata of the source joint tests, deep

`PMLinHOL_joint_tests.thy` abbreviates `AxTd ≡ ∀φ. ⊨ᵈ □ᵈφ ⊃ᵈ φ`, and
`PMLinHOL_deep_further_tests_1_alt.thy` uses the same global schemata.  Since
`⊨ᵈ` quantifies over all `W R V`, they quantify over every accessibility
relation and are refutable; every source lemma assuming them is vacuous. -/

/-- Global deep T schema (`∀φ. ⊨ᵈ □ᵈφ ⊃ᵈ φ`). -/
def AxTd (World : Type u) : Prop :=
  ∀ φ : Formula Atom, Valid World (imp (box φ) φ)

/-- Global deep B schema (`∀φ. ⊨ᵈ φ ⊃ᵈ □ᵈ◇ᵈφ`). -/
def AxBd (World : Type u) : Prop :=
  ∀ φ : Formula Atom, Valid World (imp φ (box (diamond φ)))

/-- Global deep 4 schema (`∀φ. ⊨ᵈ □ᵈφ ⊃ᵈ □ᵈ□ᵈφ`). -/
def Ax4d (World : Type u) : Prop :=
  ∀ φ : Formula Atom, Valid World (imp (box φ) (box (box φ)))

theorem AxTd_on (h : AxTd (Atom := Atom) World) (R : Relation World) :
    AxTdOn (Atom := Atom) R :=
  fun φ W V w hw => h φ W R V w hw

theorem AxBd_on (h : AxBd (Atom := Atom) World) (R : Relation World) :
    AxBdOn (Atom := Atom) R :=
  fun φ W V w hw => h φ W R V w hw

theorem Ax4d_on (h : Ax4d (Atom := Atom) World) (R : Relation World) :
    Ax4dOn (Atom := Atom) R :=
  fun φ W V w hw => h φ W R V w hw

/-- The global T schema is false whenever there is an atom and a world. -/
theorem not_AxTd [Nonempty World] (p : Atom) : ¬ AxTd (Atom := Atom) World := by
  intro h
  exact cM_reverse p (fun _ _ : World => False) (AxTd_on h _)
    (Classical.choice inferInstance : World)

/-- The global B schema is false whenever there is an atom and two distinct
worlds. -/
theorem not_AxBd (p : Atom) {a b : World} (hab : a ≠ b) :
    ¬ AxBd (Atom := Atom) World := by
  intro h
  have hs := cB_reverse p (fun x y : World => x = a ∧ y = b) (AxBd_on h _)
  exact hab (hs ⟨rfl, rfl⟩).2

/-- The global 4 schema is false whenever there is an atom and two distinct
worlds. -/
theorem not_Ax4d (p : Atom) {a b : World} (hab : a ≠ b) :
    ¬ Ax4d (Atom := Atom) World := by
  intro h
  have ht := c4_reverse p
    (fun x y : World => (x = a ∧ y = b) ∨ (x = b ∧ y = a)) (Ax4d_on h _)
  rcases ht (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with h' | h'
  · exact hab h'.2
  · exact hab h'.1

/-- Hence every source lemma `assumes KTd shows …` (and every `_alt` lemma
`AxT ∧ … ⟶ ⊨ᵈ F`) is vacuously true. -/
theorem AxTd_vacuous [Nonempty World] (p : Atom) (P : Prop) :
    AxTd (Atom := Atom) World → P :=
  fun h => absurd h (not_AxTd p)

/-- The global schemata do not even hold on the class they are meant to
characterise: a fixed reflexive frame validates `AxTdOn`, but `AxTd` fails. -/
theorem AxTdOn_refl_but_not_AxTd [Nonempty World] (p : Atom) :
    AxTdOn (Atom := Atom) (fun x y : World => x = y) ∧
      ¬ AxTd (Atom := Atom) World :=
  ⟨cM_forward _ (fun _ => rfl), not_AxTd p⟩

end Deep

end PML.Tests.Correspondence
