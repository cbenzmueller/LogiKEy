-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Tests.EmbeddingCountermodels

/-!
# Schematic-axiom experiments (`further_tests_1` and `_1_alt`)

Parallel Isabelle/HOL theory: none in `Calculi/`; this module ports released AFP test
theories of `Isabelle/FaithfulPMLinHOL/`, which the session leaves unchanged.

The Isabelle theories `PMLinHOL_deep_further_tests_1.thy` and
`PMLinHOL_deep_further_tests_1_alt.thy` ask in which modal logic, given by
*schematic axioms*, the test formulas F1–F10 hold.  They use two genuinely
different notions:

* `_1` uses **local** schemata at the current world:
  `∀w:W. (∀φ. ⟨W,R,V⟩,w ⊨ᵈ □ᵈφ ⊃ᵈ φ) ∧ … ⟶ ⟨W,R,V⟩,w ⊨ᵈ F`.
  These are `LocT`, `LocB`, `Loc4` below.  Every positive (`proof`) result of
  the source is proved here from the weakest local schema that suffices; the
  frame countermodels of `PML.Tests.EmbeddingCountermodels` carry over to the
  local notions because frame conditions imply the local schemata
  (`locT_of_reflexive`, …; `not_localValidOn_of_refuted`), and the rows that
  are frame-valid but not provable from the local schemata (F3, F6, F7 under
  local KB4/S5, F4 under every local class, F8 under local KT/S4) are refuted
  by finite models satisfying the schemata only at the evaluation world.
* `_1_alt` uses **global** schemata `AxT ≡ ∀φ. ⊨ᵈ □ᵈφ ⊃ᵈ φ`, which quantify
  over every accessibility relation.  They are false on any world type with an
  element (T) or two distinct elements (B, 4), so every `_1_alt` lemma with a
  nonempty axiom set is vacuous there; only the K rows are meaningful
  (`alt_T_vacuous`, `alt_B_vacuous`, `alt_4_vacuous`).

For the minimal shallow embedding (`PMLinHOL_shallow_minimal_further_tests_1`)
the schemata `AxT ≡ ∀φ. ⊨ᵐ □ᵐφ ⊃ᵐ φ` are faithful because `R` is a constant;
`Minimal` proves the schematic form `Ax4m R → ⊨ᵐ F1 R φ`, … by composing the
correspondences `Correspondence.Minimal.cM/cB/c4` with the frame theorems.
-/

namespace PML.Tests.LocalAxioms

universe u v

open PML
open PML.Tests.EmbeddingCountermodels

namespace Deep

open PML.Deep
open PML.Deep.Formula
open PML.Tests.FormulaSuite.Deep
open PML.Tests.Countermodels (One Two Three Four)
open PML.Tests.Countermodels.Frames (star star_reflexive star_symmetric)

variable {Atom : Type v} {World : Type u}
  (W : Universe World) (R : Relation World) (V : Valuation Atom World) (w : World)

/-- Local T schema at `w`: `∀φ. ⟨W,R,V⟩,w ⊨ᵈ □ᵈφ ⊃ᵈ φ`. -/
def LocT : Prop := ∀ φ : Formula Atom, eval W R V w (imp (box φ) φ)

/-- Local B schema at `w`: `∀φ. ⟨W,R,V⟩,w ⊨ᵈ φ ⊃ᵈ □ᵈ◇ᵈφ`. -/
def LocB : Prop := ∀ φ : Formula Atom, eval W R V w (imp φ (box (diamond φ)))

/-- Local 4 schema at `w`: `∀φ. ⟨W,R,V⟩,w ⊨ᵈ □ᵈφ ⊃ᵈ □ᵈ□ᵈφ`. -/
def Loc4 : Prop := ∀ φ : Formula Atom, eval W R V w (imp (box φ) (box (box φ)))

/-! ## Frame conditions imply the local schemata -/

theorem locT_of_reflexive (h : Reflexive R) (hw : W w) : LocT W R V w :=
  fun φ => PML.Tests.Correspondence.Deep.cM_forward R h φ W V w hw

theorem locB_of_symmetric (h : Symmetric R) (hw : W w) : LocB W R V w :=
  fun φ => PML.Tests.Correspondence.Deep.cB_forward R h φ W V w hw

theorem loc4_of_transitive (h : Transitive R) (hw : W w) : Loc4 W R V w :=
  fun φ => PML.Tests.Correspondence.Deep.c4_forward R h φ W V w hw

/-! ## Positive results of `PMLinHOL_deep_further_tests_1.thy`

The source finds proofs for F1 and F5 (K4, KB4, S4, S5), F2 and F8 (KB, KTB,
KB4), and F9 and F10 (KT, KTB, S4, S5).  Each follows from a single local
schema at `w`; no other world is involved. -/

variable {W R V w}

/-- `◇◇φ ⊃ ◇φ` from the local 4 schema (instance `¬φ`). -/
theorem F1_of_loc4 (h : Loc4 W R V w) (φ : Formula Atom) :
    eval W R V w (F1 φ) := by
  have h4 := h (neg φ)
  simp only [F1, diamond, eval] at h4 ⊢
  intro hdd hn
  exact hdd (fun v hv hwv hd => hd (h4 hn v hv hwv))

/-- `◇(φ ∧ ◇ψ) ⊃ ◇φ ∧ ◇ψ` from the local 4 schema (instance `¬ψ`). -/
theorem F5_of_loc4 (h : Loc4 W R V w) (φ ψ : Formula Atom) :
    eval W R V w (F5 φ ψ) := by
  classical
  have h4 := h (neg ψ)
  simp only [F5, eval, ModalSimp.Deep.eval_conj, ModalSimp.Deep.eval_diamond]
    at h4 ⊢
  rintro ⟨x, hx, hwx, hφ, y, hy, hxy, hψ⟩
  refine ⟨⟨x, hx, hwx, hφ⟩, ?_⟩
  apply Classical.byContradiction
  intro hn
  exact h4 (fun v hv hwv hψv => hn ⟨v, hv, hwv, hψv⟩) x hx hwx y hy hxy hψ

/-- Local B at `w` yields `◇□φ ⊃ φ` at `w` (instance `¬φ`). -/
theorem diaBox_of_locB (h : LocB W R V w) (φ : Formula Atom)
    (hdb : eval W R V w (diamond (box φ))) : eval W R V w φ := by
  classical
  have hB := h (neg φ)
  simp only [eval, ModalSimp.Deep.eval_diamond] at hB hdb
  apply Classical.byContradiction
  intro hn
  rcases hdb with ⟨x, hx, hwx, hbox⟩
  rcases hB hn x hx hwx with ⟨u, hu, hxu, hnu⟩
  exact hnu (hbox u hu hxu)

/-- `◇□φ ⊃ □◇φ` from the local B schema. -/
theorem F2_of_locB (h : LocB W R V w) (φ : Formula Atom) :
    eval W R V w (F2 φ) :=
  fun hdb => h φ (diaBox_of_locB h φ hdb)

/-- `◇□φ ⊃ φ ∨ ◇φ` from the local B schema. -/
theorem F8_of_locB (h : LocB W R V w) (φ : Formula Atom) :
    eval W R V w (F8 φ) := fun hdb =>
  (ModalSimp.Deep.eval_disj W R V w φ (diamond φ)).mpr
    (Or.inl (diaBox_of_locB h φ hdb))

/-- `□◇φ ∧ □◇¬φ ⊃ ◇◇φ` from the local T schema (instances `◇φ`, `¬◇φ`). -/
theorem F9_of_locT (h : LocT W R V w) (φ : Formula Atom) :
    eval W R V w (F9 φ) := by
  intro hconj
  have hbd := ((ModalSimp.Deep.eval_conj W R V w _ _).mp hconj).1
  have hd : eval W R V w (diamond φ) := h (diamond φ) hbd
  intro hbox
  exact h (neg (diamond φ)) hbox hd

/-- `□(φ ⊃ □ψ) ∧ □◇¬ψ ⊃ ¬□ψ` from the local T schema (instance `◇¬ψ`). -/
theorem F10_of_locT (h : LocT W R V w) (φ ψ : Formula Atom) :
    eval W R V w (F10 φ ψ) := by
  intro hconj hbψ
  have hbd := ((ModalSimp.Deep.eval_conj W R V w _ _).mp hconj).2
  apply h (diamond (neg ψ)) hbd
  intro v hv hwv hnψ
  exact hnψ (hbψ v hv hwv)

/-! ## Negative results carry over from the frame countermodels -/

/-- Validity of a deep formula at every world satisfying a local condition
`L` (the form of the `_1` lemmas). -/
def LocalValidOn (World : Type u)
    (L : Universe World → Relation World → Valuation Atom World → World → Prop)
    (φ : Formula Atom) : Prop :=
  ∀ (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World), W w → L W R V w → eval W R V w φ

/-- If every frame of `C` satisfies the local condition `L` at admitted worlds,
a frame countermodel on `C` refutes the local-schema statement as well. -/
theorem not_localValidOn_of_refuted
    {C : Relation World → Prop}
    {L : Universe World → Relation World → Valuation Atom World → World → Prop}
    (hCL : ∀ W R V w, C R → W w → L W R V w) {φ : Formula Atom}
    (h : RefutedOn World C φ) : ¬ LocalValidOn World L φ :=
  fun hv => h.1 fun W R V w hR hw => hv W R V w hw (hCL W R V w hR hw)

/-- Local KTB: `LocT ∧ LocB`. -/
abbrev LocKTB (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) : Prop := LocT W R V w ∧ LocB W R V w
/-- Local S4: `LocT ∧ Loc4`. -/
abbrev LocS4 (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) : Prop := LocT W R V w ∧ Loc4 W R V w
/-- Local KB4: `LocB ∧ Loc4`. -/
abbrev LocKB4 (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) : Prop := LocB W R V w ∧ Loc4 W R V w

theorem locKTB_of_KTB : ∀ (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World),
    PML.Tests.Correspondence.KTB R → W w → LocKTB W R V w :=
  fun _ _ _ _ hR hw =>
    ⟨locT_of_reflexive _ _ _ _ hR.1 hw, locB_of_symmetric _ _ _ _ hR.2 hw⟩

theorem locS4_of_S4 : ∀ (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World),
    PML.Tests.Correspondence.S4 R → W w → LocS4 W R V w :=
  fun _ _ _ _ hR hw =>
    ⟨locT_of_reflexive _ _ _ _ hR.1 hw, loc4_of_transitive _ _ _ _ hR.2 hw⟩

theorem locKB4_of_KB4 : ∀ (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World),
    PML.Tests.Correspondence.KB4 R → W w → LocKB4 W R V w :=
  fun _ _ _ _ hR hw =>
    ⟨locB_of_symmetric _ _ _ _ hR.1 hw, loc4_of_transitive _ _ _ _ hR.2 hw⟩

theorem locT_of_KT : ∀ (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World),
    PML.Tests.Correspondence.KT R → W w → LocT W R V w :=
  fun _ _ _ _ hR hw => locT_of_reflexive _ _ _ _ hR hw

theorem loc4_of_K4 : ∀ (W : Universe World) (R : Relation World)
    (V : Valuation Atom World) (w : World),
    PML.Tests.Correspondence.K4 R → W w → Loc4 W R V w :=
  fun _ _ _ _ hR hw => loc4_of_transitive _ _ _ _ hR hw

theorem F1_not_local_KTB : ¬ LocalValidOn Three LocKTB (F1 p) :=
  not_localValidOn_of_refuted locKTB_of_KTB F1_refuted_KTB
theorem F2_not_local_S4 : ¬ LocalValidOn Three LocS4 (F2 p) :=
  not_localValidOn_of_refuted locS4_of_S4 F2_refuted_S4
theorem F3_not_local_S4 : ¬ LocalValidOn Three LocS4 (F3 p) :=
  not_localValidOn_of_refuted locS4_of_S4 F3_refuted_S4
theorem F3_not_local_KTB : ¬ LocalValidOn Three LocKTB (F3 p) :=
  not_localValidOn_of_refuted locKTB_of_KTB F3_refuted_KTB
theorem F4_not_local_KT : ¬ LocalValidOn Three LocT (F4 p) :=
  not_localValidOn_of_refuted locT_of_KT F4_refuted_KT
theorem F5_not_local_KTB : ¬ LocalValidOn Three LocKTB (F5 p₂ q₂) :=
  not_localValidOn_of_refuted locKTB_of_KTB F5_refuted_KTB
theorem F6_not_local_KTB : ¬ LocalValidOn Three LocKTB (F6 p₂ q₂) :=
  not_localValidOn_of_refuted locKTB_of_KTB F6_refuted_KTB
theorem F6_not_local_S4 : ¬ LocalValidOn Three LocS4 (F6 p₂ q₂) :=
  not_localValidOn_of_refuted locS4_of_S4 F6_refuted_S4
theorem F7_not_local_KTB : ¬ LocalValidOn Three LocKTB (F7 p) :=
  not_localValidOn_of_refuted locKTB_of_KTB F7_refuted_KTB
theorem F7_not_local_S4 : ¬ LocalValidOn Three LocS4 (F7 p) :=
  not_localValidOn_of_refuted locS4_of_S4 F7_refuted_S4
theorem F8_not_local_K4 : ¬ LocalValidOn Two Loc4 (F8 p) :=
  not_localValidOn_of_refuted loc4_of_K4 F8_refuted_K4
theorem F9_not_local_KB4 : ¬ LocalValidOn One LocKB4 (F9 p) :=
  not_localValidOn_of_refuted locKB4_of_KB4 F9_refuted_KB4
theorem F10_not_local_KB4 : ¬ LocalValidOn One LocKB4 (F10 p₂ p₂) :=
  not_localValidOn_of_refuted locKB4_of_KB4 F10_refuted_KB4

/-! ### Rows that hold on the frame class but not under the local schemata

F3, F4, F6, F7 hold on all KB4 (F4: all KB and K4) frames, and F8 on all KT
frames, but the local schemata at `w` do not suffice: their proofs need the
frame condition at other worlds.  The following finite models satisfy the
local schemata at the evaluation world (via the pointwise frame conditions
`locT_of_refl_at`, `locB_of_sym_at`, `loc4_of_trans_at`) and falsify the
formula there.  Together with the results above, every row of
`PMLinHOL_deep_further_tests_1.thy` is decided. -/

theorem locT_of_refl_at {W : Universe World} {R : Relation World}
    {V : Valuation Atom World} {w : World} (h : R w w) (hw : W w) :
    LocT W R V w :=
  fun _ hbox => hbox w hw h

theorem locB_of_sym_at {W : Universe World} {R : Relation World}
    {V : Valuation Atom World} {w : World} (h : ∀ v, R w v → R v w) (hw : W w) :
    LocB W R V w := by
  intro φ hφ v _ hwv hbox
  exact hbox w hw (h v hwv) hφ

theorem loc4_of_trans_at {W : Universe World} {R : Relation World}
    {V : Valuation Atom World} {w : World}
    (h : ∀ v u, R w v → R v u → R w u) : Loc4 W R V w :=
  fun _ hbox _ _ hwv u hu hvu => hbox u hu (h _ u hwv hvu)

/-- Local S5: all three local schemata at `w`. -/
abbrev LocS5 (W : Universe World) (R : Relation World) (V : Valuation Atom World)
    (w : World) : Prop := LocT W R V w ∧ LocB W R V w ∧ Loc4 W R V w

/-- A single falsifying full-universe model satisfying `L` refutes the
local-schema statement. -/
theorem not_localValidOn_of_model
    {L : Universe World → Relation World → Valuation Atom World → World → Prop}
    (φ : Formula Atom) (R : Relation World) (V : Valuation Atom World) (w : World)
    (hL : L (fullUniverse World) R V w)
    (h : ¬ eval (fullUniverse World) R V w φ) : ¬ LocalValidOn World L φ :=
  fun hv => h (hv _ R V w True.intro hL)

open PML.Tests.Countermodels.Frames PML.Tests.Countermodels.Predicates in
/-- At the centre of the reflexive symmetric fork `star` all three local
schemata hold (the centre sees every world). -/
theorem star_locS5 (V : Valuation Atom Three) :
    LocS5 (fullUniverse Three) star V Three.a :=
  ⟨locT_of_refl_at (star_reflexive _) True.intro,
    locB_of_sym_at (fun _ h => star_symmetric h) True.intro,
    loc4_of_trans_at (fun _ u _ _ => by cases u <;> exact True.intro)⟩

open PML.Tests.Countermodels PML.Tests.Countermodels.Frames
  PML.Tests.Countermodels.Predicates in
theorem F3_not_local_S5 : ¬ LocalValidOn Three LocS5 (F3 p) :=
  not_localValidOn_of_model _ star (V1 aAndB3) Three.a (star_locS5 _) (by
    intro h
    apply F3_fails_on_KTB
    simpa [F3, eval, Kripke.FormulaSuite.F3] using h)

open PML.Tests.Countermodels PML.Tests.Countermodels.Frames
  PML.Tests.Countermodels.Predicates in
theorem F6_not_local_S5 : ¬ LocalValidOn Three LocS5 (F6 p₂ q₂) :=
  not_localValidOn_of_model _ star (V2 nowhere3 onlyB3) Three.a (star_locS5 _) (by
    intro h
    apply F6_fails_on_KTB
    simpa [F6, eval, Kripke.FormulaSuite.F6] using h)

open PML.Tests.Countermodels PML.Tests.Countermodels.Frames
  PML.Tests.Countermodels.Predicates in
theorem F7_not_local_S5 : ¬ LocalValidOn Three LocS5 (F7 p) :=
  not_localValidOn_of_model _ star (V1 onlyB3) Three.a (star_locS5 _) (by
    intro h
    apply F7_fails_on_KTB
    simpa [F7, eval, Kripke.FormulaSuite.F7] using h)

/-- A two-world frame: `a` is reflexive and sees the dead end `b`. -/
def loopEdge : Relation Two
  | .a, _ => True
  | .b, _ => False

/-- F8 fails under local S4 (hence local KT): at `a`, `◇□⊥` holds via the
dead end `b`, while neither `p` nor `◇p` holds. -/
theorem F8_not_local_S4 : ¬ LocalValidOn Two LocS4 (F8 p) :=
  not_localValidOn_of_model _ loopEdge (V1 fun _ => False) Two.a
    ⟨locT_of_refl_at True.intro True.intro,
      loc4_of_trans_at (fun _ u _ _ => by cases u <;> exact True.intro)⟩ (by
    intro h
    have hdb : eval (fullUniverse Two) loopEdge (V1 fun _ => False) Two.a
        (diamond (box p)) := by
      intro hn
      exact hn Two.b True.intro True.intro (fun _ _ hbx => hbx)
    rcases (ModalSimp.Deep.eval_disj _ _ _ _ _ _).mp (h hdb) with h' | h'
    · exact h'
    · exact h' fun _ _ _ hx => hx)

/-- A four-world model for F4: `w` sees every world; `x → w, y`;
`y → w, z`; `z → w, z`; `p` holds only at `z`. -/

def R4 : Relation Four
  | .w, _ => True
  | .x, .w => True
  | .x, .y => True
  | .y, .w => True
  | .y, .z => True
  | .z, .w => True
  | .z, .z => True
  | _, _ => False

def onlyZ : Four → Prop
  | .z => True
  | _ => False

/-- F4 fails under local S5 (hence under every local class): at `w`,
`□◇□◇p` holds but `x` has no `p`-successor. -/
theorem F4_not_local_S5 : ¬ LocalValidOn Four LocS5 (F4 p) :=
  not_localValidOn_of_model _ R4 (V1 onlyZ) Four.w
    ⟨locT_of_refl_at True.intro True.intro,
      locB_of_sym_at (fun v _ => by cases v <;> exact True.intro) True.intro,
      loc4_of_trans_at (fun _ u _ _ => by cases u <;> exact True.intro)⟩ (by
    intro h
    have h' : Kripke.FormulaSuite.F4 (fullUniverse Four) R4 onlyZ Four.w := by
      simpa [F4, eval, Kripke.FormulaSuite.F4] using h
    have diaZ : ∀ v, R4 v Four.z → Kripke.Dia (fullUniverse Four) R4 onlyZ v :=
      fun _ hv => ⟨Four.z, True.intro, hv, True.intro⟩
    have bdY : Kripke.Box (fullUniverse Four) R4
        (Kripke.Dia (fullUniverse Four) R4 onlyZ) Four.y := by
      intro u _ hyu
      cases u
      · exact diaZ _ True.intro
      · exact absurd hyu (by simp [R4])
      · exact absurd hyu (by simp [R4])
      · exact diaZ _ True.intro
    have bdZ : Kripke.Box (fullUniverse Four) R4
        (Kripke.Dia (fullUniverse Four) R4 onlyZ) Four.z := by
      intro u _ hzu
      cases u
      · exact diaZ _ True.intro
      · exact absurd hzu (by simp [R4])
      · exact absurd hzu (by simp [R4])
      · exact diaZ _ True.intro
    have hant : Kripke.Box (fullUniverse Four) R4
        (Kripke.Dia (fullUniverse Four) R4
          (Kripke.Box (fullUniverse Four) R4
            (Kripke.Dia (fullUniverse Four) R4 onlyZ))) Four.w := by
      intro v _ _
      cases v
      · exact ⟨Four.y, True.intro, True.intro, bdY⟩
      · exact ⟨Four.y, True.intro, True.intro, bdY⟩
      · exact ⟨Four.z, True.intro, True.intro, bdZ⟩
      · exact ⟨Four.z, True.intro, True.intro, bdZ⟩
    rcases h' hant Four.x True.intro True.intro with ⟨u, _, hxu, hu⟩
    cases u
    · exact hu
    · exact absurd hxu (by simp [R4])
    · exact hu
    · exact absurd hxu (by simp [R4]))

/-! ## `PMLinHOL_deep_further_tests_1_alt.thy`: the global schemata

Every `_alt` lemma whose axiom set contains T is vacuously true on any world
type with an element, and every lemma whose axiom set contains B or 4 is
vacuously true on any world type with two distinct elements; only the K rows
(no axioms) state a genuine validity question. -/

theorem alt_T_vacuous [Nonempty World] (p : Atom) (φ : Formula Atom) :
    PML.Tests.Correspondence.Deep.AxTd (Atom := Atom) World → Valid World φ :=
  PML.Tests.Correspondence.Deep.AxTd_vacuous p _

theorem alt_B_vacuous (p : Atom) {a b : World} (hab : a ≠ b) (φ : Formula Atom) :
    PML.Tests.Correspondence.Deep.AxBd (Atom := Atom) World → Valid World φ :=
  fun h => absurd h (PML.Tests.Correspondence.Deep.not_AxBd p hab)

theorem alt_4_vacuous (p : Atom) {a b : World} (hab : a ≠ b) (φ : Formula Atom) :
    PML.Tests.Correspondence.Deep.Ax4d (Atom := Atom) World → Valid World φ :=
  fun h => absurd h (PML.Tests.Correspondence.Deep.not_Ax4d p hab)

/-- Concretely: the `_alt` lemma `AxT ⟶ ⊨ᵈ F3` "holds" over two worlds although
`F3` is refuted even in S5. -/
theorem alt_T_F3_vacuous :
    (PML.Tests.Correspondence.Deep.AxTd (Atom := Unit)
        PML.Tests.Countermodels.Three → Valid PML.Tests.Countermodels.Three (F3 p)) ∧
      ¬ Valid PML.Tests.Countermodels.Three (F3 p) :=
  ⟨alt_T_vacuous () _, fun hv => F3_refuted_S4.1 fun W R V w _ hw => hv W R V w hw⟩

end Deep

namespace Minimal

open PML.MinimalShallow
open PML.Tests.FormulaSuite.Minimal
open PML.Tests.Correspondence.Minimal

variable {World : Type u} (R : Relation World)

/-! ## Schematic form of `PMLinHOL_shallow_minimal_further_tests_1.thy`

`AxTm`, `AxBm`, `Ax4m` are the source's `AxT`, `AxB`, `Ax4` (with `R`
constant).  Each positive source result is stated from its weakest schemata. -/

theorem F1_of_Ax4m (h : Ax4m R) (φ : Formula World) : Valid (F1 R φ) :=
  fun w => f1_of_transitive R w ((c4 R).mpr h) φ

theorem F2_of_AxBm (h : AxBm R) (φ : Formula World) : Valid (F2 R φ) :=
  fun w => f2_of_symmetric R w ((cB R).mpr h) φ

theorem F3_of_AxBm_Ax4m (hB : AxBm R) (h4 : Ax4m R) (φ : Formula World) :
    Valid (F3 R φ) :=
  fun w => f3_of_symmetric_transitive R w ((cB R).mpr hB) ((c4 R).mpr h4) φ

theorem F4_of_AxBm (h : AxBm R) (φ : Formula World) : Valid (F4 R φ) :=
  fun w => f4_of_symmetric R w ((cB R).mpr h) φ

theorem F4_of_Ax4m (h : Ax4m R) (φ : Formula World) : Valid (F4 R φ) :=
  fun w => f4_of_transitive R w ((c4 R).mpr h) φ

theorem F5_of_Ax4m (h : Ax4m R) (φ ψ : Formula World) : Valid (F5 R φ ψ) :=
  fun w => f5_of_transitive R w ((c4 R).mpr h) φ ψ

theorem F6_of_AxBm_Ax4m (hB : AxBm R) (h4 : Ax4m R) (φ ψ : Formula World) :
    Valid (F6 R φ ψ) :=
  fun w => f6_of_symmetric_transitive R w ((cB R).mpr hB) ((c4 R).mpr h4) φ ψ

theorem F7_of_AxBm_Ax4m (hB : AxBm R) (h4 : Ax4m R) (φ : Formula World) :
    Valid (F7 R φ) :=
  fun w => f7_of_symmetric_transitive R w ((cB R).mpr hB) ((c4 R).mpr h4) φ

theorem F8_of_AxTm (h : AxTm R) (φ : Formula World) : Valid (F8 R φ) :=
  fun w => f8_of_reflexive R w ((cM R).mpr h) φ

theorem F8_of_AxBm (h : AxBm R) (φ : Formula World) : Valid (F8 R φ) :=
  fun w => f8_of_symmetric R w ((cB R).mpr h) φ

theorem F9_of_AxTm (h : AxTm R) (φ : Formula World) : Valid (F9 R φ) :=
  fun w => f9_of_reflexive R w ((cM R).mpr h) φ

theorem F10_of_AxTm (h : AxTm R) (φ ψ : Formula World) : Valid (F10 R φ ψ) :=
  fun w => f10_of_reflexive R w ((cM R).mpr h) φ ψ

/-- Example of the source's two-axiom rows: `AxT ∧ Ax4 ⟶ ⊨ᵐ F1` (S4). -/
theorem F1_of_S4m (h : AxTm R ∧ Ax4m R) (φ : Formula World) : Valid (F1 R φ) :=
  F1_of_Ax4m R h.2 φ

/-- The negative rows: the schemata hold for a fixed `R` exactly when the frame
condition does (`cM`, `cB`, `c4`), so the countermodels of
`PML.Tests.EmbeddingCountermodels` refute the schematic statements too; e.g.
`AxTm R ∧ AxBm R ⟶ ⊨ᵐ F1` fails. -/
theorem F1_not_of_KTBm :
    ¬ ∀ (R : Relation PML.Tests.Countermodels.Three)
        (V : Valuation Unit PML.Tests.Countermodels.Three),
        AxTm R ∧ AxBm R → Valid (F1 R (atom V ())) := by
  intro h
  apply F1_refuted_KTB.2.2
  intro R V hR
  exact h R V ⟨(cM R).mp hR.1, (cB R).mp hR.2⟩

end Minimal

end PML.Tests.LocalAxioms
