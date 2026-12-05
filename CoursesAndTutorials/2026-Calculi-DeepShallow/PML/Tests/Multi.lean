-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Multi.Bridge
import PML.Tests.Calculus
import PML.Tests.Sahlqvist

/-!
# Tests: multimodal and epistemic logics

Parallel Isabelle/HOL theory:
`Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_multi_tests.thy`.

Two agents, `true` and `false`, on the two worlds `a` and `b`.  Kₙ does not
prove the interaction axiom `□ᵢp → □ⱼp`; S5ₙ proves T for every agent but
still not the interaction axiom, which is therefore a genuine addition and not
a consequence of knowledge; the interaction logic proves a consequence of its
axiom by completeness.  The bridge transfers unimodal results in both
directions.

**The shared carrier.**  The carrier `Two` with its two constructors, the
frames `arrow` and `universalTwo` and the predicate `onlyA2` come from
`PML.Tests.Countermodels` and its sub-namespaces `Frames` and `Predicates`,
opened here.  The multimodal semantics is polymorphic in the world type, so
the very relations that served a `Relation Two` serve a `Relations Bool Two`:
`RK` and `RS` are defined by pattern matching on `Bool`, one clause per agent,
and the universe bounding the boxes is `fullUniverse Two` in both
countermodels.

**The atom and the agent type.**  The atom type is `Unit` and the agent type
`Bool`, so `p` is `atom ()` of `Formula Unit Bool`.  It needs no suffix,
because `PML.Tests.Multi` is a namespace and the unimodal atom of
`PML.Tests.Calculus` is a different `p` in a different one; the parallel
theory, sharing one flat name space with everything it imports, has to write
`pN`.

**No auxiliary countermodel lemmas.**  Each non-derivability is a single
application of `not_deriv_of_counterexample_on` to the soundness theorem of
the logic, with the failure at the world `a` discharged by one `simp` that
unfolds the model and expands the quantifier over the carrier by
`Two.forall_iff` — the role of `Two_forall_iff` in the parallel theory, which
factors each countermodel out as a lemma of its own, `RK_counterexample`,
`RS_counterexample`, `Incl_twice_instance` and `arrow_counterexample`; those
four have no counterpart here.  `KIncl_twice` is `(KIncl_iff true false).mpr`
applied to a bare lambda: completeness, with no tactic at all.

**The bridge.**  Each of the four bridge tests is one
`Bridge.deriv_embed_iff.mp` or `.mpr` composed with an imported fact,
`PML.Tests.Calculus.T_not_in_K` or `PML.Tests.Sahlqvist.Tr_not_in_S5`.  The
parallel theory proves its own `T_not_in_K` instead, and for an arbitrary atom
type where this one fixes `Unit`, because the two rows of the polymorphic
layer are independent and neither needs the other.  Every countermodel below
is a proved theorem.
-/

namespace PML.Tests.Multi

open PML
open PML.Multi
open PML.Multi.Formula
open PML.Tests.Countermodels
open PML.Tests.Countermodels.Frames
open PML.Tests.Countermodels.Predicates
open scoped PML.MultiModal PML.DeepModal

/-! ## Two agents on two worlds -/

/-- The test atom. -/
abbrev p : Formula Unit Bool := atom ()

/-- Agent `true` sees nothing, agent `false` is the single arrow `a → b`. -/
def RK : Relations Bool Two
  | true => fun _ _ => False
  | false => arrow

/-- Agent `true` is the identity, agent `false` the universal relation: both
are equivalences. -/
def RS : Relations Bool Two
  | true => fun x y => x = y
  | false => universalTwo

/-- Every relation of `RS` is an equivalence. -/
theorem RS_equivalence : ∀ i, Deep.Soundness.EquivalenceFrame (RS i) := by
  intro i
  cases i
  · exact ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  · exact ⟨fun _ => rfl, fun _ _ h => h.symm, fun _ _ _ h₁ h₂ => h₁.trans h₂⟩

/-! ## The interaction axiom is not derivable -/

/-- Kₙ does not prove `□ₜp → □_f p`: at the world `a`, `□ₜp` holds vacuously
because agent `true` sees nothing, while `□_f p` fails because the successor `b`
refutes `p`. -/
theorem Incl_not_in_Kn : ¬ (⊢ₘ[Kn] imp (box true p) (box false p)) :=
  not_deriv_of_counterexample_on Kn_sound (fullUniverse Two) RK (fun _ => onlyA2) Two.a
    trivial trivial (by simp [Multi.eval, RK, arrow, onlyA2, fullUniverse, Two.forall_iff])

/-- S5ₙ proves T for every agent and every formula, by one application of
`Deriv.ax`; stated for arbitrary atom and agent types and hypotheses, as the
Isabelle `T_in_S5n` is. -/
theorem T_in_S5n {Atom : Type _} {Agent : Type _} (i : Agent) (φ : Formula Atom Agent)
    {Γ : Hyps Atom Agent} : Γ ⊢ₘ[S5n] imp (box i φ) φ :=
  Deriv.ax (Or.inl ⟨i, Schema.T.intro i φ⟩)

/-- S5ₙ does not prove the interaction axiom: at `a`, `□ₜp` holds since `a` sees
only itself under the identity, and `□_f p` fails at the other world.  The axiom
is therefore a genuine addition and not a consequence of knowledge. -/
theorem Incl_not_in_S5n : ¬ (⊢ₘ[S5n] imp (box true p) (box false p)) :=
  not_deriv_of_counterexample_on S5n_sound (fullUniverse Two) RS (fun _ => onlyA2) Two.a
    RS_equivalence trivial
    (by simp [Multi.eval, RS, universalTwo, onlyA2, fullUniverse, Two.forall_iff])

/-- The interaction logic proves a consequence of its axiom, by completeness:
the relation of `false` is contained in that of `true`. -/
theorem KIncl_twice :
    ⊢ₘ[KIncl true false] imp (box true (box true p)) (box false (box false p)) :=
  (KIncl_iff true false).mpr fun _ _ _ _ w hR _ hb v hv hwv u hu hvu =>
    hb v hv (hR w v hwv) u hu (hR v u hvu)

/-- By soundness and completeness of Kₙ for the maximal shallow embedding, the
interaction axiom is not valid there either. -/
theorem Incl_not_maxValid :
    ¬ ∀ (World : Type) (W : Universe World) (R : Relations Bool World)
      (V : Valuation Unit World) (w : World), True → W w →
        toMax World (imp (box true p) (box false p)) W R V w :=
  fun h => Incl_not_in_Kn (Kn_iff_maxValid.mpr h)

/-! ## The bridge -/

/-- Forwards: the unimodal distribution axiom gives the multimodal one for the
agent `()`. -/
theorem k_embed_in_Kn (φ ψ : Deep.Formula Unit) :
    ⊢ₘ[Kn] Bridge.embed (Deep.Formula.imp (Deep.Formula.box (Deep.Formula.imp φ ψ))
      (Deep.Formula.imp (Deep.Formula.box φ) (Deep.Formula.box ψ))) :=
  Bridge.deriv_embed_iff.mp (Deep.Calculus.Deriv.k φ ψ)

/-- Backwards: T is not a multimodal theorem of K with one agent, because it is
not a unimodal one. -/
theorem T_not_in_Kn_one :
    ¬ (⊢ₘ[Kn] Bridge.embed (Deep.Formula.imp (Deep.Formula.box PML.Tests.Calculus.p)
      PML.Tests.Calculus.p)) :=
  fun h => PML.Tests.Calculus.T_not_in_K (Bridge.deriv_embed_iff.mpr h)

/-- Forwards for S5: the unimodal T instance becomes the T instance of the
agent `()`. -/
theorem T_in_S5n_one :
    ⊢ₘ[S5n] Bridge.embed (Deep.Formula.imp (Deep.Formula.box PML.Tests.Calculus.p)
      PML.Tests.Calculus.p) :=
  Bridge.deriv_embed_iff_S5.mp
    (Deep.Calculus.Deriv.weaken_logic Deep.Calculus.KT_sub_S5
      (Deep.Calculus.Deriv.ax (Deep.Calculus.Schema.T.intro PML.Tests.Calculus.p)))

/-- Backwards for S5: modal collapse is not a multimodal theorem of S5 with one
agent, because it is not a unimodal one. -/
theorem collapse_not_in_S5n_one :
    ¬ (⊢ₘ[S5n] Bridge.embed (Deep.Formula.imp PML.Tests.Calculus.p
      (Deep.Formula.box PML.Tests.Calculus.p))) :=
  fun h => PML.Tests.Sahlqvist.Tr_not_in_S5 (Bridge.deriv_embed_iff_S5.mpr h)

end PML.Tests.Multi
