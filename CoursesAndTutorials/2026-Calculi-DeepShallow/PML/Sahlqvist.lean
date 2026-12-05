-- Christoph Benzmüller and Luca Pasetto, 2026
import PML.Substitution
import PML.Compactness

/-!
# Further Sahlqvist logics: S4.3, density, and Tr

Parallel Isabelle/HOL theory: `Isabelle/FaithfulPMLinHOL/Calculi/PMLinHOL_poly_sahlqvist.thy`.

Three further schemata are added on the existing apparatus, each with its
frame condition, soundness, canonical frame condition, completeness, strong
completeness, shallow transfer and substitution closure:

* `.3`, `□(□φ → ψ) ∨ □(□ψ → φ)`, for weak connectedness (any two successors
  of a world are comparable); with T and 4 it gives S4.3;
* density, `□□φ → □φ`, for dense frames (every edge factors through a
  world); alone it gives KDe;
* Tr, `φ → □φ`, for trivial frames (a world sees at most itself); with T it
  gives Triv.

The logics are bundled as `PML.Logic` values with `Logic.Canonical`
instances, so their completeness and transfer theorems are the generic ones,
as in `PML.Cube`.  The inclusions S4.2 ⊆ S4.3 ⊆ S5 are semantic, S5 ⊆ Triv
and KDe ⊆ KT are syntactic; `PML.Tests.Sahlqvist` proves them strict.

**The bounded universe.**  Of the three conditions only density is
*existential*: the intermediate world it provides must itself be admitted, so
`DenseOn` joins the `SerialOn` of `PML.Cube` and the `ConfluentOn` of
`PML.Extensions` as the third relativised existential condition of the
development, and for the same reason: a witness outside the admitted worlds
is no witness.  Weak connectedness and triviality are universal, like the
`Reflexive`, `Symmetric`, `Transitive` and `Euclidean` of T, B, 4 and 5;
they are relativised anyway, as
`WeaklyConnectedOn` and `TrivialOn`, because only the admitted successors are
visible to the box, and a condition asked of those alone is weaker, so
soundness against it is the stronger theorem.  All three frame classes
therefore constrain the universe, and all three collapse at `fullUniverse`,
which is what `weaklyConnectedOn_full_iff`, `denseOn_full_iff` and
`trivialOn_full_iff` say and what the shallow embeddings of `PML.Transfer`,
having no universe, see.  Those three equivalences are also how this side
reaches a relativised condition from an unrelativised one: the monotonicity
lemmas `weaklyConnectedOn_of_weaklyConnected` and `trivialOn_of_trivial` of
the Isabelle theory have no counterpart here, every use being at the full
universe, where `(denseOn_full_iff _).mpr` and its companions suffice.

**Why `.3` takes no `y = z` disjunct.**  The textbooks state weak
connectedness with a third disjunct, `R y z ∨ y = z ∨ R z y`.  The development
omits it, and `Dot3_correspondence` is why: the form without it is the exact
correspondent of `.3`, so adding the disjunct would weaken the condition past
what the schema demands.  It would also cost soundness, which
`Dot3_not_sound_weaklyConnectedTextbookOn` of `PML.Tests.Sahlqvist` shows on one
edge `0 → 1`: the two
successors of `0` coincide, so the textbook form holds by the new disjunct,
while `1` sees nothing, so `□φ` holds and `φ` fails there and the instance fails
at `0`.  The two forms agree exactly on reflexive frames, by
`weaklyConnectedTextbookOn_of_weaklyConnectedOn` and
`weaklyConnectedOn_of_weaklyConnectedTextbookOn`, which is what a textbook
carrying T throughout may rely on and this development, which states `.3` over
K, may not.

**Two kinds of canonical-model argument.**  Weak connectedness and triviality
of the canonical relation follow from the closure properties of maximal
members alone, so `canonR_weaklyConnected` and `canonR_trivial` are proved in
`PML.Deep.ModelExistence` from `IsACC Ax C` and hold for every abstract
consistency class admitting the schema concerned.  Density does not: it needs
the box projection of a world together with the diamonds of the members of a
successor to be consistent, an argument about the calculus, through `impList`,
which no abstract consistency class mentions.  So `canonR_dense` is stated for
`Consistent Ax` and lives in `PML.Deep.Completeness`, where the two list
lemmas it uses are proved with
`thm_of_valid`, the semantic shortcut that turns a validity into a theorem —
its only use in the development.  Confluence forces the same split in
`PML.Extensions`.

**Reading the proofs.**  `undia` removes an outer diamond by matching the
pattern `neg (box (neg θ))`, because `◇` is a derived connective and not a
constructor of `Formula`; `undia_diamond` is then `rfl`, and
`map_diamond_undia` is a structural recursion over the list written with the
equation compiler.  The consistency argument inside `canonR_dense` splits a
list with `List.filter (fun χ => decide …)` under `classical`: Lean's
`List.filter` takes a `Bool`-valued predicate, so an undecidable proposition
reaches it
through `decide` and a local classical instance, where Isabelle's `filter`
takes the HOL predicate directly.  Every theorem is schematic in the atom type, the
Lindenbaum lemma running
through `zorn`.  The closure under *substitution* below is mirrored there
declaration for declaration, being a fact about the schemata rather than
about the atom type; the theory also carries the thirteen substitution-closure
theorems of `PML.Substitution` for D, G, Alt1 and the ten logics beyond the
nine of `PML.Calculus`, which `PMLinHOL_poly_substitution` cannot see because
it imports neither the cube nor the extensions.

**Names.**  Lean's `Schema` is a namespace where the Isabelle names are flat,
so `Schema.Dot3`, `Schema.Dense` and `Schema.Tr` are `SchemaDot3`,
`SchemaDense` and `SchemaTr` there, `Schema.Dot3.intro` is `SchemaDot3_intro`,
and `Schema.Dense_substClosed` is `SchemaDense_substClosed`, as
`Schema.D_substClosed`, `Schema.G_substClosed` and `Schema.Alt1_substClosed`
are `SchemaD_substClosed`, `SchemaG_substClosed` and `SchemaAlt1_substClosed`
there; the ten logic closure theorems and
`weaklyConnectedOn_of_symmetric_transitive` keep their names unchanged.  The flattening
is also what the namespaces absorb here: the frame condition `PML.Dense` and
the schema `Schema.Dense` are two declarations of one short name, and only the
second is renamed on the other side.  The three logics take the suffix `P` of
the polymorphic Isabelle chain, becoming `S4_3P`, `KDeP` and `TrivP`, while
the six frame conditions keep their capitalised Lean names; the three bundles
become interpretations qualified by the schema name, so `Logic.S4_3.complete`
is `S4_3P.complete`.  Each of `canonR_weaklyConnected`, `canonR_trivial` and
`canonR_dense` becomes a pair there, one for the plain condition and one for
the relativised one, the Isabelle locale having two canonicity assumptions
where `Logic.Canonical` has one.
-/

/-! ## Weak connectedness, density and triviality -/

namespace PML

universe u

variable {World : Type u}

/-- Weak connectedness: two successors of a world are comparable. -/
def WeaklyConnected (R : Relation World) : Prop :=
  ∀ x y z, R x y → R x z → R y z ∨ R z y

/-- Weak connectedness on the admitted worlds.  It includes the case `y = z`,
which is the exact correspondent of `.3` and harmless on reflexive frames. -/
def WeaklyConnectedOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x y z, W x → W y → W z → R x y → R x z → R y z ∨ R z y

/-- Density: every edge factors through a world. -/
def Dense (R : Relation World) : Prop :=
  ∀ x z, R x z → ∃ y, R x y ∧ R y z

/-- Density within a universe: the intermediate world must be admitted.  This
is the frame condition of the density schema under the bounded quantification of
the embeddings. -/
def DenseOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x z, W x → W z → R x z → ∃ y, W y ∧ R x y ∧ R y z

/-- Triviality: a world sees at most itself. -/
def Trivial (R : Relation World) : Prop :=
  ∀ x y, R x y → x = y

/-- Triviality on the admitted worlds. -/
def TrivialOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x y, W x → W y → R x y → x = y

/-- On the full universe the relative condition is the plain one:
`WeaklyConnectedOn` is `WeaklyConnected`. -/
theorem weaklyConnectedOn_full_iff (R : Relation World) :
    WeaklyConnectedOn (fullUniverse World) R ↔ WeaklyConnected R :=
  ⟨fun h x y z hxy hxz => h x y z True.intro True.intro True.intro hxy hxz,
   fun h x y z _ _ _ hxy hxz => h x y z hxy hxz⟩

theorem denseOn_full_iff (R : Relation World) :
    DenseOn (fullUniverse World) R ↔ Dense R := by
  constructor
  · intro h x z hxz
    obtain ⟨y, _, hxy, hyz⟩ := h x z True.intro True.intro hxz
    exact ⟨y, hxy, hyz⟩
  · intro h x z _ _ hxz
    obtain ⟨y, hxy, hyz⟩ := h x z hxz
    exact ⟨y, True.intro, hxy, hyz⟩

theorem trivialOn_full_iff (R : Relation World) :
    TrivialOn (fullUniverse World) R ↔ Trivial R :=
  ⟨fun h x y hxy => h x y True.intro True.intro hxy, fun h x y _ _ hxy => h x y hxy⟩

/-- The textbook form of weak connectedness carries a third disjunct `y = z`.
It is implied by the form above and it is not equivalent to it: a frame in which
`x` sees `y` and `y` sees nothing satisfies the textbook form by that disjunct
and refutes `.3`, which is `Dot3_not_sound_weaklyConnectedTextbookOn` of
`PML.Tests.Sahlqvist`.
Over reflexive frames the two coincide, the disjunct `y = z` giving `R y z`,
which is why a textbook that assumes reflexivity throughout may carry it. -/
def WeaklyConnectedTextbookOn (W : Universe World) (R : Relation World) : Prop :=
  ∀ x y z, W x → W y → W z → R x y → R x z → R y z ∨ y = z ∨ R z y

/-- The weaker form follows from the stronger one, and on reflexive frames it
gives the stronger one back. -/
theorem weaklyConnectedTextbookOn_of_weaklyConnectedOn {W : Universe World}
    {R : Relation World} (h : WeaklyConnectedOn W R) : WeaklyConnectedTextbookOn W R := by
  intro x y z hx hy hz hxy hxz
  rcases h x y z hx hy hz hxy hxz with hyz | hzy
  · exact Or.inl hyz
  · exact Or.inr (Or.inr hzy)

theorem weaklyConnectedOn_of_weaklyConnectedTextbookOn {W : Universe World}
    {R : Relation World} (hrefl : Reflexive R) (h : WeaklyConnectedTextbookOn W R) :
    WeaklyConnectedOn W R := by
  intro x y z hx hy hz hxy hxz
  rcases h x y z hx hy hz hxy hxz with hyz | rfl | hzy
  · exact Or.inl hyz
  · exact Or.inl (hrefl y)
  · exact Or.inr hzy

/-- On reflexive frames weak connectedness implies confluence, on every
universe: of two comparable successors, the later one is the common
successor. -/
theorem confluentOn_of_weaklyConnectedOn {R : Relation World} {W : Universe World}
    (hrefl : Reflexive R) (h : WeaklyConnectedOn W R) : ConfluentOn W R := by
  intro x y z hx hy hz hxy hxz
  rcases h x y z hx hy hz hxy hxz with hyz | hzy
  · exact ⟨z, hz, hyz, hrefl z⟩
  · exact ⟨y, hy, hrefl y, hzy⟩

/-- Symmetry and transitivity alone make a relation weakly connected on every
universe: of two successors `y` and `z` of `x`, the first sees the second by
symmetry and transitivity.  Reflexivity is not used, and the same is true of
confluence: `R y y` follows from `R x y` by symmetry and transitivity as well,
so `confluentOn_of_symmetric_transitive` of `PML.Extensions` is stated from the
same two conditions.  The relativised `confluentOn_of_weaklyConnectedOn` above is
the one that really needs reflexivity, its witness coming from the
weak-connectedness disjunction rather than from the two successors. -/
theorem weaklyConnectedOn_of_symmetric_transitive {R : Relation World}
    (hsym : Symmetric R) (htrans : Transitive R) (W : Universe World) :
    WeaklyConnectedOn W R :=
  fun _ _ _ _ _ _ hxy hxz => Or.inl (htrans (hsym hxy) hxz)

/-- Equivalence relations are weakly connected on every universe, the corollary
in the shape the S5 call site asks for. -/
theorem weaklyConnectedOn_of_equivalence {R : Relation World}
    (h : Deep.Soundness.EquivalenceFrame R) (W : Universe World) : WeaklyConnectedOn W R :=
  weaklyConnectedOn_of_symmetric_transitive h.2.1 h.2.2 W

end PML

/-! ## The schemata and the logics -/

namespace PML.Deep.Calculus

universe v

open PML.Deep
open PML.Deep.Formula
open scoped PML.DeepModal

variable {Atom : Type v}

namespace Schema

/-- The schema `.3`: `□(□φ → ψ) ∨ □(□ψ → φ)`. -/
def Dot3 : Schema Atom := fun χ => ∃ φ ψ,
  χ = disj (box (imp (box φ) ψ)) (box (imp (box ψ) φ))

/-- The density schema `□□φ → □φ`. -/
def Dense : Schema Atom := fun χ => ∃ φ, χ = imp (box (box φ)) (box φ)

/-- The schema Tr: `φ → □φ`. -/
def Tr : Schema Atom := fun χ => ∃ φ, χ = imp φ (box φ)

theorem Dot3.intro (φ ψ : Formula Atom) :
    Dot3 (disj (box (imp (box φ) ψ)) (box (imp (box ψ) φ))) := ⟨φ, ψ, rfl⟩
theorem Dense.intro (φ : Formula Atom) : Dense (imp (box (box φ)) (box φ)) := ⟨φ, rfl⟩
theorem Tr.intro (φ : Formula Atom) : Tr (imp φ (box φ)) := ⟨φ, rfl⟩

theorem Dot3_substClosed : (Dot3 (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, ψ, rfl⟩; exact ⟨Formula.subst σ φ, Formula.subst σ ψ, rfl⟩
theorem Dense_substClosed : (Dense (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩
theorem Tr_substClosed : (Tr (Atom := Atom)).SubstClosed := by
  rintro σ χ ⟨φ, rfl⟩; exact ⟨Formula.subst σ φ, rfl⟩

end Schema

/-- S4.3: S4 with `.3`, the logic of the reflexive transitive weakly
connected frames. -/
def S4_3 : Schema Atom := Schema.T ∪ Schema.Four ∪ Schema.Dot3

/-- KDe: K with the density schema. -/
def KDe : Schema Atom := Schema.Dense

/-- Triv: T with Tr, the logic of the frames in which every world sees exactly
itself. -/
def Triv : Schema Atom := Schema.T ∪ Schema.Tr


/-- S4 is contained in S4.3 and KT in Triv, by inclusion of the schema sets. -/
theorem S4_sub_S4_3 : ∀ χ : Formula Atom, S4 χ → S4_3 χ := fun _ h => Or.inl h
theorem KT_sub_Triv : ∀ χ : Formula Atom, KT χ → Triv χ := fun _ h => Or.inl h

/-- Each of the three logics is closed under uniform substitution. -/
theorem S4_3_substClosed : (S4_3 (Atom := Atom)).SubstClosed :=
  (Schema.T_substClosed.union Schema.Four_substClosed).union Schema.Dot3_substClosed
theorem KDe_substClosed : (KDe (Atom := Atom)).SubstClosed := Schema.Dense_substClosed
theorem Triv_substClosed : (Triv (Atom := Atom)).SubstClosed :=
  Schema.T_substClosed.union Schema.Tr_substClosed

/-! ## Syntactic inclusions -/

/-- Every theorem of KDe is a theorem of KT: a density instance `□□φ → □φ` is
the T instance for `□φ`. -/
theorem KT_of_KDe {Γ : Hyps Atom} {φ : Formula Atom} (h : Γ ⊢[KDe] φ) : Γ ⊢[KT] φ :=
  Deriv.weaken_axioms (fun _ hχ => by
    obtain ⟨ψ, rfl⟩ := hχ; exact Deriv.ax (Schema.T.intro (box ψ))) h

/-- Every theorem of S5 is a theorem of Triv: a T instance is an axiom of Triv,
and the 5 instance `◇φ → □◇φ` is the Tr instance for `◇φ`. -/
theorem Triv_of_S5 {Γ : Hyps Atom} {φ : Formula Atom} (h : Γ ⊢[S5] φ) : Γ ⊢[Triv] φ :=
  Deriv.weaken_axioms (fun _ hχ => hχ.elim (fun hT => Deriv.ax (Or.inl hT))
    (fun ⟨ψ, hψ⟩ => Deriv.ax (Or.inr ⟨diamond ψ, hψ⟩))) h

end PML.Deep.Calculus

/-! ## Soundness -/

namespace PML.Deep.Soundness

universe u v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open scoped PML.DeepModal

variable {Atom : Type v} {World : Type u}

/-- `.3` is valid on weakly connected frames. -/
theorem Dot3_sound : SchemaSoundOn World WeaklyConnectedOn (Schema.Dot3 (Atom := Atom)) := by
  rintro χ ⟨φ, ψ, rfl⟩ W R V w hwc hw
  simp only [disj, eval]
  intro h₁ z hz hwz hboxψ
  apply Classical.byContradiction
  intro hφz
  apply h₁
  intro y hy hwy hboxφ
  rcases hwc w y z hw hy hz hwy hwz with hyz | hzy
  · exact absurd (hboxφ z hz hyz) hφz
  · exact hboxψ y hy hzy

/-- Density is valid on frames that are dense within the admitted worlds. -/
theorem Dense_sound : SchemaSoundOn World DenseOn (Schema.Dense (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w hden hw hbb z hz hwz
  obtain ⟨y, hy, hwy, hyz⟩ := hden w z hw hz hwz
  exact hbb y hy hwy z hz hyz

/-- Tr is valid on trivial frames. -/
theorem Tr_sound : SchemaSoundOn World TrivialOn (Schema.Tr (Atom := Atom)) := by
  rintro χ ⟨φ, rfl⟩ W R V w htr hw hφ v hv hwv
  rw [← htr w v hw hv hwv]
  exact hφ

/-- S4.3 is sound for the reflexive transitive frames that are weakly connected
within the admitted worlds. -/
theorem S4_3_sound :
    SchemaSoundOn World (fun W R => Reflexive R ∧ Transitive R ∧ WeaklyConnectedOn W R)
      (S4_3 (Atom := Atom)) :=
  SchemaSoundOn.union
    (SchemaSoundOn.union (T_sound.toFrames.mono fun _ _ h => h.1)
      (Four_sound.toFrames.mono fun _ _ h => h.2.1))
    (Dot3_sound.mono fun _ _ h => h.2.2)

theorem KDe_sound : SchemaSoundOn World DenseOn (KDe (Atom := Atom)) := Dense_sound

theorem Triv_sound :
    SchemaSoundOn World (fun W R => Reflexive R ∧ TrivialOn W R) (Triv (Atom := Atom)) :=
  SchemaSoundOn.union (T_sound.toFrames.mono fun _ _ h => h.1) (Tr_sound.mono fun _ _ h => h.2)

/-! ## Frame correspondence for .3, density and Tr -/

/-- `WeaklyConnectedOn` is the exact correspondent of `.3`, in the sense of
`ValidOnFrame` of `PML.Cube`, as soon as two atoms are available.  Let `y` and
`z` be admitted successors of an admitted `x` that are incomparable, let `a`
hold exactly at the admitted successors of `z` and `b` exactly at those of `y`.
Then `□a` holds at `z` and `b` fails there, so the first disjunct fails at `x`;
and `□b` holds at `y` and `a` fails there, so the second fails too.  Two atoms
are needed, not one: `y` and `z` may share an admitted successor, where the two
minimal valuations overlap and a single atom cannot carry both. -/
theorem Dot3_correspondence {a b : Atom} (hab : a ≠ b)
    (W : Universe World) (R : Relation World) :
    ValidOnFrame W R (Schema.Dot3 (Atom := Atom)) ↔ WeaklyConnectedOn W R := by
  constructor
  · intro h x y z hx hy hz hxy hxz
    have hD := h _ (Schema.Dot3.intro (Formula.atom a) (Formula.atom b))
      (fun c v => (c = a ∧ W v ∧ R z v) ∨ (c = b ∧ W v ∧ R y v)) x hx
    simp only [disj, eval] at hD
    apply Classical.byContradiction
    intro hno
    have h1 : ¬ R y z := fun hc => hno (Or.inl hc)
    have h2 : ¬ R z y := fun hc => hno (Or.inr hc)
    refine hD (fun hA => ?_) y hy hxy (fun u hu hyu => Or.inr ⟨trivial, hu, hyu⟩) |>.elim ?_ ?_
    · rcases hA z hz hxz (fun u hu hzu => Or.inl ⟨trivial, hu, hzu⟩) with ⟨hba, _⟩ | ⟨_, _, hyz⟩
      · exact hab hba.symm
      · exact h1 hyz
    · exact fun hc => h2 hc.2.2
    · exact fun hc => hab hc.1
  · intro h
    exact validOnFrame_of_schemaSoundOn Dot3_sound h

/-- `DenseOn` is the exact correspondent of the density schema.  Let `R x z`
hold between admitted worlds with no admitted intermediate world, and let the
atom fail at `z` alone.  Then `□φ` fails at `x`, while `□□φ` holds there, since
an admitted successor of an admitted successor of `x` that were `z` would be the
missing intermediate world. -/
theorem Dense_correspondence [Nonempty Atom] (W : Universe World) (R : Relation World) :
    ValidOnFrame W R (Schema.Dense (Atom := Atom)) ↔ DenseOn W R := by
  constructor
  · intro h x z hx hz hxz
    obtain ⟨a⟩ := ‹Nonempty Atom›
    apply Classical.byContradiction
    intro hno
    have hD := h _ (Schema.Dense.intro (Formula.atom a)) (fun _ v => v ≠ z) x hx
    exact hD (fun y hy hxy u hu hyu hc => hno ⟨y, hy, hxy, hc ▸ hyu⟩) z hz hxz rfl
  · intro h
    exact validOnFrame_of_schemaSoundOn Dense_sound h

/-- `TrivialOn` is the exact correspondent of Tr.  Let `x` see an admitted `y`
other than itself, and let the atom hold at `x` alone.  Then `φ` holds at `x`,
so Tr gives `□φ` there, and reading that at `y` gives `y = x`. -/
theorem Tr_correspondence [Nonempty Atom] (W : Universe World) (R : Relation World) :
    ValidOnFrame W R (Schema.Tr (Atom := Atom)) ↔ TrivialOn W R := by
  constructor
  · intro h x y hx hy hxy
    obtain ⟨a⟩ := ‹Nonempty Atom›
    have hT := h _ (Schema.Tr.intro (Formula.atom a)) (fun _ v => v = x) x hx
    exact (hT rfl y hy hxy).symm
  · intro h
    exact validOnFrame_of_schemaSoundOn Tr_sound h

/-! ## The three logics as bundles -/

/-- S4.3 as a bundle. -/
def _root_.PML.Deep.Logic.S4_3 : Logic.{u, v} Atom :=
  ⟨Calculus.S4_3, fun _ W R => Reflexive R ∧ Transitive R ∧ WeaklyConnectedOn W R,
    fun _ => S4_3_sound⟩
/-- KDe as a bundle. -/
def _root_.PML.Deep.Logic.KDe : Logic.{u, v} Atom :=
  ⟨Calculus.KDe, fun _ W R => DenseOn W R, fun _ => KDe_sound⟩
/-- Triv as a bundle. -/
def _root_.PML.Deep.Logic.Triv : Logic.{u, v} Atom :=
  ⟨Calculus.Triv, fun _ W R => Reflexive R ∧ TrivialOn W R, fun _ => Triv_sound⟩

end PML.Deep.Soundness

/-! ## Weak connectedness and triviality of the canonical model -/

namespace PML.Deep.ModelExistence

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.AbstractConsistency

variable {Atom : Type v} {Ax : Schema Atom} {C : FormulaSet Atom → Prop}

section
variable (hC : IsACC Ax C)
include hC

/-- The canonical relation is weakly connected when the class admits `.3`. If
two successors `H₁`, `H₂` were incomparable, there would be `□φ ∈ H₁` with
`φ ∉ H₂` and `□ψ ∈ H₂` with `ψ ∉ H₁`; the `.3` instance for `φ, ψ` in `H`
puts `□φ → ψ` into `H₁` or `□ψ → φ` into `H₂`. -/
theorem canonR_weaklyConnected (h3 : ∀ χ, Schema.Dot3 χ → Ax χ) :
    WeaklyConnected (canonR C) := by
  intro H H₁ H₂ h₁ h₂
  apply Classical.byContradiction
  intro hno
  have hn₁ : ¬ canonR C H₁ H₂ := fun h => hno (Or.inl h)
  have hn₂ : ¬ canonR C H₂ H₁ := fun h => hno (Or.inr h)
  obtain ⟨φ, hφ⟩ : ∃ φ, H₁.1 (box φ) ∧ ¬ H₂.1 φ :=
    Classical.byContradiction fun hex => hn₁ fun φ hb =>
      Classical.byContradiction fun hn => hex ⟨φ, hb, hn⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ, H₂.1 (box ψ) ∧ ¬ H₁.1 ψ :=
    Classical.byContradiction fun hex => hn₂ fun ψ hb =>
      Classical.byContradiction fun hn => hex ⟨ψ, hb, hn⟩
  have hax : H.1 (disj (box (imp (box φ) ψ)) (box (imp (box ψ) φ))) :=
    H.2.ax hC (h3 _ ⟨φ, ψ, rfl⟩)
  rcases H.2.imp_elim hC hax with h | h
  · exact hψ.2 (H₁.2.mp hC (h₁ _ (H.2.negneg hC h)) hφ.1)
  · exact hφ.2 (H₂.2.mp hC (h₂ _ h) hψ.1)

/-- The canonical relation is trivial when the class admits Tr: a successor
contains the predecessor by Tr, and is contained in it by maximality. -/
theorem canonR_trivial (hTr : ∀ χ, Schema.Tr χ → Ax χ) : Trivial (canonR C) := by
  intro H H' hR
  have sub : ∀ φ, H.1 φ → H'.1 φ := fun φ hφ =>
    hR φ (H.2.mp hC (H.2.ax hC (hTr _ (Schema.Tr.intro φ))) hφ)
  refine Subtype.ext (funext fun φ => propext ⟨sub φ, fun hφ' => ?_⟩)
  rcases H.2.complete hC φ with h | h
  · exact h
  · exact False.elim (H'.2.not_both hC hφ' (sub _ h))

end

end PML.Deep.ModelExistence

namespace PML.Deep.Completeness

universe v

open PML
open PML.Deep
open PML.Deep.Formula
open PML.Deep.Calculus
open PML.Deep.Calculus.Deriv
open PML.Deep.AbstractConsistency
open PML.Deep.ModelExistence
open PML.Deep.Soundness
open scoped PML.DeepModal

variable {Atom : Type v}

section Density
variable {Ax : Schema Atom}

/-! ## Removing an outer diamond -/

/-- Removes an outer diamond.  Since `◇` is the derived connective `¬□¬`, the
pattern is spelt out in terms of the constructors. -/
def undia : Formula Atom → Formula Atom
  | neg (box (neg θ)) => θ
  | χ => χ

/-- `undia` undoes `diamond`. -/
theorem undia_diamond (θ : Formula Atom) : undia (diamond θ) = θ := rfl

/-- A list all of whose members are diamonds is the list of the diamonds of the
list of their bodies. -/
theorem map_diamond_undia :
    ∀ {L : List (Formula Atom)}, (∀ χ ∈ L, ∃ θ, χ = diamond θ) → (L.map undia).map diamond = L
  | [], _ => rfl
  | χ :: L, h => by
      obtain ⟨θ, rfl⟩ := h χ (List.mem_cons_self ..)
      show diamond (undia (diamond θ)) :: (L.map undia).map diamond = diamond θ :: L
      rw [undia_diamond, map_diamond_undia fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)]

/-! ## Two list lemmas, proved semantically -/

/-- If the diamonds of `Θ` jointly imply falsity, then `□¬⋀Θ`: every admitted
successor refutes one member of `Θ`, because the diamond of that member
fails. -/
theorem valid_impList_diamond (φ : Formula Atom) (Θ : List (Formula Atom)) (World : Type v) :
    Valid World (imp (impList (Θ.map diamond) (neg (imp φ φ)))
      (box (neg (conjList (imp φ φ) Θ)))) := by
  intro W R V w _ himp v hv hwv hconj
  rw [eval_conjList] at hconj
  refine (eval_impList W R V w _ _).mp himp ?_ (fun h => h)
  intro χ hχ
  obtain ⟨θ, hθ, rfl⟩ := List.mem_map.mp hχ
  intro hbox
  exact hbox v hv hwv (hconj.2 θ hθ)

/-- The members of `Θ` imply their conjunction. -/
theorem valid_impList_conjList (φ : Formula Atom) (Θ : List (Formula Atom)) (World : Type v) :
    Valid World (impList Θ (conjList (imp φ φ) Θ)) := by
  intro W R V w _
  rw [eval_impList, eval_conjList]
  exact fun hΘ => ⟨fun h => h, hΘ⟩

/-! ## Density of the canonical model -/

/-- The canonical relation of the consistent sets is dense when the logic
contains the density schema.  For `H R H'`, the set of the box projection of
`H` and the diamonds of the members of `H'` is consistent: an inconsistency
gives `⊢ ⋀L₁ → □¬⋀Θ` with `□L₁ ⊆ H` and `Θ ⊆ H'`, so `□□¬⋀Θ ∈ H`, by density
`□¬⋀Θ ∈ H`, and `¬⋀Θ ∈ H'`, against `⋀Θ ∈ H'`.  A maximal extension is the
intermediate world. -/
theorem canonR_dense (hDe : ∀ χ, Schema.Dense χ → Ax χ) : Dense (canonR (Consistent Ax)) := by
  intro H H' hR
  let S : FormulaSet Atom := fun χ => H.1 (box χ) ∨ ∃ θ, χ = diamond θ ∧ H'.1 θ
  have hcons : Consistent Ax S := by
    rintro ⟨L, φ, hL, d₁, d₂⟩
    classical
    let L₁ := L.filter (fun χ => decide (H.1 (box χ)))
    let L₂ := L.filter (fun χ => decide (¬ H.1 (box χ)))
    have hL₁ : ∀ χ ∈ L₁, H.1 (box χ) := fun χ hχ => by
      simpa using (List.mem_filter.mp hχ).2
    have hL₂ : ∀ χ ∈ L₂, ∃ θ, χ = diamond θ ∧ H'.1 θ := fun χ hχ => by
      have hm := List.mem_filter.mp hχ
      have hn : ¬ H.1 (box χ) := by simpa using hm.2
      exact (hL χ hm.1).resolve_left hn
    have hsub : ∀ χ ∈ L, χ ∈ L₂ ++ L₁ := fun χ hχ => by
      by_cases hb : H.1 (box χ)
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hχ, by simpa using hb⟩)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hχ, by simpa using hb⟩)
    let ψ : Formula Atom := neg (imp φ φ)
    have dψ : ⊢[Ax] impList (L₂ ++ L₁) ψ :=
      impList_mp _ (impList_apply _ (explosion φ ψ) (impList_mono hsub d₂))
        (impList_mono hsub d₁)
    rw [impList_append] at dψ
    let Θ := L₂.map undia
    have hΘ : Θ.map diamond = L₂ :=
      map_diamond_undia fun χ hχ => (hL₂ χ hχ).elim fun θ h => ⟨θ, h.1⟩
    have hΘmem : ∀ θ ∈ Θ, H'.1 θ := fun θ hθ => by
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.mp hθ
      obtain ⟨θ₀, rfl, h₀⟩ := hL₂ χ hχ
      exact h₀
    let θs := conjList (imp φ φ) Θ
    have hX : ⊢[Ax] imp (impList L₂ ψ) (box (neg θs)) := by
      rw [← hΘ]; exact thm_of_valid (valid_impList_diamond φ Θ)
    have hbb : H.1 (box (box (neg θs))) :=
      maximal_mem_of_impList H.2 (L := L₁.map box)
        (fun χ hχ => by
          obtain ⟨χ', hχ', rfl⟩ := List.mem_map.mp hχ
          exact hL₁ χ' hχ')
        (impList_box _ (impList_apply _ hX dψ))
    have hb : H.1 (box (neg θs)) :=
      H.2.mp consistent_acc (H.2.ax consistent_acc (hDe _ (Schema.Dense.intro (neg θs)))) hbb
    have hp : H'.1 θs :=
      maximal_mem_of_impList H'.2 hΘmem (thm_of_valid (valid_impList_conjList φ Θ))
    exact H'.2.not_both consistent_acc hp (hR _ hb)
  obtain ⟨Y, hY, hsub⟩ := lindenbaum consistent_acc hcons
  refine ⟨⟨Y, hY⟩, fun χ hχ => hsub χ (Or.inl hχ), fun χ hχ => ?_⟩
  apply Classical.byContradiction
  intro hn
  have hneg : H'.1 (neg χ) := H'.2.neg_of_not_mem consistent_acc hn
  exact not_box_and_diamond_neg consistent_acc.toIsACC₀ ⟨Y, hY⟩ χ hχ
    (hsub _ (Or.inr ⟨neg χ, rfl, hneg⟩))

end Density

/-! ## The canonical relations of S4.3, KDe and Triv -/

section CanonicalRelations
variable {Ax : Schema Atom}

/-- The canonical relation is reflexive, transitive and weakly connected when
`Ax` contains the schemata of S4.3. The hypothesis is an inclusion of schemata,
so the lemma applies to S4.3 itself and to its extension by global
hypotheses. -/
theorem canon_S4_3 (h : ∀ χ, S4_3 χ → Ax χ) :
    Reflexive (canonR (Consistent Ax)) ∧ Transitive (canonR (Consistent Ax)) ∧
      WeaklyConnectedOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) :=
  ⟨canon_KT fun _ hχ => h _ (Or.inl (Or.inl hχ)), canon_K4 fun _ hχ => h _ (Or.inl (Or.inr hχ)),
    (weaklyConnectedOn_full_iff _).mpr
      (canonR_weaklyConnected consistent_acc fun _ hχ => h _ (Or.inr hχ))⟩

theorem canon_KDe (h : ∀ χ, KDe χ → Ax χ) :
    DenseOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) :=
  (denseOn_full_iff _).mpr (canonR_dense h)

theorem canon_Triv (h : ∀ χ, Triv χ → Ax χ) :
    Reflexive (canonR (Consistent Ax)) ∧
      TrivialOn (fullUniverse (Canon Ax)) (canonR (Consistent Ax)) :=
  ⟨canon_KT fun _ hχ => h _ (Or.inl hχ),
    (trivialOn_full_iff _).mpr (canonR_trivial consistent_acc fun _ hχ => h _ (Or.inr hχ))⟩

end CanonicalRelations

instance : (Logic.S4_3 (Atom := Atom)).Canonical := ⟨canon_S4_3⟩
instance : (Logic.KDe (Atom := Atom)).Canonical := ⟨canon_KDe⟩
instance : (Logic.Triv (Atom := Atom)).Canonical := ⟨canon_Triv⟩


/-! ## Weak completeness -/

/-- Weak completeness of the three logics, each one application of
`Logic.complete` to the bundle of the logic concerned. -/
theorem S4_3_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (S4_3 (Atom := Atom)))
      (fun W R => Reflexive R ∧ Transitive R ∧ WeaklyConnectedOn W R) φ) : ⊢[S4_3] φ :=
  Logic.S4_3.complete h

theorem KDe_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (KDe (Atom := Atom))) DenseOn φ) : ⊢[KDe] φ :=
  Logic.KDe.complete h

theorem Triv_complete {φ : Formula Atom}
    (h : ValidOnFrames (Canon (Triv (Atom := Atom))) (fun W R => Reflexive R ∧ TrivialOn W R) φ) :
    ⊢[Triv] φ :=
  Logic.Triv.complete h

/-! ## Soundness and completeness combined -/

/-- S4.3 proves `φ` exactly when `φ` is valid on its frame class, at every world
type. -/
theorem S4_3_iff {φ : Formula Atom} :
    (⊢[S4_3] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => Reflexive R ∧ Transitive R ∧ WeaklyConnectedOn W R) φ :=
  Logic.S4_3.iff

theorem KDe_iff {φ : Formula Atom} :
    (⊢[KDe] φ) ↔ ∀ World : Type v, ValidOnFrames World DenseOn φ :=
  Logic.KDe.iff

theorem Triv_iff {φ : Formula Atom} :
    (⊢[Triv] φ) ↔ ∀ World : Type v,
      ValidOnFrames World (fun W R => Reflexive R ∧ TrivialOn W R) φ :=
  Logic.Triv.iff

/-- Every theorem of S4.2 is a theorem of S4.3, semantically: reflexive weakly
connected frames are confluent. -/
theorem S4_3_of_S4_2 {φ : Formula Atom} (h : ⊢[S4_2] φ) : ⊢[S4_3] φ :=
  Logic.le_of_frames Logic.S4_2 Logic.S4_3
    (fun _ _ _ hR => ⟨hR.1, hR.2.1, confluentOn_of_weaklyConnectedOn hR.1 hR.2.2⟩) h

/-- Every theorem of S4.3 is a theorem of S5, semantically: equivalence
relations are weakly connected. -/
theorem S5_of_S4_3 {φ : Formula Atom} (h : ⊢[S4_3] φ) : ⊢[S5] φ :=
  Logic.le_of_frames Logic.S4_3 Logic.S5
    (fun _ W _ hR => ⟨hR.1, hR.2.2, weaklyConnectedOn_of_equivalence hR W⟩) h

/-! ## Strong completeness for global consequence -/

/-- Strong completeness for global consequence, one application of
`Logic.strong_complete` to the bundle of each logic. -/
theorem S4_3_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (S4_3 (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (S4_3 (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (S4_3 (Atom := Atom)) Γ)),
      (Reflexive R ∧ Transitive R ∧ WeaklyConnectedOn W R) →
        (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[S4_3] φ :=
  Logic.S4_3.strong_complete h

theorem KDe_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (KDe (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (KDe (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (KDe (Atom := Atom)) Γ)),
      DenseOn W R → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[KDe] φ :=
  Logic.KDe.strong_complete h

theorem Triv_strong_complete {Γ : Hyps Atom} {φ : Formula Atom}
    (h : ∀ (W : Universe (CanonHyps (Triv (Atom := Atom)) Γ))
      (R : Relation (CanonHyps (Triv (Atom := Atom)) Γ))
      (V : Valuation Atom (CanonHyps (Triv (Atom := Atom)) Γ)),
      (Reflexive R ∧ TrivialOn W R) → (∀ γ, Γ γ → GlobalTrue W R V γ) → GlobalTrue W R V φ) :
    Γ ⊢[Triv] φ :=
  Logic.Triv.strong_complete h

/-! ## Soundness and completeness with respect to the shallow embeddings -/

/-- The maximal shallow embedding, which carries the universe, is characterised
by the class of bounded frames: S4.3 proves `φ` exactly when the maximal shallow
translation of `φ` holds at every admitted world of every reflexive transitive
frame weakly connected within the admitted worlds. -/
theorem S4_3_iff_maxValid {φ : Formula Atom} :
    (⊢[S4_3] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Reflexive R ∧ Transitive R ∧ WeaklyConnectedOn W R) → W w →
        Translation.toMax World φ W R V w :=
  Logic.S4_3.iff_maxValid

theorem S4_3_iff_minValid {φ : Formula Atom} :
    (⊢[S4_3] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Reflexive R ∧ Transitive R ∧ WeaklyConnected R) →
        MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.S4_3.iff_minValid_of_full fun _ R =>
    and_congr Iff.rfl (and_congr Iff.rfl (weaklyConnectedOn_full_iff R))

theorem KDe_iff_maxValid {φ : Formula Atom} :
    (⊢[KDe] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      DenseOn W R → W w → Translation.toMax World φ W R V w :=
  Logic.KDe.iff_maxValid

theorem KDe_iff_minValid {φ : Formula Atom} :
    (⊢[KDe] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      Dense R → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.KDe.iff_minValid_of_full fun _ R => denseOn_full_iff R

theorem Triv_iff_maxValid {φ : Formula Atom} :
    (⊢[Triv] φ) ↔ ∀ (World : Type v) (W : Universe World) (R : Relation World)
      (V : Valuation Atom World) (w : World),
      (Reflexive R ∧ TrivialOn W R) → W w → Translation.toMax World φ W R V w :=
  Logic.Triv.iff_maxValid

theorem Triv_iff_minValid {φ : Formula Atom} :
    (⊢[Triv] φ) ↔ ∀ (World : Type v) (R : Relation World) (V : Valuation Atom World),
      (Reflexive R ∧ Trivial R) → MinimalShallow.Valid (Translation.toMin R V φ) :=
  Logic.Triv.iff_minValid_of_full fun _ R => and_congr Iff.rfl (trivialOn_full_iff R)

end PML.Deep.Completeness
