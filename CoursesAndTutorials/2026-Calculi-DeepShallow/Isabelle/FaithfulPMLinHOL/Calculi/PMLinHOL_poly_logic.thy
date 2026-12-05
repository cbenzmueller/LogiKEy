(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Normal modal logics as bundles\label{sec:poly_logic}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Logic.lean\<close>, polymorphic in the
world type \<open>'w\<close> and the atom type \<open>'a\<close>.

Every logic of the development is given by three data: a schema set, a class of bounded frames,
and a proof that the schemata are sound for the class. Every completeness result rests on one
further fact: the canonical relation of each extension of the logic lies in the class. The Lean
module packages the first three as the structure \<open>Logic\<close> and the fourth as the class
\<open>Logic.Canonical\<close>, and then proves soundness, soundness for global consequence, weak completeness,
the soundness-and-completeness equivalence, strong completeness for global consequence, shallow
transfer and semantic inclusion \<^emph>\<open>once\<close>, for every logic. The named per-logic theorems keep their
statements; their proofs become applications of the generic theorems to one bundle value and one
canonicity fact per logic, which \<open>PMLinHOL_poly_completeness_tests\<close> demonstrates statement by
statement. A new logic needs exactly those two.

\<^bold>\<open>Why a locale, and why two.\<close> The Isabelle counterpart of a Lean structure that carries a
proof field is a \<^theory_text>\<open>locale\<close>, not a \<^theory_text>\<open>record\<close>. Two of the three fields of \<open>Logic\<close> rule a record
out on their own. The field \<open>sound\<close> is a \<^emph>\<open>proof\<close> obligation on the other two fields, which is
what a locale assumption is and what no record field can be; and the field \<open>frames\<close> is a family
of frame classes \<^emph>\<open>indexed by the world type\<close>, which no HOL record field can be either, whereas
the type of a locale parameter may contain a type variable of the locale. The counterpart of a
Lean \<^emph>\<open>instance\<close> of \<open>Logic.Canonical\<close> is then an \<^theory_text>\<open>interpretation\<close>, and the counterpart of
Lean's instance resolution --- which supplies \<open>Logic.complete\<close> for \<open>KT\<close> the moment one writes
it --- is that an interpretation deposits every theorem of the locale under the qualified name of
that logic. Lean's \<open>(Logic.KT).complete\<close> is therefore \<open>KTP.complete\<close> here: the locale \<^emph>\<open>is\<close> the
namespace that \<open>PMLinHOL_poly_calculi\<close> had to flatten by hand for constants.

There are two locales because \<open>Logic\<close> has two universe parameters and uses them differently. The
Lean header says it: \<open>u\<close> is for the world types, at which soundness is used, \<open>v\<close> is for the
atoms, and since completeness works in the canonical model, whose world type lives in the universe
of the atoms, \<open>Canonical\<close> and everything that depends on it is stated with the universe of the
atoms in both positions. In Isabelle the same split is forced, and more sharply: the frame class
of \<open>LogicP\<close> has the type \<open>'w FrameClass\<close> for an arbitrary world type \<open>'w\<close>, while the canonicity
assumption mentions \<open>canonRP\<close> and therefore pins the world type to \<open>'a Canon\<close>. So \<open>LogicP\<close> is
the bundle together with the two theorems that hold at every world type, \<open>valid\<close> and
\<open>sound_global\<close>, and \<open>CanonicalLogicP\<close> is that locale imported at the world type \<open>'a Canon\<close> and
extended by the canonicity assumption, carrying every theorem that needs the canonical model. The
nine logics of the Lean module are nine interpretations of \<open>CanonicalLogicP\<close>; the soundness field
of each at an arbitrary world type is the already proved \<open>K_sound\<close>, \<open>\<dots>\<close>, \<open>KTB4_sound\<close> of
\<open>PMLinHOL_poly_soundness\<close>, composed with \<open>SchemaSoundP_toFrames\<close>.

\<^bold>\<open>The canonicity assumption and the universe.\<close> Lean's \<open>Canonical.canon\<close> reads
\<open>L.frames (Canon Ax') (fullUniverse _) (canonR (Consistent Ax'))\<close>: its canonical worlds are the
subtype of the maximal members, so the full universe of that subtype already \<^emph>\<open>is\<close> the universe of
admitted worlds. Under the encoding fixed by \<open>PMLinHOL_poly_calculi\<close> the worlds are the formula
predicates themselves and the admitted ones are cut out by the universe predicate
\<open>CanonWorld (ConsistentP Ax')\<close>, so Lean's single universe splits into two: weak completeness goes
through \<open>completeness_of_frames\<close>, which evaluates the canonical model on \<open>fullUniverse\<close>, and
strong completeness through \<open>strong_completeness_of_frames\<close>, which evaluates it on
\<open>CanonWorld (ConsistentP (Ax \<squnion>\<^sup>p \<Gamma>))\<close>. Lean's one assumption therefore splits in two here,
\<open>canon\<close> for the first universe and \<open>canon_on\<close> for the second, and those are exactly the two
instances that the generic theorems below use. \<open>canon\<close> is Lean's assumption verbatim; \<open>canon_on\<close>
has no Lean counterpart, for the reason just given.

The alternative --- one assumption \<open>\<And>Ax' W. \<dots> \<Longrightarrow> C W (canonRP (ConsistentP Ax'))\<close> at an
\<^emph>\<open>arbitrary\<close> universe --- is the stronger reading, and it would cost nothing for the nine logics
of the Lean module, whose frame classes constrain the accessibility relation only and ignore the
universe argument. But it is not merely stronger than needed: a class that does constrain the
universe cannot satisfy it at all. \<open>SerialOn W (canonRP \<C>)\<close> is false for the universe
\<open>\<lambda>H. H = H\<^sub>0\<close> of a single maximal \<open>H\<^sub>0\<close> that does not see itself, so the five logics containing the
schema D of \<open>PMLinHOL_poly_cube\<close> --- whose frame condition is relative seriality, the one
existential condition of the modal cube --- would be shut out of the locale and would need a
near-duplicate of their own. With the two instances as the assumption, all fifteen logics of the
modal cube are interpretations of this one locale: the nine interpretations here and the eight of
\<open>PMLinHOL_poly_cube\<close>, one of which, \<open>KB5P\<close>, is a second presentation of a logic already present.

\<^bold>\<open>Validity over an arbitrary world type.\<close> Isabelle/HOL cannot quantify over types inside a
formula, so the Lean statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close> --- \<open>Logic.iff\<close>,
\<open>Logic.iff_maxValid\<close>, \<open>Logic.iff_minValid\<close> --- are stated at the canonical world type \<open>'a Canon\<close>,
which is the instance that completeness needs; validity at every world type implies validity
there, so nothing is lost. This is exactly what \<open>PMLinHOL_poly_completeness\<close> does with its
\<open>K_iff\<close>, \<open>KT_iff\<close>, \<open>\<dots>\<close>, and its header explains it.

\<^bold>\<open>Names.\<close> Those of the Lean module. The structure \<open>Logic\<close> and the class \<open>Logic.Canonical\<close> become the
locales \<open>LogicP\<close> and \<open>CanonicalLogicP\<close>; the \<open>P\<close> follows the convention of \<open>PMLinHOL_poly_calculi\<close>,
and the unsuffixed \<open>Logic\<close> would in any case be too generic a name to claim. The members of the
namespace \<open>Logic\<close> keep their Lean names as locale facts: \<open>valid\<close>, \<open>sound_global\<close>, \<open>canon_self\<close>,
\<open>complete\<close>, \<open>iff\<close>, \<open>strong_complete\<close>, \<open>iff_maxValid\<close>, \<open>iff_minValid\<close>, \<open>iff_minValid_of_full\<close>,
\<open>le_of_frames\<close>, and \<open>iff_of_frames\<close>, which needs two bundles and is therefore a theorem outside both
locales. The nine bundle values \<open>Logic.K\<close> to \<open>Logic.KTB4\<close> become the nine interpretations, whose
qualifiers are the schema names \<open>KP\<close> to \<open>KTB4P\<close> of \<open>PMLinHOL_poly_calculi\<close>, so that
\<open>Logic.S4.complete\<close> is \<open>S4P.complete\<close>; the bare Lean names \<open>K\<close> to \<open>KTB4\<close> carry the suffix for the
same reason the schemata do. The fields \<open>ax\<close>, \<open>frames\<close> and \<open>sound\<close> become the locale parameters
\<open>Ax\<close>, \<open>C\<close> --- following \<open>PMLinHOL_poly_soundness\<close>, which writes the frame class \<open>C\<close> --- and the
assumption \<open>sound\<close>, and \<open>Canonical.canon\<close> becomes the two assumptions \<open>canon\<close> and \<open>canon_on\<close>, of
which the first is Lean's verbatim and the second has no Lean counterpart.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_logic
  imports PMLinHOL_poly_completeness PMLinHOL_poly_faithfulness
begin

subsection\<open>The bundle\<close>

text\<open>A normal modal logic: a schema set \<open>Ax\<close>, a class \<open>C\<close> of bounded frames over the world type
\<open>'w\<close>, and soundness of the schemata on the class; the counterpart of \<open>PML.Deep.Logic\<close>, whose three
fields these are.\<close>

locale LogicP =
  fixes Ax :: "'a Schema" and C :: "'w FrameClass"
  assumes sound: "SchemaSoundOnP C Ax"
begin

text\<open>Soundness: theorems are valid on the frame class. The counterpart of \<open>Logic.valid\<close>.\<close>

theorem valid: assumes h: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" shows "ValidOnFrames C \<phi>"
  by (rule soundness_theorem_on[OF h sound])

text\<open>Soundness for global consequence; the counterpart of \<open>Logic.sound_global\<close>.\<close>

theorem sound_global: assumes h: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and hC: "C W \<rho>" and h\<Gamma>: "\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu>
    \<gamma>" shows "GlobalTrueP W \<rho> \<nu> \<phi>"
  by (rule soundness_on[OF h sound hC h\<Gamma>])

end

subsection\<open>Canonicity\<close>

text\<open>The canonical relation of every extension of the logic lies in its frame class; the
counterpart of \<open>PML.Deep.Logic.Canonical\<close>. The inclusion premise is what strong completeness
needs, since that works in the canonical model of \<open>Ax \<squnion>\<^sup>p \<Gamma>\<close>. The world type is \<open>'a Canon\<close>, where
\<open>canonRP\<close> lives; Lean's one canonicity assumption splits here into \<open>canon\<close> and \<open>canon_on\<close>, one per
universe on which the generic theorems below evaluate the canonical model, for the reason given in
the header.\<close>

locale CanonicalLogicP = LogicP Ax C
  for Ax :: "'a Schema" and C :: "('a Canon) FrameClass" +
  assumes canon: "\<And>Ax'. (\<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi>)
                    \<Longrightarrow> C fullUniverse (canonRP (ConsistentP Ax'))"
    and canon_on: "\<And>Ax'. (\<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi>)
                    \<Longrightarrow> C (CanonWorld (ConsistentP Ax')) (canonRP (ConsistentP Ax'))"
begin

text\<open>The canonical relation of the logic itself lies in its class; the counterpart of
\<open>Logic.canon_self\<close>.\<close>

theorem canon_self: "C fullUniverse (canonRP (ConsistentP Ax))"
  by (rule canon) simp

subsection\<open>The generic completeness theorems\<close>

text\<open>Weak completeness on the canonical world type; the counterpart of \<open>Logic.complete\<close>.\<close>

theorem complete: assumes h: "ValidOnFrames C \<phi>" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (rule completeness_of_frames[OF canon_self h])

text\<open>Soundness and completeness: the theorems are exactly the formulas valid on the class; the
counterpart of \<open>Logic.iff\<close>.\<close>

theorem iff: "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> ValidOnFrames C \<phi>"
  using valid complete by blast

text\<open>Strong completeness for global consequence, in the canonical model of \<open>Ax \<squnion>\<^sup>p \<Gamma>\<close>; the
counterpart of \<open>Logic.strong_complete\<close>. It is the one generic theorem that needs \<open>canon_on\<close>.\<close>

theorem strong_complete: assumes h: "\<And>W \<rho> \<nu>. C W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrueP W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrueP W
    \<rho> \<nu> \<phi>" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (smt (verit, del_insts) CanonicalLogicP.canon_on CanonicalLogicP_axioms SchemaUnion_apply h
      strong_completeness_of_frames)

subsection\<open>The generic shallow-transfer theorems\<close>

text\<open>Shallow transfer, maximal shallow embedding: the theorems are the formulas whose
maximal-shallow translation holds at every admitted world of every model over the class. The
counterpart of \<open>Logic.iff_maxValid\<close>.\<close>

theorem iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>W \<rho> \<nu> w. C W \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  unfolding iff ValidOnFrames_def by (simp add: deep_max_pointwise)

text\<open>Shallow transfer, minimal shallow embedding: only the full-universe part of the class
matters, because the minimal embedding has no universe; the counterpart of
\<open>Logic.iff_minValid\<close>.\<close>

theorem iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>\<rho> \<nu>. C fullUniverse \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (metis (mono_tags, opaque_lifting) HoldsMin_def ValidMin_def canon_self
      completeness_full_of_class deep_min_pointwise fullUniverse_def not_deriv_of_counterexample_on
      sound)

text\<open>The minimal-shallow form with the full-universe restriction of the class rewritten, for
instance \<open>(\<lambda>W \<rho>. Reflexive \<rho>) fullUniverse\<close> as \<open>Reflexive\<close>. The counterpart of
\<open>Logic.iff_minValid_of_full\<close>.\<close>

theorem iff_minValid_of_full: assumes hP: "\<And>\<rho>. C fullUniverse \<rho> \<longleftrightarrow> P \<rho>" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>\<rho> \<nu>. P
    \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  unfolding iff_minValid by (simp add: hP)

subsection\<open>Semantic inclusion\<close>

text\<open>If every frame of this logic is a frame of a second one, every theorem of the second is a
theorem of this one; the counterpart of \<open>Logic.le_of_frames\<close>. The second logic enters as its two
components and the locale assumption \<open>LogicP Ax\<^sub>1 C\<^sub>1\<close>, Lean's value \<open>L\<^sub>1\<close>.\<close>

theorem le_of_frames: assumes L\<^sub>1: "LogicP Ax\<^sub>1 C\<^sub>1" and h: "\<And>W \<rho>. C W \<rho> \<Longrightarrow> C\<^sub>1 W \<rho>" and h\<phi>:
    "\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> \<phi>" shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  using L\<^sub>1 LogicP.valid canon_self completeness_of_frames h h\<phi> by blast

end

text\<open>Two logics with the same frames have the same theorems; the counterpart of
\<open>Logic.iff_of_frames\<close>. Both logics must be canonical, so the theorem lives outside both locales.\<close>

theorem iff_of_frames: assumes L\<^sub>1: "CanonicalLogicP Ax\<^sub>1 (C\<^sub>1 :: ('a Canon) FrameClass)" and L\<^sub>2:
    "CanonicalLogicP Ax\<^sub>2 C\<^sub>2" and h: "\<And>W \<rho>. C\<^sub>1 W \<rho> \<longleftrightarrow> C\<^sub>2 W \<rho>" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
    (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<phi>)"
  using CanonicalLogicP.le_of_frames[OF L\<^sub>2 CanonicalLogicP.axioms(1)[OF L\<^sub>1]]
        CanonicalLogicP.le_of_frames[OF L\<^sub>1 CanonicalLogicP.axioms(1)[OF L\<^sub>2]] h
  by blast

subsection\<open>The nine bundles of the modal cube\<close>

text\<open>One interpretation per logic; the counterparts of the Lean values \<open>Logic.K\<close> to \<open>Logic.KTB4\<close>
together with their \<open>Logic.Canonical\<close> instances. Each discharges the soundness field and the two
canonicity instances, from \<open>PMLinHOL_poly_soundness\<close> and \<open>PMLinHOL_poly_completeness\<close>
respectively; everything else is inherited. Since these nine frame classes ignore the universe
argument, \<open>canon\<close> and \<open>canon_on\<close> are the same goal here and one \<open>canon_\<close>\<open>\<dots>\<close> lemma closes both.
The frame classes are Lean's: all frames for K, and the reflexive, symmetric, transitive,
reflexive symmetric, symmetric transitive, reflexive transitive and equivalence frames for the
eight logics above it.\<close>

text\<open>K: all frames.\<close>
interpretation KP: CanonicalLogicP
  "KP :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). True"
  by unfold_locales (rule SchemaSoundP_toFrames[OF K_sound] | assumption | rule TrueI)+

text\<open>KT: reflexive frames.\<close>
interpretation KTP: CanonicalLogicP
  "KTP :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Reflexive \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF KT_sound] canon_KT | assumption | rule TrueI)+

text\<open>KB: symmetric frames.\<close>
interpretation KBP: CanonicalLogicP
  "KBP :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Symmetric \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF KB_sound] canon_KB | assumption | rule TrueI)+

text\<open>K4: transitive frames.\<close>
interpretation K4P: CanonicalLogicP
  "K4P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Transitive \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF K4_sound] canon_K4 | assumption | rule TrueI)+

text\<open>KTB: reflexive symmetric frames.\<close>
interpretation KTBP: CanonicalLogicP
  "KTBP :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Reflexive \<rho> \<and> Symmetric \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF KTB_sound] canon_KTB | assumption | rule TrueI)+

text\<open>KB4: symmetric transitive frames.\<close>
interpretation KB4P: CanonicalLogicP
  "KB4P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Symmetric \<rho> \<and> Transitive \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF KB4_sound] canon_KB4 | assumption | rule TrueI)+

text\<open>S4: reflexive transitive frames.\<close>
interpretation S4P: CanonicalLogicP
  "S4P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). Reflexive \<rho> \<and> Transitive \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF S4_sound] canon_S4 | assumption | rule TrueI)+

text\<open>S5, in the presentation by T and 5: equivalence frames.\<close>
interpretation S5P: CanonicalLogicP
  "S5P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). EquivalenceFrame \<rho>"
  by unfold_locales (rule SchemaSoundP_toFrames[OF S5_sound] canon_S5 | assumption | rule TrueI)+

text\<open>KTB4, the second presentation of S5: equivalence frames again.\<close>
interpretation KTB4P: CanonicalLogicP
  "KTB4P :: 'a Schema" "\<lambda>W (\<rho> :: ('a Canon) Relation). EquivalenceFrame \<rho>"
  by unfold_locales
     (rule SchemaSoundP_toFrames[OF KTB4_sound] canon_KTB4 | assumption | rule TrueI)+

subsection\<open>Logics over every atom type\<close>

text\<open>There is nothing to do here, and nothing to do in \<open>PML/Logic.lean\<close> either. The Lindenbaum
lemma of \<open>PMLinHOL_poly_abstract_consistency\<close> is an internal Zorn argument and carries no
countability assumption, so the atom type \<open>'a\<close> is arbitrary and every theorem above is schematic
in it; the Lean module is the same way, its \<open>zorn\<close> being the same construction over the same
arbitrary carrier.

The correspondence with the structure \<open>Logic\<close> and its \<open>Canonical\<close> instances is one layer to one
layer.\<close>
end
