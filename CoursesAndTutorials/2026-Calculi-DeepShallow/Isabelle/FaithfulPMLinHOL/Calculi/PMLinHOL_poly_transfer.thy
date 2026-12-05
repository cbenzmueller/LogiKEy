(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Transfer between the calculi and the shallow embeddings\label{sec:poly_transfer}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Transfer.lean\<close>, polymorphic
in the world type \<open>'w\<close> and the atom type \<open>'a\<close>.

Through the faithfulness theorems of \<open>PMLinHOL_poly_faithfulness\<close>, derivability in a deep calculus
yields validity of the \<^emph>\<open>translated\<close> formula in both shallow embeddings, and, combined with
completeness, every logic of the cube is sound and complete with respect to validity of the
translated formulas in the maximal and in the minimal shallow embedding. The deep calculi, the
deep semantics and the two shallow embeddings are thereby connected in both directions.

\<^bold>\<open>Where the proofs come from.\<close> The soundness half uses the per-logic soundness corollaries
\<open>K_valid\<close> and \<open>S5_valid\<close> of \<open>PMLinHOL_poly_soundness\<close>, as Lean does, and therefore holds at an
arbitrary world type \<open>'w\<close>. The four generic soundness-and-completeness theorems
\<open>iff_maxValid_of_class\<close>, \<open>iff_minValid_of_class\<close>, \<open>iff_maxValid_of_frames\<close> and
\<open>iff_minValid_of_frames\<close> are proved directly from \<open>soundness_theorem\<close>, \<open>soundness_theorem_on\<close>,
\<open>completeness_of_class\<close>, \<open>completeness_of_frames\<close> and \<open>completeness_full_of_class\<close>, again as in
Lean. The
\<^emph>\<open>per-logic\<close> theorems \<open>K_iff_maxValid\<close> to \<open>KTB4_iff_minValid\<close>, on the other hand, are each a
single application of a generic theorem of the locale \<open>CanonicalLogicP\<close> of \<open>PMLinHOL_poly_logic\<close>
to the bundle of the logic concerned, which is what the Lean module does with
\<open>Logic.KT.iff_maxValid\<close> and its companions, the bundle theorems of \<open>PML/Logic.lean\<close> standing to
its \<open>Logic\<close> structure as these do to the locale.

\<^bold>\<open>Validity over an arbitrary world type.\<close> As in \<open>PMLinHOL_poly_completeness\<close> and
\<open>PMLinHOL_poly_logic\<close>, the Lean statements whose right-hand side is \<open>\<forall> World : Type v\<close>, \<open>\<dots>\<close> are
stated at the canonical world type \<open>'a Canon\<close>, which is the instance that completeness needs. The
soundness-only theorems \<open>K_maxValid\<close>, \<open>K_minValid\<close> and \<open>S5_minValid\<close> keep an arbitrary world type,
because soundness holds at every one.

\<^bold>\<open>Constants against parameters.\<close> These theorems are about the shallow embeddings of
\<open>PMLinHOL_poly_shallow\<close> and not about the \<open>\<Turnstile>\<^sup>s\<close> and \<open>\<Turnstile>\<^sup>m\<close> of the AFP entry. The entry's
minimal shallow embedding declares \<open>R\<close> and \<open>V\<close> as HOL constants and fixes the world type to the
\<^theory_text>\<open>typedecl\<close> \<open>\<w>\<close>. A completeness statement about those embeddings is a well-formed term, but it
is not provable: \<open>\<w>\<close> carries no cardinality assumption, so nothing rules out a one-world
interpretation of it, at which \<open>\<diamond>\<^sup>s\<phi> \<supset>\<^sup>s \<box>\<^sup>s\<phi>\<close> is valid and its deep original is not derivable.
The class-based form cannot be \<^emph>\<open>stated\<close> at all: \<open>BoxM\<close> is defined from the constant \<open>R\<close>, and no
quantifier of a statement reaches inside that definition, so such a quantifier would bind a
different \<open>R\<close> from the one the box uses. That is why both shallow embeddings are restated
with the universe, the relation and the valuation as parameters and the world type polymorphic.

\<^bold>\<open>Names.\<close> Those of the Lean module, verbatim and without any \<open>P\<close>: nothing in the
\<open>PMLinHOL_poly_\<close>\<open>\<dots>\<close> chain below \<open>PMLinHOL_poly_bridge\<close> imports the AFP entry, so there is no
clash to avoid --- the same situation as for \<open>soundness_on\<close> in \<open>PMLinHOL_poly_soundness\<close> and
\<open>K_complete\<close> in \<open>PMLinHOL_poly_completeness\<close>. The two Lean namespaces \<open>PML.Deep.Soundness\<close> and
\<open>PML.Deep.Completeness\<close> that the module reopens become the first two subsections below.\<close>

theory PMLinHOL_poly_transfer
  imports PMLinHOL_poly_logic
begin

subsection\<open>Soundness at every world type\<close>

text\<open>Theorems of K are valid in the maximal shallow embedding; the counterpart of
\<open>PML.Deep.Soundness.K_maxValid\<close>.\<close>

theorem K_maxValid: assumes h: "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>" shows "\<Turnstile>\<^sup>s\<^sup>p (\<lparr>\<phi>\<rparr>\<^sup>p :: ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x)"
  by (rule iffD1[OF deepValid_iff_maxValid K_valid[OF h]])

text\<open>Theorems of K are valid in the minimal shallow embedding for every fixed relation and
valuation.\<close>

theorem K_minValid: assumes h: "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>" shows "\<Turnstile>\<^sup>m\<^sup>p toMin (\<rho> :: 'w Relation) \<nu> \<phi>"
  using ValidFullP_of_ValidP[OF K_valid[OF h]] deepFullValid_iff_minValidAllModels by blast

text\<open>Theorems of S5 are valid in the minimal shallow embedding over every fixed equivalence
relation.\<close>

theorem S5_minValid: assumes h: "\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<phi>" and hR: "EquivalenceFrame (\<rho> :: 'w Relation)" shows
    "\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>"
  unfolding ValidMin_def HoldsMin_def
  by (meson S5_sound deep_min_pointwise fullUniverse_apply h hR not_deriv_of_counterexample)

subsection\<open>Completeness with respect to the shallow embeddings\<close>

text\<open>A deep formula whose minimal-shallow translation is valid for every relation and valuation at
the canonical world type is a theorem of K.\<close>

theorem K_of_minValid: assumes h: "\<And>(\<rho> :: ('a Canon) Relation) \<nu>. \<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> (\<phi> :: 'a PMLP)"
    shows "\<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<phi>"
  using h by (simp add: KP.iff_minValid)

text\<open>Theorems of K are exactly the deep formulas whose minimal-shallow translation is valid in
every model at the canonical world type.\<close>

subsection\<open>The generic soundness-and-completeness theorems\<close>

text\<open>The four theorems below combine soundness and completeness into one equivalence, for an
arbitrary schema and an arbitrary class of relations or of frames.\<close>

text\<open>Generic form for classes of bounded frames, maximal shallow embedding.\<close>

theorem iff_maxValid_of_frames: fixes Cls :: "('a Canon) FrameClass" assumes hs: "SchemaSoundOnP Cls
    Ax" and hc: "Cls fullUniverse (canonRP (ConsistentP Ax))" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>W \<rho> \<nu> w. Cls W
    \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (metis ValidOnFrames_def completeness_of_frames deep_max_pointwise hc hs
      not_deriv_of_counterexample_on)

text\<open>Generic form for classes of bounded frames, minimal shallow embedding: only the
full-universe part of the class matters.\<close>

theorem iff_minValid_of_frames: fixes Cls :: "('a Canon) FrameClass" assumes hs: "SchemaSoundOnP Cls
    Ax" and hc: "Cls fullUniverse (canonRP (ConsistentP Ax))" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>\<rho> \<nu>. Cls
    fullUniverse \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (metis (mono_tags, opaque_lifting) HoldsMin_def LogicP.intro LogicP.valid ValidMin_def
      ValidOnFrames_def completeness_full_of_class deep_min_pointwise fullUniverse_def hc hs)

text\<open>Generic form, maximal shallow embedding: derivability in \<open>Ax\<close> is equivalent to validity of
the maximal-shallow translation on every model over the class \<open>Cls\<close>, provided \<open>Ax\<close> is sound for
\<open>Cls\<close> and the canonical relation lies in \<open>Cls\<close>.\<close>

theorem iff_maxValid_of_class: fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" assumes hs: "SchemaSoundP
    Cls Ax" and hc: "Cls (canonRP (ConsistentP Ax))" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>W \<rho> \<nu> w. Cls \<rho> \<longrightarrow> W w \<longrightarrow>
    \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule iff_maxValid_of_frames[where Cls = "\<lambda>W \<rho>. Cls \<rho>", OF SchemaSoundP_toFrames[OF hs] hc])

text\<open>Generic form, minimal shallow embedding: derivability in \<open>Ax\<close> is equivalent to validity of
the minimal-shallow translation for every relation in the class and every valuation.\<close>

theorem iff_minValid_of_class: fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" assumes hs: "SchemaSoundP
    Cls Ax" and hc: "Cls (canonRP (ConsistentP Ax))" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<forall>\<rho> \<nu>. Cls \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p
    toMin \<rho> \<nu> \<phi>))"
  by (rule iff_minValid_of_frames[where Cls = "\<lambda>W \<rho>. Cls \<rho>", OF SchemaSoundP_toFrames[OF hs] hc])

subsubsection\<open>Classes of bounded frames\<close>

text\<open>For the logics containing D the maximal shallow embedding, which carries the universe, is
characterized by a class of bounded frames, and the minimal one, which has the full universe, by
the restriction of that class to the full universe.\<close>


subsection\<open>The nine logics of the cube\<close>

text\<open>Each of the following is one application of \<open>CanonicalLogicP.iff_maxValid\<close> or
\<open>CanonicalLogicP.iff_minValid\<close> to the bundle of \<open>PMLinHOL_poly_logic\<close>; the statements are Lean's,
at the canonical world type.\<close>

theorem K_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  using KP.iff_maxValid by simp

theorem KT_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. Reflexive \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KTP.iff_maxValid)

theorem KT_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>. Reflexive \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KTP.iff_minValid)

theorem KB_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. Symmetric \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KBP.iff_maxValid)

theorem KB_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>. Symmetric \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KBP.iff_minValid)

theorem K4_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w. Transitive \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule K4P.iff_maxValid)

theorem K4_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>. Transitive \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule K4P.iff_minValid)

theorem KTB_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Reflexive \<rho> \<and> Symmetric \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KTBP.iff_maxValid)

theorem KTB_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Reflexive \<rho> \<and> Symmetric \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KTBP.iff_minValid)

theorem KB4_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Symmetric \<rho> \<and> Transitive \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KB4P.iff_maxValid)

theorem KB4_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Symmetric \<rho> \<and> Transitive \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KB4P.iff_minValid)

theorem S4_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            Reflexive \<rho> \<and> Transitive \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule S4P.iff_maxValid)

theorem S4_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            Reflexive \<rho> \<and> Transitive \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule S4P.iff_minValid)

theorem S5_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            EquivalenceFrame \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule S5P.iff_maxValid)

theorem S5_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            EquivalenceFrame \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule S5P.iff_minValid)

theorem KTB4_iff_maxValid:
  "(\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(W :: ('a Canon) Universe) \<rho> \<nu> w.
            EquivalenceFrame \<rho> \<longrightarrow> W w \<longrightarrow> \<lparr>\<phi>\<rparr>\<^sup>p W \<rho> \<nu> w)"
  by (rule KTB4P.iff_maxValid)

theorem KTB4_iff_minValid:
  "(\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('a Canon) Relation) \<nu>.
            EquivalenceFrame \<rho> \<longrightarrow> (\<Turnstile>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<phi>))"
  by (rule KTB4P.iff_minValid)

end
