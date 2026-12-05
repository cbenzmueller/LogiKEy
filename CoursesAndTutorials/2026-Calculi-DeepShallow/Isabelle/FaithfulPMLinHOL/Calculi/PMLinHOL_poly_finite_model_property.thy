(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>The finite model property\label{sec:poly_fmp}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/FiniteModelProperty.lean\<close>.

A formula that is not a theorem fails in a finite model with at most \<open>2 ^ n\<close> worlds, \<open>n\<close> the number
of its \<^emph>\<open>distinct\<close> subformulas, whose relation has the frame property of the logic. The proof
filters the refuting model given by completeness through the subformulas of the formula, with the
machinery of \<open>PMLinHOL_poly_filtration\<close>. Conversely every theorem holds on those finite frames by
soundness, so each logic is characterised by its finite frames.

The results are proved once, as \<open>fmp_of_filtration_gen\<close> and \<open>iff_finite_of_filtration_gen\<close>, for
the classes whose point-generated subframes admit a filtration, and then instantiated for all
seventeen presentations. The three textbook filtrations --- the smallest filtration for K, KT, KB,
KTB, KD and KDB, Lemmon's for K4, S4 and KD4, and the equivalence filtration for S5 and KTB4 ---
enter this one route through \<open>FiltrableGen_of_Filtrable\<close>, every class being closed under
generated subframes; the smallest filtration of the generated subframe serves K5, KD5, K45, KD45,
KB4 and KB5 directly.

\<^bold>\<open>The bound is \<open>2 ^ n\<close> for \<open>n\<close> the number of distinct subformulas.\<close> The bound is Lean's own,
\<open>length L \<le> 2 ^ length (subformulasP \<phi>)\<close>: the list \<open>L\<close> enumerating the admitted worlds has at
most \<open>2 ^ n\<close> members, with \<open>List.length\<close> and the arithmetic of \<open>nat\<close> from the Isabelle/HOL
library, exactly as Lean writes \<open>L.length \<le> 2 ^ (subformulas \<phi>).length\<close> with \<open>Nat\<close>. Since
\<open>subformulasP\<close> is duplicate-free, which \<open>nodup_subformulas\<close> proves, \<open>n\<close> is the number of
\<^emph>\<open>distinct\<close> subformulas; the bound is therefore the same bound as Lean's, and the same as
the cardinality bound
of a set encoding.
The set library, \<open>finite\<close>, \<open>card\<close> and the powerset are not used.

\<^bold>\<open>Three deviations forced by HOL, all of them already present in the deep chain.\<close> First, Lean
quantifies the world type of the finite countermodel existentially; HOL has no quantification over
types, so \<open>FiniteCountermodelP\<close> is stated at the world type \<open>'a FormulaSetP\<close> of formula
predicates, which is where the filtered worlds live and which is also the world type \<open>'a Canon\<close> of
the canonical model that completeness refutes in. Second, a model here is a bounded model, so the
countermodel is a finite \<^emph>\<open>universe\<close> inside that type rather than a finite type: Lean's
\<open>\<forall>x, x \<in> L\<close> over the subtype becomes \<open>\<forall>x. W x \<longrightarrow> MemL x L\<close>, and a frame property such as
seriality is the relativised \<open>SerialOn\<close> of \<open>PMLinHOL_poly_cube\<close>, which is Lean's own relativised
condition. Third, Lean reads weak completeness off \<open>Logic.iff\<close> of its bundle, where
the generic theorems below carry weak completeness for the source frame class as an
explicit hypothesis, in exactly the form in which \<open>PMLinHOL_poly_completeness\<close> and
\<open>PMLinHOL_poly_cube\<close> prove it, and carry soundness on the target property as the second one.
\<open>CanonicalLogicP.iff\<close> of \<open>PMLinHOL_poly_logic\<close> is the fact the first hypothesis asks for; the
instantiations below take it in its per-logic form, \<open>K_complete\<close> to \<open>KTB4_complete\<close> and
\<open>K5_complete\<close> to \<open>KB5_complete\<close>.

Lean's \<open>Filtrable\<close> is a predicate on a logic bundle and quantifies over the world type inside the
statement. Here it is a predicate on the source frame class and the
target frame property, and the world type is the type variable \<open>'w\<close> of the statement, which is
universally quantified at the outside; the eleven \<open>filtrable_\<close>\<open>\<dots>\<close> theorems are therefore
schematic in \<open>'w\<close>, which is as close to Lean's quantifier as HOL comes. One consequence: since
\<open>Filtrable\<close> does not mention the schemata, and S5 and KTB4 have the same frames, \<open>filtrable_S5\<close>
and \<open>filtrable_KTB4\<close> are literally the same statement, and the second is proved by the first.
Lean states the two separately because its \<open>Filtrable\<close> takes the whole logic, whose \<open>ax\<close> field
differs.

\<^bold>\<open>Names.\<close> Lean's, with the suffix \<open>P\<close> on the two constants whose Lean name is already a constant
of the \<open>PMLinHOL_deep_\<close>\<open>\<dots>\<close> chain: \<open>FiniteCountermodelP\<close> and \<open>ValidOnFiniteP\<close>. \<open>Filtrable\<close> has no
counterpart there and keeps Lean's name. Theorem names are Lean's verbatim ---
\<open>fmp_of_filtration_gen\<close>, \<open>iff_finite_of_filtration_gen\<close>, \<open>filtrable_K\<close> to \<open>filtrable_KTB4\<close>,
\<open>K_fmp\<close> to \<open>KB5_fmp\<close> and \<open>K_iff_finite\<close> to \<open>KB5_iff_finite\<close> --- as in \<open>PMLinHOL_poly_completeness\<close>,
which reuses \<open>KT_complete\<close> and \<open>K_iff\<close> alongside the deep chain. \<open>Filtrable_intro\<close>, \<open>FiltrableD\<close>,
\<open>Filtrable_of\<close>, \<open>ValidOnFiniteP_of_ValidOnFrames\<close> and \<open>iff_finite_of_fmp\<close> are additions: the first
two are what Lean gets from a definitional unfolding, the third is the skeleton shared by the eleven
\<open>filtrable_\<close>\<open>\<dots>\<close> theorems, which Lean writes as eleven anonymous-constructor terms, the fourth is
the trivial monotonicity that Lean inlines, and the fifth is an intermediate step that Lean inlines.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_finite_model_property
  imports PMLinHOL_poly_filtration
begin

subsection\<open>Finite countermodels and validity on finite frames\<close>

text\<open>A finite countermodel to \<open>\<phi>\<close> with at most \<open>2 ^ n\<close> admitted worlds, \<open>n\<close> the number of distinct
subformulas of \<open>\<phi>\<close>, whose bounded frame lies in the class \<open>C\<close>; the counterpart of
\<open>FiniteModelProperty.FiniteCountermodel\<close>. The admitted worlds are enumerated by a list whose
length is at most \<open>2 ^ length (subformulasP \<phi>)\<close>.\<close>

definition FiniteCountermodelP :: "('a FormulaSetP) FrameClass \<Rightarrow> 'a PMLP \<Rightarrow> bool" where
  "FiniteCountermodelP C \<phi> \<equiv> \<exists>(W::('a FormulaSetP) Universe) L \<rho> \<nu> w.
     (\<forall>x. W x \<longrightarrow> MemL x L) \<and> length L \<le> 2 ^ length (subformulasP \<phi>)
     \<and> C W \<rho> \<and> W w \<and> \<not> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

text\<open>Validity on every bounded model whose admitted worlds are enumerated by a list of at most \<open>n\<close>
elements and whose frame lies in \<open>C\<close>; the counterpart of
\<open>FiniteModelProperty.ValidOnFinite\<close>.\<close>

definition ValidOnFiniteP :: "('a FormulaSetP) FrameClass \<Rightarrow> nat \<Rightarrow> 'a PMLP \<Rightarrow> bool" where
  "ValidOnFiniteP C n \<phi> \<equiv> \<forall>(W::('a FormulaSetP) Universe) L \<rho> \<nu> w.
     (\<forall>x. W x \<longrightarrow> MemL x L) \<longrightarrow> length L \<le> n \<longrightarrow> C W \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"

lemma ValidOnFiniteP_of_ValidOnFrames: "ValidOnFrames C \<phi> \<Longrightarrow> ValidOnFiniteP C n \<phi>"
  by (auto simp: ValidOnFiniteP_def ValidOnFrames_def)

subsection\<open>Frames that admit a filtration\<close>

text\<open>Every frame of the source class \<open>C'\<close> admits a filtration whose bounded frame has the property
\<open>C\<close>; the counterpart of \<open>FiniteModelProperty.Filtrable\<close>. Lean's statement quantifies over the
world type inside the predicate; here the world type is the type variable \<open>'w\<close> of the statement.\<close>

definition Filtrable :: "'w FrameClass \<Rightarrow> ('a FormulaSetP) FrameClass \<Rightarrow> bool" where
  "Filtrable C' C \<equiv> \<forall>(W::'w Universe) \<rho> (\<nu>::('a, 'w) Valuation) S.
     SubClosedP S \<longrightarrow> C' W \<rho> \<longrightarrow> (\<exists>Rf. IsFiltrationP W \<rho> \<nu> S Rf \<and> C (FWorldP W \<rho> \<nu> S) Rf)"

lemma Filtrable_intro: fixes C' :: "'w FrameClass" and C :: "('a FormulaSetP) FrameClass" assumes
    "\<And>(W::'w Universe) \<rho> (\<nu>::('a, 'w) Valuation) S. SubClosedP S \<Longrightarrow> C' W \<rho> \<Longrightarrow> \<exists>Rf. IsFiltrationP W \<rho> \<nu>
    S Rf \<and> C (FWorldP W \<rho> \<nu> S) Rf" shows "Filtrable C' C"
  unfolding Filtrable_def using assms by blast

lemma FiltrableD: fixes C' :: "'w FrameClass" and C :: "('a FormulaSetP) FrameClass" and W :: "'w
    Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w) Valuation" and S :: "'a PMLP list" assumes
    "Filtrable C' C" and "SubClosedP S" and "C' W \<rho>" shows "\<exists>Rf. IsFiltrationP W \<rho> \<nu> S Rf \<and> C
    (FWorldP W \<rho> \<nu> S) Rf"
  using assms unfolding Filtrable_def by blast

subsection\<open>The generic theorems\<close>

text\<open>From the finite model property to the characterisation by finite frames: the schemata are
sound on the class of the finite models, so the theorems are exactly the formulas valid on the
finite frames of the class with at most \<open>2 ^ n\<close> worlds. Lean obtains the soundness direction from
the \<open>valid\<close> field of its logic bundle; here it is the hypothesis \<open>sound\<close>.\<close>

theorem iff_finite_of_fmp: fixes C :: "('a FormulaSetP) FrameClass" and Ax :: "'a Schema" and \<phi> ::
    "'a PMLP" assumes fmp: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<Longrightarrow> FiniteCountermodelP C \<phi>" and sound: "SchemaSoundOnP C
    Ax" shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> ValidOnFiniteP C (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (metis FiniteCountermodelP_def ValidOnFiniteP_def ValidOnFiniteP_of_ValidOnFrames fmp sound
      soundness_theorem_on)

subsection\<open>Frames whose point-generated subframes admit a filtration\<close>

text\<open>For K5, KD5, K45, KD45 and KB4 no filtration of an arbitrary frame of the class is given;
instead the frame is first restricted to the worlds reachable from the refuting world
(\<open>genP\<close> of \<open>PMLinHOL_poly_filtration\<close>), which preserves truth there (\<open>eval_gen\<close>), and the smallest
filtration of that generated frame has the required properties. \<open>FiltrableGen\<close> asks for a
filtration of the generated frame only, and \<open>fmp_of_filtration_gen\<close> filters that generated frame
in place of the frame itself. The counterparts of \<open>FiniteModelProperty.FiltrableGen\<close>,
\<open>FiniteModelProperty.fmp_of_filtration_gen\<close> and \<open>FiniteModelProperty.iff_finite_of_filtration_gen\<close>.\<close>

definition FiltrableGen :: "'w FrameClass \<Rightarrow> ('a FormulaSetP) FrameClass \<Rightarrow> bool" where
  "FiltrableGen C' C \<equiv> \<forall>(W::'w Universe) \<rho> (\<nu>::('a, 'w) Valuation) S r.
     SubClosedP S \<longrightarrow> C' W \<rho> \<longrightarrow> W r \<longrightarrow>
       (\<exists>Rf. IsFiltrationP (genP W \<rho> r) \<rho> \<nu> S Rf \<and> C (FWorldP (genP W \<rho> r) \<rho> \<nu> S) Rf)"

lemma FiltrableGen_intro: fixes C' :: "'w FrameClass" and C :: "('a FormulaSetP) FrameClass"
  assumes "\<And>(W::'w Universe) \<rho> (\<nu>::('a, 'w) Valuation) S r. SubClosedP S \<Longrightarrow> C' W \<rho> \<Longrightarrow> W r \<Longrightarrow>
    \<exists>Rf. IsFiltrationP (genP W \<rho> r) \<rho> \<nu> S Rf \<and> C (FWorldP (genP W \<rho> r) \<rho> \<nu> S) Rf"
  shows "FiltrableGen C' C"
  unfolding FiltrableGen_def using assms by blast

text\<open>A filtration of every frame of a class is in particular one of its point-generated subframes,
provided the class is closed under that restriction, as every class of this paper is: the three
textbook filtrations are therefore instances of the generated route. The counterpart of
\<open>FiniteModelProperty.filtrableGen_of_filtrable\<close>.\<close>

lemma FiltrableGen_of_Filtrable: fixes C' :: "'w FrameClass" and C :: "('a FormulaSetP) FrameClass"
  assumes hgen: "\<And>(W::'w Universe) \<rho> r. W r \<Longrightarrow> C' W \<rho> \<Longrightarrow> C' (genP W \<rho> r) \<rho>"
    and hf: "Filtrable C' C"
  shows "FiltrableGen C' C"
  by (smt (verit, del_insts) FiltrableGen_intro Filtrable_def hf hgen)

theorem fmp_of_filtration_gen: fixes C' :: "'w FrameClass" and C :: "('a FormulaSetP) FrameClass"
    and Ax :: "'a Schema" and \<phi> :: "'a PMLP"
  assumes complete: "ValidOnFrames C' \<phi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and hfilt: "FiltrableGen C' C"
    and nd: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>)"
  shows "FiniteCountermodelP C \<phi>"
proof -
  obtain W \<rho> \<nu> w where m: "C' W \<rho>" "W w" "\<not> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    using complete nd unfolding ValidOnFrames_def by blast
  let ?W = "genP W \<rho> w"
  have gw: "?W w" unfolding genP_def by (rule conjI[OF m(2) ReachG_refl])
  have nm: "\<not> \<langle>?W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>" using eval_gen[OF gw, where \<nu> = \<nu> and \<chi> = \<phi>] m(3) by blast
  obtain Rf where f: "IsFiltrationP ?W \<rho> \<nu> (subformulasP \<phi>) Rf"
    and fC: "C (FWorldP ?W \<rho> \<nu> (subformulasP \<phi>)) Rf"
    using hfilt[unfolded FiltrableGen_def, rule_format, OF subClosed_subformulasP m(1) m(2)]
        by blast
  have hn: "\<not> \<langle>FWorldP ?W \<rho> \<nu> (subformulasP \<phi>),Rf,fVP\<rangle>,theoryP ?W \<rho> \<nu> (subformulasP \<phi>) w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    using eval_fw[OF subClosed_subformulasP f mem_subformulasP_self gw] nm by simp
  have hw: "FWorldP ?W \<rho> \<nu> (subformulasP \<phi>) (theoryP ?W \<rho> \<nu> (subformulasP \<phi>) w)"
    unfolding FWorldP_def using gw by blast
  show ?thesis
    unfolding FiniteCountermodelP_def
    using fworld_finite[of ?W \<rho> \<nu> "subformulasP \<phi>"] fC hn hw by blast
qed

theorem iff_finite_of_filtration_gen: fixes C' :: "'w FrameClass"
    and C :: "('a FormulaSetP) FrameClass" and Ax :: "'a Schema" and \<phi> :: "'a PMLP"
  assumes complete: "ValidOnFrames C' \<phi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and hfilt: "FiltrableGen C' C"
    and sound: "SchemaSoundOnP C Ax"
  shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> ValidOnFiniteP C (2 ^ length (subformulasP \<phi>)) \<phi>"
  using complete fmp_of_filtration_gen hfilt iff_finite_of_fmp sound by blast

subsection\<open>The three filtrations, for eleven presentations\<close>

text\<open>The skeleton shared by the eleven \<open>filtrable_\<close>\<open>\<dots>\<close> theorems below: a class \<open>C'\<close> admits a
filtration with the property \<open>C\<close> as soon as, for every model over a frame of \<open>C'\<close> and every
box-closed list \<open>S\<close>, the relation \<open>Rf W \<rho> \<nu> S\<close> is a filtration and has the property. The two
hypotheses are the two facts that each theorem supplies: which of the three filtrations \<open>Rf\<close> is,
and which frame-property lemma of \<open>PMLinHOL_poly_filtration\<close> carries the condition over.\<close>

lemma Filtrable_of: fixes C' :: "'w FrameClass" and C :: "('a FormulaSetP) FrameClass"
    and Rf :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP list
                \<Rightarrow> ('a FormulaSetP) Relation"
  assumes filt: "\<And>(W::'w Universe) \<rho> (\<nu>::('a, 'w) Valuation) S.
      (\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S) \<Longrightarrow> C' W \<rho> \<Longrightarrow> IsFiltrationP W \<rho> \<nu> S (Rf W \<rho> \<nu> S)"
    and cond: "\<And>(W::'w Universe) \<rho> (\<nu>::('a, 'w) Valuation) S.
      (\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S) \<Longrightarrow> C' W \<rho> \<Longrightarrow> C (FWorldP W \<rho> \<nu> S) (Rf W \<rho> \<nu> S)"
  shows "Filtrable C' C"
  by (smt (verit, ccfv_threshold) Filtrable_def SubClosedP.simps cond filt)

text\<open>The smallest filtration serves the logics without 4: K, KT, KB, KTB, KD and KDB. Global
reflexivity needs \<open>extIdP\<close>; symmetry and relativised seriality do not.\<close>

theorem filtrable_K:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. True) (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. True)"
  by (rule Filtrable_of[where Rf = smallestP]) (blast intro: isFiltration_smallest)+

theorem filtrable_KT:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. Reflexive \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Reflexive \<rho>)"
  by (rule Filtrable_of[where Rf = "\<lambda>W \<rho> \<nu> S. extIdP (FWorldP W \<rho> \<nu> S) (smallestP W \<rho> \<nu> S)"])
     (blast intro: IsFiltrationP_extIdP isFiltration_smallest smallest_reflexive)+

theorem filtrable_KB:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. Symmetric \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho>)"
  by (rule Filtrable_of[where Rf = smallestP])
     (blast intro: isFiltration_smallest smallest_symmetric)+

theorem filtrable_KTB:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. Reflexive \<rho> \<and> Symmetric \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Symmetric \<rho>)"
  by (rule Filtrable_of[where Rf = "\<lambda>W \<rho> \<nu> S. extIdP (FWorldP W \<rho> \<nu> S) (smallestP W \<rho> \<nu> S)"])
     (blast intro: IsFiltrationP_extIdP isFiltration_smallest smallest_reflexive
                   smallest_symmetric_extIdP)+

theorem filtrable_KD:
  "Filtrable (SerialOn :: 'w FrameClass) (SerialOn :: ('a FormulaSetP) FrameClass)"
  by (rule Filtrable_of[where Rf = smallestP]) (blast intro: isFiltration_smallest smallest_serial)+

theorem filtrable_KDB:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>)"
  by (rule Filtrable_of[where Rf = smallestP])
     (blast intro: isFiltration_smallest smallest_serial smallest_symmetric)+

text\<open>Lemmon's filtration serves the logics with 4 whose source is transitive: K4, S4 and KD4.
For K4 and KD4 the relation itself has the required properties, so no extension by the identity is
needed.\<close>

theorem filtrable_K4:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. Transitive \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Transitive \<rho>)"
  by (rule Filtrable_of[where Rf = "\<lambda>W \<rho> \<nu> S. lemmonP S"])
     (blast intro: isFiltration_lemmon lemmon_transitive)+

theorem filtrable_S4:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho>)"
  by (rule Filtrable_of[where Rf = "\<lambda>W \<rho> \<nu> S. extIdP (FWorldP W \<rho> \<nu> S) (lemmonP S)"])
     (blast intro: IsFiltrationP_extIdP isFiltration_lemmon lemmon_reflexive
                   lemmon_transitive_extIdP)+

theorem filtrable_KD4:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>)"
  by (rule Filtrable_of[where Rf = "\<lambda>W \<rho> \<nu> S. lemmonP S"])
     (blast intro: isFiltration_lemmon lemmon_serial lemmon_transitive)+

text\<open>The equivalence filtration serves the two presentations of S5, which Lean also states
twice. Here the two statements coincide, because \<open>Filtrable\<close> speaks about the frames only; see
the header.\<close>

theorem filtrable_S5:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. EquivalenceFrame \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. EquivalenceFrame \<rho>)"
  by (rule Filtrable_of[where Rf = "\<lambda>W \<rho> \<nu> S. eqvP S"])
     (blast intro: isFiltration_eqv eqv_equivalence)+

theorem filtrable_KTB4:
  "Filtrable (\<lambda>(W::'w Universe) \<rho>. EquivalenceFrame \<rho>)
             (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. EquivalenceFrame \<rho>)"
  by (rule filtrable_S5)

subsection\<open>The finite model property of these eleven presentations\<close>

text\<open>The finite model property of the eleven presentations, each one application of
\<open>fmp_of_filtration_gen\<close> to the per-logic completeness theorem of \<open>PMLinHOL_poly_completeness\<close> or
\<open>PMLinHOL_poly_cube\<close> and to the matching \<open>filtrable_\<close>\<open>\<dots>\<close>, carried to the generated route by
\<open>FiltrableGen_of_Filtrable\<close>; the closure of the class under generated subframes is \<open>serialOn_gen\<close>
where the class mentions the universe and trivial otherwise.\<close>

theorem K_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. True) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. True",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_K] h])
     (use K_complete in \<open>simp add: ValidP_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem KT_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. Reflexive \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Reflexive \<rho>",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KT] h])
     (use KT_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem KB_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. Symmetric \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Symmetric \<rho>",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KB] h])
     (use KB_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem KTB_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Symmetric \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Reflexive \<rho> \<and>
      Symmetric \<rho>", OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KTB] h])
     (use KTB_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem KD_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (SerialOn :: ('a
    FormulaSetP) FrameClass) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "SerialOn :: ('a Canon) FrameClass",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KD] h])
     (rule KD_complete, assumption, blast intro: serialOn_gen)

theorem KDB_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
      Symmetric \<rho>", OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KDB] h])
     (rule KDB_complete, assumption, blast intro: serialOn_gen)

theorem K4_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. Transitive \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Transitive \<rho>",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_K4] h])
     (use K4_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem S4_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Reflexive \<rho> \<and>
      Transitive \<rho>", OF _ FiltrableGen_of_Filtrable[OF _ filtrable_S4] h])
     (use S4_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem KD4_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
      Transitive \<rho>", OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KD4] h])
     (rule KD4_complete, assumption, blast intro: serialOn_gen)

theorem S5_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. EquivalenceFrame \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. EquivalenceFrame \<rho>",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_S5] h])
     (use S5_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>, blast intro: serialOn_gen)

theorem KTB4_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP))" shows "FiniteCountermodelP (\<lambda>(W::('a
    FormulaSetP) Universe) \<rho>. EquivalenceFrame \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. EquivalenceFrame \<rho>",
        OF _ FiltrableGen_of_Filtrable[OF _ filtrable_KTB4] h])
     (use KTB4_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>,
      blast intro: serialOn_gen)

subsection\<open>Characterisation by finite frames\<close>

text\<open>Each of the eleven presentations is characterised by its finite frames, by one application of
\<open>iff_finite_of_fmp\<close> to the corresponding finite model property and to the soundness lemma of
\<open>PMLinHOL_poly_soundness\<close> or \<open>PMLinHOL_poly_cube\<close>.\<close>

theorem K_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. True)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF K_fmp SchemaSoundP_toFrames[OF K_sound]])

theorem KT_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Reflexive \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KT_fmp SchemaSoundP_toFrames[OF KT_sound]])

theorem KB_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KB_fmp SchemaSoundP_toFrames[OF KB_sound]])

theorem KTB_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Symmetric \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KTB_fmp SchemaSoundP_toFrames[OF KTB_sound]])

theorem KD_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (SerialOn :: ('a FormulaSetP) FrameClass)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KD_fmp KD_sound])

theorem KDB_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KDB_fmp KDB_sound])

theorem K4_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Transitive \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF K4_fmp SchemaSoundP_toFrames[OF K4_sound]])

theorem S4_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF S4_fmp SchemaSoundP_toFrames[OF S4_sound]])

theorem KD4_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KD4_fmp KD4_sound])

theorem S5_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. EquivalenceFrame \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF S5_fmp SchemaSoundP_toFrames[OF S5_sound]])

theorem KTB4_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. EquivalenceFrame \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KTB4_fmp SchemaSoundP_toFrames[OF KTB4_sound]])

subsection\<open>The fourth construction: the five logics with 5, or with B and 4 together\<close>

text\<open>K5, KD5, K45, KD45 and KB4 (with its second presentation KB5) have the finite model property
through the point-generated subframe and its smallest filtration, by \<open>fmp_of_filtration_gen\<close>:
Euclideanness, transitivity in the presence of Euclideanness or of symmetry, symmetry and seriality
are carried over by the lemmas of \<open>PMLinHOL_poly_filtration\<close>. With them every logic of the cube has
the finite model property and is characterised by its finite frames. The counterparts of
\<open>FiniteModelProperty.filtrableGen_K5\<close> to \<open>FiniteModelProperty.filtrableGen_KB5\<close>,
\<open>Completeness.K5_fmp\<close> to \<open>Completeness.KB5_fmp\<close> and \<open>Completeness.K5_iff_finite\<close> to
\<open>Completeness.KB5_iff_finite\<close>.\<close>

theorem filtrableGen_K5:
  "FiltrableGen (\<lambda>(W::'w Universe) \<rho>. Euclidean \<rho>)
               (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Euclidean \<rho>)"
  by (smt (verit, del_insts) FiltrableGen_def SubClosedP.simps isFiltration_smallest
      smallest_euclidean_gen)

theorem filtrableGen_KD5:
  "FiltrableGen (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>)
               (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>)"
  by (smt (verit) FiltrableGen_def SubClosedP.cases isFiltration_smallest serialOn_gen
      smallest_euclidean_gen smallest_serial)

theorem filtrableGen_K45:
  "FiltrableGen (\<lambda>(W::'w Universe) \<rho>. Transitive \<rho> \<and> Euclidean \<rho>)
               (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Transitive \<rho> \<and> Euclidean \<rho>)"
  by (smt (verit, best) FiltrableGen_def SubClosedP_box isFiltration_smallest smallest_euclidean_gen
      smallest_transitive_gen_euclid)

theorem filtrableGen_KD45:
  "FiltrableGen (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>)
               (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>)"
  by (smt (verit, best) FiltrableGen_def SubClosedP_box isFiltration_smallest serialOn_gen
      smallest_euclidean_gen smallest_serial smallest_transitive_gen_euclid)

theorem filtrableGen_KB4:
  "FiltrableGen (\<lambda>(W::'w Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>)
               (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>)"
  by (smt (verit, del_insts) FiltrableGen_def SubClosedP.simps isFiltration_smallest
      smallest_symmetric smallest_transitive_gen_symtrans)

theorem filtrableGen_KB5:
  "FiltrableGen (\<lambda>(W::'w Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>)
               (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>)"
  using filtrableGen_KB4 by auto

theorem K5_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> (\<phi> :: 'a PMLP))"
  shows "FiniteCountermodelP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Euclidean \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Euclidean \<rho>",
        OF _ filtrableGen_K5 h])
     (use K5_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>)

theorem KD5_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> (\<phi> :: 'a PMLP))"
  shows "FiniteCountermodelP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
      Euclidean \<rho>",
        OF _ filtrableGen_KD5 h])
     (rule KD5_complete)

theorem K45_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: 'a PMLP))"
  shows "FiniteCountermodelP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Transitive \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Transitive \<rho> \<and>
      Euclidean \<rho>",
        OF _ filtrableGen_K45 h])
     (use K45_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>)

theorem KD45_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: 'a PMLP))"
  shows "FiniteCountermodelP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and>
      Euclidean \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. SerialOn W \<rho> \<and>
      Transitive \<rho> \<and> Euclidean \<rho>",
        OF _ filtrableGen_KD45 h])
     (rule KD45_complete)

theorem KB4_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP))"
  shows "FiniteCountermodelP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Symmetric \<rho> \<and>
      Transitive \<rho>",
        OF _ filtrableGen_KB4 h])
     (use KB4_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>)

theorem KB5_fmp: assumes h: "\<not> (\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP))"
  shows "FiniteCountermodelP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule fmp_of_filtration_gen[where C' = "\<lambda>(W::('a Canon) Universe) \<rho>. Symmetric \<rho> \<and>
      Transitive \<rho>",
        OF _ filtrableGen_KB5 h])
     (use KB5_complete in \<open>simp add: ValidOnClass_def ValidOnFrames_def\<close>)

theorem K5_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Euclidean \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF K5_fmp SchemaSoundP_toFrames[OF K5_sound]])

theorem KD5_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KD5_fmp KD5_sound])

theorem K45_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Transitive \<rho> \<and> Euclidean \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF K45_fmp SchemaSoundP_toFrames[OF K45_sound]])

theorem KD45_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KD45_fmp KD45_sound])

theorem KB4_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KB4_fmp SchemaSoundP_toFrames[OF KB4_sound]])

theorem KB5_iff_finite:
  "(\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFiniteP (\<lambda>(W::('a FormulaSetP) Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>)
       (2 ^ length (subformulasP \<phi>)) \<phi>"
  by (rule iff_finite_of_fmp[OF KB5_fmp SchemaSoundP_toFrames[OF KB5_sound]])



subsection\<open>Completeness on every infinite type of worlds\<close>

text\<open>Completeness at the canonical type does not extend to an arbitrary type of worlds: on a type
with one element the schemata 4, B and 5 are valid (\<open>oneWorld_valid_4B5\<close>). It does extend to every
type into which the natural numbers inject, for the presentations with the finite model property.
A finite countermodel is copied into such a type along an injection of its finite universe; the
copy has the image as its universe, the relation and the valuation carried along the injection, and
a self-loop at every element outside the image, so that conditions on the whole type such as
reflexivity survive. The counterparts of the Lean declarations of the same names; Lean states the
hypothesis on the type as an injection of \<open>Nat\<close>, which is how \<open>inj e\<close> reads here.\<close>

definition imgU :: "('v \<Rightarrow> 'w) \<Rightarrow> 'v Universe \<Rightarrow> 'w Universe" where
  "imgU f W \<equiv> \<lambda>a. \<exists>x. W x \<and> a = f x"

definition liftR :: "('v \<Rightarrow> 'w) \<Rightarrow> 'v Universe \<Rightarrow> 'v Relation \<Rightarrow> 'w Relation" where
  "liftR f W \<rho> \<equiv> \<lambda>a b. (\<exists>x y. W x \<and> W y \<and> a = f x \<and> b = f y \<and> \<rho> x y) \<or> (a = b \<and> \<not> imgU f W a)"

definition liftV :: "('v \<Rightarrow> 'w) \<Rightarrow> 'v Universe \<Rightarrow> ('a, 'v) Valuation \<Rightarrow> ('a, 'w) Valuation" where
  "liftV f W \<nu> \<equiv> \<lambda>p a. \<exists>x. W x \<and> a = f x \<and> \<nu> p x"

text\<open>Truth is preserved by the copy.\<close>

lemma eval_embed:
  assumes inj: "inj_on f {x. W x}" and hx: "W x"
  shows "\<langle>imgU f W, liftR f W \<rho>, liftV f W \<nu>\<rangle>, f x \<Turnstile>\<^sup>d\<^sup>p \<phi> \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  using hx
proof (induct \<phi> arbitrary: x)
  case (AtmP a) then show ?case using inj by (auto simp: liftV_def inj_on_def)
next
  case (BoxP \<phi>)
  have succ: "liftR f W \<rho> (f x) (f y) \<longleftrightarrow> \<rho> x y" if "W y" for y
    using inj BoxP.prems that by (auto simp: liftR_def imgU_def inj_on_def)
  show ?case
  proof
    assume h: "\<langle>imgU f W, liftR f W \<rho>, liftV f W \<nu>\<rangle>, f x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
    show "\<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
      using h BoxP.hyps succ by (auto simp: imgU_def)
  next
    assume h: "\<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
    show "\<langle>imgU f W, liftR f W \<rho>, liftV f W \<nu>\<rangle>, f x \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<phi>"
      using h BoxP.hyps succ by (auto simp: imgU_def)
  qed
qed auto

text\<open>The frame conditions of the seventeen presentations survive the copy.\<close>

lemma liftR_reflexive: "Reflexive \<rho> \<Longrightarrow> Reflexive (liftR f W \<rho>)"
  by (auto simp: Reflexive_def liftR_def imgU_def)

lemma liftR_symmetric: "Symmetric \<rho> \<Longrightarrow> Symmetric (liftR f W \<rho>)"
  by (auto simp: Symmetric_def liftR_def imgU_def)

lemma liftR_transitive: "Transitive \<rho> \<Longrightarrow> inj_on f {x. W x} \<Longrightarrow> Transitive (liftR f W \<rho>)"
  unfolding Transitive_def liftR_def imgU_def inj_on_def by (smt (verit) mem_Collect_eq)

lemma liftR_euclidean: "Euclidean \<rho> \<Longrightarrow> inj_on f {x. W x} \<Longrightarrow> Euclidean (liftR f W \<rho>)"
  unfolding Euclidean_def liftR_def imgU_def inj_on_def by (smt (verit) mem_Collect_eq)

lemma liftR_serialOn: "SerialOn W \<rho> \<Longrightarrow> SerialOn (imgU f W) (liftR f W \<rho>)"
  unfolding SerialOn_def liftR_def imgU_def by blast

lemma liftR_equivalence: "EquivalenceFrame \<rho> \<Longrightarrow> inj_on f {x. W x} \<Longrightarrow> EquivalenceFrame (liftR f W \<rho>)"
  by (simp add: EquivalenceFrame_def liftR_reflexive liftR_symmetric liftR_transitive)

lemma MemL_set: "MemL x L \<longleftrightarrow> x \<in> set L"
  by (induct L) auto

text\<open>The generic theorem: a presentation with the finite model property whose class of finite
frames is preserved by the copy is complete for its class on every type into which the natural
numbers inject.\<close>

theorem complete_of_injection:
  fixes C :: "('a FormulaSetP) FrameClass" and C' :: "'w FrameClass" and e :: "nat \<Rightarrow> 'w"
    and Ax :: "'a Schema" and \<phi> :: "'a PMLP"
  assumes e: "inj e" and fmp: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<Longrightarrow> FiniteCountermodelP C \<phi>"
    and pres: "\<And>W \<rho> (f :: 'a FormulaSetP \<Rightarrow> 'w). C W \<rho> \<Longrightarrow> inj_on f {x. W x} \<Longrightarrow>
      C' (imgU f W) (liftR f W \<rho>)"
    and valid: "ValidOnFrames C' \<phi>"
  shows "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
proof (rule ccontr)
  assume "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>)"
  then obtain W L \<rho> \<nu> w where hL: "\<forall>x. W x \<longrightarrow> MemL x L" and hC: "C W \<rho>" and hw: "W w"
    and hn: "\<not> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    using fmp unfolding FiniteCountermodelP_def by blast
  have "finite {x. W x}"
    using hL by (auto simp: MemL_set intro: finite_subset[of _ "set L"])
  then obtain g :: "'a FormulaSetP \<Rightarrow> nat" where g: "inj_on g {x. W x}"
    using finite_imp_inj_to_nat_seg by blast
  have inj: "inj_on (e \<circ> g) {x. W x}"
    using g e by (simp add: comp_inj_on inj_on_subset)
  have "\<langle>imgU (e \<circ> g) W, liftR (e \<circ> g) W \<rho>, liftV (e \<circ> g) W \<nu>\<rangle>, (e \<circ> g) w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    using valid pres[OF hC inj] hw unfolding ValidOnFrames_def imgU_def by blast
  moreover have "\<langle>imgU (e \<circ> g) W, liftR (e \<circ> g) W \<rho>, liftV (e \<circ> g) W \<nu>\<rangle>, (e \<circ> g) w \<Turnstile>\<^sup>d\<^sup>p \<phi>
      \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
    by (rule eval_embed) (use inj hw in auto)
  ultimately show False
    using hn by blast
qed

theorem iff_of_injection:
  fixes C :: "('a FormulaSetP) FrameClass" and C' :: "'w FrameClass" and e :: "nat \<Rightarrow> 'w"
    and Ax :: "'a Schema" and \<phi> :: "'a PMLP"
  assumes e: "inj e" and fmp: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<Longrightarrow> FiniteCountermodelP C \<phi>"
    and pres: "\<And>W \<rho> (f :: 'a FormulaSetP \<Rightarrow> 'w). C W \<rho> \<Longrightarrow> inj_on f {x. W x} \<Longrightarrow>
      C' (imgU f W) (liftR f W \<rho>)"
    and sound: "SchemaSoundOnP C' Ax"
  shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> ValidOnFrames C' \<phi>"
proof
  assume "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  then show "ValidOnFrames C' \<phi>" by (rule soundness_theorem_on[OF _ sound])
next
  assume v: "ValidOnFrames C' \<phi>"
  show "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
    apply (rule complete_of_injection[where C = C and C' = C' and e = e])
       apply (rule e)
      apply (erule fmp)
     apply (erule (1) pres)
    apply (rule v)
    done
qed

text\<open>The seventeen presentations.\<close>
theorem K_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. True) \<phi>"
  by (rule iff_of_injection[OF e K_fmp _ SchemaSoundP_toFrames[OF K_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KT_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KTP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Reflexive \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KT_fmp _ SchemaSoundP_toFrames[OF KT_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KB_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KBP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Symmetric \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KB_fmp _ SchemaSoundP_toFrames[OF KB_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KTB_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KTBP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Reflexive \<rho> \<and> Symmetric \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KTB_fmp _ SchemaSoundP_toFrames[OF KTB_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KD_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (SerialOn :: 'w FrameClass) \<phi>"
  by (rule iff_of_injection[OF e KD_fmp _ KD_sound])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KDB_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KDBP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Symmetric \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KDB_fmp _ KDB_sound])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem K4_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>K4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Transitive \<rho>) \<phi>"
  by (rule iff_of_injection[OF e K4_fmp _ SchemaSoundP_toFrames[OF K4_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem S4_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>S4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule iff_of_injection[OF e S4_fmp _ SchemaSoundP_toFrames[OF S4_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KD4_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KD4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KD4_fmp _ KD4_sound])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem S5_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. EquivalenceFrame \<rho>) \<phi>"
  by (rule iff_of_injection[OF e S5_fmp _ SchemaSoundP_toFrames[OF S5_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KTB4_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KTB4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. EquivalenceFrame \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KTB4_fmp _ SchemaSoundP_toFrames[OF KTB4_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem K5_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>K5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Euclidean \<rho>) \<phi>"
  by (rule iff_of_injection[OF e K5_fmp _ SchemaSoundP_toFrames[OF K5_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KD5_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KD5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KD5_fmp _ KD5_sound])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem K45_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>K45P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Transitive \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule iff_of_injection[OF e K45_fmp _ SchemaSoundP_toFrames[OF K45_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KD45_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KD45P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. SerialOn W \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KD45_fmp _ KD45_sound])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KB4_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KB4P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KB4_fmp _ SchemaSoundP_toFrames[OF KB4_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

theorem KB5_iff_of_injection: assumes e: "inj (e :: nat \<Rightarrow> 'w)"
  shows "(\<turnstile>\<^sup>p\<^bsub>KB5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> ValidOnFrames (\<lambda>(W::'w Universe) \<rho>. Symmetric \<rho> \<and> Transitive \<rho>) \<phi>"
  by (rule iff_of_injection[OF e KB5_fmp _ SchemaSoundP_toFrames[OF KB5_sound]])
     (auto intro: liftR_reflexive liftR_symmetric liftR_transitive liftR_euclidean liftR_serialOn
       liftR_equivalence)

text\<open>With a type class the hypothesis on the type becomes a sort constraint; for K, as an example.
\<open>Main\<close> has no class of infinite types, so the theory declares one. Lean has no counterpart.\<close>

class infinite_worlds =
  assumes infinite_worlds: "infinite (UNIV :: 'a set)"

corollary K_iff_infinite:
  "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow>
     ValidOnFrames (\<lambda>(W::('w::infinite_worlds) Universe) \<rho>. True) \<phi>"
proof -
  obtain e :: "nat \<Rightarrow> 'w" where "inj e"
    using infinite_countable_subset[OF infinite_worlds] by blast
  then show ?thesis by (rule K_iff_of_injection)
qed

end
