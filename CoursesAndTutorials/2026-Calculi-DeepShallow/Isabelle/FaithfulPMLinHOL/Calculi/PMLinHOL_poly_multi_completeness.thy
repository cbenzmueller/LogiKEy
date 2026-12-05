(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Multimodal logic: model existence and completeness\label{sec:poly_multi_completeness}\<close>

text\<open>This theory is the parallel of the two Lean 4 modules \<open>PML/Multi/Completeness.lean\<close> and
\<open>PML/Multi/Bridge.lean\<close>.

The model-existence method of \<open>PMLinHOL_poly_abstract_consistency\<close>,
\<open>PMLinHOL_poly_model_existence\<close> and \<open>PMLinHOL_poly_completeness\<close>, with the box condition and the
canonical relation indexed by agents. An abstract consistency class for the multimodal language has
one \<open>box\<close> condition per agent, and the canonical model has one accessibility relation per agent.
The frame-condition lemmas are per agent --- \<open>canonR_reflexive i\<close> and its companions --- and the
interaction axiom \<open>\<box>\<^sub>i\<phi> \<supset> \<box>\<^sub>j\<phi>\<close> makes the canonical relation of \<open>j\<close> a subrelation of that of \<open>i\<close>
(\<open>canonR_incl\<close>). The consistent sets of the calculus of \<open>PMLinHOL_poly_multi\<close> form such a class,
which yields weak and strong completeness for \<open>K\<^sub>n\<close>, \<open>KT\<^sub>n\<close>, \<open>S4\<^sub>n\<close>, \<open>S5\<^sub>n\<close>, \<open>KD45\<^sub>n\<close> and the
interaction logic, and, through the faithfulness theorems of \<open>PMLinHOL_poly_multi\<close>, soundness and
completeness with respect to both shallow embeddings.

The bridge embeds the unimodal development into the case of one agent: formulas of \<open>'a PMLP\<close> are
translated with the single agent \<open>()\<close>, the translation preserves truth when every agent gets the
same relation (\<open>eval_embedN\<close>) and maps derivations to derivations (\<open>deriv_embedN\<close>). With the
unimodal completeness theorems of \<open>PMLinHOL_poly_completeness\<close> the converse holds as well, so the
multimodal development is a conservative generalization of the unimodal one, for K
(\<open>deriv_embed_iffN\<close>) and for S5 (\<open>deriv_embed_iff_S5N\<close>), over every atom type.

\<^bold>\<open>Zorn is reused on both sides, not repeated.\<close> The maximality principle of this theory is
\<open>zornN\<close>, and it is the \<open>zornP\<close> of \<open>PMLinHOL_poly_zorn\<close>, not a transcription of it. The
Bourbaki--Witt argument never inspects the carrier of the predicates it orders --- it uses
pointwise inclusion, unions of chains and Hilbert choice and nothing else --- so \<open>zornP\<close> and
everything its statement mentions, namely \<open>SubsetP\<close>, \<open>ChainP\<close>, \<open>UnionP\<close>, \<open>InflP\<close>, \<open>ReachP\<close> and
\<open>NormalP\<close>, are declared there at \<open>'b \<Rightarrow> bool\<close> for an arbitrary carrier \<open>'b\<close> rather than at
\<open>'a FormulaSetP\<close>. They therefore apply verbatim at \<open>'b := ('a, 'i) FormulaN\<close>, and the two
subsections \<^emph>\<open>Chains of formula predicates\<close> and \<^emph>\<open>Zorn's lemma for multimodal formula predicates\<close>
below consist of \<^theory_text>\<open>abbreviation\<close>s and \<^theory_text>\<open>lemmas\<close> aliases only. The same holds for
\<open>list_subset_chain\<close>, whose only vocabulary beyond those is the polymorphic list membership \<open>MemL\<close>,
and for \<open>SubsetN\<close> itself, which is an abbreviation for \<open>SubsetP\<close>. The \<open>N\<close>-suffixed names are kept
because the suffix rule of \<open>PMLinHOL_poly_multi\<close> fixes them and because a proof reads more easily
with them; what is not repeated is the proof. \<open>PML/Multi/Completeness.lean\<close> does the same with
the same \<open>zorn\<close> of \<open>PML/Zorn.lean\<close>, so both type variables are unconstrained on both sides.

\<^bold>\<open>Two locales.\<close> \<open>IsACCN0\<close> has the eight conditions that the Lindenbaum lemma, the truth lemma
and model existence use; \<open>IsACCN\<close> adds saturation, the cut rule. The three are proved in the weaker
locale and reach the stronger by \<^theory_text>\<open>lemmas\<close> aliases. The \<^theory_text>\<open>for\<close> clause of \<open>IsACCN\<close> only pins
the type variable names, which locale import would otherwise rename.

\<^bold>\<open>What the encoding gives for free.\<close> As in \<open>PMLinHOL_poly_model_existence\<close> the worlds of the
canonical model are the formula predicates themselves, the world type being \<open>('a, 'i) MSetN\<close>, and
the admitted ones are cut out by the universe predicate \<open>CanonWorldN \<C>\<close>; Lean carves them out as
the subtype \<open>CanonWorld C = {H // Maximal C H}\<close>, and no \<^theory_text>\<open>typedef\<close> is involved here. A non-admitted
formula predicate is given itself as its only successor \<^emph>\<open>for every agent\<close>, so that the frame
conditions hold on the whole world type; \<open>canonEvalN_full_iff\<close> records that this does not change
truth at an admitted world, and has no Lean counterpart for the same reason as in the unimodal
case. Finite character quantifies over \<^emph>\<open>lists\<close> of members, so neither finite sets nor
cardinalities are needed.

\<^bold>\<open>Validity over an arbitrary world type.\<close> Isabelle/HOL cannot quantify over types inside a
formula, so the Lean statements \<open>Kn_iff\<close>, \<open>KTn_iff\<close>, \<open>\<dots>\<close>, whose right-hand side is
\<open>\<forall> World : Type (max v w), ValidOnFrames World \<dots>\<close>, are stated here at the canonical world type
\<open>('a, 'i) CanonN\<close>, which is the instance that completeness needs; validity at every world type
implies validity there, so nothing is lost. This is what \<open>PMLinHOL_poly_completeness\<close> does with
its own \<open>'a Canon\<close>, and its header explains it.

\<^bold>\<open>Names\<close> follow the suffix rule stated in the header of \<open>PMLinHOL_poly_multi\<close>. The names
of the Zorn machinery,
\<open>ChainN\<close>, \<open>UnionN\<close>, \<open>list_subset_chainN\<close>, \<open>InflN\<close>, \<open>ReachN\<close>, \<open>NormalN\<close>, \<open>zornN\<close> and
\<open>SubsetN\<close>, are those of \<open>PMLinHOL_poly_zorn\<close> with \<open>P\<close> replaced by \<open>N\<close>; they are the
same constants and the same facts, whose Lean counterparts are the ones of \<open>PML/Zorn.lean\<close>,
which \<open>PML/Multi/Completeness.lean\<close> uses directly. Lean's
\<open>canonR_serial\<close> appears as the two lemmas
\<open>canonR_serialOn\<close> and \<open>canonR_serial\<close>, and each \<open>canon_\<close>\<open>\<dots>\<close> lemma of a logic containing D as the
two lemmas \<open>canon_KD45n\<close> and \<open>canon_KD45n_on\<close>, for the reason that \<open>PMLinHOL_poly_cube\<close> gives:
weak completeness evaluates the canonical model on \<open>fullUniverse\<close> and strong completeness on
\<open>CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))\<close>, and for a frame class that constrains the universe these
are two different goals. Lean's \<open>CanonHyps Ax \<Gamma>\<close> has no counterpart, because under this encoding it
is the same type synonym \<open>CanonN\<close> as \<open>Canon Ax\<close>, with a different universe predicate written out
where it is used.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_multi_completeness
  imports PMLinHOL_poly_multi
begin

subsection\<open>Sets of formulas\<close>

text\<open>A set of multimodal formulas, as a predicate; the counterpart of \<open>PML.Multi.MSet\<close>. It is the
same type as \<open>('a, 'i) HypsN\<close> of \<open>PMLinHOL_poly_multi\<close>, and Lean likewise declares it as a second
abbreviation of \<open>Formula Atom Agent \<Rightarrow> Prop\<close>.\<close>

type_synonym ('a, 'i) MSetN = "('a, 'i) FormulaN \<Rightarrow> bool"

text\<open>Adjoining one formula, inclusion, the set of members of a list, the singleton set and the box
projection \<open>{\<phi>. \<box>\<^sub>i\<phi> \<in> S}\<close> of agent \<open>i\<close>; the counterparts of \<open>MSet.insert\<close>, \<open>MSet.Subset\<close>,
\<open>MSet.ofList\<close>, \<open>MSet.single\<close> and \<open>MSet.boxProj\<close>. The Lean \<open>HasSubset\<close> instance that attaches \<open>\<subseteq>\<close>
to the third has no counterpart: the symbol \<open>\<subseteq>\<close> belongs to the set library.

Inclusion is \<^emph>\<open>not\<close> declared afresh: \<open>SubsetN\<close> is an \<^theory_text>\<open>abbreviation\<close> for the \<open>SubsetP\<close> of
\<open>PMLinHOL_poly_abstract_consistency\<close>, which is stated for predicates on an arbitrary carrier, so
that the whole Zorn layer below is shared.\<close>

definition insertN :: "('a, 'i) MSetN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> ('a, 'i) MSetN"
  where "insertN S \<phi> \<equiv> \<lambda>\<chi>. \<chi> = \<phi> \<or> S \<chi>"
abbreviation SubsetN :: "('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool"
  where "SubsetN \<equiv> SubsetP"
definition ofListN :: "('a, 'i) FormulaN list \<Rightarrow> ('a, 'i) MSetN"
  where "ofListN L \<equiv> \<lambda>\<chi>. MemL \<chi> L"
definition singleN :: "('a, 'i) FormulaN \<Rightarrow> ('a, 'i) MSetN"
  where "singleN \<phi> \<equiv> \<lambda>\<chi>. \<chi> = \<phi>"
definition boxProjN :: "'i \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN"
  where "boxProjN i S \<equiv> \<lambda>\<chi>. S (\<box>\<^sup>n\<^sup>p i \<chi>)"

lemma insertN_apply [simp]: "insertN S \<phi> \<chi> \<longleftrightarrow> (\<chi> = \<phi> \<or> S \<chi>)"
  by (simp add: insertN_def)
lemma ofListN_apply [simp]: "ofListN L \<chi> \<longleftrightarrow> MemL \<chi> L"
  by (simp add: ofListN_def)
lemma singleN_apply [simp]: "singleN \<phi> \<chi> \<longleftrightarrow> \<chi> = \<phi>"
  by (simp add: singleN_def)
lemma boxProjN_apply [simp]: "boxProjN i S \<chi> \<longleftrightarrow> S (\<box>\<^sup>n\<^sup>p i \<chi>)"
  by (simp add: boxProjN_def)

text\<open>Inclusion is a partial order. Lean's \<open>MSet\<close> declares neither reflexivity nor transitivity and
uses \<open>fun _ h => h\<close> where it needs them; these are the counterparts of \<open>FormulaSet.Subset.refl\<close>
and \<open>FormulaSet.Subset.trans\<close> of \<open>PML/AbstractConsistency.lean\<close>, with the antisymmetry that Lean
obtains from \<open>funext\<close> and \<open>propext\<close>. Since \<open>SubsetN\<close> \<^emph>\<open>is\<close> \<open>SubsetP\<close>, these are the facts of
\<open>PMLinHOL_poly_abstract_consistency\<close> under the names the suffix rule gives them here, the
defining equation included.\<close>

lemmas SubsetN_def = SubsetP_def
lemmas SubsetN_refl = SubsetP_refl
lemmas SubsetN_trans = SubsetP_trans
lemmas SubsetN_D = SubsetP_D

text\<open>The counterparts of \<open>MSet.subset_insert\<close> and \<open>MSet.insert_mono\<close>, with the two membership
facts that Lean writes \<open>Or.inl rfl\<close> and \<open>Or.inr h\<close>.\<close>

lemma insertN_self: "insertN S \<phi> \<phi>"
  by simp
lemma insertN_of_mem: "S \<chi> \<Longrightarrow> insertN S \<phi> \<chi>"
  by simp
lemma subset_insertN: "SubsetN S (insertN S \<phi>)"
  by (simp add: SubsetN_def)
lemma insert_monoN: "SubsetN S T \<Longrightarrow> SubsetN (insertN S \<phi>) (insertN T \<phi>)"
  by (auto simp: SubsetN_def)

subsection\<open>Abstract consistency classes\<close>

text\<open>An abstract consistency class without saturation; the counterpart of the Lean structure
\<open>PML.Multi.IsACC\<^sub>0\<close>, whose eight fields are the eight assumptions below. The one difference from
the unimodal \<open>IsACC0\<close> is that \<open>box\<close> is a condition \<^emph>\<open>per agent\<close>. The Lindenbaum lemma, the truth
lemma and model existence need no more than this (\<open>lindenbaum0\<close>, \<open>truth_lemma0\<close>,
\<open>model_existence0\<close>); saturation is exactly the cut rule, and a cut-free calculus yields a class of
this kind.\<close>

locale IsACCN0 =
  fixes Ax :: "('a, 'i) SchemaN" and \<C> :: "('a, 'i) MSetN \<Rightarrow> bool"
  assumes subset: "\<C> S \<Longrightarrow> SubsetN T S \<Longrightarrow> \<C> T"
    and compact: "(\<And>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<Longrightarrow> \<C> (ofListN L)) \<Longrightarrow> \<C> S"
    and atom: "\<C> S \<Longrightarrow> \<not> (S (a\<^sup>n\<^sup>p) \<and> S (\<not>\<^sup>n\<^sup>p (a\<^sup>n\<^sup>p)))"
    and negneg: "\<C> S \<Longrightarrow> S (\<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>)) \<Longrightarrow> \<C> (insertN S \<phi>)"
    and imp: "\<C> S \<Longrightarrow> S (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> \<C> (insertN S (\<not>\<^sup>n\<^sup>p \<phi>)) \<or> \<C> (insertN S \<psi>)"
    and negimp: "\<C> S \<Longrightarrow> S (\<not>\<^sup>n\<^sup>p (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>)) \<Longrightarrow> \<C> (insertN (insertN S \<phi>) (\<not>\<^sup>n\<^sup>p \<psi>))"
    and box: "\<C> S \<Longrightarrow> S (\<not>\<^sup>n\<^sup>p (\<box>\<^sup>n\<^sup>p i \<phi>)) \<Longrightarrow> \<C> (insertN (boxProjN i S) (\<not>\<^sup>n\<^sup>p \<phi>))"
    and ax: "\<C> S \<Longrightarrow> Ax \<phi> \<Longrightarrow> \<C> (insertN S \<phi>)"
begin

text\<open>No member of an abstract consistency class contains a formula together with its negation; the
atom condition lifts to all formulas by induction. The counterpart of \<open>IsACC\<^sub>0.not_both\<close>.\<close>

lemma not_both: "\<C> S \<Longrightarrow> S \<phi> \<Longrightarrow> S (\<not>\<^sup>n\<^sup>p \<phi>) \<Longrightarrow> False"
proof (induction \<phi> arbitrary: S)
  case (atomN a)
  then show ?case using atom by blast
next
  case (negN \<phi>)
  then show ?case by (metis insertN_apply negneg)
next
  case (impN \<phi> \<psi>)
  then show ?case by (metis imp insertN_apply negimp)
next
  case (boxN i \<phi>)
  then show ?case by (metis box boxProjN_apply insertN_apply)
qed

end

text\<open>An abstract consistency class for the multimodal logic axiomatized by \<open>Ax\<close>: an \<open>IsACCN0\<close>
that is saturated; the counterpart of \<open>PML.Multi.IsACC\<close>. Locale import is Lean's \<open>extends\<close>, so the
facts of \<open>IsACCN0\<close>, among them \<open>not_both\<close>, are available here, which is what the Lean theorem
\<open>IsACC.not_both\<close> says.\<close>

locale IsACCN = IsACCN0 Ax \<C>
  for Ax :: "('a, 'i) SchemaN" and \<C> :: "('a, 'i) MSetN \<Rightarrow> bool" +
  assumes sat: "\<C> S \<Longrightarrow> \<C> (insertN S \<phi>) \<or> \<C> (insertN S (\<not>\<^sup>n\<^sup>p \<phi>))"

subsection\<open>Maximal members\<close>

text\<open>A member of \<open>\<C>\<close> to which no formula can be added without leaving \<open>\<C>\<close>; the counterpart of
\<open>PML.Multi.Maximal\<close>. The two lemmas are the projections of the Lean conjunction, written \<open>hH.1\<close>
and \<open>hH.2\<close> there.\<close>

definition MaximalN :: "(('a, 'i) MSetN \<Rightarrow> bool) \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool"
  where "MaximalN \<C> H \<equiv> \<C> H \<and> (\<forall>\<phi>. \<C> (insertN H \<phi>) \<longrightarrow> H \<phi>)"

lemma MaximalN_mem: "MaximalN \<C> H \<Longrightarrow> \<C> H"
  by (simp add: MaximalN_def)

lemma MaximalN_of_insertN: "MaximalN \<C> H \<Longrightarrow> \<C> (insertN H \<phi>) \<Longrightarrow> H \<phi>"
  by (simp add: MaximalN_def)

subsubsection\<open>Without saturation\<close>

context IsACCN0
begin

text\<open>The closure properties of maximal members that need no saturation; the counterparts of
\<open>Maximal.not_both\<^sub>0\<close>, \<open>Maximal.negneg\<^sub>0\<close>, \<open>Maximal.imp_elim\<^sub>0\<close>, \<open>Maximal.negimp\<^sub>0\<close>, \<open>Maximal.ax\<^sub>0\<close>
and \<open>Maximal.mp\<^sub>0\<close>.\<close>

lemma MaximalN_not_both0: "MaximalN \<C> H \<Longrightarrow> H \<phi> \<Longrightarrow> H (\<not>\<^sup>n\<^sup>p \<phi>) \<Longrightarrow> False"
  using not_both MaximalN_mem by blast

lemma MaximalN_negneg0: "MaximalN \<C> H \<Longrightarrow> H (\<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>)) \<Longrightarrow> H \<phi>"
  using negneg MaximalN_def by blast

lemma MaximalN_imp_elim0: "MaximalN \<C> H \<Longrightarrow> H (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> H (\<not>\<^sup>n\<^sup>p \<phi>) \<or> H \<psi>"
  using imp MaximalN_def by blast

lemma MaximalN_negimp0: assumes H: "MaximalN \<C> H" and n: "H (\<not>\<^sup>n\<^sup>p (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>))" shows "H \<phi> \<and> H
    (\<not>\<^sup>n\<^sup>p \<psi>)"
  using negimp[OF MaximalN_mem[OF H] n] H
  by (metis MaximalN_of_insertN insert_monoN subset subset_insertN)

lemma MaximalN_ax0: "MaximalN \<C> H \<Longrightarrow> Ax \<phi> \<Longrightarrow> H \<phi>"
  using ax MaximalN_def by blast

lemma MaximalN_mp0: "MaximalN \<C> H \<Longrightarrow> H (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) \<Longrightarrow> H \<phi> \<Longrightarrow> H \<psi>"
  using MaximalN_imp_elim0 MaximalN_not_both0 by blast

end

subsubsection\<open>With saturation\<close>

context IsACCN
begin

text\<open>Maximal members are complete; the counterpart of \<open>Maximal.complete\<close>.\<close>
lemma MaximalN_complete: "MaximalN \<C> H \<Longrightarrow> H \<phi> \<or> H (\<not>\<^sup>n\<^sup>p \<phi>)"
  using sat MaximalN_def by blast

text\<open>The counterpart of \<open>Maximal.neg_of_not_mem\<close>.\<close>

lemma MaximalN_neg_of_not_mem: "MaximalN \<C> H \<Longrightarrow> \<not> H \<phi> \<Longrightarrow> H (\<not>\<^sup>n\<^sup>p \<phi>)"
  using MaximalN_complete by blast

text\<open>The saturated versions of the closure properties; in Lean these are the re-exports of the
subscripted lemmas along \<open>toIsACC\<^sub>0\<close>, and here they are aliases of the inherited facts.\<close>

lemmas MaximalN_not_both = MaximalN_not_both0
lemmas MaximalN_negneg = MaximalN_negneg0
lemmas MaximalN_imp_elim = MaximalN_imp_elim0
lemmas MaximalN_negimp = MaximalN_negimp0
lemmas MaximalN_ax = MaximalN_ax0

text\<open>Maximal members are closed under modus ponens; the counterpart of \<open>Maximal.mp\<close>.\<close>
lemmas MaximalN_mp = MaximalN_mp0

end

subsection\<open>Chains of formula predicates\<close>

text\<open>A chain for the inclusion order of multimodal formula predicates, and the union of a
collection of them; the union is the pointwise disjunction. These names have no Lean counterpart:
they are the names \<open>ChainP\<close> and \<open>UnionP\<close> of \<open>PMLinHOL_poly_zorn\<close> at the
multimodal formula type, and since those are declared for predicates on an arbitrary carrier, that
is literally what they are --- \<^theory_text>\<open>abbreviation\<close>s, not copies.\<close>

abbreviation ChainN :: "(('a, 'i) MSetN \<Rightarrow> bool) \<Rightarrow> bool"
  where "ChainN \<equiv> ChainP"

abbreviation UnionN :: "(('a, 'i) MSetN \<Rightarrow> bool) \<Rightarrow> ('a, 'i) MSetN"
  where "UnionN \<equiv> UnionP"

lemmas ChainN_def = ChainP_def
lemmas UnionN_def = UnionP_def
lemmas UnionN_apply = UnionP_apply
lemmas UnionN_least = UnionP_least

text\<open>A list of members of the union of a nonempty chain lies in a single member of the chain; the
counterpart of Lean's \<open>list_subset_chain\<close>, used there directly. This is the only property
of the union of a chain that finite character
needs. Its unimodal proof is an induction on the list that mentions no formula constructor, only
the polymorphic list membership \<open>MemL\<close>, so \<open>list_subset_chain\<close> already covers the multimodal
carrier and this is its instance.\<close>

lemmas list_subset_chainN = list_subset_chain

subsection\<open>Zorn's lemma for multimodal formula predicates\<close>

text\<open>The maximality principle: the \<open>zornP\<close> of \<open>PMLinHOL_poly_zorn\<close> at the multimodal formula
type, under the \<open>N\<close>-suffixed aliases that the suffix rule of \<open>PMLinHOL_poly_multi\<close> asks for, as
the header explains. The three rules of \<open>ReachN\<close> that the header names, \<open>reach_baseN\<close>,
\<open>reach_stepN\<close> and \<open>reach_limN\<close>, are the aliases of \<open>reach_base\<close>, \<open>reach_step\<close> and \<open>reach_lim\<close>.\<close>

abbreviation InflN :: "(('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN) \<Rightarrow> bool"
  where "InflN \<equiv> InflP"

abbreviation ReachN ::
    "(('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN) \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool"
  where "ReachN \<equiv> ReachP"

abbreviation NormalN ::
    "(('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN) \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool"
  where "NormalN \<equiv> NormalP"

lemmas InflN_def = InflP_def
lemmas InflN_D = InflP_D
lemmas reach_baseN = reach_base
lemmas reach_stepN = reach_step
lemmas reach_limN = reach_lim
lemmas ReachN_lower = ReachP_lower
lemmas NormalN_def = NormalP_def
lemmas NormalN_D = NormalP_D
lemmas ReachN_split = ReachP_split
lemmas ReachN_fixpoint = ReachP_fixpoint
lemmas zornN = zornP

subsection\<open>The Lindenbaum lemma\<close>

context IsACCN0
begin

text\<open>Finite character makes the family of members of \<open>\<C>\<close> above a fixed \<open>S\<close> closed under unions of
nonempty chains; this has no Lean counterpart, where the corresponding step is inlined in
\<open>lindenbaum\<close>.\<close>

lemma UnionN_mem: assumes ch: "ChainN Ch" and ne: "Ch T\<^sub>0" and mem: "\<And>T. Ch T \<Longrightarrow> \<C> T" shows "\<C>
    (UnionN Ch)"
proof (rule compact)
  fix L :: "('a, 'i) FormulaN list"
  assume L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> UnionN Ch \<chi>"
  obtain T where T: "Ch T" "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> T \<chi>"
    using list_subset_chainN[OF ch ne L] by blast
  have "SubsetN (ofListN L) T" using T(2) by (simp add: SubsetN_def)
  then show "\<C> (ofListN L)" by (rule subset[OF mem[OF T(1)]])
qed

text\<open>The Lindenbaum lemma without saturation: it uses only closure under subsets and finite
character. The counterpart of \<open>lindenbaum\<^sub>0\<close>, which takes its maximal member from the same
\<open>zorn\<close>, here under the alias \<open>zornN\<close>.\<close>

theorem lindenbaum0: assumes hS: "\<C> S" shows "\<exists>H. MaximalN \<C> H \<and> SubsetN S H"
  by (smt (verit, ccfv_threshold) MaximalN_def SubsetN_D UnionN_mem hS insertN_self subset_insertN
      zornN)

end

context IsACCN
begin

text\<open>The Lindenbaum lemma: every member of an abstract consistency class extends to a maximal
member.\<close>

lemmas lindenbaum = lindenbaum0

end

subsection\<open>The canonical model\<close>

text\<open>Admitted worlds: the maximal members of \<open>\<C>\<close>; the counterpart of \<open>PML.Multi.CanonWorld\<close>, which
is a subtype in Lean and the universe predicate of the bounded semantics here.\<close>

definition CanonWorldN :: "(('a, 'i) MSetN \<Rightarrow> bool) \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool"
  where "CanonWorldN \<C> H \<equiv> MaximalN \<C> H"

text\<open>Canonical accessibility of agent \<open>i\<close>: between admitted worlds, \<open>H\<close> sees \<open>H'\<close> when the box
projection of \<open>H\<close> for \<open>i\<close> is contained in \<open>H'\<close>; a non-admitted formula predicate sees exactly
itself, for every agent. The counterpart of \<open>PML.Multi.canonR\<close>, whose Lean domain is the subtype
and which therefore needs no second disjunct.\<close>

definition canonR :: "(('a, 'i) MSetN \<Rightarrow> bool) \<Rightarrow> ('i, ('a, 'i) MSetN) Relations"
  where "canonR \<C> i H H' \<equiv> (MaximalN \<C> H \<and> MaximalN \<C> H' \<and> SubsetN (boxProjN i H) H')
                             \<or> (\<not> MaximalN \<C> H \<and> H' = H)"

text\<open>Canonical valuation: membership of the atom; the counterpart of \<open>PML.Multi.canonV\<close>.\<close>

definition canonV :: "('a, ('a, 'i) MSetN) Valuation"
  where "canonV a H \<equiv> H (a\<^sup>n\<^sup>p)"

text\<open>Kripke truth in the canonical model; the counterpart of \<open>PML.Multi.canonEval\<close>. Lean's
universe is \<open>fullUniverse (CanonWorld C)\<close> because its worlds are a subtype; here it is the
predicate \<open>CanonWorldN \<C>\<close> on the type of formula predicates.\<close>

abbreviation canonEvalN ::
    "(('a, 'i) MSetN \<Rightarrow> bool) \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> ('a, 'i) FormulaN \<Rightarrow> bool"
  where "canonEvalN \<C> H \<phi> \<equiv> \<langle>CanonWorldN \<C>,canonR \<C>,canonV\<rangle>,H \<Turnstile>\<^sup>n\<^sup>p \<phi>"

text\<open>Between admitted worlds the canonical relation of \<open>i\<close> is the box-projection inclusion, and it
never leads from an admitted world to a non-admitted one. These have no Lean counterpart, where
the worlds are a subtype.\<close>

lemma canonR_max:
  "MaximalN \<C> H \<Longrightarrow> MaximalN \<C> H' \<Longrightarrow> canonR \<C> i H H' \<longleftrightarrow> SubsetN (boxProjN i H) H'"
  by (simp add: canonR_def)

lemma canonR_maxD: "canonR \<C> i H H' \<Longrightarrow> MaximalN \<C> H \<Longrightarrow> MaximalN \<C> H'"
  by (simp add: canonR_def)

context IsACCN0
begin

subsection\<open>The truth lemma\<close>

text\<open>Membership implies truth, and membership of the negation implies falsity, simultaneously by
induction on the formula; saturation is not used. The counterpart of \<open>truth_lemma\<^sub>0\<close>.\<close>

theorem truth_lemma0:
  "MaximalN \<C> H \<Longrightarrow> (H \<phi> \<longrightarrow> canonEvalN \<C> H \<phi>) \<and> (H (\<not>\<^sup>n\<^sup>p \<phi>) \<longrightarrow> \<not> canonEvalN \<C> H \<phi>)"
proof (induction \<phi> arbitrary: H)
  case (boxN i \<phi>)
  show ?case
  proof (intro conjI impI)
    assume b: "H (\<box>\<^sup>n\<^sup>p i \<phi>)"
    have "\<And>H'. CanonWorldN \<C> H' \<Longrightarrow> canonR \<C> i H H' \<Longrightarrow> canonEvalN \<C> H' \<phi>"
  by (simp add: CanonWorldN_def SubsetN_def b boxN.IH boxN.prems canonR_max)
    then show "canonEvalN \<C> H (\<box>\<^sup>n\<^sup>p i \<phi>)" by auto
  next
    assume "H (\<not>\<^sup>n\<^sup>p (\<box>\<^sup>n\<^sup>p i \<phi>))"
    then obtain H' where H': "MaximalN \<C> H'"
        "SubsetN (insertN (boxProjN i H) (\<not>\<^sup>n\<^sup>p \<phi>)) H'"
      using lindenbaum0[OF box[OF MaximalN_mem[OF boxN.prems]]] by blast
    have n: "\<not> canonEvalN \<C> H' \<phi>"
      using boxN.IH[OF H'(1)] H'(2) by (auto simp: SubsetN_def)
    have r: "canonR \<C> i H H'"
      using canonR_max[OF boxN.prems H'(1)] H'(2) by (auto simp: SubsetN_def)
    show "\<not> canonEvalN \<C> H (\<box>\<^sup>n\<^sup>p i \<phi>)"
      using r H'(1) n unfolding CanonWorldN_def by auto
  qed
qed (auto simp: canonV_def dest: MaximalN_not_both0 MaximalN_negneg0
                MaximalN_imp_elim0 MaximalN_negimp0)

subsection\<open>The model existence theorem\<close>

text\<open>Model existence without saturation: every member of an \<open>IsACCN0\<close> class is satisfied at some
admitted world of the canonical model. The counterpart of \<open>model_existence\<^sub>0\<close>.\<close>

theorem model_existence0: assumes hS: "\<C> S" shows "\<exists>H. CanonWorldN \<C> H \<and> (\<forall>\<phi>. S \<phi> \<longrightarrow> canonEvalN \<C> H
    \<phi>)"
  using lindenbaum0[OF hS] truth_lemma0 by (auto simp: CanonWorldN_def SubsetN_def)

end

context IsACCN
begin

text\<open>The truth lemma for abstract consistency classes: \<open>truth_lemma0\<close> by locale import, where Lean
composes \<open>truth_lemma\<^sub>0\<close> with \<open>toIsACC\<^sub>0\<close>.\<close>

lemmas truth_lemma = truth_lemma0

text\<open>Membership and truth coincide at every admitted world, by the two halves of the truth
lemma.\<close>

text\<open>Every member of an abstract consistency class is satisfied at some admitted world of the
canonical model; the counterpart of \<open>model_existence\<close>.\<close>

lemmas model_existence = model_existence0

end

text\<open>At an admitted world, truth in the canonical model is the same whether the boxes range over
the admitted worlds or over the whole type of formula predicates: no canonical relation ever leads
from an admitted world to a non-admitted one. The lemma has no Lean counterpart, because Lean's
canonical worlds are a subtype and its \<open>canonEval\<close> is therefore already a full-universe truth; it
is the price of replacing the subtype by a universe predicate, which
\<open>PMLinHOL_poly_model_existence\<close> pays in the same way.\<close>

lemma canonEvalN_full_iff:
  fixes \<C> :: "('a, 'i) MSetN \<Rightarrow> bool"
  shows "MaximalN \<C> H \<Longrightarrow>
     \<langle>fullUniverse,canonR \<C>,canonV\<rangle>,H \<Turnstile>\<^sup>n\<^sup>p \<phi> \<longleftrightarrow> canonEvalN \<C> H \<phi>"
  by (induction \<phi> arbitrary: H) (auto simp: CanonWorldN_def dest: canonR_maxD)

context IsACCN
begin

subsection\<open>Frame conditions of the canonical model, per agent\<close>

text\<open>T for agent \<open>i\<close> makes the canonical relation of \<open>i\<close> reflexive; the counterpart of
\<open>canonR_reflexive\<close>.\<close>

lemma canonR_reflexive: assumes hT: "\<forall>\<chi>. SchemaTN i \<chi> \<longrightarrow> Ax \<chi>" shows "Reflexive (canonR \<C> i)"
  unfolding Reflexive_def canonR_def SubsetN_def
  by (metis MaximalN_ax MaximalN_mp SchemaTN_intro boxProjN_apply hT[rule_format])

text\<open>4 for agent \<open>i\<close> makes the canonical relation of \<open>i\<close> transitive; the counterpart of
\<open>canonR_transitive\<close>.\<close>

lemma canonR_transitive: assumes h4: "\<forall>\<chi>. SchemaFourN i \<chi> \<longrightarrow> Ax \<chi>" shows "Transitive (canonR \<C> i)"
  unfolding Transitive_def canonR_def SubsetN_def
  by (metis MaximalN_ax MaximalN_mp SchemaFourN_intro boxProjN_apply h4[rule_format])

text\<open>The key step for B and 5: an admitted world containing \<open>\<box>\<^sub>i\<phi>\<close> and \<open>\<diamond>\<^sub>i\<not>\<phi>\<close> is impossible. The
counterpart of \<open>not_box_and_diamond_neg\<close>.\<close>

lemma not_box_and_diamond_neg: assumes H: "MaximalN \<C> H" and b: "H (\<box>\<^sup>n\<^sup>p i \<phi>)" and d: "H (\<diamond>\<^sup>n\<^sup>p i
    (\<not>\<^sup>n\<^sup>p \<phi>))" shows False
  by (smt (verit, ccfv_SIG) H IsACCN.lindenbaum IsACCN_axioms MaximalN_mem MaximalN_negneg
      MaximalN_not_both SubsetN_def b box boxProjN_apply d diamondN_def insertN_self subset_insertN)

text\<open>5 for agent \<open>i\<close> makes the canonical relation of \<open>i\<close> Euclidean; the counterpart of
\<open>canonR_euclidean\<close>.\<close>

lemma canonR_euclidean: assumes h5: "\<forall>\<chi>. SchemaFiveN i \<chi> \<longrightarrow> Ax \<chi>" shows "Euclidean (canonR \<C> i)"
  unfolding Euclidean_def
proof (intro allI impI)
  fix H H' H'' :: "('a, 'i) MSetN"
  assume HH': "canonR \<C> i H H'" and HH'': "canonR \<C> i H H''"
  show "canonR \<C> i H' H''"
  proof (cases "MaximalN \<C> H")
    case True
    have m1: "MaximalN \<C> H'" by (rule canonR_maxD[OF HH' True])
    have m2: "MaximalN \<C> H''" by (rule canonR_maxD[OF HH'' True])
    have s1: "SubsetN (boxProjN i H) H'" using canonR_max[OF True m1] HH' by blast
    have s2: "SubsetN (boxProjN i H) H''" using canonR_max[OF True m2] HH'' by blast
    have "SubsetN (boxProjN i H') H''"
      unfolding SubsetN_def
    proof (intro allI impI)
      fix \<phi> assume b: "boxProjN i H' \<phi>"
      show "H'' \<phi>"
      proof (rule ccontr)
        assume "\<not> H'' \<phi>"
        then have "H (\<diamond>\<^sup>n\<^sup>p i (\<not>\<^sup>n\<^sup>p \<phi>))"
          using MaximalN_complete[OF True, of "\<box>\<^sup>n\<^sup>p i (\<not>\<^sup>n\<^sup>p (\<not>\<^sup>n\<^sup>p \<phi>))"] s2
                MaximalN_negneg[OF m2] by (auto simp: diamondN_def SubsetN_def)
        then have "H (\<box>\<^sup>n\<^sup>p i (\<diamond>\<^sup>n\<^sup>p i (\<not>\<^sup>n\<^sup>p \<phi>)))"
          by (rule MaximalN_mp[OF True MaximalN_ax[OF True
                h5[rule_format, OF SchemaFiveN_intro]]])
        then show False
          using s1 b not_box_and_diamond_neg[OF m1] by (auto simp: SubsetN_def)
      qed
    qed
    then show ?thesis using m1 m2 by (simp add: canonR_def)
  next
    case False
    then show ?thesis using HH' HH'' by (simp add: canonR_def)
  qed
qed

text\<open>T and 5 for agent \<open>i\<close> make the canonical relation of \<open>i\<close> an equivalence; the counterpart of
\<open>canonR_equivalence\<close>.\<close>

lemma canonR_equivalence: assumes hT: "\<forall>\<chi>. SchemaTN i \<chi> \<longrightarrow> Ax \<chi>" and h5: "\<forall>\<chi>. SchemaFiveN i \<chi> \<longrightarrow> Ax \<chi>"
    shows "EquivalenceFrame (canonR \<C> i)"
  by (rule iffD2[OF equivalenceFrame_iff_reflexive_euclidean
        conjI[OF canonR_reflexive[OF hT] canonR_euclidean[OF h5]]])

text\<open>D for agent \<open>i\<close> makes the canonical relation of \<open>i\<close> serial within the admitted worlds. Lean's
\<open>canonR_serial\<close> appears as this lemma and the next, for the reason that \<open>PMLinHOL_poly_cube\<close>
gives. Here no witness formula has to be chosen, because the step that extends \<open>boxProjN i H\<close> to
a member of \<open>\<C>\<close> is sound for every formula; Lean takes an arbitrary atom and splits on the atom
type being empty, since a formula needs an atom and a Lean type may have none.\<close>

lemma canonR_serialOn: assumes hD: "\<forall>\<chi>. SchemaDN i \<chi> \<longrightarrow> Ax \<chi>" shows "SerialOn (CanonWorldN \<C>) (canonR
    \<C> i)"
  unfolding SerialOn_def
proof (intro allI impI)
  fix H :: "('a, 'i) MSetN"
  assume "CanonWorldN \<C> H"
  then have m: "MaximalN \<C> H" by (simp add: CanonWorldN_def)
  have "\<exists>S. \<C> S \<and> SubsetN (boxProjN i H) S"
    using box[OF MaximalN_mem[OF m]] MaximalN_mp[OF m]
          MaximalN_ax[OF m hD[rule_format, OF SchemaDN_intro]]
          MaximalN_neg_of_not_mem[OF m] subset_insertN
    by (metis diamondN_def)
  then show "\<exists>H'. CanonWorldN \<C> H' \<and> canonR \<C> i H H'"
    using lindenbaum canonR_max[OF m] SubsetN_trans by (metis CanonWorldN_def)
qed

text\<open>On the whole type of formula predicates the canonical relation of \<open>i\<close> is serial as well,
because a non-admitted predicate sees itself. Lean's \<open>canonR_serial\<close> is this statement, at its
subtype of admitted worlds.\<close>

lemma canonR_serial: assumes hD: "\<forall>\<chi>. SchemaDN i \<chi> \<longrightarrow> Ax \<chi>" shows "Serial (canonR \<C> i)"
  using canonR_serialOn[OF hD]
  unfolding Serial_def SerialOn_def CanonWorldN_def canonR_def by blast

text\<open>The interaction axiom \<open>\<box>\<^sub>i\<phi> \<supset> \<box>\<^sub>j\<phi>\<close>: the canonical relation of \<open>j\<close> is contained in that of
\<open>i\<close>; the counterpart of \<open>canonR_incl\<close>.\<close>

lemma canonR_incl: assumes hI: "\<forall>\<chi>. SchemaInclN i j \<chi> \<longrightarrow> Ax \<chi>" and r: "canonR \<C> j H H'" shows "canonR
    \<C> i H H'"
  using r unfolding canonR_def SubsetN_def
  by (metis MaximalN_ax MaximalN_mp SchemaInclN_intro boxProjN_apply hI[rule_format])

end

subsection\<open>Consistent sets\<close>

text\<open>A set is inconsistent when a finite list of its members locally derives some formula together
with its negation; the counterparts of \<open>PML.Multi.Inconsistent\<close> and \<open>PML.Multi.Consistent\<close>. The
finite subset is a \<^emph>\<open>list\<close>, as in Lean.\<close>

definition Inconsistent :: "('a, 'i) SchemaN \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool" where
  "Inconsistent Ax S \<equiv> \<exists>L \<phi>. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>)
                              \<and> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi>) \<and> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<not>\<^sup>n\<^sup>p \<phi>))"

definition Consistent :: "('a, 'i) SchemaN \<Rightarrow> ('a, 'i) MSetN \<Rightarrow> bool" where
  "Consistent Ax S \<equiv> \<not> Inconsistent Ax S"

text\<open>The counterpart of \<open>inconsistent_of_lists\<close>.\<close>

lemma inconsistent_of_listsN: assumes h\<^sub>1: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> S \<chi>" and h\<^sub>2: "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> S \<chi>"
    and d\<^sub>1: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L\<^sub>1 \<phi>" and d\<^sub>2: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L\<^sub>2 (\<not>\<^sup>n\<^sup>p \<phi>)" shows
    "Inconsistent Ax S"
  unfolding Inconsistent_def
proof (intro exI conjI)
  show "\<forall>\<chi>. MemL \<chi> (L\<^sub>1 @ L\<^sub>2) \<longrightarrow> S \<chi>" using h\<^sub>1 h\<^sub>2 by auto
  show "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (L\<^sub>1 @ L\<^sub>2) \<phi>" by (rule impList_monoN[OF _ d\<^sub>1]) simp
  show "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (L\<^sub>1 @ L\<^sub>2) (\<not>\<^sup>n\<^sup>p \<phi>)" by (rule impList_monoN[OF _ d\<^sub>2]) simp
qed

text\<open>The special case in which the negation of the locally derived formula already belongs to the
set. Lean has no separate lemma for it and inlines the pattern, with \<open>L\<^sub>2 := [neg \<phi>]\<close> and
\<open>impList_hyp\<close>, at each of its four uses; \<open>PMLinHOL_poly_completeness\<close> factors it out as
\<open>inconsistent_of_mem_neg\<close>, and so does this theory.\<close>

lemma inconsistent_of_mem_negN: assumes hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>" and d: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi>" and
    n: "S (\<not>\<^sup>n\<^sup>p \<phi>)" shows "Inconsistent Ax S"
  by (smt (verit, del_insts) Inconsistent_def MemL.simps(2) d h1N hL impList_applyN impList_cons
      impList_hypN n)

text\<open>Discharging an adjoined hypothesis; the counterpart of \<open>extract\<close>, whose Lean name is a
reserved outer-syntax keyword of Isabelle and therefore cannot name a fact at all. The replacement
list is \<open>filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L\<close>, as in Lean.\<close>

lemma extractN: assumes hL: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertN S \<phi> \<chi>" and h: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<gamma>" shows
    "\<exists>L'. (\<forall>\<chi>. MemL \<chi> L' \<longrightarrow> S \<chi>) \<and> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L' (\<phi> \<supset>\<^sup>n\<^sup>p \<gamma>))"
proof (intro exI conjI)
  show "\<forall>\<chi>. MemL \<chi> (filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L) \<longrightarrow> S \<chi>" using hL by auto
  have "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (\<phi> # filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L) \<gamma>"
    by (rule impList_monoN[OF _ h]) auto
  then show "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (filter (\<lambda>\<chi>. \<chi> \<noteq> \<phi>) L) (\<phi> \<supset>\<^sup>n\<^sup>p \<gamma>)" by simp
qed

text\<open>The counterparts of \<open>neg_of_inconsistent_insert\<close> and \<open>pos_of_inconsistent_insert_neg\<close>.\<close>

lemma neg_of_inconsistent_insertN: assumes h: "Inconsistent Ax (insertN S \<phi>)" shows "\<exists>L. (\<forall>\<chi>. MemL \<chi>
    L \<longrightarrow> S \<chi>) \<and> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<not>\<^sup>n\<^sup>p \<phi>))"
proof -
  obtain L \<psi> where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> insertN S \<phi> \<chi>"
      "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<psi>" "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L (\<not>\<^sup>n\<^sup>p \<psi>)"
    using h unfolding Inconsistent_def by blast
  obtain L\<^sub>1 where L1: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L\<^sub>1 (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>)"
    using extractN[OF L(1) L(2)] by blast
  obtain L\<^sub>2 where L2: "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L\<^sub>2 (\<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<psi>)"
    using extractN[OF L(1) L(3)] by blast
  have e\<^sub>1: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (L\<^sub>1 @ L\<^sub>2) (\<phi> \<supset>\<^sup>n\<^sup>p \<psi>)"
    by (rule impList_monoN[OF _ L1(2)]) simp
  have e\<^sub>2: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList (L\<^sub>1 @ L\<^sub>2) (\<phi> \<supset>\<^sup>n\<^sup>p \<not>\<^sup>n\<^sup>p \<psi>)"
    by (rule impList_monoN[OF _ L2(2)]) simp
  have m: "\<forall>\<chi>. MemL \<chi> (L\<^sub>1 @ L\<^sub>2) \<longrightarrow> S \<chi>" using L1(1) L2(1) by auto
  show ?thesis using impList_mpN[OF impList_applyN[OF reductioN e\<^sub>1] e\<^sub>2] m by blast
qed

lemma pos_of_inconsistent_insert_negN: assumes h: "Inconsistent Ax (insertN S (\<not>\<^sup>n\<^sup>p \<phi>))" shows "\<exists>L.
    (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<and> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi>)"
  using neg_of_inconsistent_insertN[OF h] impList_applyN[OF dneN] by blast

subsection\<open>Consistency is an abstract consistency class\<close>

text\<open>The counterpart of \<open>consistent_acc\<close>. Lean builds the structure instance
\<open>IsACC Ax (Consistent Ax)\<close> field by field; here the nine fields are the nine goals left by
\<^theory_text>\<open>unfold_locales\<close>, the eight of \<open>IsACCN0\<close> first and \<open>sat\<close> last; Lean's \<open>consistent_acc\<close>
gives \<open>sat\<close> before \<open>ax\<close>.\<close>

theorem consistent_accN:
  fixes Ax :: "('a, 'i) SchemaN"
  shows "IsACCN Ax (Consistent Ax)"
proof (unfold_locales, goal_cases subset compact atom negneg imp negimp box ax sat)
  \<comment>\<open>\<open>subset\<close>: consistency is inherited by subsets.\<close>
  case (subset S T)
  then show ?case unfolding Consistent_def Inconsistent_def SubsetN_def by blast
next
  \<comment>\<open>\<open>compact\<close>: finite character, over lists of members.\<close>
  case (compact S)
  then show ?case unfolding Consistent_def Inconsistent_def by fastforce
next
  \<comment>\<open>\<open>atom\<close>: no consistent set contains an atom together with its negation. The two
  one-element lists have to be written down; \<open>metis\<close> does not invent a list literal.\<close>
  case (atom S a)
  show ?case
  proof (rule notI)
    assume m: "S (a\<^sup>n\<^sup>p) \<and> S (\<not>\<^sup>n\<^sup>p (a\<^sup>n\<^sup>p))"
    have d\<^sub>1: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList [a\<^sup>n\<^sup>p] (a\<^sup>n\<^sup>p)" by (rule impList_hypN) simp
    have d\<^sub>2: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList [\<not>\<^sup>n\<^sup>p (a\<^sup>n\<^sup>p)] (\<not>\<^sup>n\<^sup>p (a\<^sup>n\<^sup>p))" by (rule impList_hypN) simp
    have "Inconsistent Ax S"
      by (rule inconsistent_of_listsN[OF _ _ d\<^sub>1 d\<^sub>2]) (use m in simp_all)
    then show False using atom unfolding Consistent_def by blast
  qed
next
  \<comment>\<open>\<open>negneg\<close>.\<close>
  case (negneg S \<phi>)
  then show ?case
    by (metis Consistent_def inconsistent_of_mem_negN neg_of_inconsistent_insertN)
next
  \<comment>\<open>\<open>imp\<close>. Here the list that witnesses inconsistency has to be built by hand: it is
  \<open>(\<phi> \<supset> \<psi>) # L\<^sub>1\<close>, and no search invents it.\<close>
  case (imp S \<phi> \<psi>)
  show ?case
  proof (rule ccontr)
    assume "\<not> (Consistent Ax (insertN S (\<not>\<^sup>n\<^sup>p \<phi>)) \<or> Consistent Ax (insertN S \<psi>))"
    then obtain L\<^sub>1 L\<^sub>2 where L: "\<forall>\<chi>. MemL \<chi> L\<^sub>1 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L\<^sub>1 \<phi>"
        "\<forall>\<chi>. MemL \<chi> L\<^sub>2 \<longrightarrow> S \<chi>" "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L\<^sub>2 (\<not>\<^sup>n\<^sup>p \<psi>)"
      using pos_of_inconsistent_insert_negN neg_of_inconsistent_insertN
      unfolding Consistent_def by blast
    have "Inconsistent Ax S"
    proof (rule inconsistent_of_listsN[where L\<^sub>1 = "(\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) # L\<^sub>1", OF _ L(3) _ L(4)])
      show "\<forall>\<chi>. MemL \<chi> ((\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) # L\<^sub>1) \<longrightarrow> S \<chi>" using imp(2) L(1) by auto
      show "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList ((\<phi> \<supset>\<^sup>n\<^sup>p \<psi>) # L\<^sub>1) \<psi>"
        using impList_applyN[OF imp_appN L(2)] by simp
    qed
    then show False using imp(1) unfolding Consistent_def by blast
  qed
next
  \<comment>\<open>\<open>negimp\<close>. Here the two lists come from \<open>neg_of_inconsistent_insertN\<close> and \<open>extractN\<close>,
  but their existential statements turn \<open>metis\<close> into a search that does not come back.\<close>
  case (negimp S \<phi> \<psi>)
  show ?case
    unfolding Consistent_def
    by (metis Consistent_def extractN inconsistent_of_mem_negN negimp(1,2)
        pos_of_inconsistent_insert_negN)
next
  \<comment>\<open>\<open>box\<close>: Fitting's K condition, for the agent \<open>i\<close>. The witness list \<open>map (boxN i) L\<close> is
  written down for the same reason.\<close>
  case (box S i \<phi>)
  show ?case
    unfolding Consistent_def
  proof (rule notI)
    assume "Inconsistent Ax (insertN (boxProjN i S) (\<not>\<^sup>n\<^sup>p \<phi>))"
    then obtain L where L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> boxProjN i S \<chi>" "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> impList L \<phi>"
      using pos_of_inconsistent_insert_negN by blast
    have "Inconsistent Ax S"
      by (rule inconsistent_of_mem_negN[where L = "map (boxN i) L",
            OF _ impList_boxN[OF L(2)]])
         (use L(1) box in \<open>auto simp: MemL_map\<close>)
    then show False using box unfolding Consistent_def by blast
  qed
next
  \<comment>\<open>\<open>ax\<close>: the chosen schemata may be adjoined.\<close>
  case (ax S \<phi>)
  then show ?case
    by (metis Consistent_def DerivN.axN impList_of_theoremN inconsistent_of_listsN
        neg_of_inconsistent_insertN)
next
  \<comment>\<open>\<open>sat\<close>: saturation, which is the cut rule.\<close>
  case (sat S \<phi>)
  show ?case
  by (metis Consistent_def inconsistent_of_listsN neg_of_inconsistent_insertN sat)
qed

text\<open>An underivable formula has a consistent negation; the counterpart of
\<open>consistent_single_neg\<close>.\<close>

lemma consistent_single_negN: assumes h: "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>)" shows "Consistent Ax (singleN (\<not>\<^sup>n\<^sup>p \<phi>))"
  unfolding Consistent_def
  by (metis HypsNoneN_def Inconsistent_def h impList_monoN impList_nil insertN_def
      pos_of_inconsistent_insert_negN singleN_def)

subsection\<open>Completeness\<close>

text\<open>The canonical world type of the multimodal logic \<open>Ax\<close>; the counterpart of \<open>Canon\<close>. In Lean
this is the subtype \<open>CanonWorld (Consistent Ax)\<close> of the maximal members and therefore depends on
\<open>Ax\<close>; here the worlds are the formula predicates themselves and the admitted ones are cut out by
the universe predicate \<open>CanonWorldN (Consistent Ax)\<close>, so the type does not. Lean's
\<open>CanonHyps Ax \<Gamma>\<close> is the same type synonym, with the universe predicate
\<open>CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))\<close>.\<close>

type_synonym ('a, 'i) CanonN = "('a, 'i) MSetN"

text\<open>Completeness for classes of bounded frames, full-universe form; the counterpart of
\<open>complete_full_of_frames\<close>. The Lean statement is already a full-universe one because its worlds are
a subtype, and the passage to the bounded canonical universe is \<open>canonEvalN_full_iff\<close>.\<close>

theorem complete_full_of_frames: fixes Cls :: "('i, ('a, 'i) CanonN) FrameClassN" assumes hCls: "Cls
    fullUniverse (canonR (Consistent Ax))" and hvalid: "\<And>\<rho> \<nu> w. Cls fullUniverse \<rho> \<Longrightarrow>
    \<langle>fullUniverse,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p \<phi>" shows "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (metis CanonWorldN_def IsACCN.axioms(1) IsACCN0.model_existence0 canonEvalN_full_iff
      consistent_accN consistent_single_negN eval.simps(2) hCls hvalid singleN_apply)

text\<open>Completeness for classes of bounded frames; the counterpart of \<open>complete_of_frames\<close>.\<close>

theorem complete_of_frames: fixes Cls :: "('i, ('a, 'i) CanonN) FrameClassN" assumes hCls: "Cls
    fullUniverse (canonR (Consistent Ax))" and hvalid: "ValidOnFramesN Cls \<phi>" shows "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  by (rule complete_full_of_frames[where Cls = Cls, OF hCls])
     (use hvalid in \<open>simp add: ValidOnFramesN_def\<close>)

text\<open>Soundness and completeness, generically; the counterpart of \<open>iff_of_frames\<close>, whose Lean
right-hand side quantifies over all world types and which is stated here at the canonical world
type.\<close>

theorem iff_of_framesN: fixes Cls :: "('i, ('a, 'i) CanonN) FrameClassN" assumes hs: "SchemaSoundOn
    Cls Ax" and hc: "Cls fullUniverse (canonR (Consistent Ax))" shows "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow>
    ValidOnFramesN Cls \<phi>"
  using soundness_theorem_onN[OF _ hs] complete_of_frames[where Cls = Cls, OF hc] by blast

subsubsection\<open>The canonical relations of the logics\<close>

text\<open>Each lemma takes an inclusion of the schemata of a logic in \<open>Ax\<close>, so that it applies to the
logic itself and to its extension by global hypotheses. The counterparts of \<open>canon_KTn\<close>,
\<open>canon_S4n\<close>, \<open>canon_S5n\<close>, \<open>canon_KD45n\<close> and \<open>canon_KIncl\<close>; the frame-condition lemmas of the locale
are applied to \<open>consistent_accN\<close> explicitly, as Lean passes it as the instance argument.\<close>

lemma canon_KTn: fixes Ax :: "('a, 'i) SchemaN" assumes h: "\<forall>\<chi>. KTn \<chi> \<longrightarrow> Ax \<chi>" shows "\<forall>i. Reflexive
    (canonR (Consistent Ax) i)"
  using h by (intro allI IsACCN.canonR_reflexive[OF consistent_accN]) (auto simp: KTn_def)

lemma canon_S4n: fixes Ax :: "('a, 'i) SchemaN" assumes h: "\<forall>\<chi>. S4n \<chi> \<longrightarrow> Ax \<chi>" shows "\<forall>i. Reflexive
    (canonR (Consistent Ax) i) \<and> Transitive (canonR (Consistent Ax) i)"
  using h by (intro allI conjI IsACCN.canonR_reflexive[OF consistent_accN]
      IsACCN.canonR_transitive[OF consistent_accN]) (auto simp: S4n_def)

lemma canon_S5n: fixes Ax :: "('a, 'i) SchemaN" assumes h: "\<forall>\<chi>. S5n \<chi> \<longrightarrow> Ax \<chi>" shows "\<forall>i.
    EquivalenceFrame (canonR (Consistent Ax) i)"
  using h by (intro allI IsACCN.canonR_equivalence[OF consistent_accN]) (auto simp: S5n_def)

text\<open>For \<open>KD45\<^sub>n\<close> the two universes of \<open>PMLinHOL_poly_cube\<close> are two different goals, because
seriality is relative to the universe; \<open>canon_KD45n\<close> is the \<open>fullUniverse\<close> instance that Lean
states and weak completeness uses, \<open>canon_KD45n_on\<close> the bounded one that strong completeness
needs and that has no Lean counterpart.\<close>

lemma canon_KD45n: fixes Ax :: "('a, 'i) SchemaN" assumes h: "\<forall>\<chi>. KD45n \<chi> \<longrightarrow> Ax \<chi>" shows "\<forall>i.
    SerialOn fullUniverse (canonR (Consistent Ax) i) \<and> Transitive (canonR (Consistent Ax) i) \<and>
    Euclidean (canonR (Consistent Ax) i)"
  using h by (intro allI conjI iffD2[OF serialOn_full_iff]
      IsACCN.canonR_serial[OF consistent_accN]
      IsACCN.canonR_transitive[OF consistent_accN]
      IsACCN.canonR_euclidean[OF consistent_accN]) (auto simp: KD45n_def)

lemma canon_KD45n_on: fixes Ax :: "('a, 'i) SchemaN" assumes h: "\<forall>\<chi>. KD45n \<chi> \<longrightarrow> Ax \<chi>" shows "\<forall>i.
    SerialOn (CanonWorldN (Consistent Ax)) (canonR (Consistent Ax) i) \<and> Transitive (canonR
    (Consistent Ax) i) \<and> Euclidean (canonR (Consistent Ax) i)"
  using h by (intro allI conjI IsACCN.canonR_serialOn[OF consistent_accN]
      IsACCN.canonR_transitive[OF consistent_accN]
      IsACCN.canonR_euclidean[OF consistent_accN]) (auto simp: KD45n_def)

lemma canon_KIncl: fixes Ax :: "('a, 'i) SchemaN" assumes h: "\<forall>\<chi>. KIncl i j \<chi> \<longrightarrow> Ax \<chi>" shows "\<forall>H H'.
    canonR (Consistent Ax) j H H' \<longrightarrow> canonR (Consistent Ax) i H H'"
by (metis IsACCN.canonR_incl KIncl_def consistent_accN h)

subsubsection\<open>Soundness and completeness of the logics\<close>

text\<open>\<open>K\<^sub>n\<close>, \<open>KT\<^sub>n\<close> and \<open>S4\<^sub>n\<close> are sound and complete for all bounded frames, for the frames
all of whose relations are reflexive, and for those all of whose relations are reflexive and
transitive; stated at the canonical world type, as the header explains.\<close>

theorem Kn_iff:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> ValidOnFramesN (\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). True) \<phi>"
  by (rule iff_of_framesN[OF Kn_sound]) simp

theorem KTn_iff:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>KTn\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> ValidOnFramesN
           (\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. Reflexive (\<rho> i)) \<phi>"
  by (rule iff_of_framesN[OF KTn_sound]) (rule canon_KTn, simp)

theorem S4n_iff:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>S4n\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> ValidOnFramesN
           (\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
              \<forall>i. Reflexive (\<rho> i) \<and> Transitive (\<rho> i)) \<phi>"
  by (rule iff_of_framesN[OF S4n_sound]) (rule canon_S4n, simp)

text\<open>\<open>S5\<^sub>n\<close>, the logic of knowledge of \<open>n\<close> agents, is sound and complete for the frames whose
relations are all equivalences; the counterpart of \<open>S5n_iff\<close>.\<close>
theorem S5n_iff:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> ValidOnFramesN
           (\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. EquivalenceFrame (\<rho> i)) \<phi>"
  by (rule iff_of_framesN[OF S5n_sound]) (rule canon_S5n, simp)

text\<open>\<open>KD45\<^sub>n\<close>, the logic of belief of \<open>n\<close> agents; the counterpart of \<open>KD45n_iff\<close>.\<close>
theorem KD45n_iff:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>KD45n\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> ValidOnFramesN
           (\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
              \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i)) \<phi>"
  by (rule iff_of_framesN[OF KD45n_sound]) (rule canon_KD45n, simp)

theorem KIncl_iff:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>KIncl i j\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> ValidOnFramesN
           (\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>x y. \<rho> j x y \<longrightarrow> \<rho> i x y) \<phi>"
  by (rule iff_of_framesN[OF KIncl_sound])
     (use canon_KIncl[where i = i and j = j and Ax = "KIncl i j :: ('a, 'i) SchemaN",
           simplified] in simp)

subsubsection\<open>Strong completeness for global consequence\<close>

text\<open>Global hypotheses behave exactly like additional axiom schemata; the counterpart of
\<open>deriv_iff_deriv_union\<close>. The union is \<open>\<squnion>\<^sup>n\<^sup>p\<close> of \<open>PMLinHOL_poly_multi\<close>, which is Lean's
\<open>Union (Schema Atom Agent)\<close> instance.\<close>

theorem deriv_iff_deriv_unionN: "(\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>) \<longleftrightarrow> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>\<^esub> \<phi>)"
proof
  assume "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  then show "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>\<^esub> \<phi>"
    by (induction rule: DerivN.induct) (auto intro: DerivN.intros)
next
  assume "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>\<^esub> \<phi>"
  then show "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
    by (induction rule: DerivN.induct) (auto intro: DerivN.intros)
qed

text\<open>In the canonical model of \<open>Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>\<close>, every hypothesis is globally true. Lean inlines this
step in \<open>strong_complete_of_frames\<close>; \<open>PMLinHOL_poly_completeness\<close> factors it out as
\<open>hyps_globalTrueN\<close>, and so does this theory.\<close>

lemma hyps_globalTrueN: fixes Ax \<Gamma> :: "('a, 'i) SchemaN" assumes h\<gamma>: "\<Gamma> \<gamma>" shows "GlobalTrue
    (CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))) canonV \<gamma>"
  unfolding GlobalTrue_def
  using IsACCN.truth_lemma h\<gamma> SchemaUnionN_def CanonWorldN_def consistent_accN IsACCN.MaximalN_ax
    canonEvalN_full_iff by fastforce

text\<open>Strong completeness for classes of bounded frames; the counterpart of
\<open>strong_complete_of_frames\<close>. This is the one theorem that evaluates the canonical model on the
bounded universe \<open>CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))\<close> rather than on \<open>fullUniverse\<close>; Lean's
canonical worlds are a subtype, so there the two coincide.\<close>

theorem strong_complete_of_frames: fixes Cls :: "('i, ('a, 'i) CanonN) FrameClassN" assumes hCls:
    "Cls (CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>)))" and h: "\<And>W \<rho> \<nu>.
    Cls W \<rho> \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrue W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrue W \<rho> \<nu> \<phi>" shows "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
proof (subst deriv_iff_deriv_unionN, rule ccontr)
  assume hno: "\<not> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>\<^esub> \<phi>)"
  obtain H where H: "CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>)) H"
      "\<forall>\<psi>. singleN (\<not>\<^sup>n\<^sup>p \<phi>) \<psi> \<longrightarrow> canonEvalN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>)) H \<psi>"
    using IsACCN.model_existence[OF consistent_accN consistent_single_negN[OF hno]] by blast
  have g: "GlobalTrue (CanonWorldN (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>)))
             (canonR (Consistent (Ax \<squnion>\<^sup>n\<^sup>p \<Gamma>))) canonV \<phi>"
    by (rule h[OF hCls]) (use hyps_globalTrueN in blast)
  show False using H(1,2) g unfolding GlobalTrue_def by simp
qed

text\<open>Strong completeness of the five logics; the counterparts of \<open>Kn_strong_complete\<close>,
\<open>KTn_strong_complete\<close>, \<open>S4n_strong_complete\<close>, \<open>S5n_strong_complete\<close> and \<open>KD45n_strong_complete\<close>.
Each canonical frame condition is established for the logic extended by \<open>\<Gamma>\<close>, which is why the
\<open>canon_\<close>\<open>\<dots>\<close> lemmas take an inclusion of schemata.\<close>

theorem Kn_strong_complete: assumes h: "\<And>(W::('a, 'i) CanonN Universe) \<rho> \<nu>. (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrue W
    \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrue W \<rho> \<nu> (\<phi> :: ('a, 'i) FormulaN)" shows "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> \<phi>"
proof (rule strong_complete_of_frames
    [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). True"])
  show "(\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). True)
          (CanonWorldN (Consistent (Kn \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (Kn \<squnion>\<^sup>n\<^sup>p \<Gamma>)))" by simp
qed (rule h)

theorem KTn_strong_complete: assumes h: "\<And>(W::('a, 'i) CanonN Universe) \<rho> \<nu>. (\<forall>i. Reflexive (\<rho> i)) \<Longrightarrow>
    (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrue W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrue W \<rho> \<nu> (\<phi> :: ('a, 'i) FormulaN)" shows "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>KTn\<^esub>
    \<phi>"
proof (rule strong_complete_of_frames
    [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. Reflexive (\<rho> i)"])
  show "(\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. Reflexive (\<rho> i))
          (CanonWorldN (Consistent (KTn \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (KTn \<squnion>\<^sup>n\<^sup>p \<Gamma>)))"
    using canon_KTn[of "KTn \<squnion>\<^sup>n\<^sup>p \<Gamma> :: ('a, 'i) SchemaN"] by simp
qed (rule h)

theorem S4n_strong_complete: assumes h: "\<And>(W::('a, 'i) CanonN Universe) \<rho> \<nu>. (\<forall>i. Reflexive (\<rho> i) \<and>
    Transitive (\<rho> i)) \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrue W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrue W \<rho> \<nu> (\<phi> :: ('a, 'i) FormulaN)"
    shows "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>S4n\<^esub> \<phi>"
proof (rule strong_complete_of_frames
    [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
                    \<forall>i. Reflexive (\<rho> i) \<and> Transitive (\<rho> i)"])
  show "(\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
           \<forall>i. Reflexive (\<rho> i) \<and> Transitive (\<rho> i))
          (CanonWorldN (Consistent (S4n \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (S4n \<squnion>\<^sup>n\<^sup>p \<Gamma>)))"
    using canon_S4n[of "S4n \<squnion>\<^sup>n\<^sup>p \<Gamma> :: ('a, 'i) SchemaN"] by simp
qed (rule h)

theorem S5n_strong_complete: assumes h: "\<And>(W::('a, 'i) CanonN Universe) \<rho> \<nu>. (\<forall>i. EquivalenceFrame
    (\<rho> i)) \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrue W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrue W \<rho> \<nu> (\<phi> :: ('a, 'i) FormulaN)" shows "\<Gamma>
    \<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> \<phi>"
proof (rule strong_complete_of_frames
    [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. EquivalenceFrame (\<rho> i)"])
  show "(\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. EquivalenceFrame (\<rho> i))
          (CanonWorldN (Consistent (S5n \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (S5n \<squnion>\<^sup>n\<^sup>p \<Gamma>)))"
    using canon_S5n[of "S5n \<squnion>\<^sup>n\<^sup>p \<Gamma> :: ('a, 'i) SchemaN"] by simp
qed (rule h)

theorem KD45n_strong_complete: assumes h: "\<And>(W::('a, 'i) CanonN Universe) \<rho> \<nu>. (\<forall>i. SerialOn W (\<rho> i)
    \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i)) \<Longrightarrow> (\<forall>\<gamma>. \<Gamma> \<gamma> \<longrightarrow> GlobalTrue W \<rho> \<nu> \<gamma>) \<Longrightarrow> GlobalTrue W \<rho> \<nu> (\<phi> ::
    ('a, 'i) FormulaN)" shows "\<Gamma> \<turnstile>\<^sup>n\<^sup>p\<^bsub>KD45n\<^esub> \<phi>"
proof (rule strong_complete_of_frames
    [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
                    \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i)"])
  show "(\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
           \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i))
          (CanonWorldN (Consistent (KD45n \<squnion>\<^sup>n\<^sup>p \<Gamma>))) (canonR (Consistent (KD45n \<squnion>\<^sup>n\<^sup>p \<Gamma>)))"
    using canon_KD45n_on[of "KD45n \<squnion>\<^sup>n\<^sup>p \<Gamma> :: ('a, 'i) SchemaN"] by simp
qed (rule h)

subsubsection\<open>Transfer to the shallow embeddings\<close>

text\<open>Shallow transfer, maximal embedding, generically; the counterpart of
\<open>iff_maxValid_of_frames\<close>.\<close>

theorem iff_maxValid_of_framesN: fixes Cls :: "('i, ('a, 'i) CanonN) FrameClassN" assumes hs:
    "SchemaSoundOn Cls Ax" and hc: "Cls fullUniverse (canonR (Consistent Ax))" shows "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>)
    \<longleftrightarrow> (\<forall>W \<rho> \<nu> w. Cls W \<rho> \<longrightarrow> W w \<longrightarrow> toMaxN \<phi> W \<rho> \<nu> w)"
  unfolding iff_of_framesN[OF hs hc] ValidOnFramesN_def by (simp add: eval_iff_toMaxN)

text\<open>Shallow transfer, minimal embedding, generically: only the full-universe part of the class
matters, because the minimal embedding has no universe. The counterpart of
\<open>iff_minValid_of_frames\<close>.\<close>

theorem iff_minValid_of_framesN: fixes Cls :: "('i, ('a, 'i) CanonN) FrameClassN" assumes hs:
    "SchemaSoundOn Cls Ax" and hc: "Cls fullUniverse (canonR (Consistent Ax))" shows "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax\<^esub> \<phi>)
    \<longleftrightarrow> (\<forall>\<rho> \<nu>. Cls fullUniverse \<rho> \<longrightarrow> ValidMinN (toMinN \<rho> \<nu> \<phi>))"
  by (metis (mono_tags, opaque_lifting) ValidMinN_def ValidOnFramesN_def complete_full_of_frames
      eval_full_iff_toMinN fullUniverse_apply hc hs soundness_theorem_onN)

text\<open>The instances that the Lean module states: the counterparts of \<open>Kn_iff_maxValid\<close>,
\<open>S5n_iff_maxValid\<close>, \<open>S5n_iff_minValid\<close> and \<open>KD45n_iff_maxValid\<close>.\<close>

theorem Kn_iff_maxValid:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> (\<forall>(W::('a, 'i) CanonN Universe) (\<rho> :: ('i, ('a, 'i) CanonN) Relations) \<nu> w.
            W w \<longrightarrow> toMaxN \<phi> W \<rho> \<nu> w)"
  using iff_maxValid_of_framesN
      [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). True", OF Kn_sound TrueI]
  by simp

theorem S5n_iff_maxValid:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> (\<forall>(W::('a, 'i) CanonN Universe) (\<rho> :: ('i, ('a, 'i) CanonN) Relations) \<nu> w.
            (\<forall>i. EquivalenceFrame (\<rho> i)) \<longrightarrow> W w \<longrightarrow> toMaxN \<phi> W \<rho> \<nu> w)"
  using iff_maxValid_of_framesN
      [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. EquivalenceFrame (\<rho> i)",
       OF S5n_sound canon_S5n[where Ax = "S5n :: ('a, 'i) SchemaN", simplified]]
  by simp

theorem S5n_iff_minValid:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> (\<forall>(\<rho> :: ('i, ('a, 'i) CanonN) Relations) \<nu>.
            (\<forall>i. EquivalenceFrame (\<rho> i)) \<longrightarrow> ValidMinN (toMinN \<rho> \<nu> \<phi>))"
  using iff_minValid_of_framesN
      [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations). \<forall>i. EquivalenceFrame (\<rho> i)",
       OF S5n_sound canon_S5n[where Ax = "S5n :: ('a, 'i) SchemaN", simplified]]
  by simp

theorem KD45n_iff_maxValid:
  "(\<turnstile>\<^sup>n\<^sup>p\<^bsub>KD45n\<^esub> (\<phi> :: ('a, 'i) FormulaN))
     \<longleftrightarrow> (\<forall>(W::('a, 'i) CanonN Universe) (\<rho> :: ('i, ('a, 'i) CanonN) Relations) \<nu> w.
            (\<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i))
              \<longrightarrow> W w \<longrightarrow> toMaxN \<phi> W \<rho> \<nu> w)"
  using iff_maxValid_of_framesN
      [where Cls = "\<lambda>W (\<rho> :: ('i, ('a, 'i) CanonN) Relations).
                      \<forall>i. SerialOn W (\<rho> i) \<and> Transitive (\<rho> i) \<and> Euclidean (\<rho> i)",
       OF KD45n_sound canon_KD45n[where Ax = "KD45n :: ('a, 'i) SchemaN", simplified]]
  by simp

section\<open>Multimodal logic: the bridge to the unimodal development\label{sec:poly_multi_bridge}\<close>

text\<open>Unimodal formulas embed into the multimodal language with the single agent \<open>()\<close>; the
counterpart of \<open>PML.Multi.Bridge.embed\<close>.\<close>

primrec embedN :: "'a PMLP \<Rightarrow> ('a, unit) FormulaN" where
    "embedN (a\<^sup>d\<^sup>p) = a\<^sup>n\<^sup>p"
  | "embedN (\<not>\<^sup>d\<^sup>p \<phi>) = \<not>\<^sup>n\<^sup>p (embedN \<phi>)"
  | "embedN (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) = embedN \<phi> \<supset>\<^sup>n\<^sup>p embedN \<psi>"
  | "embedN (\<box>\<^sup>d\<^sup>p \<phi>) = \<box>\<^sup>n\<^sup>p () (embedN \<phi>)"

text\<open>Truth is preserved when every agent has the same relation; the counterpart of
\<open>eval_embed\<close>.\<close>
theorem eval_embedN: "\<langle>W,(\<lambda>_. \<rho>),\<nu>\<rangle>,w \<Turnstile>\<^sup>n\<^sup>p (embedN \<phi>) \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>"
  by (induction \<phi> arbitrary: w) auto

text\<open>Unimodal derivations embed into multimodal ones; the counterpart of \<open>deriv_embed\<close>.\<close>
theorem deriv_embedN: assumes "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "\<And>\<chi>. Ax \<chi> \<Longrightarrow> Ax' (embedN \<chi>)" and "\<And>\<chi>. \<Gamma> \<chi> \<Longrightarrow> \<Gamma>'
    (embedN \<chi>)" shows "\<Gamma>' \<turnstile>\<^sup>n\<^sup>p\<^bsub>Ax'\<^esub> embedN \<phi>"
  using assms(1)
  by (induction rule: DerivP.induct)
     (simp_all add: assms(2,3) DerivN.hypN DerivN.axN DerivN.h1N DerivN.h2N DerivN.h3N
       DerivN.kN DerivN.necN, metis DerivN.mpN embedN.simps(3))

text\<open>The instances of the unimodal schemata T and 5 embed into the instances for the agent \<open>()\<close>;
Lean inlines these two steps in \<open>deriv_embed_iff_S5\<close>.\<close>

lemma embedN_S5P: assumes "S5P \<chi>" shows "S5n (embedN \<chi>)"
  using assms unfolding S5P_def S5n_def SchemaT_def SchemaFive_def
  by (force simp: SchemaAllN_def SchemaTN_def SchemaFiveN_def DiaP_def diamondN_def)

text\<open>The multimodal K with one agent is a conservative generalization of the unimodal K; the
counterpart of \<open>deriv_embed_iff\<close>. Lean's right-to-left direction goes through \<open>Deep.K_iff\<close>; here
it goes through \<open>completeness_full_of_class\<close> of \<open>PMLinHOL_poly_completeness\<close>, at the unimodal
canonical world type.\<close>

theorem deriv_embed_iff_of:
  fixes Cls :: "('a Canon) Relation \<Rightarrow> bool" and Clsn :: "(unit, 'a Canon) FrameClassN"
  assumes hax: "\<And>\<chi>. Ax \<chi> \<Longrightarrow> Axn (embedN \<chi>)" and sound: "SchemaSoundOn Clsn Axn"
    and link: "\<And>W \<rho>. Cls \<rho> \<Longrightarrow> Clsn W (\<lambda>_. \<rho>)"
    and complete: "\<And>\<chi>. ValidOnClass Cls \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<chi> :: 'a PMLP)"
  shows "(\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Axn\<^esub> embedN \<phi>)"
proof
  assume "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" then show "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Axn\<^esub> embedN \<phi>" by (rule deriv_embedN) (simp_all add: hax)
next
  assume h: "\<turnstile>\<^sup>n\<^sup>p\<^bsub>Axn\<^esub> embedN \<phi>"
  have "ValidOnClass Cls \<phi>"
    using soundness_theorem_onN[OF h sound] link
    unfolding ValidOnFramesN_def ValidOnClass_def by (metis eval_embedN)
  then show "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" by (rule complete)
qed

text\<open>The two instances: K, where the completeness hypothesis is \<open>K_complete\<close> read through
\<open>valid_iff_validOnClass_true\<close>, and S5; the counterparts of \<open>deriv_embed_iff\<close> and
\<open>deriv_embed_iff_S5\<close>.\<close>

theorem deriv_embed_iffN: "(\<turnstile>\<^sup>p\<^bsub>KP\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>Kn\<^esub> embedN \<phi>)"
  by (metis GlobalTrueP_def HypsNone_apply KP.strong_complete KP_def Kn_sound SchemaNone_apply
      ValidOnFramesN_def deriv_embedN eval_embedN soundness_theorem_onN)

theorem deriv_embed_iff_S5N: "(\<turnstile>\<^sup>p\<^bsub>S5P\<^esub> (\<phi> :: 'a PMLP)) \<longleftrightarrow> (\<turnstile>\<^sup>n\<^sup>p\<^bsub>S5n\<^esub> embedN \<phi>)"
  by (smt (verit, best) HypsNone_apply S5_iff S5n_sound ValidOnClass_def ValidOnFramesN_def
      deriv_embedN embedN_S5P eval_embedN soundness_theorem_onN)

end
