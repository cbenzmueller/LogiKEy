(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Filtration\label{sec:poly_filtration}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Filtration.lean\<close>. The finite model
property built on it is in \<open>PMLinHOL_poly_finite_model_property\<close>.

A model \<open>\<langle>W,\<rho>,\<nu>\<rangle>\<close> is filtered through a subformula-closed \<^emph>\<open>list\<close> \<open>S\<close> of formulas. A filtered
world \<^emph>\<open>is\<close> the \<open>S\<close>-theory of an admitted world, so no quotient construction is needed: two
filtered worlds are equal exactly when they contain the same formulas, which here is the
extensionality of the formula predicates. Every relation satisfying the two filtration conditions
preserves the truth of the members of \<open>S\<close> \<open>(filtration_lemma)\<close>, and there are at most \<open>2 ^ n\<close>
filtered worlds, \<open>n\<close> the length of \<open>S\<close> \<open>(fworld_finite)\<close>.

Three filtrations are given, after Chellas, \<^emph>\<open>Modal Logic\<close>, Sects. 3.5 and 3.6: the smallest one, which
preserves reflexivity, symmetry and seriality; Lemmon's transitive one, which preserves
reflexivity and seriality of a transitive source; and the equivalence one, which is an equivalence
relation outright.

\<^bold>\<open>The filtered worlds are a universe, not a type.\<close> Lean declares
\<open>FWorld = {T // \<exists>w, W w \<and> T = theory W R V S w}\<close>, a subtype, and evaluates the filtered model on
\<open>fullUniverse\<close> of it. Isabelle/HOL has no \<^theory_text>\<open>typedef\<close> that may depend on the term parameters \<open>W\<close>,
\<open>\<rho>\<close>, \<open>\<nu>\<close> and \<open>S\<close>, so the counterpart of Lean's subtype is the \<^emph>\<open>universe predicate\<close> \<open>FWorldP\<close> on
the type \<open>'a FormulaSetP\<close> of formula predicates, and the filtered model is the bounded model
\<open>\<langle>FWorldP W \<rho> \<nu> S, Rf, fVP\<rangle>\<close>. This is the same device by which \<open>PMLinHOL_poly_completeness\<close>
renders Lean's canonical world subtype as the universe \<open>CanonWorld\<close> inside \<open>'a Canon\<close>, which is
the same type \<open>'a PMLP \<Rightarrow> bool\<close>; the filtered worlds and the canonical worlds therefore live in
one and the same type. Three consequences, all of them the ones that
\<open>PMLinHOL_poly_completeness\<close> already lives with:

  \<^item> Lean's \<open>fw w hw\<close>, the filtered world of an admitted world packaged with the proof that it is
    one, splits into the term \<open>theoryP W \<rho> \<nu> S w\<close> and the lemma \<open>FWorldP_theoryP\<close>; the subtype
    projection \<open>T.1\<close> disappears, since a filtered world \<^emph>\<open>is\<close> a formula predicate.
  \<^item> Lean's \<open>fV W R V S\<close> carries the four parameters only because its type, the subtype, does;
    \<open>fVP\<close> needs none of them.
  \<^item> The \<open>back\<close> condition of \<open>IsFiltrationP\<close> and the conclusions of \<open>smallest_serial\<close> and
    \<open>lemmon_serial\<close> are relativised to \<open>FWorldP W \<rho> \<nu> S\<close>, which is exactly what Lean reads off
    its subtype. Lean's \<open>Serial\<close> on the subtype is this layer's \<open>SerialOn\<close> on the universe, so
    these two theorems are the Lean ones unchanged in the vocabulary of \<open>PMLinHOL_poly_cube\<close>.

\<^bold>\<open>The one device with no Lean counterpart: \<open>extIdP\<close>.\<close> The frame conditions \<open>Reflexive\<close>,
\<open>Symmetric\<close> and \<open>Transitive\<close> of \<open>PMLinHOL_poly_semantics\<close> speak about a whole type, as Lean's do,
and over Lean's subtype that is the same thing as speaking about the filtered worlds. Here it is
not, and a filtration relation says nothing outside the filtered universe. \<open>extIdP U \<rho>\<close>, a
relation operation declared with the frame conditions in \<open>PMLinHOL_poly_semantics\<close>, agrees with
\<open>\<rho>\<close> on \<open>U\<close> and is the identity outside it, and turns the relativised frame conditions into
the global ones there (\<open>Reflexive_extIdP\<close>, \<open>Symmetric_extIdP\<close>, \<open>Transitive_extIdP\<close>); here it
preserves being a filtration (\<open>IsFiltrationP_extIdP\<close>). Those five declarations and the three of
this theory, \<open>IsFiltrationP_extIdP\<close> and the two corollaries \<open>smallest_symmetric_extIdP\<close> and
\<open>lemmon_transitive_extIdP\<close>, have no Lean counterpart at all; they are the price of the
universe-inside-a-type encoding. Only global \<^emph>\<open>reflexivity\<close> actually needs the device:
\<open>smallestP\<close> is symmetric and relatively serial as it stands, \<open>lemmonP\<close> is transitive and \<open>eqvP\<close> an
equivalence relation on all of \<open>'a FormulaSetP\<close>, so of the logics of
\<open>PMLinHOL_poly_finite_model_property\<close> only KT, KTB and S4 use \<open>extIdP\<close>.

\<^bold>\<open>Counting without \<open>finite\<close>, \<open>card\<close> and \<open>Pow\<close>.\<close> \<open>fworld_finite\<close> is one application of
\<open>finite_preds\<close> of \<open>PMLinHOL_poly_subformulas\<close>: a filtered world is a predicate that holds only on
members of \<open>S\<close>, so the filtered worlds are enumerated by a list of at most \<open>2 ^ n\<close> of them, where
\<open>n\<close> is the length of \<open>S\<close>. The bound is Lean's own, \<open>length L \<le> 2 ^ length S\<close>, with
\<open>List.length\<close> and the arithmetic of \<open>nat\<close>. Nothing here uses the set library, finiteness,
cardinality or the powerset; where a set encoding would read finiteness off an inclusion in the
powerset of \<open>S\<close> and bound the cardinality by \<open>2 ^ card S\<close>, this theory bounds the length of a
list. Because \<open>subformulasP\<close> is duplicate-free \<open>(nodup_subformulas)\<close>, the bound for
\<open>S = subformulasP \<phi>\<close> counts the \<^emph>\<open>distinct\<close> subformulas of \<open>\<phi>\<close>, and is therefore the same bound
as the cardinality bound of the deep chain and the same bound as Lean's.

\<^bold>\<open>Closure under subformulas, and how much of it.\<close> \<open>filtration_lemma\<close> needs all four
projections of \<open>SubClosedP\<close>, one per case of its induction. The four construction lemmas
\<open>isFiltration_smallest\<close>, \<open>isFiltration_lemmon\<close>, \<open>lemmon_reflexive\<close> and
\<open>isFiltration_eqv\<close> need only closure under the argument of a box, and that one clause is what
they assume; the callers in \<open>PMLinHOL_poly_finite_model_property\<close> have \<open>SubClosedP S\<close> in
hand and pass \<open>SubClosedP_box\<close> of it.

\<^bold>\<open>Names.\<close> Lean's names, with the suffix \<open>P\<close> on the constants whose Lean name is already a
constant of the \<open>PMLinHOL_deep_\<close>\<open>\<dots>\<close> chain, as in \<open>PMLinHOL_poly_calculi\<close> and
\<open>PMLinHOL_poly_subformulas\<close>: \<open>FWorldP\<close>, \<open>fVP\<close>, \<open>IsFiltrationP\<close>, \<open>smallestP\<close>, \<open>lemmonP\<close>, \<open>eqvP\<close>
and \<open>extIdP\<close> carry it. \<open>theoryP\<close> carries it for a different reason: \<^theory_text>\<open>theory\<close> is an outer-syntax
keyword of Isabelle and cannot name a constant at all. Lean's namespace \<open>Filtration\<close> is flattened.
Theorem names are Lean's verbatim --- \<open>filtration_lemma\<close>, \<open>eval_fw\<close>, \<open>fworld_finite\<close>,
\<open>isFiltration_smallest\<close>, \<open>smallest_reflexive\<close>, \<open>smallest_symmetric\<close>,
\<open>smallest_serial\<close>, \<open>isFiltration_lemmon\<close>, \<open>lemmon_transitive\<close>, \<open>lemmon_reflexive\<close>,
\<open>lemmon_serial\<close>, \<open>isFiltration_eqv\<close> and \<open>eqv_equivalence\<close> --- following
\<open>PMLinHOL_poly_completeness\<close>, which likewise reuses \<open>KT_complete\<close>, \<open>K_iff\<close> and the rest. The deep
chain drifted from the Lean names here, with \<open>STheory\<close>, \<open>smallest_reflp\<close>, \<open>smallest_serialOn\<close>,
\<open>lemmon_serialOn\<close> and \<open>eqv_equivp\<close>; this theory does not follow that drift. The field projections
\<open>IsFiltrationP_forth\<close> and \<open>IsFiltrationP_back\<close>, the introduction rule \<open>IsFiltrationP_intro\<close>,
\<open>theoryP_apply\<close>, \<open>FWorldP_theoryP\<close>, \<open>FWorldP_obtain\<close> and \<open>FWorldP_mem\<close> are
additions: they are what Lean gets for free from a structure and from a subtype. Of these only
\<open>IsFiltrationP_intro\<close> is free here too, as the single introduction rule of an
\<^theory_text>\<open>inductive\<close> declaration.

Lean's \<open>Filtration.lean\<close> imports \<open>PML.Subformulas\<close>, \<open>PML.Soundness\<close> and \<open>PML.Cube\<close>; the two
imports below are the counterparts of the first and the third, and the third already contains the
second. The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_filtration
  imports PMLinHOL_poly_subformulas PMLinHOL_poly_cube
begin

subsection\<open>The filtered model\<close>

text\<open>The \<open>S\<close>-theory of a world: the members of \<open>S\<close> that are true there; the counterpart of
\<open>Filtration.theory\<close>. Membership in a theory is application, as everywhere in this layer.\<close>

definition theoryP ::
  "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP list \<Rightarrow> 'w \<Rightarrow> 'a FormulaSetP" where
  "theoryP W \<rho> \<nu> S w \<equiv> \<lambda>\<chi>. MemL \<chi> S \<and> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>"

lemma theoryP_apply [simp]:
  "theoryP W \<rho> \<nu> S w \<chi> \<longleftrightarrow> (MemL \<chi> S \<and> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>)"
  by (simp add: theoryP_def)

text\<open>A theory contains only members of \<open>S\<close>.\<close>

text\<open>The filtered worlds: the \<open>S\<close>-theories of the admitted worlds; the counterpart of
\<open>Filtration.FWorld\<close>, which is a subtype in Lean and a universe predicate here.\<close>

definition FWorldP ::
  "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP list \<Rightarrow> ('a FormulaSetP) Universe"
  where "FWorldP W \<rho> \<nu> S T \<equiv> \<exists>w. W w \<and> T = theoryP W \<rho> \<nu> S w"

text\<open>The filtered world of an admitted world; the counterpart of \<open>Filtration.fw\<close>, whose value is
the term \<open>theoryP W \<rho> \<nu> S w\<close> and whose proof field is this lemma.\<close>
lemma FWorldP_theoryP: "W w \<Longrightarrow> FWorldP W \<rho> \<nu> S (theoryP W \<rho> \<nu> S w)"
  unfolding FWorldP_def by blast

lemma FWorldP_obtain: "FWorldP W \<rho> \<nu> S T \<Longrightarrow> \<exists>w. W w \<and> T = theoryP W \<rho> \<nu> S w"
  unfolding FWorldP_def by assumption

text\<open>Every member of a filtered world is a member of \<open>S\<close>.\<close>
lemma FWorldP_mem: "FWorldP W \<rho> \<nu> S T \<Longrightarrow> T \<chi> \<Longrightarrow> MemL \<chi> S"
  unfolding FWorldP_def by auto

text\<open>The filtered valuation: an atom holds at a filtered world when it belongs to it; the
counterpart of \<open>Filtration.fV\<close>, which carries the four parameters only because its type does.\<close>

definition fVP :: "('a, 'a FormulaSetP) Valuation" where "fVP a T \<equiv> T (a\<^sup>d\<^sup>p)"

text\<open>The two filtration conditions, forth and back; the counterpart of the structure
\<open>Filtration.IsFiltration\<close>, whose two fields are the two premises of the single introduction rule.
The back condition is relativised to the filtered universe, which is what Lean reads off its
subtype. As with \<open>SubClosedP\<close> of \<open>PMLinHOL_poly_subformulas\<close> the predicate is given by
\<^theory_text>\<open>inductive\<close>: the introduction rule \<open>IsFiltrationP_intro\<close> and the case rule
\<open>IsFiltrationP.cases\<close> come with the declaration, and \<^theory_text>\<open>inductive_simps\<close> provides the
rewrite rule \<open>IsFiltrationP_iff\<close> in place of a defining equation.\<close>

inductive IsFiltrationP ::
  "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP list \<Rightarrow>
     ('a FormulaSetP) Relation \<Rightarrow> bool" where
  IsFiltrationP_intro:
    "\<lbrakk>\<And>w v. \<lbrakk>W w; W v; \<rho> w v\<rbrakk> \<Longrightarrow> Rf (theoryP W \<rho> \<nu> S w) (theoryP W \<rho> \<nu> S v);
      \<And>T T' \<chi>. \<lbrakk>FWorldP W \<rho> \<nu> S T; FWorldP W \<rho> \<nu> S T'; Rf T T';
         MemL (\<box>\<^sup>d\<^sup>p \<chi>) S; T (\<box>\<^sup>d\<^sup>p \<chi>)\<rbrakk> \<Longrightarrow> T' \<chi>\<rbrakk>
     \<Longrightarrow> IsFiltrationP W \<rho> \<nu> S Rf"

inductive_simps IsFiltrationP_iff: "IsFiltrationP W \<rho> \<nu> S Rf"

text\<open>The two field projections, obtained by instantiating the rewrite rule rather than by a
search; \<^theory_text>\<open>inductive\<close> provides the case rule, not these two instantiated eliminations.\<close>

lemma IsFiltrationP_forth: assumes "IsFiltrationP W \<rho> \<nu> S Rf" and "W w" and "W v" and "\<rho> w v" shows
    "Rf (theoryP W \<rho> \<nu> S w) (theoryP W \<rho> \<nu> S v)"
  using assms unfolding IsFiltrationP_iff by blast

lemma IsFiltrationP_back: assumes "IsFiltrationP W \<rho> \<nu> S Rf" and "FWorldP W \<rho> \<nu> S T" and "FWorldP W
    \<rho> \<nu> S T'" and "Rf T T'" and "MemL (\<box>\<^sup>d\<^sup>p \<chi>) S" and "T (\<box>\<^sup>d\<^sup>p \<chi>)" shows "T' \<chi>"
  using assms unfolding IsFiltrationP_iff by blast

text\<open>\<^bold>\<open>Extension of a relation by the identity.\<close> \<open>extIdP U \<rho>\<close> of \<open>PMLinHOL_poly_semantics\<close>
agrees with \<open>\<rho>\<close> on the universe \<open>U\<close> and is the identity outside it, and turns the frame
conditions relativised to \<open>U\<close> into the global ones there. Being a filtration is preserved. The
construction has no Lean counterpart; see the header.\<close>

lemma IsFiltrationP_extIdP: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" and Rf :: "('a FormulaSetP) Relation" assumes hf:
    "IsFiltrationP W \<rho> \<nu> S Rf" shows "IsFiltrationP W \<rho> \<nu> S (extIdP (FWorldP W \<rho> \<nu> S) Rf)"
  by (smt (verit, del_insts) FWorldP_theoryP IsFiltrationP_iff extIdP_def hf)

subsection\<open>The filtration lemma\<close>

text\<open>A filtration preserves the truth of the members of \<open>S\<close>: at a filtered world with the theory
of \<open>w\<close>, a member of \<open>S\<close> is true in the filtered model exactly when it is true at \<open>w\<close>. The
counterpart of \<open>Filtration.filtration_lemma\<close>. The proof is the Lean one: a structural induction
on the formula that uses only the four projections of \<open>SubClosedP\<close> and the two fields of
\<open>IsFiltrationP\<close>, and no choice, no enumeration and no earlier construction of this development
--- which is the sense in which the Lean proof depends on no axioms.\<close>

theorem filtration_lemma: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" and Rf :: "('a FormulaSetP) Relation" and \<chi> :: "'a PMLP" and
    T :: "'a FormulaSetP" and w :: 'w assumes hS: "SubClosedP S" and hf: "IsFiltrationP W \<rho> \<nu> S Rf"
    shows "MemL \<chi> S \<Longrightarrow> W w \<Longrightarrow> T = theoryP W \<rho> \<nu> S w \<Longrightarrow> (\<langle>FWorldP W \<rho> \<nu> S,Rf,fVP\<rangle>,T \<Turnstile>\<^sup>d\<^sup>p \<chi>) =
    (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>)"
proof (induction \<chi> arbitrary: T w)
  case (AtmP a)
  then show ?case by (simp add: fVP_def)
next
  case (NotP \<chi>)
  then show ?case using NotP.IH[OF SubClosedP_neg[OF hS NotP.prems(1)]] by simp
next
  case (ImpP \<chi> \<psi>)
  then show ?case
    using ImpP.IH(1)[OF SubClosedP_imp_left[OF hS ImpP.prems(1)]]
          ImpP.IH(2)[OF SubClosedP_imp_right[OF hS ImpP.prems(1)]] by simp
next
  case (BoxP \<chi>)
  have h\<chi>: "MemL \<chi> S" by (rule SubClosedP_box[OF hS BoxP.prems(1)])
  have hT: "T = theoryP W \<rho> \<nu> S w" by (rule BoxP.prems(3))
  have hFT: "FWorldP W \<rho> \<nu> S T"
    unfolding FWorldP_def using BoxP.prems(2) hT by blast
  show ?case
  by (smt (verit, ccfv_threshold) BoxP.IH BoxP.prems(1,2) FWorldP_def IsFiltrationP_iff
      evalP.simps(4) hT h\<chi> hf theoryP_apply)
qed

text\<open>Truth at the filtered world of \<open>w\<close>; the counterpart of \<open>Filtration.eval_fw\<close>.\<close>

corollary eval_fw: assumes "SubClosedP S" and "IsFiltrationP W \<rho> \<nu> S Rf" and "MemL \<chi> S" and "W w"
    shows "(\<langle>FWorldP W \<rho> \<nu> S,Rf,fVP\<rangle>,theoryP W \<rho> \<nu> S w \<Turnstile>\<^sup>d\<^sup>p \<chi>) = (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>)"
  by (rule filtration_lemma[OF assms(1,2) assms(3,4) refl])

subsection\<open>The number of filtered worlds\<close>

text\<open>There are at most \<open>2 ^ n\<close> filtered worlds, where \<open>n\<close> is the length of \<open>S\<close>; the counterpart
of \<open>Filtration.fworld_finite\<close>. A filtered world is a predicate that holds only on members of
\<open>S\<close>, so this is one application of \<open>finite_preds\<close>, and the two conditions on the enumerating
list are those of \<open>finite_preds\<close>.\<close>

theorem fworld_finite:
  fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w) Valuation"
    and S :: "'a PMLP list"
  shows "\<exists>L. (\<forall>T. FWorldP W \<rho> \<nu> S T \<longrightarrow> MemL T L) \<and> (\<forall>T. MemL T L \<longrightarrow> FWorldP W \<rho> \<nu> S T)
             \<and> length L \<le> 2 ^ length S"
  by (simp add: FWorldP_mem finite_preds)

subsection\<open>The smallest filtration\<close>

text\<open>\<open>T\<close> sees \<open>T'\<close> when some admitted worlds with these theories are related; the counterpart of
\<open>Filtration.smallest\<close>.\<close>

definition smallestP ::
  "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP list \<Rightarrow>
     ('a FormulaSetP) Relation" where
  "smallestP W \<rho> \<nu> S T T' \<equiv>
     \<exists>w v. W w \<and> W v \<and> T = theoryP W \<rho> \<nu> S w \<and> T' = theoryP W \<rho> \<nu> S v \<and> \<rho> w v"

text\<open>The smallest relation is a filtration; the counterpart of
\<open>Filtration.isFiltration_smallest\<close>. Of \<open>SubClosedP S\<close> the proof uses the box clause and
nothing else, and that clause alone is the hypothesis.\<close>

theorem isFiltration_smallest: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes hS: "\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S" shows
    "IsFiltrationP W \<rho> \<nu> S (smallestP W \<rho> \<nu> S)"
proof (rule IsFiltrationP_intro)
  show "smallestP W \<rho> \<nu> S (theoryP W \<rho> \<nu> S w) (theoryP W \<rho> \<nu> S v)"
    if "W w" and "W v" and "\<rho> w v" for w v :: 'w
    using that unfolding smallestP_def by blast
next
  fix T T' :: "'a FormulaSetP" and \<chi> :: "'a PMLP"
  assume "FWorldP W \<rho> \<nu> S T" and "FWorldP W \<rho> \<nu> S T'" and hR: "smallestP W \<rho> \<nu> S T T'"
    and hm: "MemL (\<box>\<^sup>d\<^sup>p \<chi>) S" and hb: "T (\<box>\<^sup>d\<^sup>p \<chi>)"
  show "T' \<chi>"
    using hR hm hb hS[OF hm] unfolding smallestP_def by auto
qed

text\<open>The smallest filtration preserves reflexivity; the counterpart of
\<open>Filtration.smallest_reflexive\<close>. Global reflexivity needs \<open>extIdP\<close>.\<close>

theorem smallest_reflexive: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes h: "Reflexive \<rho>" shows "Reflexive (extIdP (FWorldP W
    \<rho> \<nu> S) (smallestP W \<rho> \<nu> S))"
  by (rule Reflexive_extIdP)
     (metis FWorldP_obtain ReflexiveD[OF h] smallestP_def)

text\<open>The smallest filtration preserves symmetry; the counterpart of
\<open>Filtration.smallest_symmetric\<close>. The relation is symmetric on the whole type, so no extension is
needed.\<close>

theorem smallest_symmetric: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes h: "Symmetric \<rho>" shows "Symmetric (smallestP W \<rho> \<nu>
    S)"
  unfolding Symmetric_def smallestP_def using SymmetricD[OF h] by blast

text\<open>The smallest filtration preserves seriality; the counterpart of
\<open>Filtration.smallest_serial\<close>. Lean's \<open>Serial\<close> on the subtype of filtered worlds is \<open>SerialOn\<close> on
the filtered universe here.\<close>

theorem smallest_serial: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes h: "SerialOn W \<rho>" shows "SerialOn (FWorldP W \<rho> \<nu> S)
    (smallestP W \<rho> \<nu> S)"
  unfolding SerialOn_def
  by (metis FWorldP_def FWorldP_obtain SerialOnD[OF h] smallestP_def)

text\<open>Symmetry of the extended smallest filtration, which the logic KTB needs alongside global
reflexivity. No Lean counterpart; see the header.\<close>

lemma smallest_symmetric_extIdP: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes h: "Symmetric \<rho>" shows "Symmetric (extIdP (FWorldP W
    \<rho> \<nu> S) (smallestP W \<rho> \<nu> S))"
  by (rule Symmetric_extIdP) (metis SymmetricD[OF smallest_symmetric[OF h]])

subsection\<open>Lemmon's transitive filtration\<close>

text\<open>\<open>T\<close> sees \<open>T'\<close> when every boxed member of \<open>T\<close> in \<open>S\<close> passes to \<open>T'\<close> together with its box; the
counterpart of \<open>Filtration.lemmon\<close>. As in Lean the relation depends on \<open>S\<close> only.\<close>

definition lemmonP :: "'a PMLP list \<Rightarrow> ('a FormulaSetP) Relation" where
  "lemmonP S T T' \<equiv> \<forall>\<chi>. MemL (\<box>\<^sup>d\<^sup>p \<chi>) S \<longrightarrow> T (\<box>\<^sup>d\<^sup>p \<chi>) \<longrightarrow> T' \<chi> \<and> T' (\<box>\<^sup>d\<^sup>p \<chi>)"

text\<open>Lemmon's relation is a filtration of a transitive model; the counterpart of
\<open>Filtration.isFiltration_lemmon\<close>. Of \<open>SubClosedP S\<close> the proof uses the box clause and
nothing else, and that clause alone is the hypothesis.\<close>

theorem isFiltration_lemmon: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes hS: "\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S" and htr:
    "Transitive \<rho>" shows "IsFiltrationP W \<rho> \<nu> S (lemmonP S)"
  by (smt (verit, del_insts) IsFiltrationP_iff TransitiveD evalP.simps(4) hS htr lemmonP_def
      theoryP_apply)

text\<open>Lemmon's relation is transitive on the whole type; the counterpart of
\<open>Filtration.lemmon_transitive\<close>.\<close>

theorem lemmon_transitive: "Transitive (lemmonP S)"
  unfolding Transitive_def lemmonP_def by blast

text\<open>Lemmon's filtration preserves reflexivity; the counterpart of
\<open>Filtration.lemmon_reflexive\<close>. Of \<open>SubClosedP S\<close> the proof uses the box clause and
nothing else, and that clause alone is the hypothesis.\<close>

theorem lemmon_reflexive: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes hS: "\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S" and h:
    "Reflexive \<rho>" shows "Reflexive (extIdP (FWorldP W \<rho> \<nu> S) (lemmonP S))"
  by (smt (verit, del_insts) IsFiltrationP_back Reflexive_def extIdP_def h hS isFiltration_smallest
      lemmonP_def smallest_reflexive)

text\<open>Lemmon's filtration preserves seriality of a transitive model; the counterpart of
\<open>Filtration.lemmon_serial\<close>.\<close>

theorem lemmon_serial: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w) Valuation"
    and S :: "'a PMLP list" assumes hS: "\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S"
    and htr: "Transitive \<rho>" and h: "SerialOn W \<rho>"
    shows "SerialOn (FWorldP W \<rho> \<nu> S) (lemmonP S)"
  unfolding SerialOn_def
  by (metis FWorldP_def FWorldP_obtain IsFiltrationP_forth SerialOnD[OF h]
      isFiltration_lemmon[OF hS htr])

text\<open>Transitivity of the extended Lemmon filtration, which the logic S4 needs alongside global
reflexivity. No Lean counterpart; see the header.\<close>

lemma lemmon_transitive_extIdP:
  fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w) Valuation"
    and S :: "'a PMLP list"
  shows "Transitive (extIdP (FWorldP W \<rho> \<nu> S) (lemmonP S))"
  by (rule Transitive_extIdP) (metis TransitiveD[OF lemmon_transitive])

subsection\<open>The equivalence filtration\<close>

text\<open>\<open>T\<close> sees \<open>T'\<close> when they agree on the boxed members of \<open>S\<close>; the counterpart of
\<open>Filtration.eqv\<close>.\<close>

definition eqvP :: "'a PMLP list \<Rightarrow> ('a FormulaSetP) Relation" where
  "eqvP S T T' \<equiv> \<forall>\<chi>. MemL (\<box>\<^sup>d\<^sup>p \<chi>) S \<longrightarrow> (T (\<box>\<^sup>d\<^sup>p \<chi>) \<longleftrightarrow> T' (\<box>\<^sup>d\<^sup>p \<chi>))"

text\<open>Agreement on the boxed members of \<open>S\<close> is a filtration of an equivalence frame; the counterpart
of \<open>Filtration.isFiltration_eqv\<close>. Of \<open>SubClosedP S\<close> the proof uses the box clause and
nothing else, and that clause alone is the hypothesis.\<close>

theorem isFiltration_eqv: fixes W :: "'w Universe" and \<rho> :: "'w Relation" and \<nu> :: "('a, 'w)
    Valuation" and S :: "'a PMLP list" assumes hS: "\<And>\<phi>. MemL (\<box>\<^sup>d\<^sup>p \<phi>) S \<Longrightarrow> MemL \<phi> S" and h:
    "EquivalenceFrame \<rho>" shows "IsFiltrationP W \<rho> \<nu> S (eqvP S)"
  by (smt (verit) EquivalenceFrame_def FWorldP_obtain IsFiltrationP_iff ReflexiveD SymmetricD
      Transitive_def eqvP_def evalP.simps(4) h hS theoryP_apply)

text\<open>Agreement on the boxed members of \<open>S\<close> is an equivalence relation on all of
\<^typ>\<open>'a FormulaSetP\<close>, so no \<open>extIdP\<close> is needed; the counterpart of
\<open>Filtration.eqv_equivalence\<close>.\<close>

theorem eqv_equivalence: "EquivalenceFrame (eqvP S)"
  unfolding EquivalenceFrame_def Reflexive_def Symmetric_def Transitive_def eqvP_def
  by blast

subsection\<open>Point-generated submodels, and the smallest filtration of a generated model\<close>

text\<open>The smallest filtration of an arbitrary Euclidean model need not be Euclidean: two roots with
the same theory may have successors that are unrelated. Of a point-generated model it is, because
in a Euclidean frame any two worlds reachable from the root in one step or more are related to
each other (\<open>euclid_reach_related\<close>); in a transitive Euclidean frame the same fact gives
transitivity (\<open>gen_trans_euclid\<close>), and in a symmetric transitive frame every reachable world is
related to every other (\<open>gen_symtrans\<close>). Restricting the universe to the worlds reachable from a
point preserves truth at those worlds (\<open>eval_gen\<close>). \<open>PMLinHOL_poly_finite_model_property\<close> turns
this into the finite model property of K5, KD5, K45, KD45 and KB4. The counterparts of
\<open>Filtration.ReachG\<close>, \<open>Filtration.gen\<close>, \<open>Filtration.eval_gen\<close> and the lemmas of the same names.\<close>

inductive ReachG :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> 'w \<Rightarrow> 'w \<Rightarrow> bool"
  for W :: "'w Universe" and \<rho> :: "'w Relation" and r :: 'w where
  ReachG_refl: "ReachG W \<rho> r r"
| ReachG_step: "ReachG W \<rho> r x \<Longrightarrow> W y \<Longrightarrow> \<rho> x y \<Longrightarrow> ReachG W \<rho> r y"

definition genP :: "'w Universe \<Rightarrow> 'w Relation \<Rightarrow> 'w \<Rightarrow> 'w Universe" where
  "genP W \<rho> r x \<equiv> W x \<and> ReachG W \<rho> r x"

lemma genP_root: "W r \<Longrightarrow> genP W \<rho> r r" by (simp add: genP_def ReachG_refl)
lemma genP_W: "genP W \<rho> r x \<Longrightarrow> W x" by (simp add: genP_def)
lemma genP_step: "genP W \<rho> r x \<Longrightarrow> W y \<Longrightarrow> \<rho> x y \<Longrightarrow> genP W \<rho> r y"
  by (auto simp: genP_def intro: ReachG_step)

theorem eval_gen: assumes "genP W \<rho> r x"
  shows "\<langle>genP W \<rho> r,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<chi> \<longleftrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,x \<Turnstile>\<^sup>d\<^sup>p \<chi>"
  using assms
proof (induction \<chi> arbitrary: x)
  case (BoxP \<chi>) then show ?case by (metis evalP.simps(4) genP_W genP_step)
qed simp_all

lemma reach_has_succ: "ReachG W \<rho> r x \<Longrightarrow> \<exists>y. \<rho> x y \<Longrightarrow> \<exists>c. \<rho> r c"
  by (induction rule: ReachG.induct) blast+

lemma euclid_reach_succ:
  assumes he: "Euclidean \<rho>" and hr: "ReachG W \<rho> r x" and hxy: "\<rho> x y" and hc: "\<rho> r c"
  shows "\<rho> c y \<and> \<rho> y c"
  using hr hxy
proof (induction arbitrary: y rule: ReachG.induct)
  case ReachG_refl then show ?case using EuclideanD[OF he] hc by blast
next
  case (ReachG_step x y') then show ?case using EuclideanD[OF he] by blast
qed

lemma euclid_reach_related:
  assumes he: "Euclidean \<rho>" and hx: "ReachG W \<rho> r x" and hxy: "\<rho> x y"
    and hx': "ReachG W \<rho> r x'" and hx'y': "\<rho> x' y'"
  shows "\<rho> y y'"
  by (metis EuclideanD euclid_reach_succ he hx hx' hx'y' hxy reach_has_succ)

lemma trans_reach_root: assumes ht: "Transitive \<rho>" and "ReachG W \<rho> r x" shows "x = r \<or> \<rho> r x"
  using assms(2) by (induction rule: ReachG.induct) (blast, metis TransitiveD[OF ht])

lemma gen_trans_euclid:
  assumes ht: "Transitive \<rho>" and he: "Euclidean \<rho>" and hx: "ReachG W \<rho> r x"
    and hy': "ReachG W \<rho> r y'" and hy'z: "\<rho> y' z"
  shows "\<rho> x z"
  by (metis Euclidean_def TransitiveD he ht hx hy' hy'z trans_reach_root)

lemma symtrans_reach:
  assumes hs: "Symmetric \<rho>" and ht: "Transitive \<rho>" and hrc: "\<rho> r c" and "ReachG W \<rho> r z"
  shows "\<rho> r z"
  using assms(4)
  by (induction rule: ReachG.induct) (metis SymmetricD[OF hs] TransitiveD[OF ht] hrc, metis
      TransitiveD[OF ht])

lemma gen_symtrans:
  assumes hs: "Symmetric \<rho>" and ht: "Transitive \<rho>" and hx: "ReachG W \<rho> r x"
    and hy': "ReachG W \<rho> r y'" and hy'z: "\<rho> y' z"
  shows "\<rho> x z"
  by (meson euclidean_of_symmetric_transitive gen_trans_euclid hs ht hx hy' hy'z)

lemma serialOn_gen: "SerialOn W \<rho> \<Longrightarrow> SerialOn (genP W \<rho> r) \<rho>"
  unfolding SerialOn_def genP_def by (metis ReachG_step)

theorem smallest_euclidean_gen: fixes W :: "'w Universe" and \<rho> :: "'w Relation"
    and \<nu> :: "('a, 'w) Valuation" and S :: "'a PMLP list" assumes he: "Euclidean \<rho>"
  shows "Euclidean (smallestP (genP W \<rho> r) \<rho> \<nu> S)"
  unfolding Euclidean_def smallestP_def genP_def using euclid_reach_related[OF he] by blast

theorem smallest_transitive_gen_euclid: fixes W :: "'w Universe" and \<rho> :: "'w Relation"
    and \<nu> :: "('a, 'w) Valuation" and S :: "'a PMLP list"
  assumes ht: "Transitive \<rho>" and he: "Euclidean \<rho>"
  shows "Transitive (smallestP (genP W \<rho> r) \<rho> \<nu> S)"
  unfolding Transitive_def smallestP_def genP_def using gen_trans_euclid[OF ht he] by blast

theorem smallest_transitive_gen_symtrans: fixes W :: "'w Universe" and \<rho> :: "'w Relation"
    and \<nu> :: "('a, 'w) Valuation" and S :: "'a PMLP list"
  assumes hs: "Symmetric \<rho>" and ht: "Transitive \<rho>"
  shows "Transitive (smallestP (genP W \<rho> r) \<rho> \<nu> S)"
  unfolding Transitive_def smallestP_def genP_def using gen_symtrans[OF hs ht] by blast

end
