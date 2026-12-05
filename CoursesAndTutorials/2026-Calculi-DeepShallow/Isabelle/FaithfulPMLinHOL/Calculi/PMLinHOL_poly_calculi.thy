(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Hilbert-style proof calculi for the deep embedding\label{sec:poly_calculi}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Calculus.lean\<close>.

The deep embedding represents object-level formulas as data, so it can also represent object-level
derivations. This theory adds a family of Hilbert-style calculi for the normal modal logics K, KT,
KB, K4, KTB, KB4, S4 and S5. All calculi share the propositional Hilbert axioms H1--H3 and the
distribution axiom K, together with the rules modus ponens and necessitation; a particular logic
is obtained by choosing additional axiom schemata.

Derivations may use global hypotheses \<open>\<Gamma>\<close>. Because necessitation applies to every derived formula,
hypotheses are global assumptions: \<open>\<Gamma> \<turnstile> \<phi>\<close> means that \<open>\<phi>\<close> follows from the assumption that every
member of \<open>\<Gamma>\<close> holds everywhere. Under this reading the calculus is sound for global consequence,
and the classical deduction theorem fails.\<close>

text\<open>\<^bold>\<open>The encoding of collections of formulas.\<close> A schema, a set of global hypotheses and, later, a
set of formulas in the sense of the model existence theorem are all \<^emph>\<open>predicates\<close> on formulas:

  \<^item> \<open>'a Schema\<close> is \<open>'a PMLP \<Rightarrow> bool\<close> and \<open>'a Hyps\<close> is \<open>'a PMLP \<Rightarrow> bool\<close>;
  \<^item> membership is application, \<open>Ax \<chi>\<close> and \<open>\<Gamma> \<chi>\<close>, so it needs no vocabulary of its own;
  \<^item> inclusion is pointwise implication, \<open>\<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi>\<close>, which is how the monotonicity
    lemmas below take their hypotheses;
  \<^item> the union of two schemata is \<open>SchemaUnion\<close>, written \<open>_ \<squnion>\<^sup>p _\<close>;
  \<^item> finite collections are \<^emph>\<open>lists\<close>, with the membership predicate \<open>MemL\<close> defined below.

This is not a device for avoiding the set library of Isabelle/HOL. An axiom schema \<^emph>\<open>is\<close> the
collection of its instances, and to be an instance of it is a property of a formula, so the schema
and that property are one and the same datum; a set of global hypotheses, and a set of formulas in
the sense of the model existence theorem, are likewise given by saying which formulas belong to
them. A predicate on formulas is therefore the faithful reading of all three, and membership needs
no vocabulary beyond application. The finite collections that the abstract consistency method
quantifies over are in turn given by \<^emph>\<open>listing\<close> their members, which is exactly what a list is.
For the same reason a class of formula sets is already a predicate on predicates and is handed to
the model existence machinery directly, with no wrapper turning it into a collection of sets.

Both developments represent them so. \<open>PML/Calculus.lean\<close> declares \<open>Schema Atom\<close> and \<open>Hyps Atom\<close>
as abbreviations of \<open>Formula Atom \<Rightarrow> Prop\<close>, \<open>PML/AbstractConsistency.lean\<close> declares
\<open>FormulaSet Atom\<close> as another abbreviation of the same type, with the pointwise operations
\<open>insert\<close>, \<open>Subset\<close>, \<open>ofList\<close>, \<open>single\<close> and \<open>boxProj\<close>; it states the finite character condition
of an abstract consistency class over \<^emph>\<open>lists\<close> of members, and its class of formula sets is the
predicate \<open>C : FormulaSet Atom \<Rightarrow> Prop\<close>.

The theories that follow inherit this encoding throughout, and none of them uses the set library,
finiteness or cardinality, and only the GL and finite-model-property theories count with the type
\<open>nat\<close>; their headers point back here instead of restating it.
Each of them is polymorphic in the atom type \<open>'a\<close>, and those in which a semantics occurs are
polymorphic in the world type as well, as the Lean modules are.

Three things that the later theories need are available under this encoding without any further
machinery. The world type of the canonical model is the type \<open>'a Hyps\<close> of formula predicates itself,
and the universe of admitted worlds is the predicate \<open>Maximal \<C>\<close> on it; no \<^theory_text>\<open>typedef\<close> and no subtype
construction are involved. Finite character quantifies over lists of members,
\<open>\<forall>L. (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> S \<chi>) \<longrightarrow> \<C> (ofList L)\<close>, so neither finite sets nor cardinalities are needed. And
the Lindenbaum construction goes through Zorn's lemma proved internally over the inclusion order of
formula predicates: the union of a chain \<open>Ch :: 'a Hyps \<Rightarrow> bool\<close> is the predicate
\<open>\<lambda>\<chi>. \<exists>S. Ch S \<and> S \<chi>\<close>, and the only property of it that finite character needs is that a list of its
members lies in a single member of the chain, which is an induction on that list. In particular the
construction needs neither an enumeration of the formulas nor the type \<open>nat\<close>, and the Lean module
runs the same argument over the same arbitrary carrier.

\<^bold>\<open>Names.\<close> The names are those of the Lean module. The vocabulary of this chain must be able to
stand beside that of the AFP entry \<open>FaithfulPMLinHOL\<close>, which \<open>PMLinHOL_poly_bridge\<close> brings into
scope alongside it, so a constant of the chain carries the suffix \<open>P\<close> and a notation of the chain
a superscript \<open>\<^sup>p\<close>: \<open>DerivP\<close>, \<open>ThmP\<close> and the nine logics \<open>KP\<close> to \<open>KTB4P\<close> carry the suffix, while
\<open>Schema\<close>, \<open>Hyps\<close>, \<open>SchemaNone\<close>, \<open>SchemaT\<close>, \<open>SchemaB\<close>, \<open>SchemaFour\<close>, \<open>SchemaFive\<close> and
\<open>HypsNone\<close> do not, and the turnstile is Lean's \<open>\<Gamma> \<turnstile>[Ax] \<phi>\<close> with a \<open>\<^sup>p\<close> added, so that the
entry's \<open>\<turnstile>\<^bsub>_\<^esub>\<close> and the new one can be in scope at once. Lean's members of the namespace
\<open>Schema\<close> become the corresponding prefixed names, since Isabelle has no nested namespaces for
constants. This is the convention of the whole chain; the later headers record only which of their
own names carry the suffix.

The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_calculi
  imports PMLinHOL_poly_deep
begin

text\<open>\<^bold>\<open>Lists in place of the set library.\<close> Lean reasons about the finite hypothesis lists of the
Hilbert calculus with \<open>List.Mem\<close>, the inductively defined membership of its standard library. Its
counterpart here is \<open>MemL\<close>, defined by primitive recursion, which keeps the layer free of \<open>set\<close>
and of the finite-set vocabulary. The lemmas are those of the Lean library that this and the later
theories use: \<open>List.not_mem_nil\<close>, \<open>List.mem_cons_self\<close>, \<open>List.mem_cons_of_mem\<close>,
\<open>List.mem_append\<close>, \<open>List.mem_map\<close> and \<open>List.mem_filter\<close>.\<close>

primrec MemL :: "'b \<Rightarrow> 'b list \<Rightarrow> bool" where
    "MemL x [] = False"
  | "MemL x (y # L) = (x = y \<or> MemL x L)"

lemma MemL_cons_self: "MemL x (x # L)" by simp
lemma MemL_append [simp]: "MemL x (L @ L') \<longleftrightarrow> (MemL x L \<or> MemL x L')"
  by (induction L) auto
lemma MemL_map: "MemL y (map f L) \<longleftrightarrow> (\<exists>x. MemL x L \<and> y = f x)"
  by (induction L) auto
lemma MemL_filter [simp]: "MemL x (filter Q L) \<longleftrightarrow> (MemL x L \<and> Q x)"
  by (induction L) auto

text\<open>Inclusion of lists survives adjoining one formula to both; the counterpart of
\<open>PML.Deep.Calculus.cons_sub\<close>, which \<open>PMLinHOL_poly_tableau\<close> uses on branches.\<close>
lemma cons_sub: assumes "\<forall>\<chi>. MemL \<chi> \<Gamma> \<longrightarrow> MemL \<chi> \<Delta>" shows "\<forall>\<chi>. MemL \<chi> (a # \<Gamma>) \<longrightarrow> MemL \<chi> (a # \<Delta>)"
  using assms by simp

subsection\<open>Schemata and hypotheses\<close>

text\<open>An axiom schema, represented by the predicate that recognizes its instances, and the global
hypotheses of a derivation; the counterparts of \<open>PML.Deep.Calculus.Schema\<close> and
\<open>PML.Deep.Calculus.Hyps\<close>.\<close>

type_synonym 'a Schema = "'a PMLP \<Rightarrow> bool"
type_synonym 'a Hyps = "'a PMLP \<Rightarrow> bool"

text\<open>The union of two schemata admits the instances of either; the counterpart of the Lean
\<open>Union (Schema Atom)\<close> instance. The symbol is the lattice join rather than \<open>\<union>\<close>, which belongs to
the set library.\<close>

definition SchemaUnion :: "'a Schema \<Rightarrow> 'a Schema \<Rightarrow> 'a Schema" (infixl "\<squnion>\<^sup>p" 65)
  where "S1 \<squnion>\<^sup>p S2 \<equiv> \<lambda>\<chi>. S1 \<chi> \<or> S2 \<chi>"

lemma SchemaUnion_apply [simp]: "(S1 \<squnion>\<^sup>p S2) \<chi> \<longleftrightarrow> (S1 \<chi> \<or> S2 \<chi>)"
  by (simp add: SchemaUnion_def)

text\<open>The empty schema and the individual schemata T, B, 4 and 5; the counterparts of
\<open>Schema.none\<close>, \<open>Schema.T\<close>, \<open>Schema.B\<close>, \<open>Schema.Four\<close> and \<open>Schema.Five\<close>.\<close>

definition SchemaNone :: "'a Schema" where "SchemaNone \<equiv> \<lambda>_. False"
definition SchemaT :: "'a Schema" where "SchemaT \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>"
definition SchemaB :: "'a Schema" where "SchemaB \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"
definition SchemaFour :: "'a Schema"
  where "SchemaFour \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
definition SchemaFive :: "'a Schema"
  where "SchemaFive \<equiv> \<lambda>\<chi>. \<exists>\<phi>. \<chi> = (\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>)"

lemma SchemaNone_apply [simp]: "\<not> SchemaNone \<phi>" by (simp add: SchemaNone_def)

lemma SchemaT_intro: "SchemaT (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<phi>)" by (auto simp: SchemaT_def)
lemma SchemaB_intro: "SchemaB (\<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))" by (auto simp: SchemaB_def)
lemma SchemaFour_intro: "SchemaFour (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))" by (auto simp: SchemaFour_def)
lemma SchemaFive_intro: "SchemaFive ((\<diamond>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p \<phi>))"
  by (auto simp: SchemaFive_def)

text\<open>No hypotheses; the counterpart of \<open>Hyps.none\<close>.\<close>
definition HypsNone :: "'a Hyps" where "HypsNone \<equiv> \<lambda>_. False"

lemma HypsNone_apply [simp]: "\<not> HypsNone \<phi>" by (simp add: HypsNone_def)

subsection\<open>Derivability\<close>

text\<open>Hilbert-style derivability of a formula from the global hypotheses \<open>\<Gamma>\<close> in the normal modal
logic axiomatized by the schemata \<open>Ax\<close>; the counterpart of \<open>PML.Deep.Calculus.Deriv\<close>, with the
same argument order. Lean's notation \<open>\<Gamma> \<turnstile>[Ax] \<phi>\<close> puts the hypotheses first; since an Isabelle
mixfix template consumes the arguments of its constant in order, the notation is attached to the
abbreviation \<open>DerivFromP\<close>, which is \<open>DerivP\<close> with its first two arguments exchanged.\<close>

inductive DerivP :: "'a Schema \<Rightarrow> 'a Hyps \<Rightarrow> 'a PMLP \<Rightarrow> bool"
  for Ax :: "'a Schema" and \<Gamma> :: "'a Hyps" where
  hyp: "\<Gamma> \<phi> \<Longrightarrow> DerivP Ax \<Gamma> \<phi>"
| ax: "Ax \<phi> \<Longrightarrow> DerivP Ax \<Gamma> \<phi>"
| h1: "DerivP Ax \<Gamma> (\<phi> \<supset>\<^sup>d\<^sup>p (\<psi> \<supset>\<^sup>d\<^sup>p \<phi>))"
| h2: "DerivP Ax \<Gamma> ((\<phi> \<supset>\<^sup>d\<^sup>p (\<psi> \<supset>\<^sup>d\<^sup>p \<gamma>)) \<supset>\<^sup>d\<^sup>p ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<gamma>)))"
| h3: "DerivP Ax \<Gamma> ((\<not>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<psi> \<supset>\<^sup>d\<^sup>p \<phi>))"
| k: "DerivP Ax \<Gamma> (\<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<psi>))"
| mp: "DerivP Ax \<Gamma> (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> DerivP Ax \<Gamma> \<phi> \<Longrightarrow> DerivP Ax \<Gamma> \<psi>"
| nec: "DerivP Ax \<Gamma> \<phi> \<Longrightarrow> DerivP Ax \<Gamma> (\<box>\<^sup>d\<^sup>p \<phi>)"

text\<open>\<open>\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>\<close>: \<open>\<phi>\<close> is derivable from the global hypotheses \<open>\<Gamma>\<close> in the logic axiomatized by
\<open>Ax\<close>; Lean's \<open>\<Gamma> \<turnstile>[Ax] \<phi>\<close>.\<close>
abbreviation DerivFromP :: "'a Hyps \<Rightarrow> 'a Schema \<Rightarrow> 'a PMLP \<Rightarrow> bool" ("_ \<turnstile>\<^sup>p\<^bsub>_\<^esub> _" [50, 0, 50] 50)
  where "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<equiv> DerivP Ax \<Gamma> \<phi>"

text\<open>\<open>\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>\<close>: \<open>\<phi>\<close> is a theorem of the logic axiomatized by \<open>Ax\<close>; Lean's \<open>\<turnstile>[Ax] \<phi>\<close>.\<close>
abbreviation ThmP :: "'a Schema \<Rightarrow> 'a PMLP \<Rightarrow> bool" ("\<turnstile>\<^sup>p\<^bsub>_\<^esub> _" [0, 50] 50)
  where "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<equiv> DerivP Ax HypsNone \<phi>"

subsection\<open>The logics of the modal cube\<close>

text\<open>The minimal normal modal logic K, and the eight logics obtained from it by the schemata T, B,
4 and 5; the counterparts of \<open>K\<close>, \<open>KT\<close>, \<open>KB\<close>, \<open>K4\<close>, \<open>KTB\<close>, \<open>KB4\<close>, \<open>S4\<close>, \<open>S5\<close> and \<open>KTB4\<close>.\<close>

definition KP    :: "'a Schema" where "KP \<equiv> SchemaNone"
definition KTP   :: "'a Schema" where "KTP \<equiv> SchemaT"
definition KBP   :: "'a Schema" where "KBP \<equiv> SchemaB"
definition K4P   :: "'a Schema" where "K4P \<equiv> SchemaFour"
definition KTBP  :: "'a Schema" where "KTBP \<equiv> SchemaT \<squnion>\<^sup>p SchemaB"
text\<open>KB4 combines B and 4, not T and 4; see \<open>PML.Tests.Joint.SourceS4Typo\<close>.\<close>
definition KB4P  :: "'a Schema" where "KB4P \<equiv> SchemaB \<squnion>\<^sup>p SchemaFour"
definition S4P   :: "'a Schema" where "S4P \<equiv> SchemaT \<squnion>\<^sup>p SchemaFour"
definition S5P   :: "'a Schema" where "S5P \<equiv> SchemaT \<squnion>\<^sup>p SchemaFive"
text\<open>S5 in its alternative presentation, by T, B and 4.\<close>
definition KTB4P :: "'a Schema" where "KTB4P \<equiv> SchemaT \<squnion>\<^sup>p SchemaB \<squnion>\<^sup>p SchemaFour"

named_theorems DefLogicP
declare KP_def[DefLogicP] KTP_def[DefLogicP] KBP_def[DefLogicP] K4P_def[DefLogicP]
  KTBP_def[DefLogicP] KB4P_def[DefLogicP] S4P_def[DefLogicP] S5P_def[DefLogicP]
  KTB4P_def[DefLogicP]

subsection\<open>Structural properties and derived rules\<close>

text\<open>Derivations are monotone in the schemata and in the hypotheses; the counterpart of
\<open>Deriv.mono\<close>. Inclusion of predicates is pointwise implication, so the two hypotheses are exactly
Lean's \<open>hAx\<close> and \<open>h\<Gamma>\<close>.\<close>
lemma DerivP_mono: assumes "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "\<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi>" and "\<forall>\<chi>. \<Gamma> \<chi> \<longrightarrow> \<Gamma>' \<chi>" shows "\<Gamma>'
    \<turnstile>\<^sup>p\<^bsub>Ax'\<^esub> \<phi>"
  using assms by (induction rule: DerivP.induct) (auto intro: DerivP.intros)

text\<open>Weakening of the logic: every theorem of a weaker logic is a theorem of a stronger one.\<close>
lemma weaken_logic: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<forall>\<chi>. Ax \<chi> \<longrightarrow> Ax' \<chi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax'\<^esub> \<phi>"
  using DerivP_mono by blast

text\<open>If every axiom of \<open>Ax\<close> is derivable in \<open>Ax'\<close> from \<open>\<Gamma>\<close>, derivations in \<open>Ax\<close> transfer to \<open>Ax'\<close>.
\<open>weaken_logic\<close> is the special case in which the axioms of \<open>Ax\<close> are axioms of \<open>Ax'\<close>.\<close>
lemma weaken_axioms: assumes "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>" and "\<And>\<chi>. Ax \<chi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax'\<^esub> \<chi>" shows "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax'\<^esub> \<phi>"
  using assms(1) by (induction rule: DerivP.induct) (auto intro: DerivP.intros assms(2))

text\<open>Weakening of the hypotheses.\<close>
lemma weaken_hyps: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<forall>\<chi>. \<Gamma> \<chi> \<longrightarrow> \<Gamma>' \<chi> \<Longrightarrow> \<Gamma>' \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  using DerivP_mono by blast

text\<open>Theorems remain derivable under any hypotheses.\<close>
lemma of_theorem: "\<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi>"
  using weaken_hyps by fastforce

text\<open>The identity law \<open>\<phi> \<supset> \<phi>\<close>, derived from H1, H2 and modus ponens.\<close>
lemma imp_self: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<phi>"
  by (metis h1 h2 mp)

text\<open>Hypothetical syllogism: implication is transitive.\<close>
lemma imp_trans: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<psi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<psi> \<supset>\<^sup>d\<^sup>p \<gamma> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<gamma>"
  by (metis h1 h2 mp)

text\<open>The derived rule of regularity: \<open>\<box>\<close> is monotone with respect to derivable implications.\<close>
lemma box_mono: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<psi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p \<psi>"
  by (metis k mp nec)

text\<open>Under a boxed implication, \<open>\<box>\<close> distributes over modus ponens.\<close>
lemma box_mp: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<box>\<^sup>d\<^sup>p \<psi>"
  by (metis k mp)

subsection\<open>Inclusions between the logics\<close>

lemma K_sub: "\<forall>\<chi>. KP \<chi> \<longrightarrow> Ax \<chi>" by (simp add: KP_def)
lemma KT_sub_S4: "\<forall>\<chi>. KTP \<chi> \<longrightarrow> S4P \<chi>" by (simp add: KTP_def S4P_def)
lemma K4_sub_S4: "\<forall>\<chi>. K4P \<chi> \<longrightarrow> S4P \<chi>" by (simp add: K4P_def S4P_def)
lemma KT_sub_S5: "\<forall>\<chi>. KTP \<chi> \<longrightarrow> S5P \<chi>" by (simp add: KTP_def S5P_def)
lemma KT_sub_KTB: "\<forall>\<chi>. KTP \<chi> \<longrightarrow> KTBP \<chi>" by (simp add: KTP_def KTBP_def)
lemma KB_sub_KTB: "\<forall>\<chi>. KBP \<chi> \<longrightarrow> KTBP \<chi>" by (simp add: KBP_def KTBP_def)
lemma KB_sub_KB4: "\<forall>\<chi>. KBP \<chi> \<longrightarrow> KB4P \<chi>" by (simp add: KBP_def KB4P_def)
lemma K4_sub_KB4: "\<forall>\<chi>. K4P \<chi> \<longrightarrow> KB4P \<chi>" by (simp add: K4P_def KB4P_def)
lemma S4_sub_KTB4: "\<forall>\<chi>. S4P \<chi> \<longrightarrow> KTB4P \<chi>" by (auto simp: S4P_def KTB4P_def)
lemma KTB_sub_KTB4: "\<forall>\<chi>. KTBP \<chi> \<longrightarrow> KTB4P \<chi>" by (auto simp: KTBP_def KTB4P_def)
lemma KB4_sub_KTB4: "\<forall>\<chi>. KB4P \<chi> \<longrightarrow> KTB4P \<chi>" by (auto simp: KB4P_def KTB4P_def)

subsection\<open>Sample theorems of the individual logics\<close>

text\<open>\<open>\<box>\<box>\<phi> \<supset> \<phi>\<close> is a theorem of KT.\<close>
lemma KT_box_box_imp: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KTP\<^esub> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<phi>"
  by (metis ax imp_trans KTP_def SchemaT_intro)

text\<open>\<open>\<box>\<phi> \<supset> \<box>\<box>\<box>\<phi>\<close> is a theorem of K4.\<close>
lemma K4_box_imp_box3: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>K4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>))"
  by (metis ax box_mono imp_trans K4P_def SchemaFour_intro)

text\<open>\<open>\<box>\<phi> \<supset> \<box>\<box>\<phi>\<close> is a theorem of S4, obtained from K4 by weakening.\<close>
lemma S4_four: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S4P\<^esub> \<box>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>)"
  by (metis ax weaken_logic K4_sub_S4 K4P_def SchemaFour_intro)

text\<open>\<open>\<box>\<box>\<phi> \<supset> \<phi>\<close> is a theorem of S5, obtained from KT by weakening.\<close>
lemma S5_box_box_imp: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>S5P\<^esub> \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<phi>"
  by (rule weaken_logic[OF KT_box_box_imp KT_sub_S5])

text\<open>\<open>\<box>(\<phi> \<supset> \<phi>)\<close> is a theorem of K.\<close>
lemma K_box_imp_self: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<phi>)"
  by (rule nec[OF imp_self])

text\<open>Necessitation applies to global hypotheses: from \<open>\<phi>\<close> as a global assumption one derives
\<open>\<box>\<phi>\<close>.\<close>
lemma hyp_box: "(\<lambda>\<chi>. \<chi> = \<phi>) \<turnstile>\<^sup>p\<^bsub>KP\<^esub> \<box>\<^sup>d\<^sup>p \<phi>"
  by (blast intro: nec hyp)

end
