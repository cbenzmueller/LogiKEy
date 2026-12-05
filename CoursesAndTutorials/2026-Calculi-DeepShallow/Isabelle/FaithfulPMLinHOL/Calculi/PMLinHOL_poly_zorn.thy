(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Zorn's lemma for predicates\label{sec:poly_zorn}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Zorn.lean\<close>. It holds the
carrier-generic layer on which the Lindenbaum lemmas of the development rest: the inclusion order
of predicates on an arbitrary type \<open>'b\<close>, chains and their unions, and Zorn's lemma in the form in
which the Lindenbaum lemma uses it, proved by a Bourbaki--Witt argument. It is imported by
\<open>PMLinHOL_poly_abstract_consistency\<close>, whose Lindenbaum lemma applies it at \<open>'b := 'a PMLP\<close>, and
used again by \<open>PMLinHOL_poly_multi_completeness\<close> at \<open>'b := ('a, 'i) FormulaN\<close>.

\<^bold>\<open>Why it is proved here.\<close> Zorn's lemma is \<^emph>\<open>proved internally\<close> over the inclusion order of
predicates, since the \<open>subset_Zorn\<close> of the Isabelle/HOL library is stated for \<open>'a set\<close>. That is a
statement about vocabulary and not about reach: a predicate and a set are interchangeable through
\<open>Collect\<close>, and \<open>zornP\<close> as stated below, arbitrary carrier included, follows from the library's
\<open>subset_Zorn_nonempty\<close> in some sixty lines --- restrict the family to the members above \<open>S\<^sub>0\<close>,
carry a chain of predicates across as a chain of sets, and read the maximal element back. The
internal proof is therefore the price of keeping the set vocabulary out of the development, not
something HOL forces. It is a Bourbaki--Witt argument on the complete lattice of predicates: an
inflationary \<open>f\<close> is obtained from the failure of maximality by Hilbert choice, the inductively
defined \<open>ReachP f S\<^sub>0\<close> is the least collection of predicates that contains \<open>S\<^sub>0\<close> and is closed
under \<open>f\<close> and under unions of nonempty chains, this collection is shown to be a chain, and its
union is then a fixed point of \<open>f\<close> and hence maximal. The only property of the union of a chain
that finite character needs is \<open>list_subset_chain\<close>: a list of members of the union of a nonempty
chain lies in a single member, which is an induction on that list. In particular the construction
needs neither an enumeration of the formulas nor the type \<open>nat\<close>, which is what keeps the atom type
of every completeness theorem downstream arbitrary.

The Lean module runs the same argument, declaration for declaration: the lattice of predicates is
definable pointwise, the tower is accepted as an inductive predicate over predicates, and
\<open>Classical.choice\<close> stands in for Hilbert choice; Mathlib's \<open>zorn_subset\<close> is not available there,
but the construction is.

\<^bold>\<open>Why the carrier is arbitrary.\<close> The Bourbaki--Witt argument never inspects the carrier of the
predicates it orders: it uses only pointwise inclusion, unions of chains and Hilbert choice. The
constants it rests on --- \<open>SubsetP\<close>, \<open>ChainP\<close>, \<open>UnionP\<close>, \<open>InflP\<close>, \<open>ReachP\<close>, \<open>NormalP\<close> --- and the
two results \<open>list_subset_chain\<close> and \<open>zornP\<close> are therefore declared at \<open>'b \<Rightarrow> bool\<close> for an
arbitrary \<open>'b\<close>. At \<open>'b := 'a PMLP\<close> they are exactly the statements the unimodal Lindenbaum lemma
needs; at \<open>'b := ('a, 'i) FormulaN\<close> they are the ones the multimodal Lindenbaum lemma needs, which
is why \<open>PMLinHOL_poly_multi_completeness\<close> contains no second copy of this argument but only
\<^theory_text>\<open>abbreviation\<close>s and \<^theory_text>\<open>lemmas\<close> aliases under its own \<open>N\<close>-suffixed names. The carrier of
\<open>list_subset_chain\<close> is arbitrary as well, since its only vocabulary beyond the above is the
polymorphic list membership \<open>MemL\<close> of \<open>PMLinHOL_poly_calculi\<close>, which is why that theory is the
one import; the Lean module imports nothing of the development, \<open>List.Mem\<close> being in the core.

\<^bold>\<open>Names.\<close> Those of the Lean module with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>: \<open>SubsetP\<close>,
\<open>ChainP\<close>, \<open>UnionP\<close>, \<open>InflP\<close>, \<open>ReachP\<close>, \<open>NormalP\<close> and \<open>zornP\<close> for Lean's \<open>Subset\<close>, \<open>Chain\<close>,
\<open>Union\<close>, \<open>Infl\<close>, \<open>Reach\<close>, \<open>Normal\<close> and \<open>zorn\<close>, with \<open>list_subset_chain\<close> verbatim; the three
rules of \<open>ReachP\<close> are \<open>reach_base\<close>, \<open>reach_step\<close> and \<open>reach_lim\<close> for Lean's \<open>Reach.base\<close>,
\<open>Reach.step\<close> and \<open>Reach.lim\<close>. Lean's \<open>\<subseteq>\<close> is \<open>Subset\<close> through a \<open>HasSubset\<close> instance, which
Isabelle does not mirror: \<open>SubsetP\<close> is written out at every use. The Lean module keeps the
declarations in the namespace \<open>PML.Deep.AbstractConsistency\<close>, where \<open>PML/Multi/Completeness.lean\<close>
and the audit of \<open>Check.lean\<close> address them.\<close>

theory PMLinHOL_poly_zorn
  imports PMLinHOL_poly_calculi
begin

subsection\<open>Inclusion of predicates\<close>

text\<open>Inclusion, which is pointwise implication; the counterpart of \<open>Subset\<close>. Lean's \<open>HasSubset\<close>
instance has no counterpart, the symbol \<open>\<subseteq>\<close> belonging to the set library, and the carrier \<open>'b\<close> is
arbitrary, as the header explains.\<close>
definition SubsetP :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool"
  where "SubsetP S T \<equiv> \<forall>\<chi>. S \<chi> \<longrightarrow> T \<chi>"

text\<open>Inclusion is a partial order; the counterparts of \<open>Subset.refl\<close> and \<open>Subset.trans\<close>, with
the antisymmetry that Lean obtains from \<open>funext\<close> and \<open>propext\<close> where it needs it, and the
destruction rule \<open>Subset.D\<close>.\<close>

lemma SubsetP_refl: "SubsetP S S"
  by (simp add: SubsetP_def)

lemma SubsetP_trans: "SubsetP S T \<Longrightarrow> SubsetP T U \<Longrightarrow> SubsetP S U"
  by (simp add: SubsetP_def)

lemma SubsetP_antisym: "SubsetP S T \<Longrightarrow> SubsetP T S \<Longrightarrow> S = T"
  by (auto simp: SubsetP_def fun_eq_iff)

lemma SubsetP_D: "SubsetP S T \<Longrightarrow> S \<chi> \<Longrightarrow> T \<chi>"
  by (simp add: SubsetP_def)

subsection\<open>Chains of predicates\<close>

text\<open>A chain for the inclusion order of predicates on an arbitrary type, and the union of a
collection of them. The union is the pointwise disjunction, so no vocabulary of the set library is
involved; the counterparts of \<open>Chain\<close> and \<open>Union\<close>.\<close>

definition ChainP :: "(('b \<Rightarrow> bool) \<Rightarrow> bool) \<Rightarrow> bool"
  where "ChainP Ch \<equiv> \<forall>S T. Ch S \<longrightarrow> Ch T \<longrightarrow> SubsetP S T \<or> SubsetP T S"

definition UnionP :: "(('b \<Rightarrow> bool) \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool)"
  where "UnionP Ch \<equiv> \<lambda>\<chi>. \<exists>S. Ch S \<and> S \<chi>"

lemma UnionP_apply [simp]: "UnionP Ch \<chi> \<longleftrightarrow> (\<exists>S. Ch S \<and> S \<chi>)"
  by (simp add: UnionP_def)

text\<open>The counterpart of \<open>subset_union\<close>.\<close>
lemma SubsetP_UnionP: "Ch S \<Longrightarrow> SubsetP S (UnionP Ch)"
  by (auto simp: SubsetP_def)

text\<open>The counterpart of \<open>union_least\<close>.\<close>
lemma UnionP_least: "(\<And>S. Ch S \<Longrightarrow> SubsetP S T) \<Longrightarrow> SubsetP (UnionP Ch) T"
  by (auto simp: SubsetP_def)

text\<open>A list of members of the union of a nonempty chain lies in a single member of the chain; the
counterpart of Lean's \<open>list_subset_chain\<close>. This is the only property of the union of a chain that
finite character needs, and it is an induction on the list. Its only vocabulary beyond the chain
operations is the polymorphic list membership \<open>MemL\<close>, so it is stated over the same arbitrary
carrier.\<close>

lemma list_subset_chain: assumes ch: "ChainP Ch" and ne: "Ch S\<^sub>0" and L: "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> UnionP Ch
    \<chi>" shows "\<exists>T. Ch T \<and> (\<forall>\<chi>. MemL \<chi> L \<longrightarrow> T \<chi>)"
  using L
proof (induction L)
  case Nil
  show ?case using ne by auto
next
  case (Cons \<phi> L)
  then obtain T where T: "Ch T" "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> T \<chi>" by auto
  obtain T' where T': "Ch T'" "T' \<phi>" using Cons.prems by auto
  have "SubsetP T T' \<or> SubsetP T' T" using ch T(1) T'(1) by (simp add: ChainP_def)
  then show ?case using T T' by (metis MemL.simps(2) SubsetP_D)
qed

subsection\<open>Zorn's lemma for predicates\<close>

text\<open>Zorn's lemma for the inclusion order of predicates, in the form in which the Lindenbaum lemma
uses it. The proof is the Bourbaki--Witt argument, which is short here because predicates form a
complete lattice: the union \<open>UnionP\<close> of \<^emph>\<open>any\<close> collection exists, so chain-completeness of the
order is free and only chain-completeness of the family \<open>\<A>\<close> has to be assumed. Given an
inflationary \<open>f\<close>, the collection \<open>ReachP f S\<^sub>0\<close> is defined inductively as the least collection of
predicates containing \<open>S\<^sub>0\<close> and closed under \<open>f\<close> and under unions of nonempty chains. It is shown
to be a chain, so its union is one of its own members and therefore a fixed point of \<open>f\<close>; choosing
\<open>f\<close> by Hilbert choice to step strictly upwards wherever that is possible makes a fixed point a
maximal element. Not one step of it looks at the carrier \<open>'b\<close>, which is why the whole subsection
is stated for an arbitrary one.\<close>

text\<open>An inflationary map on predicates: it never loses a member; the counterpart of \<open>Infl\<close>.\<close>

definition InflP :: "(('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool)) \<Rightarrow> bool"
  where "InflP f \<equiv> \<forall>T. SubsetP T (f T)"

lemma InflP_D: "InflP f \<Longrightarrow> SubsetP T (f T)"
  by (simp add: InflP_def)

text\<open>The predicates reachable from \<open>S\<^sub>0\<close>: the least collection that contains \<open>S\<^sub>0\<close> and is closed
under \<open>f\<close> and under unions of nonempty chains; the counterpart of \<open>Reach\<close>, whose three rules
these are.\<close>

inductive ReachP ::
    "(('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool)) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool"
  for f :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool)" and S\<^sub>0 :: "'b \<Rightarrow> bool" where
  reach_base: "ReachP f S\<^sub>0 S\<^sub>0"
| reach_step: "ReachP f S\<^sub>0 T \<Longrightarrow> ReachP f S\<^sub>0 (f T)"
| reach_lim: "ChainP Ch \<Longrightarrow> Ch T\<^sub>0 \<Longrightarrow> (\<And>T. Ch T \<Longrightarrow> ReachP f S\<^sub>0 T)
                \<Longrightarrow> ReachP f S\<^sub>0 (UnionP Ch)"

text\<open>Every reachable predicate contains the starting one; the counterpart of \<open>Reach.lower\<close>.\<close>

lemma ReachP_lower: assumes infl: "InflP f" and hy: "ReachP f S\<^sub>0 y" shows "SubsetP S\<^sub>0 y"
  using hy
proof (induction rule: ReachP.induct)
  case reach_base
  show ?case by (rule SubsetP_refl)
next
  case (reach_step T)
  then show ?case by (meson InflP_D SubsetP_trans infl)
next
  case (reach_lim Ch T\<^sub>0)
  then show ?case by (meson SubsetP_UnionP SubsetP_trans)
qed

text\<open>A reachable predicate that a step of \<open>f\<close> cannot slip past: no reachable predicate lies
strictly below it with its \<open>f\<close>-image not below it either. This is the \<^emph>\<open>normal\<close>, or extreme,
element of the Bourbaki--Witt argument; the counterpart of \<open>Normal\<close>.\<close>

definition NormalP ::
    "(('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool)) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool"
  where "NormalP f S\<^sub>0 x \<equiv> \<forall>y. ReachP f S\<^sub>0 y \<longrightarrow> SubsetP y x \<longrightarrow> (y = x \<or> SubsetP (f y) x)"

lemma NormalP_D:
  "NormalP f S\<^sub>0 x \<Longrightarrow> ReachP f S\<^sub>0 y \<Longrightarrow> SubsetP y x \<Longrightarrow> y = x \<or> SubsetP (f y) x"
  by (simp add: NormalP_def)

text\<open>A normal reachable predicate splits the reachable ones: each of them is below it, or else
above its \<open>f\<close>-image. The counterpart of \<open>Reach.split\<close>, case for case: at a step, the predicate
below the step is compared with the normal one; at a limit, either some member of the chain lies
above the image or every member lies below the normal predicate.\<close>

lemma ReachP_split: assumes infl: "InflP f" and hx: "ReachP f S\<^sub>0 x" and nx: "NormalP f S\<^sub>0 x" and
    hy: "ReachP f S\<^sub>0 y" shows "SubsetP y x \<or> SubsetP (f x) y"
  using hy
proof (induction rule: ReachP.induct)
  case reach_base
  show ?case using ReachP_lower[OF infl hx] by blast
next
  case (reach_step T)
  show ?case
  using InflP_def NormalP_D SubsetP_def infl nx reach_step.IH reach_step.hyps by fastforce
next
  case (reach_lim Ch T\<^sub>0)
  show ?case
  by (smt (verit, best) SubsetP_def UnionP_apply reach_lim.IH)
qed

text\<open>Every reachable predicate is normal; the counterpart of \<open>Reach.normal\<close>. The step case is
Lean's: a reachable predicate below \<open>f T\<close> either lies below \<open>T\<close>, where normality of \<open>T\<close> decides,
or lies above \<open>f T\<close> by the splitting lemma and then equals it.\<close>

lemma ReachP_NormalP: assumes infl: "InflP f" and hx: "ReachP f S\<^sub>0 x" shows "NormalP f S\<^sub>0 x"
  using hx
proof (induction rule: ReachP.induct)
  case reach_base
  show ?case
    unfolding NormalP_def
    by (meson ReachP_lower SubsetP_antisym infl)
next
  case (reach_step T)
  show ?case
    unfolding NormalP_def
  by (metis InflP_def NormalP_def ReachP_split SubsetP_antisym SubsetP_refl SubsetP_trans infl
      reach_step.IH reach_step.hyps)
next
  case (reach_lim Ch T\<^sub>0)
  show ?case
    unfolding NormalP_def
  by (smt (verit, ccfv_threshold) InflP_def NormalP_D ReachP_split SubsetP_antisym SubsetP_def
      UnionP_apply infl reach_lim.IH reach_lim.hyps(3))
qed

text\<open>The reachable predicates form a chain; the counterpart of \<open>Reach.chain\<close>.\<close>

lemma ReachP_ChainP: assumes infl: "InflP f" shows "ChainP (ReachP f S\<^sub>0)"
  unfolding ChainP_def
  by (meson InflP_D ReachP_NormalP ReachP_split SubsetP_trans infl)

text\<open>Hence the union of all reachable predicates is itself reachable, and is a fixed point of
\<open>f\<close>; the counterparts of \<open>Reach.union\<close> and \<open>Reach.fixpoint\<close>.\<close>

lemma ReachP_UnionP: assumes infl: "InflP f" shows "ReachP f S\<^sub>0 (UnionP (ReachP f S\<^sub>0))"
  using ReachP_ChainP infl reach_base reach_lim by blast

lemma ReachP_fixpoint: assumes infl: "InflP f" shows "f (UnionP (ReachP f S\<^sub>0)) = UnionP (ReachP f
    S\<^sub>0)"
  by (meson InflP_D ReachP_UnionP SubsetP_UnionP SubsetP_antisym infl reach_step)

text\<open>Zorn's lemma in the form the Lindenbaum lemma uses: a family \<open>\<A>\<close> of predicates that
has a member \<open>S\<^sub>0\<close> and is closed under unions of nonempty chains has a member that contains \<open>S\<^sub>0\<close>
and is maximal for inclusion. The carrier \<open>'b\<close> is arbitrary, so this one statement serves the
unimodal Lindenbaum lemma of \<open>PMLinHOL_poly_abstract_consistency\<close> and the multimodal one of
\<open>PMLinHOL_poly_multi_completeness\<close>; the counterpart of \<open>zorn\<close>.\<close>

theorem zornP: fixes \<A> :: "('b \<Rightarrow> bool) \<Rightarrow> bool" assumes start: "\<A> S\<^sub>0" and chainclosed: "\<And>Ch T.
    ChainP Ch \<Longrightarrow> Ch T \<Longrightarrow> (\<And>T'. Ch T' \<Longrightarrow> \<A> T') \<Longrightarrow> \<A> (UnionP Ch)" shows "\<exists>M. \<A> M \<and> SubsetP S\<^sub>0 M \<and> (\<forall>X. \<A>
    X \<longrightarrow> SubsetP M X \<longrightarrow> SubsetP X M)"
proof -
  \<comment>\<open>\<open>Up T X\<close>: \<open>X\<close> is a member of \<open>\<A>\<close> strictly above \<open>T\<close>.\<close>
  define Up :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool) \<Rightarrow> bool"
    where "Up = (\<lambda>T X. \<A> X \<and> SubsetP T X \<and> \<not> SubsetP X T)"
  define f :: "('b \<Rightarrow> bool) \<Rightarrow> ('b \<Rightarrow> bool)"
    where "f = (\<lambda>T. if (\<exists>X. Up T X) then (SOME X. Up T X) else T)"
  have fUp: "\<And>T. \<exists>X. Up T X \<Longrightarrow> Up T (f T)"
  by (metis f_def exE_some)
  have fNone: "\<And>T. \<not> (\<exists>X. Up T X) \<Longrightarrow> f T = T"
  by (metis f_def)
  have infl: "InflP f"
    unfolding InflP_def by (metis SubsetP_refl Up_def fNone fUp)
  have pres: "\<And>T. \<A> T \<Longrightarrow> \<A> (f T)"
    by (metis Up_def fNone fUp)
  have fix_max: "\<And>T. f T = T \<Longrightarrow> \<forall>X. \<A> X \<longrightarrow> SubsetP T X \<longrightarrow> SubsetP X T"
    by (metis SubsetP_refl Up_def fUp)
  \<comment>\<open>Every reachable predicate is a member of \<open>\<A>\<close>.\<close>
  have reachA: "\<And>T. ReachP f S\<^sub>0 T \<Longrightarrow> \<A> T"
  proof -
    fix T :: "'b \<Rightarrow> bool"
    assume "ReachP f S\<^sub>0 T"
    then show "\<A> T"
      by (induction rule: ReachP.induct; meson chainclosed pres start)
  qed
  let ?M = "UnionP (ReachP f S\<^sub>0)"
  have hM: "ReachP f S\<^sub>0 ?M" by (rule ReachP_UnionP[OF infl])
  have "\<A> ?M" by (rule reachA[OF hM])
  moreover have "SubsetP S\<^sub>0 ?M" by (rule ReachP_lower[OF infl hM])
  moreover have "\<forall>X. \<A> X \<longrightarrow> SubsetP ?M X \<longrightarrow> SubsetP X ?M"
    by (rule fix_max[OF ReachP_fixpoint[OF infl]])
  ultimately show ?thesis by blast
qed

end
