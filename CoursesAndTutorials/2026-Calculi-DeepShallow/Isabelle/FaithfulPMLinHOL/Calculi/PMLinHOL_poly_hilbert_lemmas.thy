(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Propositional lemmas and local consequence in the Hilbert
calculi\label{sec:poly_hilbert_lemmas}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/HilbertLemmas.lean\<close>.

The completeness proof needs classical propositional reasoning inside the Hilbert calculus of
\<open>PMLinHOL_poly_calculi\<close>: double negation, contraposition, explosion and reductio. All of these are
derived from H1--H3 alone.

The derivations are organized around local consequence from a finite list of hypotheses,
represented by the nested implication \<open>impListP [\<chi>\<^sub>1, \<dots>, \<chi>\<^sub>n] \<phi> = \<chi>\<^sub>n \<supset> \<dots> \<supset> \<chi>\<^sub>1 \<supset> \<phi>\<close>. Since the head
hypothesis is the innermost implication, the deduction theorem for the head holds by definition,
and the remaining structural rules --- hypotheses, weakening, modus ponens and monotonicity in the
list --- are derived once and for all. This is the propositional toolbox that Lemma 7.5 of
Benzmüller, Brown and Kohlhase \<^cite>\<open>benzHOL\<close> needs when the calculus is Hilbert-style rather than
natural deduction.

The hypothesis lists are genuine lists, as in Lean; membership in them is the predicate \<open>MemL\<close> of
\<open>PMLinHOL_poly_calculi\<close>, whose counterpart in Lean is \<open>List.Mem\<close>. Lean's \<open>\<forall> \<chi> \<in> L, \<chi> \<in> L'\<close>
becomes \<open>\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> L'\<close>.

Lean states \<open>imp_weaken\<close>, \<open>imp_comp\<close> and \<open>explosion\<close> in this module rather than with the calculi,
and so does this theory. The only name that carries the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close> is
\<open>impListP\<close>.\<close>

theory PMLinHOL_poly_hilbert_lemmas
  imports PMLinHOL_poly_calculi
begin

subsection\<open>Basic propositional theorems\<close>

text\<open>Weakening by an arbitrary antecedent.\<close>
lemma imp_weaken: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<chi> \<supset>\<^sup>d\<^sup>p \<phi>"
  by (metis h1 mp)

text\<open>Composition.\<close>
lemma imp_comp: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<psi> \<supset>\<^sup>d\<^sup>p \<gamma>) \<supset>\<^sup>d\<^sup>p ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<gamma>))"
  by (metis h1 h2 imp_trans)

text\<open>Explosion.\<close>
lemma explosion: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<not>\<^sup>d\<^sup>p \<phi> \<supset>\<^sup>d\<^sup>p (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>)"
  by (metis h1 h3 imp_trans)

subsection\<open>Local consequence\<close>

text\<open>Nested implication with the head hypothesis innermost; the counterpart of
\<open>PML.Deep.Calculus.impList\<close>.\<close>

primrec impListP :: "'a PMLP list \<Rightarrow> 'a PMLP \<Rightarrow> 'a PMLP" where
    "impListP [] \<phi> = \<phi>"
  | "impListP (\<chi> # L) \<phi> = impListP L (\<chi> \<supset>\<^sup>d\<^sup>p \<phi>)"

lemmas impListP_nil = impListP.simps(1)
lemmas impListP_cons = impListP.simps(2)

text\<open>A local consequence holds at a world exactly when its conclusion does once all its
hypotheses do; the counterpart of \<open>eval_impList\<close>. It is a semantic fact about \<open>impListP\<close> and sits
next to it, for \<open>PMLinHOL_poly_compactness\<close> and \<open>PMLinHOL_poly_sahlqvist\<close> to read.\<close>

lemma eval_impList:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p impListP L \<phi>
     \<longleftrightarrow> ((\<forall>\<chi>. MemL \<chi> L \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<chi>) \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<phi>)"
  by (induction L arbitrary: \<phi>) auto

text\<open>The conjunction of a list of formulas over a base formula, which is its value on the empty
list; the counterpart of \<open>conjList\<close>, the dual of \<open>impListP\<close> that \<open>PMLinHOL_poly_sahlqvist\<close> pairs
with it.\<close>

primrec conjListP :: "'a PMLP \<Rightarrow> 'a PMLP list \<Rightarrow> 'a PMLP" where
    "conjListP \<beta> [] = \<beta>"
  | "conjListP \<beta> (\<psi> # L) = \<psi> \<and>\<^sup>d\<^sup>p conjListP \<beta> L"

text\<open>Its truth condition; the counterpart of \<open>eval_conjList\<close>.\<close>
lemma evalP_conjList:
  "\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p conjListP \<beta> L \<longleftrightarrow>
     (\<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<beta> \<and> (\<forall>\<psi>. MemL \<psi> L \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p \<psi>))"
  by (induction L) (auto simp: evalP_AndP)

text\<open>A theorem holds under any list of hypotheses.\<close>
lemma impListP_of_theorem: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi>"
  by (induction L arbitrary: \<phi>) (auto intro: imp_weaken)

text\<open>Modus ponens under a list of hypotheses.\<close>
lemma impListP_mp:
  "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<psi>"
proof (induction L arbitrary: \<phi> \<psi>)
  case Nil
  then show ?case by (simp add: mp)
next
  case (Cons \<chi> L)
  then show ?case by (metis impListP_cons impListP_of_theorem h2)
qed

text\<open>A hypothesis is derivable from its list.\<close>
lemma impListP_hyp: "MemL \<chi> L \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<chi>"
proof (induction L)
  case Nil
  then show ?case by simp
next
  case (Cons a L)
  then show ?case
    by (metis MemL.simps(2) impListP_cons impListP_mp impListP_of_theorem h1 imp_self)
qed

text\<open>Monotonicity in the hypothesis list, covering weakening, contraction and permutation.\<close>
lemma impListP_mono:
  "\<forall>\<chi>. MemL \<chi> L \<longrightarrow> MemL \<chi> L' \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L' \<phi>"
proof (induction L arbitrary: \<phi>)
  case Nil
  then show ?case using impListP_of_theorem by simp
next
  case (Cons a L)
  then show ?case by (metis MemL.simps(2) impListP_cons impListP_mp impListP_hyp)
qed

text\<open>Theorems lift to local consequences, in applied form.\<close>
lemma impListP_apply: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<psi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<psi>"
  using impListP_mp impListP_of_theorem by blast

lemma impListP_imp_trans:
  "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<psi> \<supset>\<^sup>d\<^sup>p \<gamma>)
     \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L (\<phi> \<supset>\<^sup>d\<^sup>p \<gamma>)"
  using impListP_mp[OF impListP_apply[OF imp_comp]] by blast

text\<open>\<open>\<phi> \<supset> ((\<phi> \<supset> \<psi>) \<supset> \<psi>)\<close>.\<close>
lemma imp_app: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p ((\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p \<psi>)" 
  by (meson DerivP.mp h1 h2)

subsection\<open>Negation\<close>

text\<open>Double negation elimination, derived under the hypothesis \<open>\<not>\<not>\<phi>\<close>.\<close>
lemma dne: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<phi>"
  by (meson DerivP.mp h1 h2 h3)

text\<open>Double negation introduction.\<close>
lemma dni: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> \<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<phi>)"
  by (metis h3 dne mp)

text\<open>Contraposition.\<close>
lemma contrapos: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p (\<not>\<^sup>d\<^sup>p \<psi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<phi>)"
  by (meson DerivP.mp h1 h2 h3 dne dni imp_comp)

text\<open>\<open>(\<phi> \<supset> \<not>\<phi>) \<supset> \<not>\<phi>\<close>.\<close>
lemma neg_of_imp_neg: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<phi>) \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<phi>"
  by (metis DerivP.mp contrapos h2 h3 imp_app imp_trans)

text\<open>Reductio.\<close>
lemma reductio: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p ((\<phi> \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<psi>) \<supset>\<^sup>d\<^sup>p \<not>\<^sup>d\<^sup>p \<phi>)"  
  by (meson DerivP.mp contrapos imp_comp neg_of_imp_neg)

subsection\<open>Modal lifting\<close>

text\<open>Necessitation under hypotheses: boxing a local consequence boxes the hypotheses.\<close>
lemma impListP_box: "\<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP L \<phi> \<Longrightarrow> \<Gamma> \<turnstile>\<^sup>p\<^bsub>Ax\<^esub> impListP (map BoxP L) (\<box>\<^sup>d\<^sup>p \<phi>)"
proof (induction L arbitrary: \<phi>)
  case Nil
  then show ?case by (simp add: nec)
next
  case (Cons \<chi> L)
  then show ?case by (metis impListP_cons impListP_apply k list.simps(9))
qed

end
