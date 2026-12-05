(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: public announcement logic\label{sec:poly_pal_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/PAL.lean\<close>, polymorphic
in the world type \<open>'w\<close> and the atom type \<open>'a\<close>.

Announcing an atom makes it true, and the Moore sentence \<open>\<mu> = p \<and> \<not>\<box>p\<close> becomes false when it is
announced: \<open>[\<mu>]\<not>\<mu>\<close> is a theorem of public announcement logic over S5 (indeed over K), while
\<open>[\<mu>]\<mu>\<close> is not, so \<open>[\<phi>]\<phi>\<close> is not valid in general. Announcements restrict the universe, which
destroys seriality \<^emph>\<open>within\<close> the admitted worlds: the D instance is valid on all serial bounded
frames, but its announced form is not, which is why the soundness theorem of \<open>PMLinHOL_poly_pal\<close>
is stated for classes of relations only and why the development has no sound KD version of this
semantics.

\<^bold>\<open>The carriers.\<close> As in Lean, the countermodels live on a small inductive carrier: the two
worlds \<open>Two_a\<close> and \<open>Two_b\<close> of \<open>PMLinHOL_poly_countermodels\<close>, the counterparts of Lean's
\<open>Two.a\<close> and \<open>Two.b\<close>. That theory also supplies the frame \<open>universalTwo\<close> and the valuation
predicate \<open>onlyA2\<close> of \<open>PML/Tests/Countermodels.lean\<close>, and \<open>PMLinHOL_poly_cube_tests\<close> the frame
\<open>arrowLoop\<close> of \<open>PML/Tests/Cube.lean\<close>; this theory imports both, exactly as \<open>PML/Tests/PAL.lean\<close>
imports \<open>PML/Tests/Cube.lean\<close>. The equivalence of \<open>universalTwo\<close> is discharged inline below,
where Lean discharges it inline too. The atom type of the Moore examples is \<open>unit\<close> and of the D
example \<open>bool\<close>, exactly as in Lean, where they are \<open>Unit\<close> and \<open>Bool\<close>; the announcement atom
\<open>pAP\<close>, Lean's \<open>PML.Tests.PAL.p\<close> under the suffix of \<open>PMLinHOL_poly_pal\<close>, is a \<open>unit PALP\<close> and so
a different constant from the \<open>unit PMLP\<close> atom \<open>p\<close> of the shared theory, which stays in scope
here; Lean keeps the two apart by their namespaces, \<open>PML.Tests.PAL.p\<close> and \<open>PML.Tests.Calculus.p\<close>.

No countermodel below is left to a model finder: each is a frame, a valuation and a world given
explicitly, and each non-derivability statement is a proved theorem.\<close>

theory PMLinHOL_poly_pal_tests
  imports PMLinHOL_poly_pal PMLinHOL_poly_cube_tests
begin

subsection\<open>Announcing an atom\<close>

text\<open>The single atom of the Moore examples.\<close>

abbreviation pAP :: "unit PALP" where "pAP \<equiv> ()\<^sup>a\<^sup>p"

text\<open>Announcing an atom makes it true.\<close>

theorem ann_atom_self: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>KP\<^esub> [pAP]\<^sup>a\<^sup>p pAP"
  by (simp add: K_iffAP ValidOnClassAP_def)

text\<open>The reduction of an announced atom; the counterpart of the Lean \<^theory_text>\<open>example\<close> that evaluates
\<open>reduce (ann p p)\<close>.\<close>

lemma reduce_ann_atom: "reduce ([a\<^sup>a\<^sup>p]\<^sup>a\<^sup>p(a\<^sup>a\<^sup>p)) = (a\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p (a\<^sup>d\<^sup>p)"
  by simp

subsection\<open>The Moore sentence\<close>

text\<open>The Moore sentence \<open>p \<and> \<not>\<box>p\<close>.\<close>

abbreviation moore :: "unit PALP" where "moore \<equiv> pAP \<and>\<^sup>a\<^sup>p (\<not>\<^sup>a\<^sup>p(\<box>\<^sup>a\<^sup>p pAP))"

text\<open>After the Moore sentence has been announced, it is false: every remaining world satisfies
\<open>p\<close>, so \<open>\<box>p\<close> holds. A theorem of public announcement logic over S5, indeed over K.\<close>

theorem moore_unsuccessful: "\<turnstile>\<^sup>a\<^sup>p\<^bsub>S5P\<^esub> [moore]\<^sup>a\<^sup>p(\<not>\<^sup>a\<^sup>pmoore)"
  by (auto simp: S5_iffAP ValidOnClassAP_def)

text\<open>\<open>[\<phi>]\<phi>\<close> is not valid in general: the Moore sentence holds at \<open>Two_a\<close> in the universal two-world
model with \<open>p\<close> true only at \<open>Two_a\<close>, but not after it has been announced, because then \<open>Two_a\<close> is
the only admitted world and it satisfies \<open>p\<close>.\<close>

theorem ann_self_not_valid: "\<not> \<turnstile>\<^sup>a\<^sup>p\<^bsub>S5P\<^esub> [moore]\<^sup>a\<^sup>pmoore"
proof (rule not_deriv_of_counterexampleAP
    [where C = EquivalenceFrame and Ax = "S5P :: unit Schema" and \<rho> = universalTwo
       and W = fullUniverse and w = Two_a and \<nu> = "\<lambda>_. onlyA2"])
  show "SchemaSoundP (EquivalenceFrame :: Two Relation \<Rightarrow> bool) (S5P :: unit Schema)"
    by (rule S5_sound)
  show "EquivalenceFrame universalTwo"
    by (simp add: EquivalenceFrame_def universalTwo_def
                  Reflexive_def Symmetric_def Transitive_def)
  show "(fullUniverse :: Two Universe) Two_a" by simp
  show "\<not> \<langle>fullUniverse,universalTwo,\<lambda>_. onlyA2\<rangle>,Two_a \<Turnstile>\<^sup>a\<^sup>p [moore]\<^sup>a\<^sup>pmoore"
    by (simp add: Two_forall_iff universalTwo_def onlyA2_def)
qed

subsection\<open>Announcements do not preserve seriality within the universe\<close>

text\<open>The D instance \<open>\<box>p \<supset> \<diamond>p\<close>, with \<open>p\<close> the atom \<^term>\<open>True\<close> of the two-atom type
\<^typ>\<open>bool\<close>.\<close>

abbreviation dInstance :: "bool PMLP"
  where "dInstance \<equiv> \<box>\<^sup>d\<^sup>p (True\<^sup>d\<^sup>p) \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p (True\<^sup>d\<^sup>p)"

text\<open>Announcements do not preserve validity on serial bounded frames: the D instance holds on all
of them, but after announcing the atom \<^term>\<open>False\<close>, true only at \<open>Two_a\<close> of the frame
\<open>Two_a \<rightarrow> Two_b\<close> with a loop at \<open>Two_b\<close>, the arrow into the loop leaves \<open>Two_a\<close> without an admitted
successor, so \<open>\<box>p\<close> holds vacuously while \<open>\<diamond>p\<close> fails.\<close>

theorem D_not_preserved_by_announcement:
  "(\<forall>(W::'w Universe) \<rho> \<nu> w. SerialOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p dInstance)
   \<and> \<not> evalAP arrowLoop (\<lambda>b x. b = False \<and> onlyA2 x)
         ([False\<^sup>a\<^sup>p]\<^sup>a\<^sup>p(embed dInstance)) fullUniverse Two_a"
proof
  have d: "\<turnstile>\<^sup>p\<^bsub>KDP\<^esub> (dInstance :: bool PMLP)" by (rule ax) (simp add: KDP_def SchemaD_intro)
  show "\<forall>(W::'w Universe) \<rho> \<nu> w. SerialOn W \<rho> \<longrightarrow> W w \<longrightarrow> \<langle>W,\<rho>,\<nu>\<rangle>,w \<Turnstile>\<^sup>d\<^sup>p dInstance"
    using KD_valid[OF d, unfolded ValidOnFrames_def] by blast
next
  show "\<not> evalAP arrowLoop (\<lambda>b x. b = False \<and> onlyA2 x)
          ([False\<^sup>a\<^sup>p]\<^sup>a\<^sup>p(embed dInstance)) fullUniverse Two_a"
    by (simp add: DiaP_def Two_forall_iff onlyA2_def)
qed

subsection\<open>Predicates on worlds admit no compositional announcement operator\<close>

text\<open>For PML the minimal shallow embedding sends a formula to a predicate on worlds, for a fixed
relation and valuation, and has no universe to restrict. What is minimal depends on the language:
an announcement restricts the universe, so the formulas of a compositional embedding of it must
depend on more than a world, on the universe or, as \<open>toRelAP\<close> below shows, on the relation. This
is stated here as what is actually provable: \<^emph>\<open>no\<close> binary operation on world predicates agrees with the
announcement for all arguments. One frame, one valuation and two formulas suffice, and the
quantifier over the operation is what makes the statement a non-expressibility result rather than
an observation about the translation we happen to have written.

Take the frame \<open>Two_a \<rightarrow> Two_b\<close> with the atom true at \<open>Two_a\<close> alone. Then \<open>\<box>p\<close> and
\<open>\<not>p\<close> have the same minimal translation, both true at \<open>Two_b\<close> and false at \<open>Two_a\<close>: at
\<open>Two_a\<close> the successor \<open>Two_b\<close> refutes \<open>p\<close>, and at \<open>Two_b\<close> there is no successor at all.
Announcing \<open>p\<close> separates them at \<open>Two_a\<close>: the announcement discards \<open>Two_b\<close>, so \<open>\<box>p\<close>
becomes vacuously true there, while \<open>\<not>p\<close> is false at \<open>Two_a\<close> whatever the universe is. An
operation fed the two equal translations would have to return both values at \<open>Two_a\<close>.

What this does \<^emph>\<open>not\<close> say is that an announcement formula has no minimal translation: by
\<open>deriv_reduce\<close> every one of them is provably equivalent to a static formula, which has one. It
is the operator that has no compositional interpretation on world predicates, not the formulas
that cannot be translated. The maximal shallow embedding takes the universe as an argument and
therefore has the operator
(\<open>annS\<close>, \<open>toMaxAP\<close>); passing the domain as an extra argument is also how the shallow
LogiKEy embedding of announcements in the sense of Benzm\"uller and Reiche proceeds.
Announcements are an example; the argument is expected to carry over to other operators that
change a component of the model which the minimal embedding keeps fixed.\<close>

theorem no_minimal_announcement_operator:
  "\<not> (\<exists>F :: Two \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> Two \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> Two \<sigma>\<^sub>m\<^sub>i\<^sub>n.
        \<forall>\<psi> \<phi> :: unit PMLP.
          (\<lambda>w. evalAP arrow (\<lambda>_. onlyA2) ([embed \<psi>]\<^sup>a\<^sup>p(embed \<phi>)) fullUniverse w)
            = F (toMin arrow (\<lambda>_. onlyA2) \<psi>) (toMin arrow (\<lambda>_. onlyA2) \<phi>))"
proof
  let ?\<nu> = "(\<lambda>_. onlyA2) :: (unit, Two) Valuation"
  let ?p = "()\<^sup>d\<^sup>p :: unit PMLP"
  assume "\<exists>F :: Two \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> Two \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> Two \<sigma>\<^sub>m\<^sub>i\<^sub>n.
            \<forall>\<psi> \<phi> :: unit PMLP.
              (\<lambda>w. evalAP arrow ?\<nu> ([embed \<psi>]\<^sup>a\<^sup>p(embed \<phi>)) fullUniverse w)
                = F (toMin arrow ?\<nu> \<psi>) (toMin arrow ?\<nu> \<phi>)"
  then obtain F :: "Two \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> Two \<sigma>\<^sub>m\<^sub>i\<^sub>n \<Rightarrow> Two \<sigma>\<^sub>m\<^sub>i\<^sub>n" where
    hF: "\<And>\<psi> \<phi> :: unit PMLP.
           (\<lambda>w. evalAP arrow ?\<nu> ([embed \<psi>]\<^sup>a\<^sup>p(embed \<phi>)) fullUniverse w)
             = F (toMin arrow ?\<nu> \<psi>) (toMin arrow ?\<nu> \<phi>)" by blast

  \<comment> \<open>The two formulas have the same minimal translation: both false at \<open>Two_a\<close>, both true
      at \<open>Two_b\<close>.\<close>
  have heq: "toMin arrow ?\<nu> (\<box>\<^sup>d\<^sup>p ?p) = toMin arrow ?\<nu> (\<not>\<^sup>d\<^sup>p ?p)"
  proof (rule ext)
    fix x :: Two
    show "toMin arrow ?\<nu> (\<box>\<^sup>d\<^sup>p ?p) x = toMin arrow ?\<nu> (\<not>\<^sup>d\<^sup>p ?p) x"
      by (cases x)
         (simp_all add: boxMin_def negMin_def atomMin_def arrow_def onlyA2_def Two_forall_iff)
  qed

  \<comment> \<open>The announcement separates them at \<open>Two_a\<close>.\<close>
  have hbox: "evalAP arrow ?\<nu> ([embed ?p]\<^sup>a\<^sup>p(embed (\<box>\<^sup>d\<^sup>p ?p))) fullUniverse Two_a"
    by (simp add: arrow_def onlyA2_def Two_forall_iff)
  have hneg: "\<not> evalAP arrow ?\<nu> ([embed ?p]\<^sup>a\<^sup>p(embed (\<not>\<^sup>d\<^sup>p ?p))) fullUniverse Two_a"
    by (simp add: onlyA2_def)

  \<comment> \<open>An operation fed the two equal translations returns one predicate, so the two
      announcements would have the same truth set.\<close>
  have "(\<lambda>w. evalAP arrow ?\<nu> ([embed ?p]\<^sup>a\<^sup>p(embed (\<box>\<^sup>d\<^sup>p ?p))) fullUniverse w)
          = (\<lambda>w. evalAP arrow ?\<nu> ([embed ?p]\<^sup>a\<^sup>p(embed (\<not>\<^sup>d\<^sup>p ?p))) fullUniverse w)"
    by (simp only: hF heq)
  from fun_cong[OF this, of Two_a] hbox hneg show False by simp
qed

subsection\<open>Relation-dependent formulas admit a compositional announcement operator\<close>

text\<open>Predicates on worlds do not suffice, but the universe is not the only remedy. If a formula may
depend on the relation, an announcement can be read as removing the edges into the worlds at which
the announced formula is false. \<open>toRelAP\<close> interprets every connective, the announcement included,
by an operation on the interpretations of its arguments. The counterpart of Lean's
\<open>PML.Tests.PAL.toRel\<close>.\<close>

primrec toRelAP :: "('a, 'w) Valuation \<Rightarrow> 'a PALP \<Rightarrow> 'w Relation \<Rightarrow> 'w \<Rightarrow> bool" where
    "toRelAP \<nu> (a\<^sup>a\<^sup>p) = (\<lambda>\<rho> w. \<nu> a w)"
  | "toRelAP \<nu> (\<not>\<^sup>a\<^sup>p \<phi>) = (\<lambda>\<rho> w. \<not> toRelAP \<nu> \<phi> \<rho> w)"
  | "toRelAP \<nu> (\<phi> \<supset>\<^sup>a\<^sup>p \<psi>) = (\<lambda>\<rho> w. toRelAP \<nu> \<phi> \<rho> w \<longrightarrow> toRelAP \<nu> \<psi> \<rho> w)"
  | "toRelAP \<nu> (\<box>\<^sup>a\<^sup>p \<phi>) = (\<lambda>\<rho> w. \<forall>v. \<rho> w v \<longrightarrow> toRelAP \<nu> \<phi> \<rho> v)"
  | "toRelAP \<nu> ([\<psi>]\<^sup>a\<^sup>p \<phi>) =
       (\<lambda>\<rho> w. toRelAP \<nu> \<psi> \<rho> w \<longrightarrow> toRelAP \<nu> \<phi> (\<lambda>x y. \<rho> x y \<and> toRelAP \<nu> \<psi> \<rho> y) w)"

text\<open>Faithfulness of \<open>toRelAP\<close>: truth relative to a universe is truth over the relation restricted
to that universe. The counterpart of Lean's \<open>PML.Tests.PAL.eval_iff_toRel\<close>.\<close>

theorem eval_iff_toRel:
  "evalAP \<rho> \<nu> \<phi> W w \<longleftrightarrow> toRelAP \<nu> \<phi> (\<lambda>x y. \<rho> x y \<and> W y) w"
proof (induct \<phi> arbitrary: W w)
  case (AnnAP \<psi> \<phi>)
  have hR: "(\<lambda>x y. \<rho> x y \<and> (W y \<and> evalAP \<rho> \<nu> \<psi> W y)) =
            (\<lambda>x y. (\<rho> x y \<and> W y) \<and> toRelAP \<nu> \<psi> (\<lambda>x y. \<rho> x y \<and> W y) y)"
    using AnnAP.hyps(1) by blast
  show ?case using AnnAP.hyps hR by (simp del: evalAP.simps add: evalAP.simps(5))
qed auto

text\<open>On the full universe, truth of every formula with announcements is the relation-dependent
interpretation. The counterpart of Lean's \<open>PML.Tests.PAL.eval_full_iff_toRel\<close>.\<close>

theorem eval_full_iff_toRel: "evalAP \<rho> \<nu> \<phi> fullUniverse w \<longleftrightarrow> toRelAP \<nu> \<phi> \<rho> w"
  using eval_iff_toRel[of \<rho> \<nu> \<phi> fullUniverse w] by (simp add: fullUniverse_def)

end
