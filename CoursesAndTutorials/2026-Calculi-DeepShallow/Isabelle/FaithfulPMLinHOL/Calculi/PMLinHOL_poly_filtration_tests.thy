(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: subformulas, filtration and the finite model
  property\label{sec:poly_filtration_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Filtration.lean\<close>.

The subformula and sublist machinery of \<open>PMLinHOL_poly_subformulas\<close> is evaluated on small inputs,
an infinite model is filtered into a model with at most \<open>2 ^ n\<close> worlds, \<open>n\<close> the number of distinct
subformulas, and the non-derivability results of \<open>PMLinHOL_poly_calculi_tests\<close> are turned into
finite countermodels of bounded size with the frame property of the logic. The atom type is
\<open>unit\<close> and the single atom is \<open>p\<close>, as in Lean; the atom comes from
\<open>PMLinHOL_poly_countermodels\<close>, which holds the declarations that Lean shares between its test
modules, and the non-derivability results from \<open>PMLinHOL_poly_calculi_tests\<close>, the counterpart of
the \<open>PML.Tests.Calculus\<close> that the Lean module imports.

\<^bold>\<open>The infinite carrier and the numbers.\<close> Lean filters the successor relation on \<open>Nat\<close>, and so
does this theory: the carrier is \<open>nat\<close> and the relation is \<open>succP\<close>, \<open>n\<close> seeing \<open>n + 1\<close>. Lean's
test says that \<open>powerList [1, 2, 3]\<close> has \<open>8\<close> members and that the filtered successor model has at
most \<open>2 ^ 4 = 16\<close> worlds; here the two assertions are \<open>length (powerList [1, 2, 3]) = 8\<close> and
\<open>length L \<le> 16\<close>, with the same numerals. The \<open>16\<close> is obtained by evaluating
\<open>2 ^ length (subformulasP (\<box>p \<supset> \<box>\<box>p))\<close>, so the test does assert the number \<open>16\<close> and not merely
the generic bound.

\<^bold>\<open>Names.\<close> Lean's, with \<open>P\<close> on \<open>succP\<close>, whose Lean name \<open>succ\<close> is too close to the \<open>Suc\<close> of the
Isabelle/HOL library to use unsuffixed. \<open>subformulas_Four\<close>, \<open>subClosed_example\<close>, \<open>succ_serial\<close>,
\<open>succ_filtered\<close>, \<open>succ_filtration_preserves\<close> and \<open>T_on_finite_reflexive\<close> are Lean's names;
Lean's \<^theory_text>\<open>example\<close>s are unnamed \<^theory_text>\<open>lemma\<close>s here.

Nothing in this theory uses the set library, finiteness, cardinality or the powerset, and no
countermodel is left to a model finder. The theory imports nothing from the AFP entry.\<close>

theory PMLinHOL_poly_filtration_tests
  imports PMLinHOL_poly_finite_model_property PMLinHOL_poly_calculi_tests
begin

subsection\<open>Subformulas and sublists\<close>

text\<open>The subformula list has no repetitions: \<open>p \<supset> \<box>p\<close> has three subformulas, not four.\<close>

lemma "subformulasP (p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p) = [p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p, \<box>\<^sup>d\<^sup>p p, p]"
  by (simp add: insertNew_def)

text\<open>\<open>\<box>p \<supset> \<box>\<box>p\<close> has four distinct subformulas, where the list with repetitions would have
six.\<close>

theorem subformulas_Four:
  "subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))
     = [\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p), \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p), \<box>\<^sup>d\<^sup>p p, p]"
  by (simp add: insertNew_def)

lemma "Nodup (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)))"
  by (rule nodup_subformulas)

text\<open>\<open>powerList\<close> of a three-element list has eight members.\<close>

lemma "length (powerList [1, 2, 3::nat]) = 8"
  by simp

text\<open>Every filter of a list is one of its sublists.\<close>

lemma "MemL (filter (\<lambda>x. x \<noteq> 2) [1, 2, 3::nat]) (powerList [1, 2, 3::nat])"
  by (rule filter_mem_powerList)

text\<open>The subformulas of \<open>\<box>p \<supset> \<box>\<box>p\<close> are closed under subformulas.\<close>

theorem subClosed_example: "SubClosedP (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)))"
  by (rule subClosed_subformulasP)

subsection\<open>Filtering an infinite model\<close>

text\<open>The successor relation on \<open>nat\<close>, an infinite, irreflexive, serial frame; the counterpart of
\<open>succ\<close>.\<close>

definition succP :: "nat Relation" where "succP n m \<equiv> m = n + 1"

text\<open>The successor relation is serial on the full universe of \<open>nat\<close>.\<close>

theorem succ_serial: "SerialOn (fullUniverse :: nat Universe) succP"
  by (simp add: SerialOn_def succP_def)

text\<open>Filtered through the four distinct subformulas of \<open>\<box>p \<supset> \<box>\<box>p\<close>, the successor model has at
most \<open>2 ^ 4 = 16\<close> worlds, and the smallest filtration of it is serial on the filtered universe.
The \<open>16\<close> is the evaluated bound of \<open>fworld_finite\<close>.\<close>

theorem succ_filtered:
  fixes \<nu> :: "(unit, nat) Valuation"
  shows "(\<exists>L. (\<forall>T. FWorldP fullUniverse succP \<nu>
                     (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))) T \<longrightarrow> MemL T L)
             \<and> length L \<le> 16)
         \<and> SerialOn (FWorldP fullUniverse succP \<nu>
                       (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))))
             (smallestP fullUniverse succP \<nu>
                (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))))"
proof
  obtain L where L: "\<forall>T. FWorldP fullUniverse succP \<nu>
                           (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))) T \<longrightarrow> MemL T L"
    and Lb: "length L \<le> 2 ^ length (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)))"
    using fworld_finite[of "fullUniverse :: nat Universe" succP \<nu>
            "subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"]
    by blast
  have "length L \<le> 16" using Lb[unfolded subformulas_Four] by simp
  then show "\<exists>L. (\<forall>T. FWorldP fullUniverse succP \<nu>
                        (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))) T \<longrightarrow> MemL T L)
                 \<and> length L \<le> 16"
    using L by blast
next
  show "SerialOn (FWorldP fullUniverse succP \<nu>
                    (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))))
          (smallestP fullUniverse succP \<nu>
             (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))))"
    by (rule smallest_serial[OF succ_serial])
qed

text\<open>Truth of the subformulas is preserved by the smallest filtration.\<close>

theorem succ_filtration_preserves:
  fixes \<nu> :: "(unit, nat) Valuation" and n :: nat
  shows "(\<langle>FWorldP fullUniverse succP \<nu> (subformulasP (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))),
            smallestP fullUniverse succP \<nu> (subformulasP (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))), fVP\<rangle>,
          theoryP fullUniverse succP \<nu> (subformulasP (\<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))) n
            \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))
         = (\<langle>fullUniverse,succP,\<nu>\<rangle>,n \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  by (meson SubClosedP_box filtration_lemma fullUniverse_apply isFiltration_smallest
      mem_subformulasP_self subClosed_subformulasP)

subsection\<open>Finite countermodels from non-derivability\<close>

text\<open>4 fails in a finite reflexive model with at most \<open>2 ^ 4\<close> worlds.\<close>

lemma "FiniteCountermodelP (\<lambda>(W::(unit FormulaSetP) Universe) \<rho>. Reflexive \<rho>)
         (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))"
  by (rule KT_fmp[OF Four_not_in_KTP])

text\<open>T fails in a finite transitive model.\<close>

lemma "FiniteCountermodelP (\<lambda>(W::(unit FormulaSetP) Universe) \<rho>. Transitive \<rho>)
         (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  by (rule K4_fmp[OF T_not_in_K4P])

text\<open>B fails in a finite reflexive transitive model.\<close>

lemma "FiniteCountermodelP
         (\<lambda>(W::(unit FormulaSetP) Universe) \<rho>. Reflexive \<rho> \<and> Transitive \<rho>)
         (p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p))"
  by (rule S4_fmp[OF B_not_in_S4P])

text\<open>Theorems hold on every finite frame of the class, by \<open>KT_iff_finite\<close>.\<close>

theorem T_on_finite_reflexive:
  "ValidOnFiniteP (\<lambda>(W::(unit FormulaSetP) Universe) \<rho>. Reflexive \<rho>)
     (2 ^ length (subformulasP (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p))) (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)"
  using KT_iff_finite T_in_KTP by blast

end
