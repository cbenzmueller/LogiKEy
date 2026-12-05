(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Tests: the cut-free tableau calculus\label{sec:poly_tableau_tests}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Tableau.lean\<close>. Closed tableaux
are stated for small formulas, obtained from Hilbert derivations through
\<open>tab_iff_hilbert_K\<close> and \<open>tab_iff_hilbert_KT\<close> (the Lean module builds the first four by hand,
rule by rule), and refuted through the separation results of the
Hilbert calculi: T has no closed tableau without the rule T, and 4 has none even with it.

\<^bold>\<open>The two separation results come from below.\<close> The Lean module imports \<open>T_not_in_K\<close> and
\<open>Four_not_in_KT\<close> from \<open>PML/Tests/Calculus.lean\<close>, together with the finite frames of
\<open>PML/Tests/Countermodels.lean\<close>, and this theory does the same: it imports
\<open>PMLinHOL_poly_calculi_tests\<close>, the counterpart of the former, which in turn imports
\<open>PMLinHOL_poly_countermodels\<close>, the counterpart of the latter. The two facts are \<open>T_not_in_KP\<close> and
\<open>Four_not_in_KTP\<close> there, with the suffix \<open>P\<close> of \<open>PMLinHOL_poly_calculi\<close>. The frame used here keeps
Lean's name \<open>arrow\<close>, which clashes with nothing. Lean's world
types \<open>Two\<close> and \<open>Three\<close> are the \<^theory_text>\<open>datatype\<close>s of the shared theory, whose constructors are the
flattened \<open>Two_a\<close>, \<open>Two_b\<close>, \<open>Three_a\<close>, \<open>Three_b\<close> and \<open>Three_c\<close>, since Isabelle has no nested
namespaces for datatype constructors.

Every other name is Lean's verbatim --- \<open>p\<close>, \<open>closed_imp_self\<close>, \<open>closed_box_imp_self\<close>,
\<open>closed_box_imp\<close>, \<open>closed_T\<close>, \<open>closed_K_axiom\<close>, \<open>not_closed_T\<close> and \<open>not_closed_Four_KT\<close> ---
except that the final anonymous Lean \<^verbatim>\<open>example\<close> for cut is named
\<open>closed_imp_self_by_cut\<close> here, Isabelle having no anonymous theorems.

Every countermodel below is a proved theorem.\<close>

theory PMLinHOL_poly_tableau_tests
  imports PMLinHOL_poly_tableau PMLinHOL_poly_calculi_tests
begin

subsection\<open>Closed tableaux for small formulas\<close>

text\<open>Lean builds the four tableaux of this subsection by hand. Here each is obtained from the
Hilbert calculus through \<open>tab_iff_hilbert_K\<close> or \<open>tab_iff_hilbert_KT\<close>; the remarks before the
theorems describe the tableau that Lean builds.\<close>

text\<open>The separation results \<open>T_not_in_KP\<close> and \<open>Four_not_in_KTP\<close> that the
refutations below consume, the single atom \<open>p\<close> and the finite frames they are proved on all come
from \<open>PMLinHOL_poly_calculi_tests\<close> and, through it, from \<open>PMLinHOL_poly_countermodels\<close>; see the
header.\<close>

text\<open>\<open>p \<supset> p\<close> has a closed tableau: the rule for \<open>\<not>(\<phi> \<supset> \<psi>)\<close> puts \<open>p\<close> and \<open>\<not>p\<close> on the
branch.\<close>

theorem closed_imp_self: "Closed False False [\<not>\<^sup>d\<^sup>p (p \<supset>\<^sup>d\<^sup>p p)]"
  by (simp add: imp_self tab_iff_hilbert_K)

text\<open>\<open>\<box>p \<supset> \<box>p\<close> has a closed tableau without any modal rule.\<close>

theorem closed_box_imp_self: "Closed False False [\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p)]"
  by (simp add: imp_self tab_iff_hilbert_K)

text\<open>\<open>\<box>(p \<supset> p)\<close> closes by the modal rule, which moves \<open>\<not>(p \<supset> p)\<close> to a new branch.\<close>

theorem closed_box_imp: "Closed False False [\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (p \<supset>\<^sup>d\<^sup>p p))]"
  using closed_imp_self nec tab_iff_hilbert_K by blast

text\<open>T closes with the rule T.\<close>

theorem closed_T: "Closed True False [\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)]"
  by (metis DerivP.simps KTP_def SchemaT_intro tab_iff_hilbert_KT)

subsection\<open>Closed tableaux obtained from Hilbert derivations\<close>

text\<open>The K axiom has a closed tableau, obtained from its Hilbert derivation through the
equivalence of the two calculi.\<close>

theorem closed_K_axiom:
  "Closed False False [\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p (p \<supset>\<^sup>d\<^sup>p q) \<supset>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p q))]"
  using k tab_iff_hilbert_K by blast

subsection\<open>Formulas without a closed tableau\<close>

text\<open>Without the rule T, T has no closed tableau: a closed tableau would give a Hilbert
derivation in K, which the arrow frame refutes.\<close>

theorem not_closed_T: "\<not> Closed False False [\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p)]"
  using T_not_in_KP tab_iff_hilbert_K by blast

text\<open>With the rule T, 4 still has no closed tableau.\<close>

theorem not_closed_Four_KT: "\<not> Closed True False [\<not>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p))]"
  using Four_not_in_KTP tab_iff_hilbert_KT by blast

subsection\<open>Cut, admissibly\<close>

text\<open>Cut is admissible: the two premises of a cut on \<open>p\<close> close, hence so does the conclusion,
although the calculus has no cut rule. The counterpart of the final Lean \<^verbatim>\<open>example\<close>.\<close>

theorem closed_imp_self_by_cut: "Closed False False [\<not>\<^sup>d\<^sup>p (p \<supset>\<^sup>d\<^sup>p p)]"
  using closed_imp_self by auto

end
