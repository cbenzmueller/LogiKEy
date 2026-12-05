(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>The two compositional translations\label{sec:poly_translations}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Translations.lean\<close>.

Both translations are defined by primitive recursion on the deeply embedded formula and are
compositional: every object-level connective is mapped to the corresponding shallow one. The
translation \<open>toMax\<close> into the maximal shallow embedding needs no parameters; the translation
\<open>toMin\<close> into the minimal one takes the accessibility relation and the valuation as explicit
parameters, which plays the same role as declaring them as HOL constants in
\<open>PMLinHOL_shallow_minimal\<close>.

The names are those of the Lean module, \<open>PML.Translation.toMax\<close> and \<open>PML.Translation.toMin\<close>.
\<open>toMax\<close> also gets a notation in the style of the entry's \<open>\<lparr>_\<rparr>\<close>, namely \<open>\<lparr>_\<rparr>\<^sup>p\<close>; \<open>toMin\<close> is
written in plain application because of its two parameters, exactly as in Lean. In Lean the world
type is an explicit argument of \<open>toMax\<close>; here it is determined by the result type.\<close>

theory PMLinHOL_poly_translations
  imports PMLinHOL_poly_deep PMLinHOL_poly_shallow
begin

subsection\<open>Deep to maximal shallow\<close>

text\<open>Compositional translation from deep syntax to the maximal shallow embedding; the
counterpart of \<open>PML.Translation.toMax\<close>.\<close>

primrec toMax :: "'a PMLP \<Rightarrow> ('a, 'w) \<sigma>\<^sub>m\<^sub>a\<^sub>x" ("\<lparr>_\<rparr>\<^sup>p") where
    "\<lparr>a\<^sup>d\<^sup>p\<rparr>\<^sup>p = a\<^sup>s\<^sup>p"
  | "\<lparr>\<not>\<^sup>d\<^sup>p \<phi>\<rparr>\<^sup>p = \<not>\<^sup>s\<^sup>p \<lparr>\<phi>\<rparr>\<^sup>p"
  | "\<lparr>\<phi> \<supset>\<^sup>d\<^sup>p \<psi>\<rparr>\<^sup>p = \<lparr>\<phi>\<rparr>\<^sup>p \<supset>\<^sup>s\<^sup>p \<lparr>\<psi>\<rparr>\<^sup>p"
  | "\<lparr>\<box>\<^sup>d\<^sup>p \<phi>\<rparr>\<^sup>p = \<box>\<^sup>s\<^sup>p \<lparr>\<phi>\<rparr>\<^sup>p"

text\<open>The translation commutes with the derived connectives.\<close>

subsection\<open>Deep to minimal shallow\<close>

text\<open>Compositional translation from deep syntax to the minimal shallow embedding, with the
accessibility relation and the valuation as explicit parameters; the counterpart of
\<open>PML.Translation.toMin\<close>.\<close>

primrec toMin :: "'w Relation \<Rightarrow> ('a, 'w) Valuation \<Rightarrow> 'a PMLP \<Rightarrow> 'w \<sigma>\<^sub>m\<^sub>i\<^sub>n" where
    "toMin \<rho> \<nu> (a\<^sup>d\<^sup>p) = atomMin \<nu> a"
  | "toMin \<rho> \<nu> (\<not>\<^sup>d\<^sup>p \<phi>) = \<not>\<^sup>m\<^sup>p (toMin \<rho> \<nu> \<phi>)"
  | "toMin \<rho> \<nu> (\<phi> \<supset>\<^sup>d\<^sup>p \<psi>) = toMin \<rho> \<nu> \<phi> \<supset>\<^sup>m\<^sup>p toMin \<rho> \<nu> \<psi>"
  | "toMin \<rho> \<nu> (\<box>\<^sup>d\<^sup>p \<phi>) = boxMin \<rho> (toMin \<rho> \<nu> \<phi>)"

text\<open>The translation commutes with the derived connectives.\<close>

end
