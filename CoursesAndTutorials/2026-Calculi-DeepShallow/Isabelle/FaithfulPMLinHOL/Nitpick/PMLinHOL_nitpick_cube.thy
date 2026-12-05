(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>Countermodels found by Nitpick\label{sec:nitpick_cube}\<close>

text\<open>This theory has no Lean counterpart: it records what the model finder \<open>nitpick\<close> does for the
order of the modal cube, \<open>cube_order\<close> of \<open>PMLinHOL_poly_cube_tests\<close>. The 44 non-derivability
theorems that \<open>sig_complete\<close> collects are proved there from countermodels written down by hand.
Here each of the 44 semantic statements behind them -- the instance at \<open>p\<close> of a schema outside
the signature of a logic, on the frames of that logic -- is given to \<open>nitpick\<close> with no further
information. Every call carries \<open>expect = genuine\<close>, so the session fails unless \<open>nitpick\<close> finds a
genuine countermodel; \<open>card 'w = 1-3\<close> lets it try one, two and three worlds in turn. The whole
theory checks in a few seconds.

The last subsection shows the enumeration of countermodels: with \<open>card\<close> fixing the number of
worlds and \<open>max_genuine\<close> bounding the number of models, \<open>nitpick\<close> lists the countermodels of a
given size. The session is kept apart from \<open>FaithfulPMLinHOL_Calculi\<close> because \<open>nitpick\<close> calls
an external solver.\<close>

theory PMLinHOL_nitpick_cube
  imports FaithfulPMLinHOL_Calculi.PMLinHOL_poly_cube_tests
begin

subsection\<open>The 44 countermodels of the cube\<close>

text\<open>D is not valid on the frames of K.\<close>
lemma "True \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of K.\<close>
lemma "True \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of K.\<close>
lemma "True \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of K.\<close>
lemma "True \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of K.\<close>
lemma "True \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KD.\<close>
lemma "Serial \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of KD.\<close>
lemma "Serial \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of KD.\<close>
lemma "Serial \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of KD.\<close>
lemma "Serial \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of KT.\<close>
lemma "Reflexive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of KT.\<close>
lemma "Reflexive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of KT.\<close>
lemma "Reflexive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>D is not valid on the frames of KB.\<close>
lemma "Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KB.\<close>
lemma "Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of KB.\<close>
lemma "Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of KB.\<close>
lemma "Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>D is not valid on the frames of K4.\<close>
lemma "Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of K4.\<close>
lemma "Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of K4.\<close>
lemma "Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of K4.\<close>
lemma "Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>D is not valid on the frames of K5.\<close>
lemma "Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of K5.\<close>
lemma "Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of K5.\<close>
lemma "Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of K5.\<close>
lemma "Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KDB.\<close>
lemma "Serial \<rho> \<and> Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of KDB.\<close>
lemma "Serial \<rho> \<and> Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of KDB.\<close>
lemma "Serial \<rho> \<and> Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KD4.\<close>
lemma "Serial \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of KD4.\<close>
lemma "Serial \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of KD4.\<close>
lemma "Serial \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KD5.\<close>
lemma "Serial \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of KD5.\<close>
lemma "Serial \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of KD5.\<close>
lemma "Serial \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>D is not valid on the frames of K45.\<close>
lemma "Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of K45.\<close>
lemma "Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of K45.\<close>
lemma "Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Four is not valid on the frames of KTB.\<close>
lemma "Reflexive \<rho> \<and> Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<box>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of KTB.\<close>
lemma "Reflexive \<rho> \<and> Symmetric \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>D is not valid on the frames of KB4.\<close>
lemma "Symmetric \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<diamond>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KB4.\<close>
lemma "Symmetric \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of S4.\<close>
lemma "Reflexive \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>Five is not valid on the frames of S4.\<close>
lemma "Reflexive \<rho> \<and> Transitive \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p) \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>T is not valid on the frames of KD45.\<close>
lemma "Serial \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

text\<open>B is not valid on the frames of KD45.\<close>
lemma "Serial \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow> \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p (\<diamond>\<^sup>d\<^sup>p p)"
  nitpick [expect = genuine, card 'w = 1-3, timeout = 30] oops

subsection\<open>Enumerating countermodels\<close>

text\<open>T is not valid on the frames of KD45. There are 27 countermodels with three worlds, in five
isomorphism classes. On the minimal shallow embedding, \<open>nitpick\<close> lists one model of each class,
together with repetitions that differ only in the Skolem function of seriality. On the deep
embedding the same search is of little use: every interpretation of the recursive truth function
\<open>evalP\<close> on the subformulas counts as a separate model, so that the bound \<open>max_genuine\<close> is reached
by repetitions of the same frame and valuation: with two worlds, the first 50 models that
\<open>nitpick\<close> reports below are the two countermodels, each repeated.\<close>

lemma "Serial \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow>
    HoldsMin (w::'w) (impMin (boxMin \<rho> (atomMin \<nu> ())) (atomMin \<nu> ()))"
  nitpick [expect = genuine, card 'w = 3, max_genuine = 10, timeout = 60] oops

lemma "Serial \<rho> \<and> Transitive \<rho> \<and> Euclidean \<rho> \<Longrightarrow>
    \<langle>fullUniverse, \<rho>, \<nu>\<rangle>, (w::'w) \<Turnstile>\<^sup>d\<^sup>p \<box>\<^sup>d\<^sup>p p \<supset>\<^sup>d\<^sup>p p"
  nitpick [expect = genuine, card 'w = 2, max_genuine = 50, timeout = 60] oops

end
