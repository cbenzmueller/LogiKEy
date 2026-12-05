(* Christoph Benzmüller and Luca Pasetto, 2026 *)
section\<open>The shared countermodel suite, polymorphic in worlds and
  atoms\label{sec:poly_countermodels}\<close>

text\<open>This theory is the parallel of the Lean 4 module \<open>PML/Tests/Countermodels.lean\<close>: the finite
carriers on which every countermodel of the development lives, the finite frames and valuations
built on them, and the frame conditions those frames satisfy or fail. Lean collects this material
in one module that the test modules import; so does this theory, which the eleven test theories of
the polymorphic layer import, directly or through one another, in place of declaring it again. It
is the counterpart of \<open>PML.Tests.Countermodels\<close>.

Four declarations of \<open>PML/Tests/Calculus.lean\<close> are here as well, because Lean keeps them shared
too --- \<open>PML.Tests.Calculus\<close> defines each of them once and \<open>PML/Tests/Cube.lean\<close>,
\<open>PML/Tests/Extensions.lean\<close> and \<open>PML/Tests/Sahlqvist.lean\<close> reuse them: the valuation \<open>onlyA3\<close> of
\<open>PML.Tests.Calculus.Predicates\<close>, the single atom \<open>p\<close>, and the two proper-sublogic predicates
\<open>ProperSublogicOver\<close> and \<open>ProperSublogic\<close>. In the Isabelle chain the counterpart of
\<open>PML/Tests/Calculus.lean\<close> is \<open>PMLinHOL_poly_calculi_tests\<close>, which is a sibling of the other test
theories rather than their ancestor, so the four are declared here, where every test theory can
reach them.

\<^bold>\<open>Names.\<close> Lean's, with the namespaces \<open>Frames\<close> and \<open>Predicates\<close> flattened and the constructors
of the carriers flattened likewise, as elsewhere in the polymorphic layer: Lean's \<open>One.w\<close>,
\<open>Two.a\<close>, \<open>Two.b\<close>, \<open>Three.a\<close>\<open>\<dots>\<close>\<open>Three.c\<close> and \<open>Four.w\<close>\<open>\<dots>\<close>\<open>Four.z\<close> become \<open>One_w\<close>, \<open>Two_a\<close>,
\<open>Two_b\<close>, \<open>Three_a\<close>\<open>\<dots>\<close>\<open>Three_c\<close> and \<open>Four_w\<close>\<open>\<dots>\<close>\<open>Four_z\<close>, and the namespace members
\<open>One.forall_iff\<close>, \<open>\<dots>\<close> become \<open>One_forall_iff\<close>, \<open>\<dots>\<close>, just as \<open>Maximal.mem\<close> becomes
\<open>Maximal_mem\<close> in \<open>PMLinHOL_poly_abstract_consistency\<close>.

\<^bold>\<open>Carriers, not an opaque signature.\<close> Lean declares \<open>One\<close>, \<open>Two\<close>, \<open>Three\<close> and \<open>Four\<close> as
inductive types, and so does this theory: they are \<^theory_text>\<open>datatype\<close>s, not segments of \<open>nat\<close> and not
the opaque \<^theory_text>\<open>typedecl\<close> world type of the AFP entry. Distinctness of worlds is therefore a
theorem, which is what makes the two-world and two-atom separations of the test theories
unconditional. Quantification over a carrier is expanded by the \<open>forall_iff\<close> lemmas of Lean,
with the dual \<open>exists_iff\<close> companions that Isabelle's \<open>simp\<close> needs as rewrite rules and that Lean
discharges by \<open>exact \<langle>Two.b, trivial\<rangle>\<close> at each use.

\<^bold>\<open>Frames by equation, and the fact bundles.\<close> Lean defines each frame and each valuation by a
pattern match whose default case is \<open>False\<close>; the \<^theory_text>\<open>definition\<close>s below list the same pairs in
equational form. The defining equations are collected in the named-theorem bundles \<open>FramesP\<close> and
\<open>PredsP\<close>, and the carrier expansions in \<open>Carriers\<close>; together with the truth-definition
equations these are what the \<open>finite_model\<close> bundles of the test theories pass to \<open>simp\<close>, in place
of Lean's \<open>finite_model\<close> tactic.\<close>

theory PMLinHOL_poly_countermodels
  imports PMLinHOL_poly_calculi
begin

subsection\<open>The finite carriers\<close>

text\<open>The one-, two-, three- and four-world carriers; the counterparts of \<open>One\<close>, \<open>Two\<close>, \<open>Three\<close> and
\<open>Four\<close>.\<close>

datatype One = One_w
datatype Two = Two_a | Two_b
datatype Three = Three_a | Three_b | Three_c
datatype Four = Four_w | Four_x | Four_y | Four_z

text\<open>Quantification over the finite carriers unfolds to finite conjunctions, so that \<open>simp\<close> can
evaluate deep formulas on them; the counterparts of \<open>One.forall_iff\<close>, \<open>Two.forall_iff\<close>,
\<open>Three.forall_iff\<close> and \<open>Four.forall_iff\<close>. The dual \<open>exists\<close> forms have no Lean counterpart, where
an existential over a carrier is taken apart by \<open>rcases\<close>; they are stated here because Isabelle's
\<open>simp\<close> needs them as rewrite rules, and because the bounded diamond of \<open>PMLinHOL_poly_deep\<close> and
the existential frame conditions \<open>Serial\<close>, \<open>Confluent\<close> and \<open>Dense\<close> are proved by them.\<close>

lemma One_forall_iff: "(\<forall>x. P x) \<longleftrightarrow> P One_w"
  by (metis One.exhaust)
lemma Two_forall_iff: "(\<forall>x. P x) \<longleftrightarrow> P Two_a \<and> P Two_b"
  by (metis Two.exhaust)
lemma Three_forall_iff: "(\<forall>x. P x) \<longleftrightarrow> P Three_a \<and> P Three_b \<and> P Three_c"
  by (metis Three.exhaust)
lemma Four_forall_iff: "(\<forall>x. P x) \<longleftrightarrow> P Four_w \<and> P Four_x \<and> P Four_y \<and> P Four_z"
  by (metis Four.exhaust)

lemma One_exists_iff: "(\<exists>x. P x) \<longleftrightarrow> P One_w"
  by (metis One.exhaust)
lemma Two_exists_iff: "(\<exists>x. P x) \<longleftrightarrow> P Two_a \<or> P Two_b"
  by (metis Two.exhaust)
lemma Three_exists_iff: "(\<exists>x. P x) \<longleftrightarrow> P Three_a \<or> P Three_b \<or> P Three_c"
  by (metis Three.exhaust)
lemma Four_exists_iff: "(\<exists>x. P x) \<longleftrightarrow> P Four_w \<or> P Four_x \<or> P Four_y \<or> P Four_z"
  by (metis Four.exhaust)

named_theorems Carriers
declare One_forall_iff[Carriers] Two_forall_iff[Carriers] Three_forall_iff[Carriers]
  Four_forall_iff[Carriers] One_exists_iff[Carriers] Two_exists_iff[Carriers]
  Three_exists_iff[Carriers] Four_exists_iff[Carriers]

subsection\<open>The finite frames\<close>

text\<open>The frames of \<open>PML.Tests.Countermodels.Frames\<close>. Lean defines each of them by a pattern match
whose default case is \<open>False\<close>; the equational form below lists the same pairs.\<close>

text\<open>One reflexive world.\<close>
definition loopOne :: "One Relation" where "loopOne \<equiv> \<lambda>_ _. True"

text\<open>One isolated world.\<close>
definition emptyOne :: "One Relation" where "emptyOne \<equiv> \<lambda>_ _. False"

text\<open>A single directed edge \<open>a \<rightarrow> b\<close>.\<close>
definition arrow :: "Two Relation" where "arrow x y \<equiv> x = Two_a \<and> y = Two_b"

text\<open>A symmetric two-cycle, without reflexive edges.\<close>
definition twoCycle :: "Two Relation"
  where "twoCycle x y \<equiv> (x = Two_a \<and> y = Two_b) \<or> (x = Two_b \<and> y = Two_a)"

text\<open>The universal two-world relation.\<close>
definition universalTwo :: "Two Relation" where "universalTwo \<equiv> \<lambda>_ _. True"

text\<open>Reflexive symmetric path \<open>a \<midarrow> b \<midarrow> c\<close>, without the edge \<open>a \<midarrow> c\<close>.\<close>
definition path :: "Three Relation"
  where "path x y \<equiv> x = y \<or> (x = Three_a \<and> y = Three_b) \<or> (x = Three_b \<and> y = Three_a)
                          \<or> (x = Three_b \<and> y = Three_c) \<or> (x = Three_c \<and> y = Three_b)"

text\<open>Reflexive symmetric fork, with centre \<open>a\<close> and leaves \<open>b\<close> and \<open>c\<close>.\<close>
definition star :: "Three Relation"
  where "star x y \<equiv> x = y \<or> (x = Three_a \<and> y = Three_b) \<or> (x = Three_b \<and> y = Three_a)
                          \<or> (x = Three_a \<and> y = Three_c) \<or> (x = Three_c \<and> y = Three_a)"

text\<open>Reflexive transitive fork: \<open>a\<close> sees both terminal leaves.\<close>
definition preorderFork :: "Three Relation"
  where "preorderFork x y \<equiv> x = y \<or> (x = Three_a \<and> y = Three_b) \<or> (x = Three_a \<and> y = Three_c)"

text\<open>Reflexive directed chain \<open>a \<rightarrow> b \<rightarrow> c\<close> with the transitive edge omitted.\<close>
definition nonTransitiveChain :: "Three Relation"
  where "nonTransitiveChain x y \<equiv> x = y \<or> (x = Three_a \<and> y = Three_b)
                                        \<or> (x = Three_b \<and> y = Three_c)"

named_theorems FramesP
declare loopOne_def[FramesP] emptyOne_def[FramesP] arrow_def[FramesP] twoCycle_def[FramesP]
  universalTwo_def[FramesP] path_def[FramesP] star_def[FramesP] preorderFork_def[FramesP]
  nonTransitiveChain_def[FramesP]

subsection\<open>The frame conditions of the finite frames\<close>

text\<open>The counterparts of \<open>Frames.loopOne_reflexive\<close>, \<open>Frames.emptyOne_symmetric\<close>,
\<open>Frames.emptyOne_transitive\<close>, \<open>Frames.arrow_transitive\<close>, \<open>Frames.twoCycle_symmetric\<close>,
\<open>Frames.path_reflexive\<close>, \<open>Frames.path_symmetric\<close>, \<open>Frames.star_reflexive\<close>,
\<open>Frames.star_symmetric\<close>, \<open>Frames.preorderFork_reflexive\<close>,
\<open>Frames.preorderFork_transitive\<close> and \<open>Frames.nonTransitiveChain_reflexive\<close>, together with
\<open>loopOne_transitive\<close>, which Lean states in \<open>PML/Tests/GL.lean\<close>. The symmetry of \<open>loopOne\<close> and
the three conditions of \<open>universalTwo\<close> have no Lean counterpart of their own: Lean discharges
them inline by \<open>fun _ _ _ => trivial\<close> and the like.

The conditions that need a frame-condition predicate declared further up the chain stay with the
test theory that uses them, as they do in Lean: \<open>emptyOne_euclidean\<close> and \<open>twoCycle_serial\<close> in
\<open>PMLinHOL_poly_cube_tests\<close>, \<open>preorderFork_not_confluent\<close>, \<open>twoCycle_functional\<close> and
\<open>universalTwo_not_functional\<close> in \<open>PMLinHOL_poly_extensions_tests\<close>, and \<open>arrow_not_dense\<close>,
\<open>universalTwo_equivalence\<close> and \<open>universalTwo_not_trivial\<close> in
\<open>PMLinHOL_poly_sahlqvist_tests\<close>.\<close>

lemma loopOne_reflexive: "Reflexive loopOne" by (simp add: Reflexive_def loopOne_def)
lemma loopOne_symmetric: "Symmetric loopOne" by (simp add: Symmetric_def loopOne_def)
lemma loopOne_transitive: "Transitive loopOne" by (simp add: Transitive_def loopOne_def)

lemma emptyOne_symmetric: "Symmetric emptyOne" by (simp add: Symmetric_def emptyOne_def)
lemma emptyOne_transitive: "Transitive emptyOne" by (simp add: Transitive_def emptyOne_def)

lemma arrow_transitive: "Transitive arrow" by (auto simp: Transitive_def arrow_def)

lemma twoCycle_symmetric: "Symmetric twoCycle" by (auto simp: Symmetric_def twoCycle_def)

lemma path_reflexive: "Reflexive path" by (simp add: Reflexive_def path_def)
lemma path_symmetric: "Symmetric path" by (auto simp: Symmetric_def path_def)

lemma star_reflexive: "Reflexive star" by (simp add: Reflexive_def star_def)
lemma star_symmetric: "Symmetric star" by (auto simp: Symmetric_def star_def)

lemma preorderFork_reflexive: "Reflexive preorderFork"
  by (simp add: Reflexive_def preorderFork_def)
lemma preorderFork_transitive: "Transitive preorderFork"
  by (auto simp: Transitive_def preorderFork_def)

lemma nonTransitiveChain_reflexive: "Reflexive nonTransitiveChain"
  by (simp add: Reflexive_def nonTransitiveChain_def)

text\<open>The three frames that are deliberately not transitive; the counterparts of
\<open>Frames.path_not_transitive\<close>, \<open>Frames.star_not_transitive\<close> and
\<open>Frames.nonTransitiveChain_not_transitive\<close>.\<close>

lemma path_not_transitive: "\<not> Transitive path"
  by (simp add: Transitive_def path_def Three_forall_iff)

lemma star_not_transitive: "\<not> Transitive star"
  by (simp add: Transitive_def star_def Three_forall_iff)

lemma nonTransitiveChain_not_transitive: "\<not> Transitive nonTransitiveChain"
  by (simp add: Transitive_def nonTransitiveChain_def Three_forall_iff)

subsection\<open>The finite valuations\<close>

text\<open>The world predicates of \<open>PML.Tests.Countermodels.Predicates\<close>, together with \<open>onlyA3\<close> of
\<open>PML.Tests.Calculus.Predicates\<close>, which Lean also keeps shared. A valuation of the one-atom type
\<open>unit\<close> is \<open>\<lambda>_. \<pi>\<close> for one of these predicates \<open>\<pi>\<close>.\<close>

definition falseOne :: "One \<Rightarrow> bool" where "falseOne \<equiv> \<lambda>_. False"
definition onlyA2 :: "Two \<Rightarrow> bool" where "onlyA2 x \<equiv> x = Two_a"
definition onlyB2 :: "Two \<Rightarrow> bool" where "onlyB2 x \<equiv> x = Two_b"
definition onlyA3 :: "Three \<Rightarrow> bool" where "onlyA3 x \<equiv> x = Three_a"
definition onlyB3 :: "Three \<Rightarrow> bool" where "onlyB3 x \<equiv> x = Three_b"
definition onlyC3 :: "Three \<Rightarrow> bool" where "onlyC3 x \<equiv> x = Three_c"
definition aAndB3 :: "Three \<Rightarrow> bool" where "aAndB3 x \<equiv> x = Three_a \<or> x = Three_b"
definition nowhere3 :: "Three \<Rightarrow> bool" where "nowhere3 \<equiv> \<lambda>_. False"

named_theorems PredsP
declare falseOne_def[PredsP] onlyA2_def[PredsP] onlyB2_def[PredsP] onlyA3_def[PredsP]
  onlyB3_def[PredsP] onlyC3_def[PredsP] aAndB3_def[PredsP] nowhere3_def[PredsP]

subsection\<open>The single atom and the proper sublogics\<close>

text\<open>The single atom of the separation tests, over the one-element atom type; the counterpart of
\<open>PML.Tests.Calculus.p\<close>; Lean redeclares it, as an \<open>abbrev\<close>, in each test module that uses it.\<close>

abbreviation p :: "unit PMLP" where "p \<equiv> ()\<^sup>d\<^sup>p"

text\<open>\<open>Ax\<^sub>1\<close> is a proper sublogic of \<open>Ax\<^sub>2\<close>: every theorem of the first is a theorem of the second,
and some theorem of the second is not a theorem of the first. The counterparts of
\<open>ProperSublogicOver\<close> and \<open>ProperSublogic\<close>; Lean's explicit atom-type argument of the first has no
counterpart, since the atom type already occurs in the type of a schema.\<close>

definition ProperSublogicOver :: "'a Schema \<Rightarrow> 'a Schema \<Rightarrow> bool"
  where "ProperSublogicOver Ax\<^sub>1 Ax\<^sub>2 \<equiv>
           (\<forall>\<phi>. (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> \<phi>) \<longrightarrow> (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<phi>))
             \<and> (\<exists>\<phi>::'a PMLP. (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<phi>) \<and> \<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> \<phi>))"

text\<open>Proper sublogic over a single atom.\<close>
definition ProperSublogic :: "unit Schema \<Rightarrow> unit Schema \<Rightarrow> bool"
  where "ProperSublogic Ax\<^sub>1 Ax\<^sub>2 \<equiv> ProperSublogicOver Ax\<^sub>1 Ax\<^sub>2"

text\<open>The three introduction rules, which have no Lean counterpart: Lean builds the pair by hand at
each use. \<open>ProperSublogicOverI\<close> takes the inclusion as a preservation of derivability and
\<open>ProperSublogicOverI_of_sub\<close> takes it as an inclusion of the schemata, which is the form in which
\<open>PMLinHOL_poly_calculi\<close> states the inclusions of the cube; \<open>ProperSublogicI\<close> is the first of the
two at the atom type \<open>unit\<close>, over which the fifteen logics are separated.

The \<open>\<chi> :: 'a PMLP\<close> and \<open>\<chi> :: unit PMLP\<close> annotations of the uses below are there because an Isar
\<^theory_text>\<open>show\<close> elaborates its statement before matching it against the pending goal, so without them the
first premise would be offered to the proof at an arbitrary atom type.\<close>

lemma ProperSublogicOverI: assumes sub: "\<And>\<chi>. \<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<chi>" and yes: "\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<phi>" and
    no: "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> (\<phi> :: 'a PMLP))" shows "ProperSublogicOver (Ax\<^sub>1 :: 'a Schema) Ax\<^sub>2"
  unfolding ProperSublogicOver_def using assms by blast

lemma ProperSublogicOverI_of_sub: assumes "\<forall>\<chi>. Ax\<^sub>1 \<chi> \<longrightarrow> Ax\<^sub>2 \<chi>" and "\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<phi>" and "\<not> \<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub>
    \<phi>" shows "ProperSublogicOver Ax\<^sub>1 Ax\<^sub>2"
  unfolding ProperSublogicOver_def using assms weaken_logic by blast

lemma ProperSublogicI: assumes sub: "\<And>\<chi>. \<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> \<chi> \<Longrightarrow> \<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<chi>" and yes: "\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>2\<^esub> \<phi>" and no:
    "\<not> (\<turnstile>\<^sup>p\<^bsub>Ax\<^sub>1\<^esub> (\<phi> :: unit PMLP))" shows "ProperSublogic Ax\<^sub>1 Ax\<^sub>2"
  unfolding ProperSublogic_def by (rule ProperSublogicOverI[OF sub yes no])

end
