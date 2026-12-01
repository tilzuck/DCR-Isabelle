theory Run
  imports Semantics
begin

section \<open>Runs\<close>

text \<open>
  \<^cite>\<open>\<open>Def. 4\<close> in EPTCS69\<close> defines a run \<open>(e\<^sub>0, a\<^sub>0), (e\<^sub>1, a\<^sub>1), \<dots>\<close> of \<open>T(G)\<close> to be
  the sequence of labels of a sequence of transitions \<open>M\<^sub>i \<rightarrow>\<^bsub>(e\<^sub>i, a\<^sub>i)\<^esub> M\<^sub>i\<^sub>+\<^sub>1\<close>, where
  \<open>M\<^sub>i = (Ex\<^sub>i, Re\<^sub>i, In\<^sub>i)\<close> and \<open>M\<^sub>0\<close> is the marking of \<open>G\<close>. Runs may be finite or
  infinite.

  We keep the markings \<open>M\<^sub>i\<close> next to the labels \<open>(e\<^sub>i, a\<^sub>i)\<close>, because acceptance refers to
  them. A finite run is therefore a pair of lists \<open>ls\<close> and \<open>Ms\<close>, and an infinite run a
  pair of sequences \<open>ls\<close> and \<open>Ms\<close> indexed by the natural numbers.
\<close>

subsection \<open>Finite runs\<close>

text \<open>
  A sequence of transitions \<open>M\<^sub>i \<rightarrow>\<^bsub>(e\<^sub>i, a\<^sub>i)\<^esub> M\<^sub>i\<^sub>+\<^sub>1\<close>, for \<open>i < n\<close>, is represented by two
  separate lists:
  \<^item> \<open>ls\<close>, the labels \<open>(e\<^sub>i, a\<^sub>i)\<close> of the transitions, which form the run of the paper;
  \<^item> \<open>Ms\<close>, the markings \<open>M\<^sub>i\<close> that the transitions pass through.

  \<open>Ms\<close> has one marking more than \<open>ls\<close> has labels: the label \<open>ls ! i\<close> leads from the
  marking \<open>Ms ! i\<close> to the marking \<open>Ms ! Suc i\<close>. With two lists, \<open>ls\<close> is exactly the
  run of the paper and \<open>Ms ! i\<close> is exactly \<open>M\<^sub>i\<close>. A single list of transitions
  \<open>(M\<^sub>i, (e\<^sub>i, a\<^sub>i), M\<^sub>i\<^sub>+\<^sub>1)\<close> would store every marking in between twice, and would need the
  extra condition that consecutive transitions agree on it. The first marking \<open>Ms ! 0\<close> is
  not fixed here; a finite run, below, starts in the marking \<open>marking G\<close> of the graph \<open>G\<close>.
\<close>

definition transitions ::
    "('event, 'action) dcr_graph \<Rightarrow> ('event \<times> 'action) list \<Rightarrow> 'event marking list \<Rightarrow> bool" where
  "transitions G ls Ms \<longleftrightarrow>
    length Ms = Suc (length ls) \<and> (\<forall>i < length ls. G \<turnstile> Ms ! i \<rightarrow>\<^bsub>ls ! i\<^esub> Ms ! Suc i)"

text \<open>A sequence of transitions with labels \<open>ls\<close> through markings \<open>Ms\<close> has exactly one
  marking more than it has labels.\<close>

lemma transitions_length_markings:
  assumes "transitions G ls Ms"
  shows "length Ms = Suc (length ls)"
  using assms by (simp add: transitions_def)

text \<open>The last marking \<open>last Ms\<close> of a sequence of transitions is \<open>Ms ! length ls\<close>, the one
  after the last label of \<open>ls\<close>.\<close>

lemma transitions_last:
  assumes "transitions G ls Ms"
  shows "last Ms = Ms ! length ls"
proof -
  have len: "length Ms = Suc (length ls)"
    using assms by (rule transitions_length_markings)
  then have "Ms \<noteq> []"
    by auto
  with len show ?thesis
    by (simp add: last_conv_nth)
qed

text \<open>
  A sequence of transitions with labels \<open>ls\<close> through markings \<open>Ms\<close> can be extended at the
  end: if \<open>G \<turnstile> last Ms \<rightarrow>\<^bsub>l\<^esub> M'\<close>, then \<open>ls @ [l]\<close> and \<open>Ms @ [M']\<close> are again a sequence of
  transitions.
\<close>

lemma transitions_snoc:
  assumes "transitions G ls Ms" and "G \<turnstile> last Ms \<rightarrow>\<^bsub>l\<^esub> M'"
  shows "transitions G (ls @ [l]) (Ms @ [M'])"
proof -
  have len: "length Ms = Suc (length ls)"
    using assms(1) by (rule transitions_length_markings)
  have last_nth: "last Ms = Ms ! length ls"
    using assms(1) by (rule transitions_last)
  have "G \<turnstile> (Ms @ [M']) ! i \<rightarrow>\<^bsub>(ls @ [l]) ! i\<^esub> (Ms @ [M']) ! Suc i"
    if "i < length (ls @ [l])" for i
  proof (cases "i < length ls")
    case True
    then show ?thesis
      using assms(1) len by (simp add: transitions_def nth_append)
  next
    case False
    with that have "i = length ls"
      by simp
    then show ?thesis
      using assms(2) len last_nth by (simp add: nth_append)
  qed
  then show ?thesis
    using len by (simp add: transitions_def)
qed

text \<open>We define a finite run as being bound by the size of a finite list. A sequence of labels
  \<open>ls\<close> and markings \<open>Ms\<close> is a finite run of the graph \<open>G\<close> if it is a valid transition
  sequence for \<open>G\<close> and the first marking \<open>Ms ! 0\<close> is the marking \<open>marking G\<close> of the graph.\<close>

definition finite_run ::
    "('event, 'action) dcr_graph \<Rightarrow> ('event \<times> 'action) list \<Rightarrow> 'event marking list \<Rightarrow> bool" where
  "finite_run G ls Ms \<longleftrightarrow> transitions G ls Ms \<and> Ms ! 0 = marking G"

text \<open>
  The definition of \<^const>\<open>transitions\<close> speaks about positions \<open>i\<close> in the lists \<open>ls\<close> and
  \<open>Ms\<close>. To check a concrete sequence, such as the runs of the examples, it is easier to
  go through the lists one transition at a time, following how lists are built from \<open>[]\<close>
  and \<open>#\<close>. The next three lemmas do this. They are simplification rules: on a concrete run, the
  simplifier applies \<open>transitions_Cons\<close> once per label, which leaves one transition to
  check for each, and \<open>transitions_Nil\<close> closes the remaining empty sequence.
\<close>

lemma transitions_Nil [simp]: "transitions G [] [M]"
  by (simp add: transitions_def)

lemma transitions_Cons [simp]:
  "transitions G (l # ls) (M # M' # Ms) \<longleftrightarrow> G \<turnstile> M \<rightarrow>\<^bsub>l\<^esub> M' \<and> transitions G ls (M' # Ms)"
  by (auto simp: transitions_def All_less_Suc2)

text \<open>Helper lemma for quickly identifying a matching label sequence \<open>ls\<close> and marking
  sequence \<open>Ms\<close> based on their lengths.\<close>
lemma transitions_length [simp]:
  "transitions G ls [] = False"
  "transitions G (l # ls) [M] = False"
  "transitions G [] (M # M' # Ms) = False"
  by (simp_all add: transitions_def)

text \<open>
  Two sequences of transitions through markings \<open>Ms\<close> and \<open>Ms'\<close>, with the same labels \<open>ls\<close>
  and the same first marking \<open>Ms ! 0 = Ms' ! 0\<close>, pass through the same markings:
  \<open>Ms = Ms'\<close>. This holds because transitions are deterministic: the marking
  \<open>Ms ! Suc i\<close> after a transition is determined by the marking \<open>Ms ! i\<close> before it and the
  label \<open>ls ! i\<close>.
\<close>

lemma transitions_unique:
  assumes "transitions G ls Ms" and "transitions G ls Ms'" and "Ms ! 0 = Ms' ! 0"
  shows "Ms = Ms'"
proof (rule nth_equalityI)
  show "length Ms = length Ms'"
    using assms by (simp add: transitions_def)
  show "Ms ! i = Ms' ! i" if "i < length Ms" for i
    using that 
  proof (induction i)
    case 0
    show ?case using assms by simp
  next
   case (Suc i)
    then have i: "i < length ls" and IH: "Ms ! i = Ms' ! i"
      using transitions_length_markings[OF assms(1)] by simp_all
    have "G \<turnstile> Ms ! i \<rightarrow>\<^bsub>ls ! i\<^esub> Ms ! Suc i" and "G \<turnstile> Ms' ! i \<rightarrow>\<^bsub>ls ! i\<^esub> Ms' ! Suc i"
      using assms i by (simp_all add: transitions_def)
    then show ?case 
      using IH step_deterministic by metis
  qed
qed

text \<open>
  A finite run is determined by its labels: two finite runs with the same labels \<open>ls\<close> have
  the same markings, \<open>Ms = Ms'\<close>, because both start in the marking \<open>marking G\<close> of the
  graph. Acceptance, which refers to the markings, therefore depends only on the labels.
\<close>

lemma finite_run_unique:
  assumes "finite_run G ls Ms" and "finite_run G ls Ms'"
  shows "Ms = Ms'"
  using assms by (auto simp: finite_run_def intro: transitions_unique)

subsection \<open>Infinite runs\<close>

text \<open>
  An infinite sequence \<open>x\<^sub>0, x\<^sub>1, x\<^sub>2, \<dots>\<close> is represented as a function on the natural
  numbers, with \<open>x i\<close> standing for \<open>x\<^sub>i\<close>. A function is defined for every natural number,
  so the sequence has no last element. An infinite run consists of two such sequences:
  the labels, with \<open>ls i\<close> for \<open>(e\<^sub>i, a\<^sub>i)\<close>, and the markings, with \<open>Ms i\<close> for \<open>M\<^sub>i\<close>.
\<close>

definition infinite_run ::
    "('event, 'action) dcr_graph \<Rightarrow> (nat \<Rightarrow> 'event \<times> 'action) \<Rightarrow> (nat \<Rightarrow> 'event marking) \<Rightarrow> bool" where
  "infinite_run G ls Ms \<longleftrightarrow> Ms 0 = marking G \<and> (\<forall>i. G \<turnstile> Ms i \<rightarrow>\<^bsub>ls i\<^esub> Ms (Suc i))"

text \<open>Likewise, an infinite run is determined by its labels: two infinite runs with the same
  labels \<open>ls\<close> have the same markings, \<open>Ms = Ms'\<close>.\<close>

lemma infinite_run_unique:
  assumes "infinite_run G ls Ms" and "infinite_run G ls Ms'"
  shows "Ms = Ms'"
proof
  show "Ms i = Ms' i" for i
  proof (induction i)
    case 0
    then show ?case using assms by (simp add: infinite_run_def)
  next
    case (Suc i)
    then show ?case
      using assms step_deterministic by (metis infinite_run_def)
  qed
qed

end
