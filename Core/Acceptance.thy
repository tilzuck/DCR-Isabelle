theory Acceptance
  imports Run
begin

section \<open>Acceptance\<close>

text \<open>
  \<^cite>\<open>\<open>Def. 4\<close> in EPTCS69\<close> calls a run accepting if no pending response is ignored
  forever: for every \<open>i\<close> and every event \<open>e \<in> Re\<^sub>i\<close> that is pending in the marking
  \<open>M\<^sub>i\<close>, there is a \<open>j \<ge> i\<close> with \<open>e = e\<^sub>j\<close> or \<open>e \<notin> In\<^sub>j\<close>, i.e. \<open>e\<close> is later executed or
  excluded. Acceptance is a property of runs of a graph \<open>G\<close>: an accepting run of \<open>G\<close> is a
  run of \<open>G\<close> that also satisfies this condition. The event \<open>e\<^sub>j\<close> of the label
  \<open>(e\<^sub>j, a\<^sub>j)\<close> is its first component, \<open>fst (ls ! j)\<close> for a finite run and \<open>fst (ls j)\<close>
  for an infinite one.
\<close>

subsection \<open>Finite runs\<close>

text \<open>
  The paper writes the condition for infinite runs. A finite run with \<open>n\<close> labels \<open>ls\<close> has
  markings \<open>M\<^sub>0, \<dots>, M\<^sub>n\<close> but events only \<open>e\<^sub>0, \<dots>, e\<^bsub>n-1\<^esub>\<close>. We let \<open>i\<close> and \<open>j\<close> range over
  \<open>0, \<dots>, n\<close>, and count \<open>e = e\<^sub>j\<close> only for \<open>j < n\<close>.
\<close>

definition accepting_finite_run ::
    "('event, 'action) dcr_graph \<Rightarrow> ('event \<times> 'action) list \<Rightarrow> 'event marking list \<Rightarrow> bool" where
  "accepting_finite_run G ls Ms \<longleftrightarrow>
    finite_run G ls Ms \<and>
    (\<forall>i \<le> length ls. \<forall>e \<in> Re (Ms ! i). \<exists>j. i \<le> j \<and> j \<le> length ls \<and>
       ((j < length ls \<and> e = fst (ls ! j)) \<or> e \<notin> In (Ms ! j)))"

text \<open>
  A pending event stays pending until it is executed. If \<open>e\<close> is pending in the marking
  \<open>Ms ! i\<close>, and none of the labels \<open>ls ! j\<close> with \<open>i \<le> j < k\<close> executes \<open>e\<close>, then \<open>e\<close> is
  still pending in the marking \<open>Ms ! k\<close>.
\<close>

lemma transitions_pending_stays:
  assumes "transitions G ls Ms" and "i \<le> k" and "k \<le> length ls"
    and "e \<in> Re (Ms ! i)" and "\<forall>j. i \<le> j \<and> j < k \<longrightarrow> e \<noteq> fst (ls ! j)"
  shows "e \<in> Re (Ms ! k)"
  using assms(2,3,5)
proof (induction k)
  case 0
  then show ?case
    using assms(4) by simp
next
  case (Suc k)
  show ?case
  proof (cases "i \<le> k")
    case True
    with Suc have pending: "e \<in> Re (Ms ! k)"
      by simp
    from Suc.prems have step: "G \<turnstile> Ms ! k \<rightarrow>\<^bsub>ls ! k\<^esub> Ms ! Suc k"
      using assms(1) by (simp add: transitions_def)
    from Suc.prems True have not_executed: "e \<noteq> fst (ls ! k)"
      by simp
    obtain e' a' where label: "ls ! k = (e', a')"
      by fastforce
    show ?thesis
      using step pending not_executed step_pending_resolved unfolding label by fastforce
  next
    case False
    with Suc.prems have "i = Suc k"
      by simp
    then show ?thesis
      using assms(4) by simp
  qed
qed

text \<open>
  A finite run \<open>ls\<close>, \<open>Ms\<close> of \<open>G\<close> is accepting iff its last marking \<open>last Ms\<close> has no
  included pending response. The paper remarks this after Def. 4, and it is the
  definition of acceptance in \<^cite>\<open>AFP23\<close>.
\<close>

lemma accepting_finite_run_iff_last:
  "accepting_finite_run G ls Ms \<longleftrightarrow> finite_run G ls Ms \<and> Re (last Ms) \<inter> In (last Ms) = {}"
proof
  assume acc: "accepting_finite_run G ls Ms"
  then have run: "finite_run G ls Ms"
    and cond: "\<forall>i \<le> length ls. \<forall>e \<in> Re (Ms ! i). \<exists>j. i \<le> j \<and> j \<le> length ls \<and>
       ((j < length ls \<and> e = fst (ls ! j)) \<or> e \<notin> In (Ms ! j))"
    by (simp_all add: accepting_finite_run_def)
  show "finite_run G ls Ms \<and> Re (last Ms) \<inter> In (last Ms) = {}"
  proof
    show "finite_run G ls Ms" by (fact run)
  next
    have last_nth: "last Ms = Ms ! length ls"
      using run transitions_last unfolding finite_run_def by blast
    have "e \<notin> In (Ms ! length ls)" if "e \<in> Re (Ms ! length ls)" for e
      using cond that by fastforce
    then show "Re (last Ms) \<inter> In (last Ms) = {}"
      unfolding last_nth by blast
  qed
next
  assume "finite_run G ls Ms \<and> Re (last Ms) \<inter> In (last Ms) = {}"
  then have run: "finite_run G ls Ms" and last: "Re (last Ms) \<inter> In (last Ms) = {}"
    by simp_all
  have trans: "transitions G ls Ms"
    using run by (simp add: finite_run_def)
  have "\<forall>i \<le> length ls. \<forall>e \<in> Re (Ms ! i). \<exists>j. i \<le> j \<and> j \<le> length ls \<and>
       ((j < length ls \<and> e = fst (ls ! j)) \<or> e \<notin> In (Ms ! j))"
  proof (intro allI impI ballI)
    fix i e
    assume i: "i \<le> length ls" and e: "e \<in> Re (Ms ! i)"
    show "\<exists>j. i \<le> j \<and> j \<le> length ls \<and> ((j < length ls \<and> e = fst (ls ! j)) \<or> e \<notin> In (Ms ! j))"
    proof (cases "\<exists>j. i \<le> j \<and> j < length ls \<and> e = fst (ls ! j)")
      case True
      then show ?thesis
        by auto
    next
      case False
      then have "e \<in> Re (Ms ! length ls)"
        using transitions_pending_stays[OF trans i order.refl e] by auto
      then have "e \<notin> In (Ms ! length ls)"
        using last transitions_last[OF trans] by auto
      then show ?thesis
        using i by auto
    qed
  qed
  then show "accepting_finite_run G ls Ms"
    using run by (simp add: accepting_finite_run_def)
qed

subsection \<open>Infinite runs\<close>

definition accepting_infinite_run ::
    "('event, 'action) dcr_graph \<Rightarrow> (nat \<Rightarrow> 'event \<times> 'action) \<Rightarrow> (nat \<Rightarrow> 'event marking) \<Rightarrow> bool"
  where
  "accepting_infinite_run G ls Ms \<longleftrightarrow>
    infinite_run G ls Ms \<and>
    (\<forall>i. \<forall>e \<in> Re (Ms i). \<exists>j \<ge> i. e = fst (ls j) \<or> e \<notin> In (Ms j))"

end
