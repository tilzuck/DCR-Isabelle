theory Reachable
  imports Run
begin

section \<open>Reachable markings\<close>

text \<open>
  \<^cite>\<open>\<open>Fig. 4\<close> in EPTCS69\<close> draws the transition system \<open>T(G)\<close> of an example graph \<open>G\<close>
  with the markings that can be reached from the marking of \<open>G\<close>. The paper does not
  define reachability separately; we define it through runs. A marking \<open>M\<close> is reachable
  in \<open>G\<close> if it is the last marking \<open>last Ms\<close> of a finite run \<open>ls\<close>, \<open>Ms\<close> of \<open>G\<close>.
\<close>

definition reachable :: "('event, 'action) dcr_graph \<Rightarrow> 'event marking \<Rightarrow> bool" where
  "reachable G M \<longleftrightarrow> (\<exists>ls Ms. finite_run G ls Ms \<and> last Ms = M)"

text \<open>The marking \<open>marking G\<close> of the graph is reachable, by the run without labels.\<close>

lemma reachable_initial: "reachable G (marking G)"
  unfolding reachable_def finite_run_def
  by (rule exI[of _ "[]"], rule exI[of _ "[marking G]"]) simp

text \<open>A marking \<open>M'\<close> reached by a transition \<open>G \<turnstile> M \<rightarrow>\<^bsub>l\<^esub> M'\<close> from a reachable marking
  \<open>M\<close> is reachable: the run that reaches \<open>M\<close> is extended by the label \<open>l\<close>.\<close>

lemma reachable_step:
  assumes "reachable G M" and "G \<turnstile> M \<rightarrow>\<^bsub>l\<^esub> M'"
  shows "reachable G M'"
proof -
  from assms(1) obtain ls Ms where run: "finite_run G ls Ms" and last: "last Ms = M"
    unfolding reachable_def by blast
  then have trans: "transitions G ls Ms" and first: "Ms ! 0 = marking G"
    by (simp_all add: finite_run_def)
  have "Ms \<noteq> []"
    using transitions_length_markings[OF trans] by auto
  then have "(Ms @ [M']) ! 0 = marking G"
    using first by (simp add: nth_append)
  moreover have "transitions G (ls @ [l]) (Ms @ [M'])"
    using trans assms(2) last by (simp add: transitions_snoc)
  ultimately have "finite_run G (ls @ [l]) (Ms @ [M'])"
    by (simp add: finite_run_def)
  then show ?thesis
    unfolding reachable_def by fastforce
qed

text \<open>
  A property \<open>P\<close> of markings that holds for the marking \<open>marking G\<close> of the graph and is
  preserved by every transition \<open>G \<turnstile> M \<rightarrow>\<^bsub>l\<^esub> M'\<close> holds for every reachable marking \<open>M\<close>.
  This is how statements about all reachable markings are proved.
\<close>

lemma reachable_invariant:
  assumes "reachable G M" and "P (marking G)"
    and "\<And>M l M'. P M \<Longrightarrow> G \<turnstile> M \<rightarrow>\<^bsub>l\<^esub> M' \<Longrightarrow> P M'"
  shows "P M"
proof -
  from assms(1) obtain ls Ms where run: "finite_run G ls Ms" and last: "last Ms = M"
    unfolding reachable_def by blast
  then have trans: "transitions G ls Ms" and first: "Ms ! 0 = marking G"
    by (simp_all add: finite_run_def)
  have "P (Ms ! i)" if "i \<le> length ls" for i
    using that
  proof (induction i)
    case 0
    then show ?case
      using first assms(2) by simp
  next
    case (Suc i)
    then have "P (Ms ! i)" and "G \<turnstile> Ms ! i \<rightarrow>\<^bsub>ls ! i\<^esub> Ms ! Suc i"
      using trans by (simp_all add: transitions_def)
    then show ?case
      by (rule assms(3))
  qed
  then have "P (Ms ! length ls)"
    by simp
  then show ?thesis
    using last transitions_last[OF trans] by simp
qed

end
