theory Prescribe_Medicine
  imports Acceptance Reachable
begin

section \<open>The prescribe-medicine example\<close>

text \<open>
  The graph of \<^cite>\<open>\<open>Fig. 3(a)\<close> in EPTCS69\<close>, taken from a field study of oncology
  workflow at Danish hospitals: a doctor \<^emph>\<open>prescribes medicine\<close> and \<^emph>\<open>signs\<close> the prescription, and a nurse
  \<^emph>\<open>gives the medicine\<close>. Each relation is written as the set of its arrows.
  The roles D (doctor) and N (nurse) are those of the figure; they enter the formalisation
  with distributed graphs (Def. 5).
\<close>

text \<open>
  \<^latex>\<open>
  \begin{center}
  \begin{dcrgraph}
    \activity[role=D]{prescribe medicine}{pm}
    \activity[role=D, below=2cm of pm]{sign}{s}
    \activity[role=N, right=3cm of pm]{give medicine}{gm}
    \condition{pm}{s}
    \response{pm}{s}
    \response{pm}{gm}
    \condition{s}{gm}
  \end{dcrgraph}
  \end{center}\<close>
\<close>

datatype event =
  Prescribe  \<comment> \<open>\<^emph>\<open>prescribe medicine\<close>, by a doctor\<close>
| Sign       \<comment> \<open>\<^emph>\<open>sign\<close>, by a doctor\<close>
| Give       \<comment> \<open>\<^emph>\<open>give medicine\<close>, by a nurse\<close>

text \<open>In the marking, nothing has been executed, nothing is pending, and all events are
  included.\<close>

definition prescribe_medicine :: "(event, string) dcr_graph" where
  "prescribe_medicine =
    \<lparr>marking = \<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>,
     condition = {(Prescribe, Sign), (Sign, Give)},
     response = {(Prescribe, Sign), (Prescribe, Give)},
     inclusion = {},
     exclusion = {},
     label = (\<lambda>e. case e of
        Prescribe \<Rightarrow> ''prescribe medicine''
      | Sign \<Rightarrow> ''sign''
      | Give \<Rightarrow> ''give medicine'')\<rparr>"

text \<open>\<open>Prescribe\<close> and \<open>Sign\<close> are related by both a condition and a response.\<close>

lemma "Prescribe \<rightarrow>\<bullet>\<^bsub>prescribe_medicine\<^esub> Sign \<and> Prescribe \<bullet>\<rightarrow>\<^bsub>prescribe_medicine\<^esub> Sign"
  by (simp add: prescribe_medicine_def)

text \<open>\<open>Sign\<close> is the only condition of \<open>Give\<close>.\<close>

lemma "{e. e \<rightarrow>\<bullet>\<^bsub>prescribe_medicine\<^esub> Give} = {Sign}"
  by (auto simp: prescribe_medicine_def)

text \<open>There are no include or exclude arrows.\<close>

lemma "\<not> e \<rightarrow>+\<^bsub>prescribe_medicine\<^esub> e' \<and> \<not> e \<rightarrow>%\<^bsub>prescribe_medicine\<^esub> e'"
  by (simp add: prescribe_medicine_def)

subsection \<open>Transitions\<close>

text \<open>In the initial marking, only \<open>Prescribe\<close> is enabled: \<open>Sign\<close> and \<open>Give\<close> wait for
  their conditions.\<close>

lemma "{e. enabled prescribe_medicine (marking prescribe_medicine) e} = {Prescribe}"
proof (rule set_eqI)
  fix e
  show "e \<in> {e. enabled prescribe_medicine (marking prescribe_medicine) e} \<longleftrightarrow> e \<in> {Prescribe}"
    by (cases e) (auto simp: enabled_def prescribe_medicine_def)
qed

text \<open>Executing \<open>Prescribe\<close> makes \<open>Sign\<close> and \<open>Give\<close> pending.\<close>

lemma "prescribe_medicine \<turnstile> marking prescribe_medicine \<rightarrow>\<^bsub>(Prescribe, ''prescribe medicine'')\<^esub>
    \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>"
  by (auto simp: prescribe_medicine_def)

subsection \<open>Runs\<close>

text \<open>The doctor prescribes and signs, then the nurse gives the medicine. Afterwards
  nothing is pending.\<close>

lemma "finite_run prescribe_medicine
    [(Prescribe, ''prescribe medicine''), (Sign, ''sign''), (Give, ''give medicine'')]
    [\<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>,
     \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>,
     \<lparr>Ex = {Prescribe, Sign}, Re = {Give}, In = UNIV\<rparr>,
     \<lparr>Ex = {Prescribe, Sign, Give}, Re = {}, In = UNIV\<rparr>]"
  by (auto simp: finite_run_def prescribe_medicine_def)

text \<open>\<open>Prescribe\<close> has no conditions, so the doctor can prescribe forever. In this infinite
  run, \<open>Sign\<close> and \<open>Give\<close> stay pending from the first step on.\<close>

lemma "infinite_run prescribe_medicine
    (\<lambda>i. (Prescribe, ''prescribe medicine''))
    (\<lambda>i. if i = 0 then \<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>
         else \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>)"
  by (auto simp: infinite_run_def prescribe_medicine_def)

subsection \<open>Acceptance\<close>

text \<open>The finite run above is accepting: in its last marking nothing is pending. We check
  this with \<open>accepting_finite_run_iff_last\<close>.\<close>

lemma "accepting_finite_run prescribe_medicine
    [(Prescribe, ''prescribe medicine''), (Sign, ''sign''), (Give, ''give medicine'')]
    [\<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>,
     \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>,
     \<lparr>Ex = {Prescribe, Sign}, Re = {Give}, In = UNIV\<rparr>,
     \<lparr>Ex = {Prescribe, Sign, Give}, Re = {}, In = UNIV\<rparr>]"
  unfolding accepting_finite_run_iff_last by (auto simp: finite_run_def prescribe_medicine_def)

text \<open>The infinite run above, in which the doctor prescribes forever, is not accepting:
  \<open>Sign\<close> is pending in the marking \<open>Ms 1\<close>, and in every later marking \<open>Ms j\<close> it is still
  included and is not the executed event.\<close>

lemma "\<not> accepting_infinite_run prescribe_medicine
    (\<lambda>i. (Prescribe, ''prescribe medicine''))
    (\<lambda>i. if i = 0 then \<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>
         else \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>)"
  by (auto simp: accepting_infinite_run_def dest!: spec[of _ 1])

subsection \<open>The reachable markings (Fig. 4)\<close>

text \<open>
  \<^cite>\<open>\<open>Fig. 4\<close> in EPTCS69\<close> shows the transition system of this graph: exactly 8
  markings are reachable, and 2 of them have no included pending response. We first
  describe \<^const>\<open>enabled\<close> and \<^const>\<open>execute\<close> for this graph concretely, and then prove
  that the reachable markings are exactly the 8 of the figure.
\<close>

text \<open>An event \<open>e\<close> is enabled in a marking \<open>M\<close> iff it is included, \<open>Sign\<close> waits for an
  included \<open>Prescribe\<close> to be executed, and \<open>Give\<close> for an included \<open>Sign\<close>.\<close>

lemma enabled_prescribe_medicine:
  "enabled prescribe_medicine M e \<longleftrightarrow>
    e \<in> In M \<and> (e = Sign \<longrightarrow> Prescribe \<in> In M \<longrightarrow> Prescribe \<in> Ex M)
            \<and> (e = Give \<longrightarrow> Sign \<in> In M \<longrightarrow> Sign \<in> Ex M)"
  by (cases e) (auto simp: enabled_def prescribe_medicine_def)

text \<open>Executing an event \<open>e\<close> in a marking \<open>M\<close> adds \<open>e\<close> to the executed events and removes it
  from the pending ones; executing \<open>Prescribe\<close> also makes \<open>Sign\<close> and \<open>Give\<close> pending. The
  included events \<open>In M\<close> never change.\<close>

lemma execute_prescribe_medicine:
  "execute prescribe_medicine M e =
    \<lparr>Ex = insert e (Ex M),
     Re = (if e = Prescribe then insert Sign (insert Give (Re M - {Prescribe})) else Re M - {e}),
     In = In M\<rparr>"
  by (cases e) (auto simp: execute_def prescribe_medicine_def)

text \<open>
  A marking \<open>M\<close> is reachable iff it is one of the 8 markings of Fig. 4. For \<open>\<Longrightarrow>\<close>, the 8
  markings contain the marking of the graph and are closed under transitions. For
  \<open>\<Longleftarrow>\<close>, each of them is reached from the marking of the graph by a chain of transitions.
\<close>

lemma reachable_prescribe_medicine:
  "reachable prescribe_medicine M \<longleftrightarrow>
       M = \<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign}, Re = {Give}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign}, Re = {Sign, Give}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign, Give}, Re = {}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign, Give}, Re = {Sign}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign, Give}, Re = {Sign, Give}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign, Give}, Re = {Give}, In = UNIV\<rparr>"
  (is "_ \<longleftrightarrow> ?P M")
proof
  assume "reachable prescribe_medicine M"
  then show "?P M"
  proof (rule reachable_invariant)
    show "?P (marking prescribe_medicine)"
      by (simp add: prescribe_medicine_def)
  next
    fix M l M'
    assume P: "?P M" and step: "prescribe_medicine \<turnstile> M \<rightarrow>\<^bsub>l\<^esub> M'"
    obtain e a where l: "l = (e, a)"
      by fastforce
    from step[unfolded l step_iff]
    have en: "enabled prescribe_medicine M e" and M': "M' = execute prescribe_medicine M e"
      by simp_all
    from P en show "?P M'"
      unfolding M' enabled_prescribe_medicine execute_prescribe_medicine
      by (elim disjE; cases e) (simp_all add: insert_commute insert_Diff_if)
  qed
next
  let ?G = prescribe_medicine
  have r1: "reachable ?G \<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>"
    using reachable_initial[of ?G] by (simp add: prescribe_medicine_def)
  have r2: "reachable ?G \<lparr>Ex = {Prescribe}, Re = {Sign, Give}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r1, of "(Prescribe, ''prescribe medicine'')"])
      (auto simp: prescribe_medicine_def)
  have r3: "reachable ?G \<lparr>Ex = {Prescribe, Sign}, Re = {Give}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r2, of "(Sign, ''sign'')"])
      (auto simp: prescribe_medicine_def)
  have r4: "reachable ?G \<lparr>Ex = {Prescribe, Sign}, Re = {Sign, Give}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r3, of "(Prescribe, ''prescribe medicine'')"])
      (auto simp: prescribe_medicine_def)
  have r5: "reachable ?G \<lparr>Ex = {Prescribe, Sign, Give}, Re = {}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r3, of "(Give, ''give medicine'')"])
      (auto simp: prescribe_medicine_def)
  have r6: "reachable ?G \<lparr>Ex = {Prescribe, Sign, Give}, Re = {Sign}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r4, of "(Give, ''give medicine'')"])
      (auto simp: prescribe_medicine_def)
  have r7: "reachable ?G \<lparr>Ex = {Prescribe, Sign, Give}, Re = {Sign, Give}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r6, of "(Prescribe, ''prescribe medicine'')"])
      (auto simp: prescribe_medicine_def)
  have r8: "reachable ?G \<lparr>Ex = {Prescribe, Sign, Give}, Re = {Give}, In = UNIV\<rparr>"
    by (rule reachable_step[OF r7, of "(Sign, ''sign'')"])
      (auto simp: prescribe_medicine_def)
  assume "?P M"
  then show "reachable ?G M"
    using r1 r2 r3 r4 r5 r6 r7 r8 by (elim disjE) simp_all
qed

text \<open>
  Exactly 2 of the reachable markings \<open>M\<close> have no included pending response,
  \<open>Re M \<inter> In M = {}\<close>: the marking of the graph, and the marking after all three events
  have been executed and nothing is pending. By \<open>accepting_finite_run_iff_last\<close>, these
  are the markings in which a finite run can end and be accepting.
\<close>

lemma "reachable prescribe_medicine M \<and> Re M \<inter> In M = {} \<longleftrightarrow>
       M = \<lparr>Ex = {}, Re = {}, In = UNIV\<rparr>
     \<or> M = \<lparr>Ex = {Prescribe, Sign, Give}, Re = {}, In = UNIV\<rparr>"
  unfolding reachable_prescribe_medicine by auto

end
