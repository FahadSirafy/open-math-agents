import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
# Level-45 certificate at 71

This uses the finite witness criterion in the prime-43 reduction. That
reduction credits TheBarLab for the parent reduction, W43 and W36 for the
trace, and W114 for its exact rational witness framework.

The initial state has successors 103 and 127. The former continues to 127
and then to 151. The latter and the state at 151 have no successors. At each
state, Lean enumerates the admissible exponents and subsets and checks the
rational bounds with the displayed costs and cutoffs.
-/

namespace Level45At71

private def states : List (ℕ × ℕ × ℕ × ℕ × Finset ℕ) :=
  [(45, 71, 0, 134217728, {13, 19, 31, 43, 71}),
   (44, 103, 0, 1073741824, {19, 31, 43, 71, 103}),
   (43, 127, 0, 137438953472, {19, 31, 43, 71, 103, 127}),
   (42, 151, 0, 1099511627776, {31, 43, 71, 103, 127, 151}),
   (44, 127, 0, 17179869184, {13, 19, 31, 43, 71, 127})]

private def witness (l b c D : ℕ) (X : Finset ℕ) : Prop :=
  (l, b, c, D, X) ∈ states

private instance (l b c D : ℕ) (X : Finset ℕ) : Decidable (witness l b c D X) :=
  inferInstanceAs (Decidable ((l, b, c, D, X) ∈ states))

end Level45At71

open Level45At71

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  refine ⟨witness, by decide +kernel, ?_, ?_⟩
  · intro b c D X h
    simp [witness, states] at h
  · intro l b c D X h
    simp only [witness, states, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
      | ⟨hl, rfl, rfl, rfl, rfl⟩
    · obtain rfl : l = 44 := by omega
      refine Or.inr ⟨128, 1117, 13,
        (fun f =>
          if f = 19 then 1 / 75 else
          if f = 31 then 1 / 495 else
          if f = 71 then 1 / 141 else
          1 / 558),
        1 / 558, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 1423, 13,
        (fun f =>
          if f = 19 then 1 / 75 else
          if f = 31 then 1 / 495 else
          if f = 71 then 1 / 141 else
          if f = 103 then 1 / 411 else
          1 / 711),
        1 / 711, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 42 := by omega
      refine Or.inr ⟨152, 2141, 13,
        (fun f =>
          if f = 19 then 1 / 303 else
          if f = 31 then 1 / 495 else
          if f = 71 then 1 / 141 else
          if f = 103 then 1 / 411 else
          1 / 1070),
        1 / 1070, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 41 := by omega
      refine Or.inr ⟨152, 2840, 13,
        (fun f =>
          if f = 31 then 1 / 495 else
          if f = 71 then 1 / 141 else
          if f = 103 then 1 / 411 else
          2 / 2839),
        2 / 2839, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
    · obtain rfl : l = 43 := by omega
      refine Or.inr ⟨128, 1578, 13,
        (fun f =>
          if f = 19 then 1 / 75 else
          if f = 31 then 1 / 495 else
          if f = 71 then 1 / 141 else
          2 / 1577),
        2 / 1577, ?_⟩
      repeat' apply And.intro
      all_goals try dsimp only [witness]
      all_goals decide +kernel
