import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2

-- Credit: @FahadSirafy
-- The exponent residue forces 241 into n. Its unitary contribution then forces 11.
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2 (kdiv chain)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hS hsize hprod _ _ _ _ _ _ _ _ _ hsmall _ _ _ _ _ hp _ _ _ he
  exfalso
  obtain ⟨hprime, _, hsquare⟩ := (hS _).mp hp
  have hbase : 9113387193240421672340993 ∣ n := (dvd_pow_self _ two_ne_zero).trans hsquare
  have h241 : 241 ∣ n := kdiv (k := 8) hn hprime hbase he (by decide) (by decide)
  have h242 := chain n 241 hn S hS hsize hprod (by norm_num) (by decide) (by decide) h241
  have h11 : 11 ∣ n := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 11 2)
    ((by decide : 11 ∣ 1 + 241).trans h242)
  have impossible := hsmall 11 (by norm_num) h11 (by decide)
  norm_num at impossible
