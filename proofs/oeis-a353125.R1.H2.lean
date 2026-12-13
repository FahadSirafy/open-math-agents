import OMAReductions.R_oeis_a353125_R1
import Mathlib

/- A353125. Siegel-Walfisz bound from the strong prime number theorem.
The analytic part is adapted from Steve Hubbard's GoldbachLean,
commit 66fcde35b41d48d357908aebea60bfe352084ccc, entries/heathbrown1985.
Copyright 2026 Steve Hubbard and upstream contributors. Apache-2.0.
The code has been trimmed, reorganized, and adjusted for Mathlib 4.33.1.
Notation and tactics have been replaced and individual proofs modified.
The source notices and Apache license are reproduced below.
-/

/-! ## LeanLab.PNTPort.BV.Helpers -/
section
namespace LeanLab.PNTPort.BV
open Finset Real ArithmeticFunction
noncomputable def psiBad (x : ℝ) (q : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), Λ n
lemma card_primeFactors_mul_log_two_le {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log q := by
  have h1 : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have h2 : ((2 : ℝ)) ^ q.primeFactors.card ≤ q := by exact_mod_cast h1
  have := Real.log_le_log (by positivity) h2
  rwa [Real.log_pow] at this
theorem psiBad_le {x : ℝ} (hx : 1 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    psiBad x q ≤ Real.log q / Real.log 2 * Real.log x := by
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  set D := ∏ p ∈ q.primeFactors, p ^ (Nat.log p N) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have step1 : psiBad x q ≤ Real.log D := by
    unfold psiBad
    rw [← vonMangoldt_sum, ← Finset.sum_filter_ne_zero]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨⟨hn1, hnN⟩, hcop⟩, hΛ⟩ := hn
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_ne_zero_iff.mp hΛ)
      have hpq : p ∣ q := by
        by_contra h
        exact hcop (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr h))
      have hpm : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpq, by omega⟩
      have hkl : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
      rw [Nat.mem_divisors]
      exact ⟨(pow_dvd_pow p hkl).trans (Finset.dvd_prod_of_mem _ hpm), hD0⟩
    · intro _ _ _; exact vonMangoldt_nonneg
  have step2 : Real.log D ≤ q.primeFactors.card * Real.log N := by
    rw [hD, Nat.cast_prod, Real.log_prod]
    · rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      apply Real.log_le_log
      · have := hp'.pos; positivity
      · exact_mod_cast Nat.pow_log_le_self p (by omega)
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have := hp'.pos
      positivity
  have hlogN : Real.log N ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le (by linarith))
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hcard : (q.primeFactors.card : ℝ) ≤ Real.log q / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    exact card_primeFactors_mul_log_two_le hq
  have hq0 : 0 ≤ Real.log q / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hq)) (Real.log_nonneg (by norm_num))
  calc psiBad x q ≤ q.primeFactors.card * Real.log N := step1.trans step2
    _ ≤ Real.log q / Real.log 2 * Real.log N := by gcongr
    _ ≤ Real.log q / Real.log 2 * Real.log x := by gcongr
theorem log_rpow_le_rpow (a ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
    Real.log x ^ a ≤ K * x ^ ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_or_gt a 0 with ha | ha
  · refine ⟨Real.log 2 ^ a, Real.rpow_pos_of_pos hl2 a, fun x hx => ?_⟩
    have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have h1 : Real.log x ^ a ≤ Real.log 2 ^ a :=
      Real.rpow_le_rpow_of_nonpos hl2 hlx ha
    have h2 : 1 ≤ x ^ ε := Real.one_le_rpow (by linarith) hε.le
    have h3 : 0 < Real.log 2 ^ a := Real.rpow_pos_of_pos hl2 a
    nlinarith
  · have hεa : 0 < ε / a := div_pos hε ha
    refine ⟨1 / (ε / a) ^ a, by positivity, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by linarith
    have hlog0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h1 : Real.log x ≤ x ^ (ε / a) / (ε / a) := Real.log_le_rpow_div hx0 hεa
    have h2 : Real.log x ^ a ≤ (x ^ (ε / a) / (ε / a)) ^ a :=
      Real.rpow_le_rpow hlog0 h1 ha.le
    rw [Real.div_rpow (by positivity) hεa.le, ← Real.rpow_mul hx0,
      div_mul_cancel₀ ε ha.ne'] at h2
    calc Real.log x ^ a ≤ x ^ ε / (ε / a) ^ a := h2
      _ = 1 / (ε / a) ^ a * x ^ ε := by ring
theorem log_rpow_le_sqrt (a : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 2 ≤ x →
    Real.log x ^ a ≤ K * Real.sqrt x := by
  obtain ⟨K, hK, h⟩ := log_rpow_le_rpow a (1 / 2) (by norm_num)
  refine ⟨K, hK, fun x hx => ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact h x hx
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
end LeanLab.PNTPort.BV
end
/-! ## LeanLab.HeathBrown1985.Statements -/
section
noncomputable section
namespace LeanLab.HeathBrown1985
open Real Finset
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open scoped Classical
def psi (x : ℝ) (k l : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k), Λ n
def SiegelWalfisz : Prop :=
  ∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ A →
      |psi x k l - x / (Nat.totient k : ℝ)| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))
end LeanLab.HeathBrown1985
end
end
/-! ## LeanLab.PNTPort.LargeSieve.Multiplicative -/
section
namespace LeanLab.PNTPort.LargeSieve
open Complex Finset Real
section ZModSums
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
lemma conj_char_of_isUnit (χ : DirichletCharacter ℂ q) {y : ZMod q} (hy : IsUnit y) :
    (starRingEnd ℂ) (χ y) = χ y⁻¹ := by
  have h1 : ‖χ y‖ = 1 := by
    rw [show y = (hy.unit : ZMod q) from hy.unit_spec.symm, DirichletCharacter.unit_norm_eq_one]
  rw [← Complex.inv_eq_conj h1]
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]
end ZModSums
section Gauss
variable {q : ℕ} [NeZero q]
end Gauss
end LeanLab.PNTPort.LargeSieve
end
/-! ## LeanLab.PNTPort.BV.Characters -/
section
namespace LeanLab.PNTPort.BV
open Finset Real ArithmeticFunction
noncomputable def psiChi {q : ℕ} (x : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) * χ (n : ZMod q)
lemma isUnit_natCast_iff {q : ℕ} (n : ℕ) : IsUnit (n : ZMod q) ↔ n.Coprime q :=
  ZMod.isUnit_iff_coprime n q
theorem psi_orth {q : ℕ} [NeZero q] (x : ℝ) {a : ℕ} (ha : a.Coprime q) :
    ((HeathBrown1985.psi x q a : ℝ) : ℂ) * q.totient =
      ∑ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * psiChi x χ := by
  have hu : IsUnit (a : ZMod q) := (isUnit_natCast_iff a).2 ha
  unfold psiChi HeathBrown1985.psi
  simp_rw [mul_sum]
  rw [sum_comm]
  have h : ∀ n ∈ Icc 1 ⌊x⌋₊, ∑ χ : DirichletCharacter ℂ q,
      (starRingEnd ℂ) (χ a) * ((vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      if n % q = a % q then (vonMangoldt n : ℂ) * q.totient else 0 := by
    intro n _
    have : ∀ χ : DirichletCharacter ℂ q, (starRingEnd ℂ) (χ a) * ((vonMangoldt n : ℂ) * χ (n : ZMod q)) =
        (vonMangoldt n : ℂ) * (χ (a : ZMod q)⁻¹ * χ (n : ZMod q)) := by
      intro χ
      rw [LargeSieve.conj_char_of_isUnit χ hu]
      ring
    rw [sum_congr rfl (fun χ _ => this χ), ← mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
    by_cases hn : n % q = a % q
    · have : (a : ZMod q) = n := (ZMod.natCast_eq_natCast_iff' a n q).2 hn.symm
      rw [if_pos this, if_pos hn]
    · have : ¬ (a : ZMod q) = n := fun h => hn ((ZMod.natCast_eq_natCast_iff' a n q).1 h).symm
      rw [if_neg this, if_neg hn, mul_zero]
  rw [sum_congr rfl h, ← sum_filter]
  push_cast
  rw [sum_mul]
theorem abs_psi_sub_le {q : ℕ} [NeZero q] (x : ℝ) {a : ℕ} (ha : a.Coprime q) :
    |HeathBrown1985.psi x q a - x / q.totient| ≤
      (‖psiChi x (1 : DirichletCharacter ℂ q) - x‖ +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiChi x χ‖) / q.totient := by
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hu : IsUnit (a : ZMod q) := (isUnit_natCast_iff a).2 ha
  have horth := psi_orth (q := q) x ha
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)), MulChar.one_apply hu,
    map_one, one_mul] at horth
  have key : ((HeathBrown1985.psi x q a - x / q.totient : ℝ) : ℂ) * q.totient =
      (psiChi x (1 : DirichletCharacter ℂ q) - x) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (starRingEnd ℂ) (χ a) * psiChi x χ := by
    push_cast
    rw [sub_mul, horth, div_mul_cancel₀ _ (by exact_mod_cast hφ.ne')]
    ring
  have hnorm : |HeathBrown1985.psi x q a - x / q.totient| * q.totient ≤
      ‖psiChi x (1 : DirichletCharacter ℂ q) - x‖ +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiChi x χ‖ := by
    have := congrArg norm key
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast] at this
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans ?_))
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    have h1 : ‖(starRingEnd ℂ) (χ a)‖ ≤ 1 := by
      rw [Complex.norm_conj]; exact DirichletCharacter.norm_le_one χ _
    calc ‖(starRingEnd ℂ) (χ a)‖ * ‖psiChi x χ‖ ≤ 1 * ‖psiChi x χ‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖psiChi x χ‖ := one_mul _
  rw [le_div_iff₀ hφ]
  exact hnorm
theorem norm_psiChi_one_sub {q : ℕ} [NeZero q] (x : ℝ) :
    ‖psiChi x (1 : DirichletCharacter ℂ q) - Chebyshev.psi x‖ ≤
      ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n q), vonMangoldt n := by
  have hpsi : (Chebyshev.psi x : ℂ) = ∑ n ∈ Icc 1 ⌊x⌋₊, (vonMangoldt n : ℂ) := by
    rw [Chebyshev.psi, show Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ by ext n; simp; omega]
    push_cast; rfl
  unfold psiChi
  rw [hpsi, ← sum_sub_distrib, ← sum_filter_add_sum_filter_not (Icc 1 ⌊x⌋₊)
    (fun n => ¬ Nat.Coprime n q)]
  have hgood : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ ¬ Nat.Coprime n q),
      ((vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q) - (vonMangoldt n : ℂ)) = 0 := by
    apply sum_eq_zero
    intro n hn
    rw [mem_filter, not_not] at hn
    rw [MulChar.one_apply ((isUnit_natCast_iff n).2 hn.2), mul_one, sub_self]
  rw [hgood, add_zero]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro n hn
  rw [mem_filter] at hn
  have hnu : ¬ IsUnit (n : ZMod q) := fun h => hn.2 ((isUnit_natCast_iff n).1 h)
  rw [MulChar.map_nonunit _ hnu, mul_zero, zero_sub, norm_neg, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
end LeanLab.PNTPort.BV
end
/-! ## LeanLab.PNTPort.DirichletZF.Growth -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Finset Filter Asymptotics MeasureTheory Set
variable {N : ℕ}
lemma sum_range_shift_of_periodic {M : Type*} [AddCommGroup M] (f : ℕ → M)
    (hf : ∀ n, f (n + N) = f n) (m : ℕ) :
    ∑ k ∈ range N, f (m + k) = ∑ k ∈ range N, f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    obtain ⟨M', rfl⟩ : ∃ M', N = M' + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun k ↦ f (m + k))]
    have : f (m + 1 + M') = f (m + (M' + 1)) := by ring_nf
    rw [this, show m + (M' + 1) = m + (M' + 1) from rfl]
    have hp : f (m + (M' + 1)) = f m := hf m
    rw [hp]
    simp only [add_zero]
    have : ∀ k, f (m + 1 + k) = f (m + (k + 1)) := fun k ↦ by ring_nf
    simp only [this]
lemma sum_range_eq_zero [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∑ k ∈ range N, χ k = 0 := by
  rw [← MulChar.sum_eq_zero_of_ne_one hχ]
  refine sum_nbij' (fun i : ℕ ↦ (i : ZMod N)) (fun a ↦ a.val) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact mem_univ _
  · intro a _; exact mem_range.mpr (ZMod.val_lt a)
  · intro i hi; exact ZMod.val_cast_of_lt (mem_range.mp hi)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro i _; rfl
lemma norm_sum_range_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ k‖ ≤ N := by
  have hper : ∀ m, ∑ k ∈ range (m + N), χ k = ∑ k ∈ range m, χ k := by
    intro m
    rw [sum_range_add, sum_range_shift_of_periodic (fun k ↦ χ k)
      (fun k ↦ by simp) m, sum_range_eq_zero hχ, add_zero]
  have hmod : ∀ n, ∑ k ∈ range n, χ k = ∑ k ∈ range (n % N), χ k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < N
      · rw [Nat.mod_eq_of_lt hn]
      · push Not at hn
        have hN := Nat.pos_of_ne_zero (NeZero.ne N)
        have e : n = (n - N) + N := by omega
        rw [e, hper, ih _ (by omega), Nat.add_mod_right]
  rw [hmod]
  calc ‖∑ k ∈ range (n % N), χ k‖ ≤ ∑ k ∈ range (n % N), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1 : ℝ) := sum_le_sum fun k _ ↦ DirichletCharacter.norm_le_one χ k
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne N))).le
lemma norm_sum_Icc_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ N := by
  have h0 : ∑ k ∈ range (n + 1), χ k = χ 0 + ∑ k ∈ Icc 1 n, χ k := by
    rw [sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Nat.cast_zero]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
  have hz : χ (0 : ZMod N) = 0 ∨ N = 1 := by
    rcases eq_or_ne N 1 with h | h
    · exact Or.inr h
    · left
      have : ¬ IsUnit (0 : ZMod N) := by
        have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.mpr h
        exact not_isUnit_zero
      exact χ.map_nonunit this
  rcases hz with hz | hN
  · have := norm_sum_range_le hχ (n + 1)
    rwa [h0, hz, zero_add] at this
  · subst hN
    exact absurd (Subsingleton.elim χ 1) hχ
noncomputable def A (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊t⌋₊, χ k
lemma norm_A_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    ‖A χ t‖ ≤ N := norm_sum_Icc_le hχ _
lemma measurable_A (χ : DirichletCharacter ℂ N) : Measurable (A χ) :=
  (measurable_from_nat (f := fun n : ℕ ↦ ∑ k ∈ Icc 1 n, χ k)).comp Nat.measurable_floor
noncomputable def g (χ : DirichletCharacter ℂ N) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator (A χ)
lemma integral_eq_mellin (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) = mellin (g χ) (-s) := by
  rw [mellin]
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • g χ t =
      (Ioi (1 : ℝ)).indicator (fun t ↦ A χ t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht, smul_eq_mul]
      rw [mul_comm]; congr 2; ring
    · simp [g, indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
  simp
lemma differentiableAt_mellin_g [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (mellin (g χ)) (-s) := by
  have hmeas : Measurable (g χ) := (measurable_A χ).indicator measurableSet_Ioi
  have hbdd : ∀ t, ‖g χ t‖ ≤ N := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht]; exact norm_A_le hχ t
    · simp [g, indicator_of_notMem ht]
  refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    refine ⟨Ioi 0 ∩ Iio (x + 1), inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith)), ?_⟩
    refine Measure.integrableOn_of_bounded (M := N) ?_ hmeas.aestronglyMeasurable
      (Eventually.of_forall hbdd)
    rw [Ioi_inter_Iio, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  · refine IsBigO.of_bound N (Eventually.of_forall fun t ↦ ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hbdd t
  · simpa using hs
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have : t ∉ Ioi (1 : ℝ) := fun h ↦ by
      rw [Set.mem_Ioi] at h; linarith [ht.2]
    simp only [g, indicator_of_notMem this]
  · simp
lemma LSeries_eq_integral [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (χ n : ℂ)) s = s * ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) := by
  have hS : LSeriesSummable (fun n : ℕ ↦ (χ n : ℂ)) s :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne N) χ).mpr hs
  have hO : (fun n ↦ ∑ k ∈ Icc 1 n, ((fun n : ℕ ↦ (χ n : ℂ)) : ℕ → ℂ) k) =O[atTop] fun n ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound N (Eventually.of_forall fun n ↦ ?_)
    simp only [Real.rpow_zero, norm_one, mul_one]
    exact norm_sum_Icc_le hχ n
  rw [LSeries_eq_mul_integral _ le_rfl (by linarith) hS hO]
  rfl
theorem LFunction_eq_integral [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1)) := by
  set U : Set ℂ := {z | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hF : DifferentiableOn ℂ (fun z ↦ z * mellin (g χ) (-z)) U := by
    intro z hz
    refine (differentiableAt_id.mul ?_).differentiableWithinAt
    exact (differentiableAt_mellin_g hχ hz).comp z differentiableAt_id.neg
  have hL : DifferentiableOn ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have hconv : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds 2] fun z ↦ z * mellin (g χ) (-z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_integral hχ hz,
      integral_eq_mellin]
  have := (hL.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq (hF.analyticOnNhd hUo)
    hconv h2 hev hs
  rw [this, integral_eq_mellin]
theorem norm_LFunction_le [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re := by
  rw [LFunction_eq_integral hχ hs, norm_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ (N : ℝ) * t ^ (-(s.re + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
  have hle : ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), (N : ℝ) * t ^ (-(s.re + 1)) := by
    refine norm_integral_le_of_norm_le hint ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (norm_A_le hχ t) (Real.rpow_nonneg ht0.le _)
  have hval : ∫ t in Ioi (1 : ℝ), (N : ℝ) * t ^ (-(s.re + 1)) = N / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [Real.one_rpow]
    have : s.re ≠ 0 := hs.ne'
    rw [show -(s.re + 1) + 1 = -s.re by ring]
    field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (N / s.re) := by rw [← hval]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = N * ‖s‖ / s.re := by ring
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.StrongPNT.Auxiliary -/
section
namespace Complex
end Complex
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    DifferentiableAt ℝ (fun x : ℝ ↦ e x) z :=
  hf.hasDerivAt.comp_ofReal.differentiableAt
lemma deriv.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (hf : DifferentiableAt ℂ e z) :
    deriv (fun x : ℝ ↦ e x) z = deriv e z :=
  hf.hasDerivAt.comp_ofReal.deriv
lemma DifferentiableAt.ofReal_comp {z : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z :=
  hf.hasDerivAt.ofReal_comp.differentiableAt
open Complex ContinuousLinearMap in
lemma HasDerivAt.of_hasDerivAt_ofReal_comp {z : ℝ} {f : ℝ → ℝ} {u : ℂ}
    (hf : HasDerivAt (fun y ↦ (f y : ℂ)) u z) :
    ∃ u' : ℝ, u = u' ∧ HasDerivAt f u' z := by
  lift u to ℝ
  · have H := (imCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt.deriv
    simp only [Function.comp_def, imCLM_apply, ofReal_im, deriv_const] at H
    rwa [eq_comm, comp_apply, imCLM_apply, toSpanSingleton_apply_one] at H
  refine ⟨u, rfl, ?_⟩
  convert! (reCLM.hasFDerivAt.comp z hf.hasFDerivAt).hasDerivAt
  rw [comp_apply, toSpanSingleton_apply_one, reCLM_apply, ofReal_re]
lemma DifferentiableAt.ofReal_comp_iff {z : ℝ} {f : ℝ → ℝ} :
    DifferentiableAt ℝ (fun (y : ℝ) ↦ (f y : ℂ)) z ↔ DifferentiableAt ℝ f z := by
  refine ⟨fun H ↦ ?_, ofReal_comp⟩
  obtain ⟨u, _, hu₂⟩ := H.hasDerivAt.of_hasDerivAt_ofReal_comp
  exact HasDerivAt.differentiableAt hu₂
lemma Differentiable.ofReal_comp_iff {f : ℝ → ℝ} :
    Differentiable ℝ (fun (y : ℝ) ↦ (f y : ℂ)) ↔ Differentiable ℝ f :=
  forall_congr' fun _ ↦ DifferentiableAt.ofReal_comp_iff
lemma deriv.ofReal_comp {z : ℝ} {f : ℝ → ℝ} :
    deriv (fun (y : ℝ) ↦ (f y : ℂ)) z = deriv f z := by
  by_cases hf : DifferentiableAt ℝ f z
  · exact hf.hasDerivAt.ofReal_comp.deriv
  · have hf' := mt DifferentiableAt.ofReal_comp_iff.mp hf
    rw [deriv_zero_of_not_differentiableAt hf, deriv_zero_of_not_differentiableAt hf',
      Complex.ofReal_zero]
end
/-! ## LeanLab.PNTPort.StrongPNT.MellinCalculus -/
section
open scoped ContDiff
theorem MeasureTheory.setIntegral_integral_swap {α : Type*} {β : Type*} {E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : MeasureTheory.Measure α}
    {ν : MeasureTheory.Measure β} [NormedAddCommGroup E]
    [MeasureTheory.SigmaFinite ν] [NormedSpace ℝ E] [MeasureTheory.SigmaFinite μ]
    (f : α → β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn (f.uncurry) (s ×ˢ t) (μ.prod ν)) :
    (∫ (x : α) in s, ∫ (y : β) in t, f x y ∂ν ∂μ)
      = ∫ (y : β) in t, ∫ (x : α) in s, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  convert hf.integrable
  exact Measure.prod_restrict s t
open Complex Topology Filter Real MeasureTheory Set
variable {𝕂 : Type*} [RCLike 𝕂]
lemma MeasureTheory.integral_comp_mul_right_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (y * a) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_mul_right_Ioi (fun y ↦ f y / y) 0 ha
  simp only [RCLike.ofReal_mul, zero_mul, eq_inv_smul_iff₀ (ne_of_gt ha)] at this
  rw [← integral_smul] at this
  rw [← this, setIntegral_congr_fun (by simp)]
  intro _ _
  simp only [RCLike.real_smul_eq_coe_mul]
  rw [mul_comm (a : 𝕂), div_mul, mul_div_assoc, div_self ?_, mul_one]
  exact (RCLike.ofReal_ne_zero).mpr <| ne_of_gt ha
lemma MeasureTheory.integral_comp_mul_left_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a * y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  convert integral_comp_mul_right_I0i_haar f ha using 5; ring
lemma MeasureTheory.integral_comp_rpow_I0i_haar_real (f : ℝ → ℝ) {p : ℝ} (hp : p ≠ 0) :
    ∫ (y : ℝ) in Ioi 0, |p| * f (y ^ p) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  rw [← integral_comp_rpow_Ioi (fun y ↦ f y / y) hp, setIntegral_congr_fun (by simp)]
  intro y hy
  have ypos : 0 < y := mem_Ioi.mp hy
  simp only [rpow_sub_one ypos.ne', smul_eq_mul]
  field_simp
lemma MeasureTheory.integral_comp_inv_I0i_haar (f : ℝ → 𝕂) :
    ∫ (y : ℝ) in Ioi 0, f (1 / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  have := integral_comp_rpow_Ioi (fun y ↦ f y / y) (p := -1) (by simp)
  rw [← this, setIntegral_congr_fun (by simp)]
  intro y hy
  have : (y : 𝕂) ≠ 0 := (RCLike.ofReal_ne_zero).mpr <| LT.lt.ne' hy
  simp only [abs_neg, abs_one, rpow_neg_one, map_inv₀, div_inv_eq_mul,
    RCLike.real_smul_eq_coe_mul, RCLike.algebraMap_eq_ofReal]
  ring_nf
  simp [field]
lemma MeasureTheory.integral_comp_div_I0i_haar
    (f : ℝ → 𝕂) {a : ℝ} (ha : 0 < a) :
    ∫ (y : ℝ) in Ioi 0, f (a / y) / y = ∫ (y : ℝ) in Ioi 0, f y / y := by
  calc
    _ = ∫ (y : ℝ) in Ioi 0, f (a * y) / y := ?_
    _ = _ := integral_comp_mul_left_I0i_haar f ha
  convert (integral_comp_inv_I0i_haar fun y ↦ f (a * (1 / y))).symm using 4
  · rw [mul_one_div]
  · rw [one_div_one_div]
@[simp]
lemma Function.support_abs {α : Type*} (f : α → 𝕂) :
    (fun x ↦ ‖f x‖).support = f.support := by
  simp only [support, ne_eq]; simp_rw [norm_ne_zero_iff]
@[simp]
lemma Function.support_ofReal {f : ℝ → ℝ} :
    (fun x ↦ ((f x) : ℂ)).support = f.support := by
  apply Function.support_comp_eq (g := ofReal); simp
lemma Function.support_mul_subset_of_subset {s : Set ℝ} {f g : ℝ → 𝕂}
    (fSupp : f.support ⊆ s) : (f * g).support ⊆ s := by
  simp_rw [support_mul', inter_subset, subset_union_of_subset_right fSupp]
lemma Function.support_deriv_subset_Icc {a b : ℝ} {f : ℝ → 𝕂}
    (fSupp : f.support ⊆ Set.Icc a b) :
    (deriv f).support ⊆ Set.Icc a b := by
    have := support_deriv_subset (f := fun x ↦ f x)
    dsimp [tsupport] at this
    have := subset_trans this <| closure_mono fSupp
    rwa [closure_Icc] at this
lemma SetIntegral.integral_eq_integral_inter_of_support_subset {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t : Set ℝ} {f : ℝ → E} (h : f.support ⊆ t) (ht : MeasurableSet t) :
    ∫ x in s, f x ∂μ = ∫ x in s ∩ t, f x ∂μ := by
  rw [← setIntegral_indicator ht, indicator_eq_self.2 h]
lemma SetIntegral.integral_eq_integral_inter_of_support_subset_Icc {a b} {μ : Measure ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {f : ℝ → E} (h : f.support ⊆ Icc a b) (hs : Icc a b ⊆ s) :
    ∫ x in s, f x ∂μ = ∫ x in Icc a b, f x ∂μ := by
  rw [SetIntegral.integral_eq_integral_inter_of_support_subset h measurableSet_Icc,
      inter_eq_self_of_subset_right hs]
lemma intervalIntegral.norm_integral_le_of_norm_le_const' {a b C : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hab : a ≤ b) (h : ∀ x ∈ (Icc a b), ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  exact fun x hx ↦ h x <| mem_Icc_of_Ioc <| uIoc_of_le hab ▸ hx
lemma Filter.TendstoAtZero_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂) (ha : 0 < a)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f (𝓝[>]0) (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioo_mem_nhdsGT ha] with c hc; replace hc := (mem_Ioo.mp hc).2
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp
lemma Filter.TendstoAtTop_of_support_in_Icc {a b : ℝ} (f : ℝ → 𝕂)
    (fSupp : f.support ⊆ Set.Icc a b) :
    Tendsto f atTop (𝓝 0) := by
  apply Tendsto.comp (tendsto_nhds_of_eventually_eq ?_) tendsto_id
  filter_upwards [Ioi_mem_atTop b] with c hc; rw [mem_Ioi] at hc
  have h : c ∉ Icc a b := fun h ↦ by linarith [mem_Icc.mp h]
  convert mt (Function.support_subset_iff.mp fSupp c) h; simp
lemma deriv.ofReal_comp' {f : ℝ → ℝ} :
    deriv (fun x : ℝ ↦ (f x : ℂ)) = (fun x ↦ ((deriv f) x : ℂ)) :=
  funext fun _ ↦ deriv.ofReal_comp
lemma PartialIntegration (f g : ℝ → ℂ)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0))
    (gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0))
    (lim_at_zero : Tendsto (f * g) (𝓝[>] 0) (𝓝 0))
    (lim_at_inf : Tendsto (f * g) atTop (𝓝 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  simpa using integral_Ioi_mul_deriv_eq_deriv_mul
    (fun x hx ↦ fDiff.hasDerivAt (Ioi_mem_nhds hx))
    (fun x hx ↦ gDiff.hasDerivAt (Ioi_mem_nhds hx))
    fDerivgInt gDerivfInt lim_at_zero lim_at_inf
lemma PartialIntegration_of_support_in_Icc {a b : ℝ} (f g : ℝ → ℂ) (ha : 0 < a)
    (h : a ≤ b)
    (fSupp : f.support ⊆ Set.Icc a b)
    (fDiff : DifferentiableOn ℝ f (Ioi 0))
    (gDiff : DifferentiableOn ℝ g (Ioi 0))
    (fderivCont : ContinuousOn (deriv f) (Ioi 0))
    (gderivCont : ContinuousOn (deriv g) (Ioi 0)) :
    ∫ x in Ioi 0, f x * deriv g x = -∫ x in Ioi 0, deriv f x * g x := by
  have Icc_sub : Icc a b ⊆ Ioi 0 := (Icc_subset_Ioi_iff h).mpr ha
  have fderivSupp := Function.support_deriv_subset_Icc fSupp
  have fgSupp : (f * g).support ⊆ Icc a b := Function.support_mul_subset_of_subset fSupp
  have fDerivgInt : IntegrableOn (f * deriv g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fSupp).mp
    exact fDiff.continuousOn.mono Icc_sub |>.mul (gderivCont.mono Icc_sub) |>.integrableOn_Icc
  have gDerivfInt : IntegrableOn (deriv f * g) (Ioi 0) := by
    apply (integrableOn_iff_integrable_of_support_subset <|
           Function.support_mul_subset_of_subset fderivSupp).mp
    exact fderivCont.mono Icc_sub |>.mul (gDiff.continuousOn.mono Icc_sub) |>.integrableOn_Icc
  have lim_at_zero : Tendsto (f * g) (𝓝[>]0) (𝓝 0) :=
    TendstoAtZero_of_support_in_Icc (f * g) ha fgSupp
  have lim_at_inf : Tendsto (f * g) atTop (𝓝 0) := TendstoAtTop_of_support_in_Icc (f * g) fgSupp
  apply PartialIntegration f g fDiff gDiff fDerivgInt gDerivfInt lim_at_zero lim_at_inf
noncomputable def MellinConvolution (f g : ℝ → 𝕂) (x : ℝ) : 𝕂 :=
  ∫ y in Ioi 0, f y * g (x / y) / y
lemma MellinConvolutionSymmetric (f g : ℝ → 𝕂) {x : ℝ} (xpos : 0 < x) :
    MellinConvolution f g x = MellinConvolution g f x := by
  unfold MellinConvolution
  calc
    _ = ∫ y in Ioi 0, f (y * x) * g (1 / y) / y := ?_
    _ = _ := ?_
  · rw [← integral_comp_mul_right_I0i_haar (fun y ↦ f y * g (x / y)) xpos]
    simp [div_mul_cancel_right₀ <| ne_of_gt xpos]
  · convert (integral_comp_inv_I0i_haar fun y ↦ f (y * x) * g (1 / y)).symm using 3
    rw [one_div_one_div, mul_comm, mul_comm_div, one_mul]
lemma MellinConvolutionTransform (f g : ℝ → ℂ) (s : ℂ)
    (hf : IntegrableOn (fun x y ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)).uncurry
      (Ioi 0 ×ˢ Ioi 0)) :
    mellin (MellinConvolution f g) s = mellin f s * mellin g s := by
  dsimp [mellin, MellinConvolution]
  set f₁ : ℝ × ℝ → ℂ :=
    fun ⟨x, y⟩ ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)
  calc
    _ = ∫ (x : ℝ) in Ioi 0, ∫ (y : ℝ) in Ioi 0, f₁ (x, y) := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0, f₁ (x, y) :=
        setIntegral_integral_swap _ hf
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x / y) / ↑y * ↑x ^ (s - 1) := rfl
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * g (x * y / y) / ↑y * ↑(x * y) ^ (s - 1) * y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, ∫ (x : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * (g x * ↑x ^ (s - 1)) := ?_
    _ = ∫ (y : ℝ) in Ioi 0,
        f y * ↑y ^ (s - 1) * ∫ (x : ℝ) in Ioi 0, g x * ↑x ^ (s - 1) := ?_
    _ = _ := integral_mul_const _ _
  <;> try (rw [setIntegral_congr_fun (by simp)]; intro y hy; simp only [ofReal_mul])
  · simp only [integral_mul_const, f₁, mul_comm]
  · simp only [integral_mul_const]
    have := integral_comp_mul_right_Ioi
      (fun x ↦ f y * g (x / y) / (y : ℂ) * (x : ℂ) ^ (s - 1)) 0 hy
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := slitPlane_ne_zero (Or.inl hy)
    field_simp at this ⊢
    simp only [ofReal_mul, one_div, mul_zero, real_smul, ofReal_inv, field] at this ⊢
    rw [← this]
    field_simp
    congr with x
    ring_nf
  · rw [setIntegral_congr_fun (by simp)]
    intro x hx
    have y_ne_zeroℝ : y ≠ 0 := ne_of_gt (mem_Ioi.mp hy)
    have y_ne_zeroℂ : (y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zeroℝ
    field_simp
    rw [mul_cpow_ofReal_nonneg hy.le hx.le]
    ring
  · apply integral_const_mul
  · congr <;> ext <;> ring
lemma MellinOfPsi_aux {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ (x : ℝ) in Ioi 0, (ν x) * (x : ℂ) ^ (s - 1) =
    - (1 / s) * ∫ (x : ℝ) in Ioi 0, (deriv ν x) * (x : ℂ) ^ s := by
  let g (s : ℂ) := fun (x : ℝ)  ↦ x ^ s / s
  have gderiv {s : ℂ} (hs : s ≠ 0) {x: ℝ} (hx : x ∈ Ioi 0) :
      deriv (g s) x = x ^ (s - 1) := by
    have := HasDerivAt.cpow_const (c := s) (hasDerivAt_id (x : ℂ)) (Or.inl hx)
    simp_rw [mul_one, id_eq] at this
    rw [deriv_div_const, deriv.comp_ofReal (e := fun x ↦ x ^ s)]
    · rw [this.deriv, mul_div_right_comm, div_self hs, one_mul]
    · apply hasDerivAt_deriv_iff.mp
      simp only [this.deriv, this]
  calc
    _ =  ∫ (x : ℝ) in Ioi 0, ↑(ν x) * deriv (@g s) x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv (fun x ↦ ↑(ν x)) x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * @g s x := ?_
    _ = -∫ (x : ℝ) in Ioi 0, deriv ν x * x ^ s / s := by simp only [mul_div, g]
    _ = _ := ?_
  · rw [setIntegral_congr_fun (by simp)]
    intro _ hx
    simp only [gderiv hs hx]
  · apply PartialIntegration_of_support_in_Icc (ν ·) (g s)
      (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
    · simpa only [Function.support_subset_iff, ne_eq, ofReal_eq_zero]
    · exact (Differentiable.ofReal_comp_iff.mpr
        (diffν.differentiable (by norm_num))).differentiableOn
    · refine DifferentiableOn.div_const ?_ s
      intro a ha
      refine DifferentiableAt.comp_ofReal (e := fun x ↦ x ^ s) ?_ |>.differentiableWithinAt
      apply differentiableAt_fun_id.cpow (differentiableAt_const s) <| by exact Or.inl ha
    · simp only [deriv.ofReal_comp']
      exact continuous_ofReal.comp (diffν.continuous_deriv (by norm_num)) |>.continuousOn
    · apply ContinuousOn.congr (f := fun (x : ℝ) ↦ (x : ℂ) ^ (s - 1)) ?_
        fun x hx ↦ gderiv hs hx
      exact Continuous.continuousOn (by continuity) |>.cpow continuousOn_const (by simp)
  · congr; funext; congr
    apply (hasDerivAt_deriv_iff.mpr ?_).ofReal_comp.deriv
    exact diffν.contDiffAt.differentiableAt (by norm_num)
  · simp only [neg_mul, neg_inj]
    conv => lhs; rhs; intro; rw [← mul_one_div, mul_comm]
    rw [integral_const_mul]
lemma MellinOfPsi {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ C > 0, ∀ (σ₁ : ℝ) (_ : 0 < σ₁) (s : ℂ) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2),
    ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
  let f := fun (x : ℝ) ↦ ‖deriv ν x‖
  have cont : ContinuousOn f (Icc (1 / 2) 2) :=
    (Continuous.comp (by continuity) <| diffν.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨a, _, max⟩ := isCompact_Icc.exists_isMaxOn (f := f) (by norm_num) cont
  let σ₂ : ℝ := 2
  let C : ℝ := f a * 2 ^ σ₂ * (3 / 2)
  have mainBnd : ∀ (σ₁ : ℝ), 0 < σ₁ → ∀ (s : ℂ), σ₁ ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (ν x : ℂ)) s‖ ≤ C * ‖s‖⁻¹ := by
    intro σ₁ σ₁pos s hs₁ hs₂
    have s_ne_zero: s ≠ 0 := fun h ↦ by linarith [zero_re ▸ h ▸ hs₁]
    simp only [mellin, f, MellinOfPsi_aux diffν suppν s_ne_zero, norm_mul, smul_eq_mul, mul_comm]
    gcongr
    · simp
    calc
      _ ≤ ∫ (x : ℝ) in Ioi 0, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ = ∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖ := ?_
      _ ≤ ‖∫ (x : ℝ) in Icc (1 / 2) 2, ‖(deriv ν x * (x : ℂ) ^ s)‖‖ :=
          le_abs_self _
      _ ≤ _ := ?_
    · simp_rw [norm_integral_le_integral_norm]
    · apply SetIntegral.integral_eq_integral_inter_of_support_subset_Icc
      · simp only [Function.support_abs, Function.support_mul, Function.support_ofReal]
        apply subset_trans (by apply inter_subset_left) <| Function.support_deriv_subset_Icc suppν
      · exact (Icc_subset_Ioi_iff (by norm_num)).mpr (by norm_num)
    · have := intervalIntegral.norm_integral_le_of_norm_le_const' (C := f a * 2 ^ σ₂)
        (f := fun x ↦ f x * ‖(x : ℂ) ^ s‖) (a := (1 / 2 : ℝ)) ( b := 2) (by norm_num) ?_
      · simp only [Real.norm_eq_abs, norm_real, norm_mul] at this ⊢
        rwa [(by norm_num: |(2 : ℝ) - 1 / 2| = 3 / 2),
            intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc] at this
      · intro x hx;
        have f_bound := isMaxOn_iff.mp max x hx
        have pow_bound : ‖(x : ℂ) ^ s‖ ≤ 2 ^ σ₂ := by
          rw [norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Icc.mp hx])]
          have xpos : 0 ≤ x := by linarith [(mem_Icc.mp hx).1]
          have h := rpow_le_rpow xpos (mem_Icc.mp hx).2 (by linarith : 0 ≤ s.re)
          exact le_trans h <| rpow_le_rpow_of_exponent_le (by norm_num) hs₂
        convert! mul_le_mul f_bound pow_bound (norm_nonneg _) ?_ using 1 <;> simp [f]
  have Cnonneg : 0 ≤ C := by
    have hh := mainBnd 1 (by norm_num) ((3 : ℂ) / 2) (by norm_num) (by norm_num)
    have hhh : 0 ≤ ‖mellin (fun x ↦ (ν x : ℂ)) ((3 : ℂ) / 2)‖ := by positivity
    have hhhh : 0 < ‖(3 : ℂ) / 2‖⁻¹ := by norm_num
    have := hhh.trans hh
    exact (mul_nonneg_iff_of_pos_right hhhh).mp this
  by_cases CeqZero : C = 0
  · refine ⟨1, by linarith, ?_⟩
    intro ε εpos s hs₁ hs₂
    have := mainBnd ε εpos s hs₁ hs₂
    rw [CeqZero, zero_mul] at this
    have : 0 ≤ 1 * ‖s‖⁻¹ := by positivity
    linarith
  · exact ⟨C, lt_of_le_of_ne Cnonneg fun a ↦ CeqZero (id (Eq.symm a)), mainBnd⟩
noncomputable def DeltaSpike (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun x ↦ ν (x ^ (1 / ε)) / ε
lemma DeltaSpikeMass {ν : ℝ → ℝ} (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ}
    (εpos : 0 < ε) : ∫ x in Ioi 0, ((DeltaSpike ν ε) x) / x = 1 :=
  calc
    _ = ∫ (x : ℝ) in Ioi 0, (|1/ε| * x ^ (1 / ε - 1)) •
      ((fun z ↦ (ν z) / z) (x ^ (1 / ε))) := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards with x hx
      simp only [smul_eq_mul, abs_of_pos (one_div_pos.mpr εpos)]
      symm; calc
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε)) * x ^ (1 / ε - 1) * (1 / ε) := by ring
        _ = _ := by rw [rpow_sub hx, rpow_one]
        _ = (ν (x ^ (1 / ε)) / x ^ (1 / ε) * x ^ (1 / ε) / x) * (1/ ε) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt (rpow_pos_of_pos hx (1/ε)))]
        _ = (ν (x ^ (1 / ε)) / ε / x) := by ring
    _ = 1 := by
      rw [integral_comp_rpow_Ioi (fun z ↦ (ν z) / z), ← mass_one]
      simp only [ne_eq, div_eq_zero_iff, one_ne_zero, εpos.ne', or_self, not_false_eq_true]
lemma DeltaSpikeSupport_aux {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x).support ⊆ Icc (2 ^ (-ε)) (2 ^ ε) := by
  unfold DeltaSpike
  simp only [one_div, Function.support_subset_iff, ne_eq, ite_eq_left_iff, not_lt, div_eq_zero_iff,
    not_forall, exists_prop, mem_Icc, and_imp]
  intro x hx h; push Not at h
  have := suppν <| Function.mem_support.mpr h.1
  simp only [one_div, mem_Icc] at this
  have hl := (le_rpow_inv_iff_of_pos (by norm_num) hx εpos).mp this.1
  rw [inv_rpow (by norm_num) ε, ← rpow_neg (by norm_num)] at hl
  refine ⟨hl, (rpow_inv_le_iff_of_pos ?_ (by norm_num) εpos).mp this.2⟩
  linarith [(by apply rpow_nonneg (by norm_num) : 0 ≤ (2 : ℝ) ^ (-ε))]
lemma DeltaSpikeSupport' {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    DeltaSpike ν ε x ≠ 0 → x ∈ Icc (2 ^ (-ε)) (2 ^ ε) := by
  intro h
  have : (fun x ↦ if x < 0 then 0 else DeltaSpike ν ε x) x = DeltaSpike ν ε x := by
    simp [xnonneg]
  rw [← this] at h
  exact (Function.support_subset_iff.mp <| DeltaSpikeSupport_aux εpos suppν) _ h
lemma DeltaSpikeSupport {ν : ℝ → ℝ} {ε x : ℝ} (εpos : 0 < ε) (xnonneg : 0 ≤ x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    x ∉ Icc (2 ^ (-ε)) (2 ^ ε) → DeltaSpike ν ε x = 0 := by
  contrapose!; exact DeltaSpikeSupport' εpos xnonneg suppν
lemma DeltaSpikeContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ DeltaSpike ν ε x) := by
  apply diffν.continuous.comp (g := ν) _ |>.div_const
  exact continuous_id.rpow_const fun _ ↦ Or.inr <| div_nonneg (by norm_num) εpos.le
lemma DeltaSpikeOfRealContinuous {ν : ℝ → ℝ} {ε : ℝ} (εpos : 0 < ε)
    (diffν : ContDiff ℝ 1 ν) : Continuous (fun x ↦ (DeltaSpike ν ε x : ℂ)) :=
  continuous_ofReal.comp <| DeltaSpikeContinuous εpos diffν
theorem MellinOfDeltaSpike (ν : ℝ → ℝ) {ε : ℝ} (εpos : ε > 0) (s : ℂ) :
    mellin (fun x ↦ (DeltaSpike ν ε x : ℂ)) s = mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  unfold DeltaSpike
  push_cast
  rw [mellin_div_const, mellin_comp_rpow (fun x ↦ (ν x : ℂ)), abs_of_nonneg (by positivity)]
  simp only [one_div, inv_inv, ofReal_inv, div_inv_eq_mul, real_smul]
  rw [mul_div_cancel_left₀ _ (ne_zero_of_re_pos εpos)]
  ring_nf
lemma MellinOf1 (s : ℂ) (h : s.re > 0) :
    mellin ((fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0)) s = 1 / s := by
  have he : (fun x : ℝ ↦ if 0 < x ∧ x ≤ 1 then (1 : ℂ) else 0) =
      Set.indicator (Set.Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) := by
    funext x
    by_cases hx : 0 < x ∧ x ≤ 1
    · rw [if_pos hx, Set.indicator_of_mem (show x ∈ Set.Ioc 0 1 from hx)]
    · rw [if_neg hx, Set.indicator_of_notMem (show x ∉ Set.Ioc 0 1 from hx)]
  rw [he]
  exact (hasMellin_one_Ioc h).right
noncomputable def Smooth1 (ν : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  MellinConvolution (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) (DeltaSpike ν ε)
lemma Smooth1Properties_estimate {ε : ℝ} (εpos : 0 < ε) :
    (1 - 2 ^ (-ε)) / ε < Real.log 2 := by
  apply (div_lt_iff₀' εpos).mpr
  have : 1 - 1 / (2 : ℝ) ^ ε = ((2 : ℝ) ^ ε - 1) / (2 : ℝ) ^ ε := by
    rw [sub_div, div_self (by positivity)]
  rw [← Real.log_rpow (by norm_num), rpow_neg (by norm_num), inv_eq_one_div (2 ^ ε), this]
  set c := (2 : ℝ) ^ ε
  have hc : 1 < c := by
    rw [← rpow_zero (2 : ℝ)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num) εpos
  apply (div_lt_iff₀' (by positivity)).mpr <| lt_sub_iff_add_lt'.mp ?_
  let f := (fun x ↦ x * Real.log x - x)
  rw [(by simp [f] : -1 = f 1), (by simp [f] : c * Real.log c - c = f c)]
  have mono: StrictMonoOn f <| Ici 1 := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · apply continuousOn_id.mul (continuousOn_id.log ?_) |>.sub continuousOn_id
      intro x hx; simp only [mem_Ici] at hx; simp only [id_eq, ne_eq]; linarith
    · intro x hx; simp only [nonempty_Iio, interior_Ici', mem_Ioi] at hx
      dsimp only [f]
      rw [deriv_fun_sub, deriv_fun_mul, Real.deriv_log, deriv_id'', one_mul, mul_inv_cancel₀]
      · simp [log_pos hx]
      · linarith
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_log_iff, ne_eq]; linarith
      · exact differentiableAt_fun_id.mul <| differentiableAt_fun_id.log (by linarith)
      · simp only [differentiableAt_fun_id]
  exact mono (by rw [mem_Ici]) (mem_Ici.mpr <| le_of_lt hc) hc
lemma Smooth1Properties_below_aux {x ε : ℝ} (hx : x ≤ 1 - Real.log 2 * ε) (εpos : 0 < ε) :
    x < 2 ^ (-ε) := by
  calc
    x ≤ 1 - Real.log 2 * ε := hx
    _ < 2 ^ (-ε) := ?_
  rw [sub_lt_iff_lt_add, add_comm, ← sub_lt_iff_lt_add]
  exact (div_lt_iff₀ εpos).mp <| Smooth1Properties_estimate εpos
lemma Smooth1Properties_below {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∃ (c : ℝ), 0 < c ∧ c = Real.log 2 ∧
      ∀ (ε x) (_ : 0 < ε), 0 < x → x ≤ 1 - c * ε → Smooth1 ν ε x = 1 := by
  set c := Real.log 2; use c
  refine ⟨log_pos (by norm_num), rfl, ?_⟩
  intro ε x εpos xpos hx
  have hx2 := Smooth1Properties_below_aux hx εpos
  rewrite [← DeltaSpikeMass mass_one εpos]
  unfold Smooth1 MellinConvolution
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        indicator (Ioc 0 1) (fun y ↦ DeltaSpike ν ε (x / y) / ↑y) y := ?_
    _ = ∫ (y : ℝ) in Ioi 0, DeltaSpike ν ε (x / y) / y := ?_
    _ = _ := integral_comp_div_I0i_haar (fun y ↦ DeltaSpike ν ε y) xpos
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    by_cases h : y ≤ 1 <;> simp [indicator, mem_Ioi.mp hy, h]
  · rw [setIntegral_congr_fun (by simp)]
    intro y hy
    have : y ≠ 0 := by
      rintro rfl
      simp at hy
    simp only [indicator_apply_eq_self, mem_Ioc, not_and, not_le, div_eq_zero_iff, this, or_false]
    intro hy2; replace hy2 := hy2 <| mem_Ioi.mp hy
    apply DeltaSpikeSupport εpos ?_ suppν
    · simp only [mem_Icc, not_and, not_le]; intro
      linarith [(by apply (div_lt_iff₀ (by linarith)).mpr; nlinarith : x / y < 2 ^ (-ε))]
    · rw [le_div_iff₀ (by linarith), zero_mul]; exact xpos.le
lemma Smooth1Properties_above_aux {x ε : ℝ} (hx : 1 + (2 * Real.log 2) * ε ≤ x)
    (hε : ε ∈ Ioo 0 1) :
    2 ^ ε < x := by
  calc
    x ≥ 1 + (2 * Real.log 2) * ε := hx
    _ > 2 ^ ε := ?_
  refine lt_add_of_sub_left_lt <| (div_lt_iff₀ hε.1).mp ?_
  calc
    2 * Real.log 2 > 2 * (1 - 2 ^ (-ε)) / ε := ?_
    _ > 2 ^ ε * (1 - 2 ^ (-ε)) / ε := ?_
    _ = (2 ^ ε - 1) / ε := ?_
  · field_simp
    exact Smooth1Properties_estimate hε.1
  · have : (2 : ℝ) ^ ε < 2 := by
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hε.2
      rwa [Real.rpow_one] at h
    have pos: 0 < (1 - 2 ^ (-ε)) / ε := by
      refine div_pos ?_ hε.1
      rw [sub_pos]
      have h := rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) (neg_lt_zero.mpr hε.1)
      rwa [Real.rpow_zero] at h
    have := (mul_lt_mul_iff_left₀ pos).mpr this
    ring_nf at this ⊢
    exact this
  · have : (2 : ℝ) ^ ε * (2 : ℝ) ^ (-ε) = (2 : ℝ) ^ (ε - ε) := by
      rw [← rpow_add (by norm_num), add_neg_cancel, sub_self]
    conv => lhs; lhs; ring_nf; rhs; simp [this]
lemma Smooth1Properties_above_aux2 {x y ε : ℝ} (hε : ε ∈ Ioo 0 1) (hy : y ∈ Ioc 0 1)
  (hx2 : 2 ^ ε < x) :
    2 < (x / y) ^ (1 / ε) := by
  obtain ⟨εpos, ε1⟩ := hε
  obtain ⟨ypos, y1⟩ := hy
  calc
    _ > (2 ^ ε / y) ^ (1 / ε) := ?_
    _ = 2 / y ^ (1 / ε) := ?_
    _ ≥ 2 / y := ?_
    _ ≥ 2 := ?_
  · rw [gt_iff_lt, div_rpow, div_rpow, lt_div_iff₀, mul_comm_div, div_self, mul_one]
    <;> try positivity
    · exact rpow_lt_rpow (by positivity) hx2 (by positivity)
    · exact LT.lt.le <| lt_trans (by positivity) hx2
  · rw [div_rpow, ← rpow_mul, mul_div_cancel₀ 1 <| ne_of_gt εpos, rpow_one] <;> positivity
  · have : y ^ (1 / ε) ≤ y := by
      nth_rewrite 2 [← rpow_one y]
      exact rpow_le_rpow_of_exponent_ge ypos y1 (by linarith [one_lt_one_div εpos ε1])
    have pos : 0 < y ^ (1 / ε) := rpow_pos_of_pos ypos _
    rw [ge_iff_le, div_le_iff₀, div_mul_eq_mul_div, le_div_iff₀', mul_comm] <;> try linarith
  · rw [ge_iff_le, le_div_iff₀ <| ypos]; exact (mul_le_iff_le_one_right zero_lt_two).mpr y1
lemma Smooth1Properties_above {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ (c : ℝ), 0 < c ∧ c = 2 * Real.log 2 ∧
      ∀ (ε x) (_ : ε ∈ Ioo 0 1), 1 + c * ε ≤ x → Smooth1 ν ε x = 0 := by
  set c := 2 * Real.log 2; use c
  constructor
  · simp only [c, zero_lt_two, mul_pos_iff_of_pos_left]; exact log_pos (by norm_num)
  constructor
  · rfl
  intro ε x hε hx
  have hx2 := Smooth1Properties_above_aux hx hε
  unfold Smooth1 MellinConvolution
  simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have ypos := mem_Ioi.mp hy
  by_cases y1 : y ≤ 1
  swap
  · simp [ypos, y1]
  simp only [mem_Ioi.mp hy, y1, and_self, ↓reduceIte, div_eq_zero_iff]; left
  apply DeltaSpikeSupport hε.1 ?_ suppν
  on_goal 1 =>
    simp only [mem_Icc, not_and, not_le]
  on_goal 2 =>
    suffices h : 2 ^ ε < x / y by
      linarith [(by apply rpow_pos_of_pos (by norm_num) : 0 < (2 : ℝ) ^ ε)]
  all_goals
  try intro
  have : x / y = ((x / y) ^ (1 / ε)) ^ ε := by
    rw [← rpow_mul]
    simp only [one_div, inv_mul_cancel₀ (ne_of_gt hε.1), rpow_one]
    apply div_nonneg_iff.mpr; left;
    exact ⟨(le_trans (rpow_pos_of_pos (by norm_num) ε).le) hx2.le, ypos.le⟩
  rw [this]
  refine rpow_lt_rpow (by norm_num) ?_ hε.1
  exact Smooth1Properties_above_aux2 hε ⟨ypos, y1⟩ hx2
lemma DeltaSpikeNonNeg_of_NonNeg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
     {x ε : ℝ} (xpos : 0 < x) (εpos : 0 < ε) :
    0 ≤ DeltaSpike ν ε x := by
  dsimp [DeltaSpike]
  have : 0 < x ^ (1 / ε) := by positivity
  have : 0 ≤ ν (x ^ (1 / ε)) := νnonneg _ this
  positivity
lemma MellinConvNonNeg_of_NonNeg {f g : ℝ → ℝ} (f_nonneg : ∀ x > 0, 0 ≤ f x)
    (g_nonneg : ∀ x > 0, 0 ≤ g x) {x : ℝ} (xpos : 0 < x) :
    0 ≤ MellinConvolution f g x := by
  dsimp [MellinConvolution]
  apply MeasureTheory.setIntegral_nonneg
  · exact measurableSet_Ioi
  · intro y ypos; simp only [mem_Ioi] at ypos
    have : 0 ≤ f y := f_nonneg _ ypos
    have : 0 < x / y := by positivity
    have : 0 ≤ g (x / y) := g_nonneg _ this
    positivity
lemma Smooth1Nonneg {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x) {ε x : ℝ}
    (xpos : 0 < x) (εpos : 0 < ε) : 0 ≤ Smooth1 ν ε x := by
  dsimp [Smooth1]
  apply MellinConvNonNeg_of_NonNeg ?_ ?_ xpos
  · intro y hy; by_cases h : y ≤ 1 <;> simp [h, hy]
  · intro y ypos; exact DeltaSpikeNonNeg_of_NonNeg νnonneg ypos εpos
lemma Smooth1LeOne_aux {x ε : ℝ} {ν : ℝ → ℝ} (xpos : 0 < x) (εpos : 0 < ε)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) :
    ∫ (y : ℝ) in Ioi 0, ν ((x / y) ^ (1 / ε)) / ε / y = 1 := by
    calc
      _ = ∫ (y : ℝ) in Ioi 0, (ν (y ^ (1 / ε)) / ε) / y := ?_
      _ = ∫ (y : ℝ) in Ioi 0, ν y / y := ?_
      _ = 1 := mass_one
    · have := integral_comp_div_I0i_haar (fun y ↦ ν ((x / y) ^ (1 / ε)) / ε) xpos
      convert! this.symm using 1
      congr; funext y; congr; field_simp [mul_comm]
    · have := integral_comp_rpow_I0i_haar_real (fun y ↦ ν y) (one_div_ne_zero εpos.ne')
      rw [← this, abs_of_pos <| one_div_pos.mpr εpos]
      field_simp
lemma Smooth1LeOne {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (mass_one : ∫ x in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) {x : ℝ} (xpos : 0 < x) :
    Smooth1 ν ε x ≤ 1 := by
  unfold Smooth1 MellinConvolution DeltaSpike
  have := Smooth1LeOne_aux xpos εpos mass_one
  calc
    _ = ∫ (y : ℝ) in Ioi 0,
        (fun y ↦ if y ∈ Ioc 0 1 then 1 else 0) y * (ν ((x / y) ^ (1 / ε)) / ε / y) := ?_
    _ ≤ ∫ (y : ℝ) in Ioi 0, (ν ((x / y) ^ (1 / ε)) / ε) / y := ?_
    _ = 1 := this
  · rw [setIntegral_congr_fun (by simp)]
    simp only [ite_mul, one_mul, zero_mul, RCLike.ofReal_real_eq_id, id_eq, mem_Ioc]
    intro y hy; aesop
  · refine setIntegral_mono_on ?_ (integrable_of_integral_eq_one this) (by simp) ?_
    · refine integrable_of_integral_eq_one this |>.bdd_mul ?_
        (ae_of_all _ <| by aesop)
      have : (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) =
          indicator (Ioc 0 1) (1 : ℝ → ℝ) := by
        aesop
      simp only [mem_Ioc, this, measurableSet_Ioc, aestronglyMeasurable_indicator_iff]
      exact aestronglyMeasurable_one
    · simp only [ite_mul, one_mul, zero_mul]
      intro y hy
      by_cases h : y ≤ 1
      · aesop
      field_simp
      simp only [mem_Ioc, h, and_false, ↓reduceIte, one_div, mul_zero]
      simp only [mem_Ioi] at hy
      apply div_nonneg
      · apply νnonneg; exact rpow_pos_of_pos (div_pos xpos <| mem_Ioi.mp hy) _
      · positivity
lemma MellinOfSmooth1a {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s =
      s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s) := by
  let f' : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x
  let f : ℝ → ℂ := fun x ↦ DeltaSpike ν ε x / x
  let g : ℝ → ℂ := fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0
  let F : ℝ × ℝ → ℂ := Function.uncurry fun x y ↦ f y * g (x / y) * (x : ℂ) ^ (s - 1)
  let S := {⟨x, y⟩ : ℝ × ℝ | 0 < x  ∧ x ≤ y ∧ 2 ^ (-ε) ≤ y ∧ y ≤ 2 ^ ε}
  let F' : ℝ × ℝ → ℂ := piecewise S (fun ⟨x, y⟩ ↦ f y * (x : ℂ) ^ (s - 1))
     (fun _ ↦ 0)
  let Tx := Ioc 0 ((2 : ℝ) ^ ε)
  let Ty := Icc ((2 : ℝ) ^ (-ε)) ((2 : ℝ) ^ ε)
  have Seq : S = (Tx ×ˢ Ty) ∩ {(x, y) : ℝ × ℝ | x ≤ y} := by
    ext ⟨x, y⟩; constructor
    · exact fun h ↦ ⟨⟨⟨h.1, le_trans h.2.1 h.2.2.2⟩, ⟨h.2.2.1, h.2.2.2⟩⟩, h.2.1⟩
    · exact fun h ↦  ⟨h.1.1.1, ⟨h.2, h.1.2.1, h.1.2.2⟩⟩
  have SsubI : S ⊆ Ioi 0 ×ˢ Ioi 0 :=
    fun z hz ↦ ⟨hz.1, lt_of_lt_of_le (by apply rpow_pos_of_pos; norm_num) hz.2.2.1⟩
  have SsubT: S ⊆ Tx ×ˢ Ty := by simp_rw [Seq, inter_subset_left]
  have Smeas : MeasurableSet S := by
    rw [Seq]; apply MeasurableSet.inter ?_ <| measurableSet_le measurable_fst measurable_snd
    simp [measurableSet_prod, Tx, Ty]
  have int_F: IntegrableOn F (Ioi 0 ×ˢ Ioi 0) := by
    apply IntegrableOn.congr_fun (f := F') ?_ ?_ (by simp [measurableSet_prod]); swap
    · simp only [F, F', f, g, mul_ite, mul_one, mul_zero]
      intro ⟨x, y⟩ hz
      by_cases hS : ⟨x, y⟩ ∈ S <;> simp only [hS, piecewise]
      <;> simp only [mem_prod, mem_Ioi, mem_ofPred_eq, not_and, not_le, S] at hz hS
      · simp [div_pos hz.1 hz.2, (div_le_one hz.2).mpr hS.2.1]
      · by_cases hxy : x / y ≤ 1
        swap
        · simp [hxy]
        have hy : y ∉ Icc (2 ^ (-ε)) (2 ^ ε) := by
          simp only [mem_Icc, not_and, not_le]; exact hS hz.1 <| (div_le_one hz.2).mp hxy
        simp [DeltaSpikeSupport εpos hz.2.le suppν hy]
    · apply Integrable.piecewise Smeas ?_ integrableOn_zero
      simp only [IntegrableOn, Measure.restrict_restrict_of_subset SsubI]
      apply MeasureTheory.Integrable.mono_measure ?_
      · apply MeasureTheory.Measure.restrict_mono' SsubT.eventuallyLE le_rfl
      have : volume.restrict (Tx ×ˢ Ty) = (volume.restrict Tx).prod (volume.restrict Ty) := by
        rw [Measure.prod_restrict, MeasureTheory.Measure.volume_eq_prod]
      erw [this]; conv => lhs; intro; rw [mul_comm]
      apply MeasureTheory.Integrable.mul_prod (f := fun x ↦ (x : ℂ) ^ (s - 1))
        (μ := Measure.restrict volume Tx)
      · simp only [Tx]
        rw [← IntegrableOn, integrableOn_Ioc_iff_integrableOn_Ioo,
          intervalIntegral.integrableOn_Ioo_cpow_iff]
        · simp [hs]
        · apply rpow_pos_of_pos (by norm_num)
      · apply (ContinuousOn.div ?_ ?_ ?_).integrableOn_compact isCompact_Icc
        · exact (DeltaSpikeOfRealContinuous εpos diffν).continuousOn
        · exact continuous_ofReal.continuousOn
        · intro x hx; simp only [mem_Icc] at hx; simp only [ofReal_ne_zero]
          linarith [(by apply rpow_pos_of_pos (by norm_num) : (0 : ℝ) < 2 ^ (-ε))]
  have : mellin (MellinConvolution g f') s = mellin g s * mellin f' s := by
    rw [mul_comm, ← MellinConvolutionTransform f' g s
      (by convert int_F using 1; simp only [f', F, f]; field_simp)]
    dsimp [mellin]; rw [setIntegral_congr_fun (by simp)]
    intro x hx; simp_rw [MellinConvolutionSymmetric _ _ <| mem_Ioi.mp hx]
  convert! this using 1
  · congr; funext x; convert! integral_ofReal.symm
    simp only [MellinConvolution, RCLike.ofReal_div, ite_mul, one_mul, zero_mul, @apply_ite ℝ ℂ,
      algebraMap.coe_zero, g]; rfl
  · rw [MellinOf1 s hs, MellinOfDeltaSpike ν εpos s]
    simp
lemma MellinOfSmooth1b {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Set.Icc (1 / 2) 2) :
    ∃ (C : ℝ) (_ : 0 < C), ∀ (σ₁ : ℝ) (_ : 0 < σ₁)
    (s) (_ : σ₁ ≤ s.re) (_ : s.re ≤ 2) (ε : ℝ) (_ : 0 < ε) (_ : ε < 1),
    ‖mellin (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfPsi diffν suppν
  refine ⟨C, Cpos, ?_⟩
  intro σ₁ σ₁pos s hs1 hs2 ε εpos ε_lt_one
  rw [MellinOfSmooth1a diffν suppν εpos <| lt_of_le_of_lt' hs1 σ₁pos]
  have hh1 : ε * σ₁ ≤ (ε * s).re := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  have hh2 : (ε * s).re ≤ 2 := by
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith
  calc
    ‖s⁻¹ * mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ =
        ‖s⁻¹‖ * ‖mellin (fun x ↦ (ν x : ℂ)) (ε * s)‖ := by simp
    _                        ≤ ‖s⁻¹‖ * (C * (ε * ‖s‖)⁻¹) := by
      gcongr
      convert! hC (ε * σ₁) (by positivity) (ε * s) hh1 hh2
      simp [abs_eq_self.mpr εpos.le]
    _                        = C * (ε * ‖s‖ ^ 2)⁻¹ := by
      simp only [norm_inv, mul_inv_rev]
      ring
lemma Smooth1ContinuousAt {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : SmoothingF.support ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (εpos : 0 < ε) {y : ℝ} (ypos : 0 < y) :
    ContinuousAt (fun x ↦ Smooth1 SmoothingF ε x) y := by
  apply ContinuousAt.congr
    (f := (fun x ↦ MellinConvolution (DeltaSpike SmoothingF ε)
      (fun x ↦ if 0 < x ∧ x ≤ 1 then 1 else 0) x)) _
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply MellinConvolutionSymmetric _ _ hx
  apply continuousAt_of_dominated (bound := (fun x ↦ 2 ^ ε * DeltaSpike SmoothingF ε x))
  · filter_upwards [lt_mem_nhds ypos] with x hx
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · apply Measurable.mul
      · exact Continuous.measurable <| DeltaSpikeContinuous εpos diffSmoothingF
      · apply Measurable.ite _ (by fun_prop) (by fun_prop)
        apply MeasurableSet.congr (s := Ici x) (by measurability)
        ext a
        constructor
        · intro ha
          have apos : 0 < a := lt_of_lt_of_le hx ha
          constructor
          · exact div_pos hx apos
          · exact (div_le_one apos).mpr ha
        · intro ha
          have : 0 < a := (div_pos_iff_of_pos_left hx).mp ha.1
          exact (div_le_one this).mp ha.2
    · fun_prop
  · filter_upwards [lt_mem_nhds ypos] with x hx
    filter_upwards [ae_restrict_mem (by measurability)] with t ht
    simp only [mul_ite, mul_one, mul_zero, RCLike.ofReal_real_eq_id, id_eq, norm_div, norm_eq_abs]
    by_cases! h : DeltaSpike SmoothingF ε t = 0
    · simp [h]
    have := DeltaSpikeSupport' εpos ht.le suppSmoothingF h
    have dsnonneg : 0 ≤ DeltaSpike SmoothingF ε t := by
      apply DeltaSpikeNonNeg_of_NonNeg <;> assumption
    calc
      _ ≤ |DeltaSpike SmoothingF ε t| / |t| := by
        gcongr
        · split_ifs with h
          · apply le_refl
          · exact dsnonneg
      _ ≤ _ := by
        rw [_root_.abs_of_nonneg dsnonneg, mul_comm, div_eq_mul_one_div, _root_.abs_of_pos ht]
        gcongr
        apply (one_div_le ht (by bound)).mpr
        · convert this.1 using 1
          rw [div_eq_iff (by positivity), ← rpow_add (by norm_num), neg_add_cancel, rpow_zero]
  · apply Integrable.const_mul
    apply (integrable_indicator_iff (by measurability)).mp
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (2 ^ (-ε)) (2 ^ ε)) _).mp
    · apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply ContinuousOn.congr  (f := DeltaSpike SmoothingF ε)
      · apply Continuous.continuousOn
        apply DeltaSpikeContinuous<;> assumption
      · intro x hx
        have : x ∈ Ioi 0 := by
          apply mem_Ioi.mpr
          apply lt_of_lt_of_le (by bound) hx.1
        rw [indicator, if_pos this]
    · unfold indicator
      simp_rw [mem_Ioi]
      apply Function.support_subset_iff.mpr
      simp only [ne_eq, ite_eq_right_iff, Classical.not_imp, mem_Icc, and_imp]
      intro x hx
      apply DeltaSpikeSupport' εpos hx.le suppSmoothingF
  · have : ∀ᵐ (a : ℝ) ∂volume.restrict (Ioi 0), a ≠ y := by
      apply ae_iff.mpr
      simp
    filter_upwards [ae_restrict_mem (by measurability), this] with x hx hx2
    simp only [mem_Ioi] at hx
    apply ContinuousAt.div_const
    apply ContinuousAt.mul (by fun_prop)
    have : (fun x_1 ↦ if 0 < x_1 / x ∧ x_1 / x ≤ 1 then 1 else 0) =
        (Ioc 0 x).indicator (fun _ ↦ (1 : ℝ)) := by
      ext t
      unfold indicator
      simp [div_pos_iff_of_pos_right, div_le_one₀, hx]
    rw [this]
    apply ContinuousOn.continuousAt_indicator (by fun_prop)
    simp [frontier_Ioc hx, ypos.ne', hx2.symm]
lemma Smooth1MellinConvergent {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) : MellinConvergent (fun x ↦ (Smooth1 Ψ ε x : ℂ)) s := by
  apply mellinConvergent_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx
lemma Smooth1MellinDifferentiable {Ψ : ℝ → ℝ} {ε : ℝ} (diffΨ : ContDiff ℝ 1 Ψ)
    (suppΨ : Ψ.support ⊆ Icc (1 / 2) 2) (hε : ε ∈ Ioo 0 1)
    (Ψnonneg : ∀ x > 0, 0 ≤ Ψ x) (mass_one : ∫ x in Ioi 0, Ψ x / x = 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin (fun x ↦ (Smooth1 Ψ ε x : ℂ))) s := by
  apply mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one _ _ _ hs
  · apply ContinuousOn.locallyIntegrableOn _ (by measurability)
    apply continuousOn_of_forall_continuousAt
    exact fun x hx ↦ Smooth1ContinuousAt diffΨ Ψnonneg suppΨ hε.1 hx |>.ofReal
  · rw [Asymptotics.isBigO_iff]
    use 1
    obtain ⟨c, cpos, ceq, hc⟩ := Smooth1Properties_above suppΨ
    filter_upwards [eventually_ge_atTop (1 + c * ε)] with x hx
    rw [hc _ _ hε hx]
    simp only [ofReal_zero, norm_zero, neg_mul, one_mul, norm_eq_abs, abs_exp]
    bound
  · rw [Asymptotics.isBigO_iff]
    use 1
    filter_upwards [eventually_mem_nhdsWithin] with x hx
    simp only [norm_real, norm_eq_abs, neg_zero, rpow_zero, one_mem, CStarRing.norm_of_mem_unitary,
      mul_one]
    rw [_root_.abs_of_nonneg <| Smooth1Nonneg Ψnonneg hx hε.1]
    exact Smooth1LeOne Ψnonneg mass_one hε.1 hx
end
/-! ## LeanLab.PNTPort.StrongPNT.Mathlib.Algebra.Notation.Support -/
section
namespace Function
variable {α : Type*} [Zero α]
theorem support_id : support (id : α → α) = {0}ᶜ := by
  ext; simp
theorem support_id' {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ :=
  support_id
end Function
end
/-! ## LeanLab.PNTPort.StrongPNT.SmoothExistence -/
section
open MeasureTheory Set Real
open scoped ContDiff
lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]
lemma SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, Function.support_id']
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith
end
/-! ## LeanLab.PNTPort.StrongPNT.EulerMaclaurin -/
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  exact ((measurable_id.sub (measurable_from_nat.comp Nat.measurable_floor)).sub measurable_const).aestronglyMeasurable
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (B1 t : 𝕜)) volume :=
    RCLike.continuous_ofReal.comp_aestronglyMeasurable aestronglyMeasurable_B1
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) hmeas (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end
/-! ## LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles -/
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x x₁ x₂ y y₁ y₂ σ : ℝ}
noncomputable def HIntegral (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
noncomputable def VIntegral (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
noncomputable def RectangleIntegral (f : ℂ → E) (z w : ℂ) : E :=
    HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im +
    VIntegral f w.re z.im w.im - VIntegral f z.re z.im w.im
noncomputable def VerticalIntegral (f : ℂ → E) (σ : ℝ) : E :=
    I • ∫ t : ℝ, f (σ + t * I)
noncomputable abbrev VerticalIntegral' (f : ℂ → E) (σ : ℝ) : E :=
    (1 / (2 * π * I)) • VerticalIntegral f σ
lemma verticalIntegral_split_three (a b : ℝ)
    (hf : Integrable (fun t : ℝ ↦ f (σ + t * I))) :
    VerticalIntegral f σ =
      I • (∫ t in Iic a, f (σ + t * I)) + VIntegral f σ a b +
      I • ∫ t in Ici b, f (σ + t * I) := by
  simp_rw [VerticalIntegral, VIntegral, ← smul_add]
  congr
  rw [← integral_Iic_sub_Iic hf.restrict hf.restrict, add_sub_cancel,
    integral_Iic_eq_integral_Iio, integral_Iio_add_Ici hf.restrict hf.restrict]
abbrev HolomorphicOn (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
theorem existsDifferentiableOn_of_bddAbove [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (hc : s ∈ nhds c)
    (hd : HolomorphicOn f (s \ {c}))
    (hb : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      HolomorphicOn g s ∧ Set.EqOn f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove hc hd hb,
    fun z hz ↦ if h : z = c then (hz.2 h).elim
      else by simp [h]⟩
theorem HolomorphicOn.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : HolomorphicOn f U)
    (hU : Rectangle z w ⊆ U) :
    RectangleIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
lemma IsBigO_to_BddAbove {f : ℂ → ℂ} {p : ℂ}
    (f_near_p : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp only [isBigO_iff, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary, mul_one] at f_near_p
  obtain ⟨c, hc⟩ := f_near_p
  dsimp [Filter.Eventually, nhdsWithin] at hc
  rw [mem_inf_principal'] at hc
  obtain ⟨U, hU, ⟨U_is_open, p_in_U⟩⟩ := mem_nhds_iff.mp hc
  use U
  constructor
  · exact IsOpen.mem_nhds U_is_open p_in_U
  · refine bddAbove_def.mpr ?_
    use c
    intro y hy
    simp only [Function.comp_apply, mem_image, Set.mem_sdiff, mem_singleton_iff] at hy
    obtain ⟨x, ⟨x_in_U, x_not_p⟩, fxy⟩ := hy
    rw [← fxy]
    simpa [x_not_p] using hU x_in_U
end
/-! ## LeanLab.PNTPort.StrongPNT.ZetaBounds -/
section
open Complex Topology Filter Interval Set Asymptotics
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
theorem ResidueOfTendsTo {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (hU : U ∈ 𝓝 p)
    (hf : HolomorphicOn f (U \ {p}))
    {A : ℂ}
    (h_limit : Tendsto (fun s ↦ (s - p) * f s) (𝓝[≠] p) (𝓝 A)) :
    ∃ V ∈ 𝓝 p,
    BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (V \ {p})) := by
  have h_event : ∀ᶠ s in 𝓝[≠] p, ‖(s - p) * f s - A‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_nhds :
      ∀ᶠ s in 𝓝 p, s ≠ p → ‖(s - p) * f s - A‖ < 1 := by
    exact (eventually_nhdsWithin_iff).1 h_event
  rcases (eventually_nhds_iff.1 h_event_nhds) with ⟨V₀, hV₀_mem, hV₀_prop⟩
  have h_bound :
      ∀ s, s ∈ V₀ \ {p} → ‖(s - p) * f s‖ ≤ ‖A‖ + 1 := by
    intro s hs
    rcases hs with ⟨hV₀, hsne⟩
    calc ‖(s - p) * f s‖ = ‖((s - p) * f s - A) + A‖ := by
          ring_nf
        _ ≤ ‖(s - p) * f s - A‖ + ‖A‖ := norm_add_le ((s - p) * f s - A) A
        _ ≤ 1 + ‖A‖ := add_le_add_left (le_of_lt (hV₀_mem s hV₀ hsne)) ‖A‖
        _ = ‖A‖ + 1 := add_comm 1 ‖A‖
  have h_bdd :
      BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (V₀ \ {p})) := by
    refine ⟨‖A‖ + 1, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact h_bound s hs
  set W : Set ℂ := V₀ ∩ U with hW_def
  have hW_mem : (W : Set ℂ) ∈ 𝓝 p := inter_mem (IsOpen.mem_nhds hV₀_prop.1 hV₀_prop.2) hU
  have h_subset_V₀ : (W \ {p}) ⊆ (V₀ \ {p}) := by
    intro z hz; exact ⟨hz.1.1, hz.2⟩
  have h_prod_holo : HolomorphicOn (fun z ↦ (z - p) * f z) (W \ {p}) := by
    have h_id : HolomorphicOn (fun z : ℂ ↦ z - p) (W \ {p}) :=
      Differentiable.differentiableOn (Differentiable.sub_const differentiable_fun_id p)
    have hfW : HolomorphicOn f (W \ {p}) := by
      apply hf.mono
      exact Set.sdiff_subset_sdiff_left inter_subset_right
    simpa using! h_id.mul hfW
  have h_bdd_W : BddAbove (norm ∘ (fun s ↦ (s - p) * f s) '' (W \ {p})) :=
    h_bdd.mono (image_mono h_subset_V₀)
  obtain ⟨g, hg_holo, hg_eq⟩ :=
    existsDifferentiableOn_of_bddAbove hW_mem h_prod_holo h_bdd_W
  have h_event_eq :
      (fun z ↦ g z) =ᶠ[𝓝[≠] p] fun z ↦ (z - p) * f z := by
    have hW_diff_mem : (W \ {p} : Set ℂ) ∈ 𝓝[≠] p :=
      sdiff_mem_nhdsWithin_compl hW_mem {p}
    exact (hg_eq.eventuallyEq_of_mem hW_diff_mem).symm
  have h_tendsto_gA : Tendsto g (𝓝[≠] p) (𝓝 A) :=
      h_limit.congr' (id (EventuallyEq.symm h_event_eq))
  have hpW : p ∈ W := by
    exact mem_of_mem_nhds hW_mem
  have h_cont_g : ContinuousAt g p := by
    apply (hg_holo.continuousOn.continuousWithinAt hpW).continuousAt hW_mem
  have h_tendsto_gp : Tendsto g (𝓝[≠] p) (𝓝 (g p)) :=
    h_cont_g.tendsto.mono_left inf_le_left
  have g_p_eq : g p = A :=
    tendsto_nhds_unique' (NormedField.nhdsNE_neBot p) h_tendsto_gp h_tendsto_gA
  let q : ℂ → ℂ := fun z ↦ (g z - A) / (z - p)
  have h_deriv : HasDerivAt g (deriv g p) p := by
    exact DifferentiableOn.hasDerivAt hg_holo hW_mem
  have h_q_limit : Tendsto q (𝓝[≠] p) (𝓝 (deriv g p)) := by
    rw [hasDerivAt_iff_tendsto_slope] at h_deriv
    unfold slope at h_deriv
    simp only [vsub_eq_sub, smul_eq_mul, inv_mul_eq_div, g_p_eq] at h_deriv
    exact h_deriv
  have h_event_q : ∀ᶠ z in 𝓝[≠] p, ‖q z - deriv g p‖ < 1 := by
    simp_rw [← dist_eq_norm_sub]
    exact h_q_limit.eventually (Metric.ball_mem_nhds _ (by norm_num))
  have h_event_q_nhds : ∀ᶠ z in 𝓝 p, z ≠ p → ‖q z - deriv g p‖ < 1 := by
    simpa using (eventually_nhdsWithin_iff).1 h_event_q
  rcases (eventually_nhds_iff.1 h_event_q_nhds) with
    ⟨V₁, hV₁_mem, hV₁_prop⟩
  have h_q_bound :
      ∀ z, z ∈ V₁ \ {p} → ‖q z‖ ≤ ‖deriv g p‖ + 1 := by
    intro z hz
    rcases hz with ⟨hV₁, hz_ne⟩
    calc ‖q z‖ = ‖(q z - deriv g p) + (deriv g p)‖ := by
          ring_nf
        _ ≤ ‖q z - deriv g p‖ + ‖deriv g p‖ := norm_add_le (q z - deriv g p) (deriv g p)
        _ ≤ 1 + ‖deriv g p‖  := add_le_add_left (le_of_lt (hV₁_mem z hV₁ hz_ne)) ‖deriv g p‖
        _ = ‖deriv g p‖ + 1 := add_comm 1 ‖deriv g p‖
  have h_eq_diff :
      EqOn (fun z ↦ f z - A * (z - p)⁻¹) q (W \ {p}) := by
    intro z hz
    simp only
    have hz_ne : (z - p) ≠ 0 := sub_ne_zero.mpr hz.2
    have hgz : g z = (z - p) * f z := by
      exact id (EqOn.symm hg_eq) hz
    simp only [hgz, q]
    field_simp
  apply IsBigO_to_BddAbove
  rw [isBigO_iff]
  use ‖deriv g p‖ + 1
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [IsOpen.mem_nhds hV₁_prop.1 hV₁_prop.2, hW_mem] with z hV₁ hW z_ne_p
  specialize h_eq_diff ⟨ hW, z_ne_p⟩
  simp only [Pi.sub_apply, Pi.one_apply, one_mem, CStarRing.norm_of_mem_unitary,
    mul_one] at h_eq_diff ⊢
  rw [h_eq_diff]
  exact h_q_bound _ ⟨hV₁, z_ne_p⟩
theorem analyticAt_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
  AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz
theorem riemannZetaResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (riemannZeta - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  have zeta_holc : HolomorphicOn riemannZeta (univ \ {1}) := by
    intro y hy
    exact DifferentiableAt.differentiableWithinAt <| differentiableAt_riemannZeta hy.2
  convert ResidueOfTendsTo univ_mem zeta_holc riemannZeta_residue_one using 6
  simp
theorem deriv_eqOn_of_eqOn_punctured (f g : ℂ → ℂ) (U : Set ℂ) (p : ℂ)
    (hU_open : IsOpen U)
    (h_eq : EqOn f g (U \ {p})) :
    EqOn (deriv f) (deriv g) (U \ {p}) := by
  intro x hx
  apply EventuallyEq.deriv_eq
  filter_upwards [IsOpen.mem_nhds (hU_open.sdiff isClosed_singleton) hx] with t ht using h_eq ht
theorem analytic_deriv_bounded_near_point
    (f : ℂ → ℂ) {U : Set ℂ} {p : ℂ} (hU : IsOpen U) (hp : p ∈ U) (hf : HolomorphicOn f U) :
    (deriv f) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have U_in_filter : U ∈ 𝓝 p := by
    exact IsOpen.mem_nhds hU hp
  have T := (analyticOn_iff_differentiableOn hU).mpr hf
  have T2 : ContDiffOn ℂ 1 f U :=
      DifferentiableOn.contDiffOn hf hU
  have T3 : ContinuousOn (fun x ↦ ((deriv f) x)) U := by
    apply T2.continuousOn_deriv_of_isOpen hU (by simp)
  have T4 := T3.continuousAt U_in_filter
  have T5 : (deriv f) =O[𝓝 p] (1 : ℂ → ℂ) :=
    T4.norm.isBoundedUnder_le.isBigO_one ℂ
  exact Asymptotics.IsBigO.mono T5 inf_le_left
theorem derivative_const_plus_product {g : ℂ → ℂ} (A p x : ℂ) (hg : DifferentiableAt ℂ g x) :
    deriv ((fun _ ↦ A) + g * fun s ↦ s - p) x = deriv g x * (x - p) + g x := by
  rw [deriv_add (by fun_prop) (by fun_prop), deriv_const, deriv_mul hg (by fun_prop)]
  simp
lemma deriv_inv_sub {x p : ℂ} (hp : x ≠ p) :
  deriv (fun z => (z - p)⁻¹) x =  -((x - p) ^ 2)⁻¹ := by
  rw [deriv_fun_inv'' (by fun_prop) (by grind)]
  simp
  field
theorem deriv_f_minus_A_inv_sub_clean (f : ℂ → ℂ) (A x p : ℂ)
    (hf : DifferentiableAt ℂ f x) (hp : x ≠ p) :
    deriv (f  - (fun z ↦ A * (z - p)⁻¹)) x = deriv f x + A * ((x - p) ^ 2)⁻¹ := by
  have h1 : DifferentiableAt ℂ (fun z => (z - p)⁻¹) x := by
    fun_prop (disch := grind)
  rw [deriv_sub hf (h1.const_mul A), deriv_const_mul A h1, deriv_inv_sub hp]
  ring
theorem nonZeroOfBddAbove {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, IsOpen V ∧ ∀ s ∈ V \ {p}, f s ≠ 0 := by
  have h_decomp : ∀ s, f s = (f s - A * (s - p)⁻¹) + A * (s - p)⁻¹ := by
    intro s
    ring
  obtain ⟨M, hM⟩ := f_near_p
  have A_norm_pos : 0 < ‖A‖ := norm_pos_iff.mpr A_ne_zero
  let δ := ‖A‖ / (‖M‖ + 1)
  have δ_pos : 0 < δ := by
    refine div_pos A_norm_pos (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)
  obtain ⟨V, hV_open, hV_mem, hV_sub⟩ : ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∩ Metric.ball p δ := by
    obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := mem_nhds_iff.mp U_in_nhds
    let V := W ∩ Metric.ball p δ
    have VNp : V ∈ 𝓝 p := (𝓝 p).inter_mem (IsOpen.mem_nhds hW_open hW_mem)
      (Metric.ball_mem_nhds p δ_pos)
    exact ⟨V, IsOpen.inter hW_open Metric.isOpen_ball, mem_of_mem_nhds VNp,
      inter_subset_inter_left _ hW_sub⟩
  use V, mem_nhds_iff.mpr ⟨V, subset_refl V, hV_open, hV_mem⟩, hV_open
  intro s hs
  have hs_in_U : s ∈ U := hV_sub hs.1 |>.1
  have hs_near_p : dist s p < δ := hV_sub hs.1 |>.2
  have hs_ne_p : s ≠ p := hs.2
  rw [h_decomp s]
  have bound_first : ‖f s - A * (s - p)⁻¹‖ ≤ M := by
    apply hM
    exact ⟨s, ⟨hs_in_U, hs_ne_p⟩, rfl⟩
  have large_second : ‖M‖ + 1 < ‖A * (s - p)⁻¹‖ := by
    rw [norm_mul, norm_inv, ← div_eq_mul_inv]
    rw [lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne_p))]
    rw [mul_comm, ← lt_div_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg M) one_pos)]
    rw [dist_eq_norm_sub] at hs_near_p
    exact hs_near_p
  by_contra h_zero
  rw [add_eq_zero_iff_eq_neg] at h_zero
  rw [h_zero, norm_neg] at bound_first
  have : ‖M‖ + 1 < ‖M‖ := (lt_of_lt_of_le (lt_of_lt_of_le large_second bound_first)
    (Real.le_norm_self M))
  norm_num at this
theorem logDerivResidue' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (U_is_open : IsOpen U)
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have simpleHolo : HolomorphicOn (fun s ↦ A / (s - p)) (U \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact fun x hx => by rw [sub_ne_zero]; exact hx
    · rintro s ⟨_, hs⟩ ; exact hs
  have f_minus_pole_is_holomorphic : HolomorphicOn (f - (fun s ↦ A * (s - p)⁻¹)) (U \ {p}) := by
    exact (DifferentiableOn.sub_iff_right holc).mpr simpleHolo
  let ⟨g, ⟨g_is_holomorphic, g_is_f_minus_pole⟩⟩ := existsDifferentiableOn_of_bddAbove
    U_in_nhds f_minus_pole_is_holomorphic f_near_p
  let h := (fun _ ↦ A) + g * (fun (s : ℂ) ↦ (s - p))
  have linear_is_holomorphic : HolomorphicOn (fun (s : ℂ ) ↦ (s - p)) U := by
    exact DifferentiableOn.sub_const differentiableOn_id p
  have h_is_holomorphic : HolomorphicOn h U := by
    have T := DifferentiableOn.mul g_is_holomorphic linear_is_holomorphic
    exact DifferentiableOn.const_add A T
  have h_continuous : ContinuousOn h U :=
    by exact DifferentiableOn.continuousOn h_is_holomorphic
  have deriv_h_identity : ∀x ∈ (U \ {p}), (deriv h) x = f x + (deriv f x) * (x - p) := by
    intro x x_in_u_not_p
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff x_in_u_not_p
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    have weird : U ∈ 𝓝 x := by
      exact IsOpen.mem_nhds (U_is_open) (x_in_u)
    rw [derivative_const_plus_product, ← g_is_f_minus_pole x_in_u_not_p,
      ← deriv_eqOn_of_eqOn_punctured _ _ U p U_is_open g_is_f_minus_pole x_in_u_not_p,
      deriv_f_minus_A_inv_sub_clean]
    · simp only [Pi.sub_apply]
      have := sub_ne_zero_of_ne x_not_p
      field_simp
      ring
    · apply holc.differentiableAt
      exact Filter.inter_mem weird <| compl_singleton_mem_nhds x_not_p
    · exact x_not_p
    · exact g_is_holomorphic.differentiableAt weird
  have h_identity : ∀x ∈ (U \ {p}), h x = (f x) * (x - p)  := by
    intro x x_in_u_not_p
    have hyp_x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp x_in_u_not_p).2
    simp only [h, Pi.add_apply, Pi.mul_apply]
    rw [← g_is_f_minus_pole x_in_u_not_p]
    simp only [Pi.sub_apply]
    field [sub_ne_zero.mpr hyp_x_not_p]
  have log_deriv_f_plus_pole_equal_log_deriv_h :
      EqOn (deriv f * f⁻¹ + fun s ↦ (s - p)⁻¹) ((deriv h) * h⁻¹) (U \ {p}) := by
    simp only [Set.mem_sdiff, mem_singleton_iff, ne_eq, and_imp, Function.comp_apply, Pi.sub_apply,
      DifferentiableOn.sub_iff_right, differentiableOn_const, DifferentiableOn.fun_sub_iff_left,
      holc] at *
    intro x hyp_x
    have x_not_p : x ≠ p := by
      exact ((Set.mem_sdiff x).mp hyp_x).2
    have x_in_u : x ∈ U := by exact Set.mem_of_mem_sdiff hyp_x
    simp only [Pi.add_apply, Pi.mul_apply, Pi.inv_apply]
    rw [deriv_h_identity _ x_in_u x_not_p, h_identity _ x_in_u x_not_p]
    field [sub_ne_zero.mpr x_not_p, non_zero x (x_in_u) x_not_p]
  have h_inv_bounded :
      h⁻¹ =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    have : ContinuousAt h⁻¹ p := by
      apply ContinuousOn.continuousAt h_continuous U_in_nhds |>.inv₀
      simp [h, A_ne_zero]
    exact Asymptotics.IsBigO.mono (this.norm.isBoundedUnder_le.isBigO_one ℂ) inf_le_left
  have h_deriv_bounded :
        (deriv h) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
          analytic_deriv_bounded_near_point h U_is_open
            (by exact mem_of_mem_nhds U_in_nhds) h_is_holomorphic
  have h_log_deriv_bounded :
    ((deriv h) * h⁻¹) =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
      have T := Asymptotics.IsBigO.mul h_deriv_bounded h_inv_bounded
      exact IsBigO.of_const_mul_right T
  have u_not_p_in_filter : U \ {p} ∈ 𝓝[≠] p := by
    exact sdiff_mem_nhdsWithin_compl U_in_nhds {p}
  have T := Set.EqOn.eventuallyEq_of_mem log_deriv_f_plus_pole_equal_log_deriv_h u_not_p_in_filter
  exact EventuallyEq.trans_isBigO T h_log_deriv_bounded
theorem logDerivResidue {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    by
      let ⟨U', ⟨a,b,c⟩⟩ := mem_nhds_iff.mp U_in_nhds
      have W : (U' \ {p}) ⊆ U' := by
        exact Set.sdiff_subset
      have T : (U' \ {p}) ⊆ (U \ {p}) := by
        exact Set.sdiff_subset_sdiff a (subset_refl _)
      refine logDerivResidue' b ?_ ?_ (IsOpen.mem_nhds b c) A_ne_zero ?_
      · intro x hyp_x
        exact non_zero x <| T hyp_x
      · exact DifferentiableOn.mono holc T
      · exact (f_near_p.mono (image_mono (Set.sdiff_subset_sdiff a (subset_refl _))))
lemma BddAbove_to_IsBigO {f : ℂ → ℂ} {p : ℂ}
    {U : Set ℂ} (hU : U ∈ 𝓝 p) (bdd : BddAbove (norm ∘ f '' (U \ {p}))) :
    f =O[𝓝[≠] p] (1 : ℂ → ℂ)  := by
  dsimp [BddAbove, upperBounds] at bdd
  rcases bdd with ⟨C, hC⟩
  have h : ∀ x ∈ U \ {p}, ‖f x‖ ≤ C := by
    intro x hx
    have fx_is_norm : ‖f x‖ ∈ norm ∘ f ''(U \ {p}) := by
      exact ⟨x, hx, rfl⟩
    exact hC fx_is_norm
  rw [Asymptotics.isBigO_iff]
  use C
  rw [eventually_nhdsWithin_iff]
  simp only [Set.mem_sdiff, mem_singleton_iff, and_imp, mem_compl_iff, Pi.one_apply, one_mem,
    CStarRing.norm_of_mem_unitary, mul_one] at h ⊢
  filter_upwards [hU] using h
theorem logDerivResidue'' {f : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (non_zero : ∀ x ∈ U \ {p}, f x ≠ 0)
    (holc : HolomorphicOn f (U \ {p}))
    (U_in_nhds : U ∈ 𝓝 p) {A : ℂ} (A_ne_zero : A ≠ 0)
    (f_near_p : BddAbove (norm ∘ (f - fun s ↦ A * (s - p)⁻¹) '' (U \ {p}))) :
    ∃ V ∈ 𝓝 p, BddAbove (norm ∘ (deriv f * f⁻¹ + (fun s ↦ (s - p)⁻¹)) '' (V \ {p})) := by
  apply IsBigO_to_BddAbove
  exact logDerivResidue non_zero holc U_in_nhds A_ne_zero f_near_p
theorem riemannZetaLogDerivResidue :
    ∃ U ∈ 𝓝 1, BddAbove (norm ∘ (-((deriv riemannZeta) / riemannZeta) - (fun s ↦ (s - 1)⁻¹)) '' (U \ {1})) := by
  obtain ⟨U,U_in_nhds, hU⟩ := riemannZetaResidue
  have hU' : BddAbove (norm ∘ (riemannZeta - fun s ↦ 1 * (s - 1)⁻¹) '' (U \ {1})) := by
    simp only [Function.comp_apply, Pi.sub_apply, one_mul] at hU ⊢
    exact hU
  obtain ⟨V,V_in_nhds, V_is_open, hV⟩ := nonZeroOfBddAbove U_in_nhds one_ne_zero hU'
  let W := V ∩ interior U
  have hW : ∀ s ∈ W \ {1}, riemannZeta s ≠ 0 := by
    intro s hs
    have s_in_V_diff : s ∈ V \ {1} := ⟨hs.1.1, hs.2⟩
    exact hV s s_in_V_diff
  have ζ_holc: HolomorphicOn riemannZeta (W \ {1}) := by
    intro y hy
    simp only [Set.mem_sdiff, mem_singleton_iff] at hy
    refine DifferentiableAt.differentiableWithinAt ?_
    apply differentiableAt_riemannZeta hy.2
  have W_in_nhds : W ∈ 𝓝 1 := by
    refine inter_mem V_in_nhds ?_
    exact interior_mem_nhds.mpr U_in_nhds
  have := logDerivResidue'' hW ζ_holc W_in_nhds one_ne_zero
  have HW : BddAbove (norm ∘ (riemannZeta - fun s ↦ (s - 1)⁻¹) '' (W \ {1})) := by
    obtain ⟨c, hc⟩ := bddAbove_def.mp hU
    apply bddAbove_def.mpr
    use c
    rintro y ⟨x, x_in_W, fxy⟩
    apply hc
    exact ⟨x, ⟨interior_subset x_in_W.1.2, x_in_W.2⟩, fxy⟩
  simp only [one_mul] at this
  have aux: ∀ a, ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by
    intro a
    calc ‖-(deriv riemannZeta a / riemannZeta a) - (a - 1)⁻¹‖
         = ‖-((deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹)‖ := by ring_nf
       _ = ‖(deriv riemannZeta a / riemannZeta a) + (a - 1)⁻¹‖ := by rw [norm_neg]
  simp only [Function.comp_apply, Pi.sub_apply] at hU
  simp only [Function.comp_apply, Pi.sub_apply, Pi.neg_apply, Pi.div_apply, aux]
  apply this HW
theorem riemannZetaLogDerivResidueBigO :
    (-(deriv riemannZeta) / riemannZeta - fun z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  obtain ⟨U, hU, bdd⟩ := riemannZetaLogDerivResidue
  convert BddAbove_to_IsBigO hU bdd using 2
  rw [neg_div]
noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])
lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf
lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]
lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3
lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop
lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact isOpen_lt (g := fun (z : ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, _root_.abs_abs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp
open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring_nf
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp hx
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf
noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))
lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (c := fun z ↦ - (N : ℂ) ^ z) (d := fun z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * Real.log N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero
lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1
lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity
lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma logt_gt_one {t : ℝ} (t_ge : 3 ≤ t) : 1 < Real.log t :=
  (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
open ArithmeticFunction (vonMangoldt)
end
/-! ## LeanLab.PNTPort.StrongPNT.MediumPNT -/
section
open Set Function Filter Complex Real
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev
namespace Chebyshev
end Chebyshev
open ComplexConjugate
open MeasureTheory
lemma SmoothedChebyshevDirichlet_aux_integrable {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    MeasureTheory.Integrable
      (fun (y : ℝ) ↦ mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + y * I)) := by
  obtain ⟨c, cpos, hc⟩ := MellinOfSmooth1b diffSmoothingF suppSmoothingF
  apply Integrable.mono' (g := (fun t ↦ c / ε * 1 / (1 + t ^ 2)))
  · apply Integrable.const_mul integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply continuous_iff_continuousAt.mpr
    intro x
    have := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
      SmoothingFpos mass_one (s := σ + x * I) (by simp only [add_re, ofReal_re, mul_re, I_re,
        mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]; linarith) |>.continuousAt
    fun_prop
  · filter_upwards [] with t
    calc
      _≤ c / ε * 1 / (σ^2 + t^2) := by
        convert hc (σ / 2) (by linarith) (σ + t * I) (by simp only [add_re, ofReal_re, mul_re,
          I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, half_le_self_iff]; linarith)
          (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; linarith) ε εpos  ε_lt_one using 1
        simp only [mul_one, Complex.sq_norm, normSq_apply, add_re, ofReal_re, mul_re, I_re,
          mul_zero, ofReal_im, I_im, sub_self, add_zero, add_im, mul_im, zero_add, mul_inv_rev]
        ring_nf
      _ ≤ _ := by
        gcongr; nlinarith
open Filter Topology
end
/-! ## LeanLab.PNTPort.StrongPNT.StrongPNT -/
section
open Nat Filter Topology Set Function Complex Real ComplexConjugate MeasureTheory
open ArithmeticFunction (vonMangoldt)
lemma AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (hyp_r : r ≤ R)
    (analytic : AnalyticOn ℂ f (Metric.closedBall 0 R))
    (cond : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (wInS : w ∈ Metric.closedBall 0 r) :
    ‖f w‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.closedBall 0 r) Metric.isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.closure_closedBall]
    exact AnalyticOn.differentiableOn
      (AnalyticOn.mono analytic
        (Metric.closedBall_subset_closedBall hyp_r))
  · rw [frontier_closedBall']
    exact cond
  · rw [Metric.closure_closedBall]
    exact wInS
theorem borelCaratheodory' {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Mpos : 0 < M) (Rpos : 0 < R) (hyp_r : r < R)
    (analytic : AnalyticOn ℂ f (Metric.ball 0 R))
    (zeroAtZero : f 0 = 0)
    (realPartBounded : ∀ z ∈ Metric.ball 0 R, (f z).re ≤ M)
    (hyp_z : z ∈ Metric.closedBall 0 r) :
    ‖f z‖ ≤ (2 * M * r) / (R - r) := by
  have h_borelCaratheodory : ∀ ε > 0, ‖f z‖ ≤ (2 * (M + ε) * ‖z‖) / (R - ‖z‖) := by
    intro ε εpos;
    apply Complex.borelCaratheodory_zero;
    exacts [by linarith, analytic.differentiableOn,
      fun z hz => by rw [Set.mem_ofPred_eq]; linarith [realPartBounded z hz],
      Rpos, by exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hyp_z) hyp_r),
      zeroAtZero]
  have h_limit : ‖f z‖ ≤ (2 * M * ‖z‖) / (R - ‖z‖) := by
    have h_limit : Filter.Tendsto (fun ε => (2 * (M + ε) * ‖z‖) / (R - ‖z‖))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * M * ‖z‖) / (R - ‖z‖))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by ring_nf))
      exact Continuous.div_const
        ((continuous_const.mul (continuous_const.add continuous_id)).mul continuous_const) _
    refine le_of_tendsto_of_tendsto tendsto_const_nhds h_limit ?_
    exact Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε => h_borelCaratheodory ε hε
  rw [mem_closedBall_iff_norm, sub_zero] at hyp_z
  refine le_trans h_limit ?_;
  gcongr
  exact mul_nonneg (mul_nonneg (zero_le_two) (le_of_lt Mpos)) (le_trans (norm_nonneg z) hyp_z)
lemma cauchy_formula_deriv {r r' R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (r_lt_r' : r < r') (r'_lt_R : r' < R)
    (hf_on_ball : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hz : z ∈ Metric.closedBall 0 r) :
    deriv f z = (1 / (2 * Real.pi * I)) • ∮ w in C(0, r'), (w - z)⁻¹ ^ 2 • f w := by
  have hz_in_ball : z ∈ Metric.ball 0 r' :=
    Metric.mem_ball.mpr <| (Metric.mem_closedBall.mp hz).trans_lt r_lt_r'
  simp [← Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball (Metric.closedBall_subset_ball r'_lt_R) hf_on_ball hz_in_ball]
lemma DerivativeBound {M r r' R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Mpos : 0 < M) (pos_r : 0 < r) (r_lt_r' : r < r') (r'_lt_R : r' < R)
    (analytic_f : AnalyticOn ℂ f (Metric.ball 0 R))
    (f_zero_at_zero : f 0 = 0)
    (re_f_le_M : ∀ z ∈ Metric.ball 0 R, (f z).re ≤ M)
    (z_in_r : z ∈ Metric.closedBall 0 r) :
    ‖(deriv f) z‖ ≤ 2 * M * (r') ^ 2 / ((R - r') * (r' - r) ^ 2) := by
  rw [cauchy_formula_deriv r_lt_r' r'_lt_R analytic_f.differentiableOn  z_in_r, one_div]
  grw [circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by linarith)
    (C := 2 * M * r' / ((R - r') * (r' - r) ^ 2))]
  · exact le_of_eq (by ring)
  · intro z' hz'
    rw [smul_eq_mul, norm_mul]
    grw[borelCaratheodory' Mpos (by grind) r'_lt_R analytic_f f_zero_at_zero  re_f_le_M
      (Metric.sphere_subset_closedBall hz')]
    suffices ‖(z' - z)⁻¹ ^ 2‖ ≤ 1 / (r' - r) ^ 2 by
      grw [this]
      · exact le_of_eq (by field)
      · refine mul_nonneg (mul_nonneg ?_ ?_) (inv_nonneg.mpr ?_) <;> linarith
    have hdist : r' - r ≤ ‖z' - z‖ := by
      simp only [mem_sphere_iff_norm, sub_zero, Metric.mem_closedBall,
        _root_.dist_zero_right] at hz' z_in_r
      rw [← hz']
      exact le_trans (by linarith) (norm_sub_norm_le z' z)
    rw [norm_pow, norm_inv, one_div, inv_pow]
    gcongr
theorem BorelCaratheodoryDeriv {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Mpos : 0 < M) (rpos : 0 < r) (hyp_r : r < R)
    (analytic_f : AnalyticOn ℂ f (Metric.ball 0 R))
    (zeroAtZero : f 0 = 0)
    (realPartBounded : ∀ z ∈ Metric.ball 0 R, (f z).re ≤ M)
    (hyp_z : z ∈ Metric.closedBall 0 r) :
    ‖deriv f z‖ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
  have hr' : 2 * M * ((R + r) / 2) ^ 2 / ((R - (R + r) / 2) * ((R + r) / 2 - r) ^ 2) =
      4 * M * (R + r) ^ 2 / (R - r) ^ 3 := by
    have h1 : R - r ≠ 0 := sub_ne_zero.mpr hyp_r.ne'
    rw [show R - (R + r) / 2 = (R - r) / 2 by ring, show (R + r) / 2 - r = (R - r) / 2 by ring]
    field_simp
    ring
  calc ‖deriv f z‖
    _ ≤ 4 * M * (R + r) ^ 2 / (R - r) ^ 3 := hr' ▸
      DerivativeBound Mpos rpos (by linarith) (by linarith)
        analytic_f zeroAtZero realPartBounded hyp_z
    _ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
      have : 16 * M * R ^ 2 = 4 * M * (2 * R) ^ 2 := by ring_nf
      rw [this]; bound
theorem LogOfAnalyticFunction {r R : ℝ} {B : ℂ → ℂ}
    (zero_lt_r : 0 < r) (r_lt_R : r < R)
    (BanalyticOnNhdOfDR : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (Bnonzero : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0) :
    ∃ (J_B : ℂ → ℂ), (AnalyticOnNhd ℂ J_B (Metric.ball 0 R)) ∧
      (J_B 0 = 0) ∧
      (∀ z ∈ Metric.closedBall 0 r, (deriv J_B) z = (deriv B) z / (B z)) ∧
      (∀ z ∈ Metric.ball 0 R, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J_B z).re) := by
  obtain ⟨J_B, hJB⟩ : ∃ J_B : ℂ → ℂ, (∀ z ∈ Metric.ball 0 R, (HasDerivAt J_B (deriv B z / B z) z)) ∧
      J_B 0 = 0 ∧ (∀ z ∈ Metric.ball 0 R, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J_B z).re) := by
    set f : ℂ → ℂ := fun z => deriv B z / B z;
    have hf : AnalyticOnNhd ℂ f (Metric.ball 0 R) :=
      (BanalyticOnNhdOfDR.deriv.mono Metric.ball_subset_closedBall).div
        (BanalyticOnNhdOfDR.mono Metric.ball_subset_closedBall)
        (fun z hz => Bnonzero z <| Metric.ball_subset_closedBall hz)
    obtain ⟨J, hJ⟩ := DifferentiableOn.isExactOn_ball hf.differentiableOn
    refine ⟨fun z ↦ J z - J 0, fun z hz ↦ (hJ z hz).sub_const _, by simp, ?_⟩
    set H : ℂ → ℂ := fun z => Complex.exp (J z - J 0) / B z
    have hJB_deriv : ∀ z ∈ Metric.ball 0 R, HasDerivAt (fun z ↦ J z - J 0) (f z) z :=
      fun z hz ↦ (hJ z hz).sub_const _
    have hH_deriv : ∀ z ∈ Metric.ball 0 R, HasDerivAt H 0 z := by
      intro z hz
      have := (Complex.hasDerivAt_exp _).comp z (hJB_deriv z hz)
      convert! this.div (BanalyticOnNhdOfDR.differentiableOn.differentiableAt
        (Metric.closedBall_mem_nhds_of_mem hz) |>.hasDerivAt)
        (Bnonzero z <| Metric.ball_subset_closedBall hz) using 1
      ring_nf!; grind
    have hH_const : ∀ z ∈ Metric.ball 0 R, H z = H 0 := by
      intro z hz
      have h_diffOn : DifferentiableOn ℂ H (Metric.ball 0 R) :=
        fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 R) h_diffOn ?_ hz
        (Metric.mem_ball_self (Metric.pos_of_mem_ball hz))
      intro x hx
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hx,
        ← ContinuousLinearMap.toSpanSingleton_zero]
      exact (hH_deriv x hx).hasFDerivAt.fderiv
    have h_exp_re : ∀ z ∈ Metric.ball 0 R, Real.exp (J z - J 0).re = ‖B z‖ / ‖B 0‖ := by
      intro z hz
      have hc := hH_const z hz
      simp only [H, sub_self, Complex.exp_zero, one_div] at hc
      rw [div_eq_iff (Bnonzero z (Metric.ball_subset_closedBall hz)), mul_comm] at hc
      rw [← Complex.norm_exp, ← norm_div, div_eq_mul_inv]
      exact enorm_eq_iff_norm_eq.mp (congrArg enorm hc)
    intro z hz
    have hBz := Bnonzero z (Metric.ball_subset_closedBall hz)
    have hB0 := Bnonzero 0 (by norm_num; linarith)
    rw [← Real.log_div (norm_ne_zero_iff.mpr hBz) (norm_ne_zero_iff.mpr hB0),
      ← h_exp_re z hz, Real.log_exp]
  have hmem : ∀ z, z ∈ Metric.ball (0 : ℂ) r → z ∈ Metric.closedBall (0 : ℂ) R := by
    intro z hz
    apply Metric.mem_closedBall.mpr
    rw [Metric.mem_ball] at hz
    linarith
  refine ⟨J_B, fun z hz => ?_, hJB.2.1, fun z hz => ?_, hJB.2.2⟩
  · exact DifferentiableOn.analyticAt
      (fun w hw ↦ (hJB.1 w hw).differentiableAt.differentiableWithinAt)
      (IsOpen.mem_nhds Metric.isOpen_ball hz)
  · exact (hJB.1 z (Metric.closedBall_subset_ball r_lt_R hz)).deriv
theorem LogOfAnalyticFunction' {r' r R : ℝ} {B : ℂ → ℂ}
    (r'_pos : 0 < r') (r'_lt_r : r' < r) (r_lt_R : r < R)
    (BanalyticOnNhdOfDR : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) R))
    (Bnonzero : ∀ z ∈ Metric.closedBall (0 : ℂ) r, B z ≠ 0) :
    ∃ (J_B : ℂ → ℂ), (AnalyticOnNhd ℂ J_B (Metric.ball 0 r)) ∧
      (J_B 0 = 0) ∧
      (∀ z ∈ Metric.closedBall 0 r', (deriv J_B) z = (deriv B) z / (B z)) ∧
      (∀ z ∈ Metric.ball 0 r, Real.log ‖B z‖ - Real.log ‖B 0‖ = (J_B z).re) := by
  have BanalyticOnNhdOfDr : AnalyticOnNhd ℂ B (Metric.closedBall (0 : ℂ) r) :=
    BanalyticOnNhdOfDR.mono (Metric.closedBall_subset_closedBall r_lt_R.le)
  exact LogOfAnalyticFunction r'_pos r'_lt_r BanalyticOnNhdOfDr Bnonzero
def SetOfZeros (R : ℝ) (f : ℂ → ℂ) : Set ℂ := {ρ : ℂ | ‖ρ‖ ≤ R ∧ f ρ = 0}
lemma finiteSetOfZeros_mono {r : ℝ} {f : ℂ → ℂ}
    (r_lt_one : r < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) :
    (SetOfZeros r f).Finite := by
  apply Set.Finite.subset finiteZeros
  unfold SetOfZeros
  refine ofPred_subset_ofPred.mpr ?_
  intro z hz
  exact ⟨by linarith, hz.2⟩
open Classical
noncomputable def ZeroFactor (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h1 : AnalyticAt ℂ f z then
    if h2 : analyticOrderAt f z ≠ ⊤ then
      (h1.analyticOrderAt_ne_top.mp h2).choose z
    else 0
  else 0
lemma ZeroFactorization {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (RleOne : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0)
    (hρ : ρ ∈ SetOfZeros R f) :
    ∃ h_ρ : ℂ → ℂ, AnalyticAt ℂ h_ρ ρ ∧ h_ρ ρ ≠ 0 ∧ ZeroFactor f ρ = h_ρ ρ ∧
      f =ᶠ[nhds ρ] fun z ↦ (z - ρ) ^ analyticOrderNatAt f ρ * h_ρ z := by
  have zero_mem_closedBall : 0 ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero, norm_zero]
    exact zero_le_one
  have ρ_mem_closedBall : ρ ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw[mem_closedBall_iff_norm, sub_zero]
    linarith[hρ.1]
  have orderAtZeroIsZero : analyticOrderAt f 0 = 0 := by
    rw[analyticOrderAt_eq_zero]
    exact Or.symm (Decidable.not_or_of_imp fun a a_1 ↦ hf_neq_zero_at_zero a)
  have finiteOrder : analyticOrderAt f ρ ≠ ⊤ := by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected hfAnalytic
      (Metric.isPreconnected_closedBall) zero_mem_closedBall ρ_mem_closedBall
      (lt_top_iff_ne_top.mp ?_)
    rw[orderAtZeroIsZero]
    exact ENat.top_pos
  have AnalyticAt_ρ : AnalyticAt ℂ f ρ := by exact (hfAnalytic ρ ρ_mem_closedBall)
  obtain ⟨h_ρ, h_ρ_neq_zero_at_zero, f_eq⟩ :=
    (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose_spec
  set g := (AnalyticAt_ρ.analyticOrderAt_ne_top.mp finiteOrder).choose
  refine ⟨g, h_ρ, h_ρ_neq_zero_at_zero, ?_, f_eq⟩
  simp only [ZeroFactor, AnalyticAt_ρ, ↓reduceDIte, ne_eq, finiteOrder, not_false_eq_true,
    smul_eq_mul, g]
noncomputable def Cf (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then
    if _ : z ∈ SetOfZeros r f then
      ZeroFactor f z / ∏ ρ ∈ (finite_zeros_mono.toFinset \ {z}), (z - ρ) ^ (analyticOrderNatAt f ρ)
    else
      f z / ∏ ρ ∈ (finite_zeros_mono.toFinset), (z - ρ) ^ (analyticOrderNatAt f ρ)
  else 1
lemma analyticAt_finset_prod_sub_pow (s : Finset ℂ) (g : ℂ → ℕ) (w : ℂ) :
    AnalyticAt ℂ (fun z => ∏ ρ ∈ s, (z - ρ) ^ g ρ) w := by
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s' hne ih =>
    have : (fun z => ∏ ρ ∈ insert a s', (z - ρ) ^ g ρ) =
      fun z => (z - a) ^ g a * ∏ ρ ∈ s', (z - ρ) ^ g ρ :=
      funext fun z => Finset.prod_insert hne
    rw [this]
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul ih
lemma CfAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (Cf r f) (Metric.closedBall (0 : ℂ) R) := by
  intro w hw
  unfold Cf
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    by_cases w_in_zeros : w ∈ SetOfZeros r f
    · obtain ⟨hW, hhWanalytic, hhWne_zero, hhWeq⟩ :=
        ZeroFactorization (by linarith)
          (hfAnalytic.mono (Metric.closedBall_subset_closedBall (by linarith))) hf_neq_zero_at_zero
          w_in_zeros
      have h_eq : ∀ᶠ z in nhds w,
          (if h : z ∈ SetOfZeros r f then ZeroFactor f z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {z},
          (z - ρ) ^ analyticOrderNatAt f ρ else f z / ∏ ρ ∈ finite_zeros_mono.toFinset,
          (z - ρ) ^ analyticOrderNatAt f ρ) =
          hW z / ∏ ρ ∈ finite_zeros_mono.toFinset \ {w}, (z - ρ) ^ analyticOrderNatAt f ρ := by
        filter_upwards [hhWeq.2, hhWanalytic.continuousAt.eventually_ne hhWne_zero] with z hz hz'
        by_cases h : z = w
        · subst h
          rw [dif_pos w_in_zeros]
          congr 1
          exact hhWeq.1
        · have z_not_in : z ∉ SetOfZeros r f := by
            intro hmem
            have hfz : f z = 0 := hmem.2
            rw [hz] at hfz
            exact absurd hfz (mul_ne_zero (pow_ne_zero _ (sub_ne_zero_of_ne h)) hz')
          rw [dif_neg z_not_in, hz]
          have hw_mem : w ∈ finite_zeros_mono.toFinset :=
            finite_zeros_mono.mem_toFinset.mpr w_in_zeros
          rw [Finset.prod_eq_prod_sdiff_singleton_mul hw_mem
            (fun ρ => (z - ρ) ^ analyticOrderNatAt f ρ)]
          rw [mul_comm ((z - w) ^ analyticOrderNatAt f w) (hW z)]
          rw [mul_div_mul_right _ _ (pow_ne_zero _ (sub_ne_zero_of_ne h))]
      apply hhWanalytic.div _ _ |> fun h => h.congr _;
      · use fun z => ∏ ρ ∈ finite_zeros_mono.toFinset \ { w }, ( z - ρ ) ^ analyticOrderNatAt f ρ;
      · exact analyticAt_finset_prod_sub_pow _ _ _
      · simp only [Finset.prod_eq_zero_iff, ne_eq, pow_eq_zero_iff', Finset.mem_sdiff, and_imp,
          Finite.mem_toFinset, Finset.mem_singleton, not_exists, not_and, Decidable.not_not]
        intro x _ h_ne_w
        exact fun h_eq_w => absurd (sub_eq_zero.mp h_eq_w).symm h_ne_w
      · filter_upwards [ h_eq ] with z hz using hz.symm
    · apply AnalyticAt.congr _ _
      · exact fun z => f z / ∏ ρ ∈ finite_zeros_mono.toFinset, ( z - ρ ) ^ analyticOrderNatAt f ρ
      · refine AnalyticAt.div ?_ ?_ ?_
        · exact hfAnalytic w ( Metric.mem_closedBall.mpr <| le_trans hw.out <| by linarith )
        · exact analyticAt_finset_prod_sub_pow _ _ _
        · simp only [ ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
          sub_eq_zero, ↓existsAndEq, true_and, not_and, Decidable.not_not]
          exact fun h => absurd h w_in_zeros
      · filter_upwards [IsOpen.mem_nhds (isOpen_compl_iff.mpr finite_zeros_mono.isClosed)
          w_in_zeros] with z hz
        split_ifs with h
        · exact absurd h hz
        · rfl
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticAt_const
noncomputable def BlaschkeB (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (SetOfZeros r f).Finite then (Cf r f) z *
    (∏ ρ ∈ finite_zeros_mono.toFinset, (R - z * (conj ρ) / R) ^ (analyticOrderNatAt f ρ))
  else 1
lemma BlaschkeAnalytic {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    AnalyticOnNhd ℂ (BlaschkeB r R f) (Metric.closedBall (0 : ℂ) R) := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  unfold BlaschkeB
  by_cases finite_zeros_mono : (SetOfZeros r f).Finite
  · simp only [finite_zeros_mono, ↓reduceDIte]
    refine AnalyticOnNhd.mul (CfAnalytic r_lt_R R_lt_one hfAnalytic hf_neq_zero_at_zero)
      (Finset.analyticOnNhd_fun_prod (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset ?_)
    intro w hw
    refine AnalyticOnNhd.fun_pow
      (AnalyticOnNhd.sub analyticOnNhd_const
        (AnalyticOnNhd.div (AnalyticOnNhd.mul analyticOnNhd_id analyticOnNhd_const)
          analyticOnNhd_const ?_)) _
    intro w' hw'
    exact_mod_cast ne_of_gt R_pos
  · simp only [finite_zeros_mono, ↓reduceDIte]
    exact analyticOnNhd_const
lemma BlaschkeOfZero {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    ‖BlaschkeB r R f 0‖ = ‖f 0‖ *
      (∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
        (R / ‖ρ‖) ^ (analyticOrderNatAt f ρ)) := by
  have zero_not_zero : ¬(0 ∈ SetOfZeros r f) := by
    apply notMem_ofPred_iff.mpr
    simp only [norm_zero, not_and]
    intro r
    exact mem_support.mp hf_neq_zero_at_zero
  unfold BlaschkeB Cf
  simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, zero_not_zero, ↓reduceDIte, zero_sub,
    zero_mul, zero_div, sub_zero, Complex.norm_mul, Complex.norm_div, norm_prod, norm_pow, norm_neg,
    norm_real, norm_eq_abs]
  rw[div_eq_mul_inv, mul_assoc, abs_of_pos (by linarith)]
  refine (mul_right_inj' (norm_ne_zero_iff.mpr hf_neq_zero_at_zero)).mpr ?_
  rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp only [div_eq_inv_mul, mul_pow, inv_pow]
lemma norm_fOfZero_le_norm_BlaschkeOfZero {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    ‖f 0‖ ≤ ‖BlaschkeB r R f 0‖ := by
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  rw [BlaschkeOfZero r_pos r_lt_one r_lt_R finiteZeros hf_neq_zero_at_zero, ← mul_one ‖f 0‖]
  refine mul_le_mul (by rw[mul_one]) ?_ (zero_le_one) (mul_nonneg (norm_nonneg (f 0)) zero_le_one)
  rw [← Finset.prod_const_one (s := (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset)]
  apply Finset.prod_le_prod
  · intro ρ hρ
    exact zero_le_one
  · intro ρ hρ
    simp only [SetOfZeros, Finite.mem_toFinset, mem_ofPred_eq] at hρ
    apply one_le_pow₀
    rw[one_le_div]
    · linarith
    · rw [norm_pos_iff]
      by_contra h
      rw [h] at hρ
      exact hf_neq_zero_at_zero hρ.2
lemma DiskBound {B r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) (fz_bound : ∀ (z : ℂ), ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (hz : z ∈ Metric.closedBall (0 : ℂ) R) :
    ‖BlaschkeB r R f z‖ ≤ B := by
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  refine AnalyticOn.norm_le_of_norm_le_on_sphere (le_refl R) (AnalyticOnNhd.analyticOn
    (BlaschkeAnalytic r_pos r_lt_R R_lt_one finiteZeros hfAnalytic hf_neq_zero_at_zero)) ?_ hz
  intro w hw
  rw[mem_sphere_iff_norm, sub_zero] at hw
  have hw_not_in : ¬(w ∈ SetOfZeros r f) := by
    apply notMem_ofPred_iff.mpr
    intro le_r
    linarith
  have Bf_eq_f_at_w : ‖BlaschkeB r R f w‖ = ‖f w‖ := by
    unfold BlaschkeB Cf
    simp only [finiteSetOfZeros_mono r_lt_one finiteZeros, hw_not_in, ↓reduceDIte, Complex.norm_mul,
      Complex.norm_div, norm_prod, norm_pow]
    rw[div_eq_mul_inv, mul_assoc, mul_right_eq_self₀]
    by_cases fw_normZero : ‖f w‖ = 0
    · exact Or.inr fw_normZero
    · apply Or.inl
      rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro w' hw'_in
      have hfact : (R : ℂ) - w * starRingEnd ℂ w' / R = (conj w - conj w') * w / R := by
        rw[sub_mul, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hw, ofReal_pow]
        field_simp
      rw [hfact, norm_div, norm_mul, ← map_sub, norm_conj, Complex.norm_real, hw,
        Real.norm_of_nonneg (le_of_lt R_pos)]
      field_simp
      rw[← div_pow, div_self, one_pow]
      rw[Set.Finite.mem_toFinset] at hw'_in
      exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun h => hw_not_in (h ▸ hw'_in)))
  rw[Bf_eq_f_at_w]
  exact fz_bound w (le_of_eq hw)
lemma BlaschkeNonzero {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (finiteZeros : (SetOfZeros 1 f).Finite)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (hf_neq_zero_at_zero : f 0 ≠ 0) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r, BlaschkeB r R f z ≠ 0 := by
  have r_lt_one : r < 1 := lt_trans r_lt_R R_lt_one
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  intro z hz
  have hz_norm_le_r : ‖z‖ ≤ r := by rwa [mem_closedBall_iff_norm, sub_zero] at hz
  have hz_norm_lt_R : ‖z‖ < R := by linarith
  let hFin := finiteSetOfZeros_mono r_lt_one finiteZeros
  have hBProd : ∏ ρ ∈ hFin.toFinset,
      (↑R - z * (starRingEnd ℂ) ρ / ↑R) ^ analyticOrderNatAt f ρ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ
    apply pow_ne_zero
    norm_num [ sub_eq_zero, Complex.ext_iff ];
    simp only [SetOfZeros, Finite.mem_toFinset, mem_ofPred_eq] at hρ
    rw [ eq_div_iff ] <;> norm_num [ Complex.normSq, Complex.norm_def ] at *;
    · rw [Real.sqrt_lt' (by linarith)] at hz_norm_lt_R
      rw [ Real.sqrt_le_iff ] at hρ
      refine fun h => absurd h ?_
      nlinarith [sq_nonneg ( z.re - ρ.re ), sq_nonneg ( z.im - ρ.im ),
        mul_lt_mul_of_pos_left r_lt_R R_pos]
    · linarith
  unfold BlaschkeB Cf
  by_cases z_in_zeros : z ∈ SetOfZeros r f
  · simp only [hFin, z_in_zeros, ↓reduceDIte]
    obtain ⟨_, _, hne, heq⟩ := ZeroFactorization (by linarith)
      (hfAnalytic.mono (Metric.closedBall_subset_closedBall (by linarith))) hf_neq_zero_at_zero
      z_in_zeros
    rw [heq.1]
    refine mul_ne_zero (div_ne_zero hne (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
      pow_ne_zero _ (sub_ne_zero.mpr fun h =>
        (Finset.mem_sdiff.mp hρ).2 (Finset.mem_singleton.mpr h.symm)))) hBProd
  · simp only [hFin, z_in_zeros, ↓reduceDIte]
    refine mul_ne_zero (div_ne_zero (fun hfz => z_in_zeros ⟨hz_norm_le_r, hfz⟩)
      (Finset.prod_ne_zero_iff.mpr fun ρ hρ =>
        pow_ne_zero _ (sub_ne_zero.mpr fun h => z_in_zeros (h ▸ hFin.mem_toFinset.mp hρ)))) hBProd
theorem ZerosBound {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_one : r < 1) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ ≤
      1 / Real.log (R / r) * Real.log B := by
  have R_pos : 0 < R := lt_trans r_pos r_lt_R
  have hf0_ne_zero : f 0 ≠ 0 := by rw [hf0_eq_one]; exact one_ne_zero
  have blaschke_eq := BlaschkeOfZero r_pos r_lt_one r_lt_R finiteZeros hf0_ne_zero
  rw[hf0_eq_one, norm_one, one_mul] at blaschke_eq
  rw [one_div, inv_mul_eq_div,
    le_div_iff₀ (Real.log_pos (by simp only [lt_div_iff₀ r_pos, one_mul, r_lt_R])), ← Real.log_pow]
  refine Real.log_le_log (pow_pos (div_pos R_pos r_pos) _) ?_
  calc (R / r) ^ ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset, analyticOrderNatAt f ρ
      = ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
        (R / r) ^ analyticOrderNatAt f ρ := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
        (R / ‖ρ‖) ^ analyticOrderNatAt f ρ := by
      apply Finset.prod_le_prod
      · intro ρ _
        exact pow_nonneg (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) _
      · intro ρ hρ
        have hρ_mem := (finiteSetOfZeros_mono r_lt_one finiteZeros).mem_toFinset.mp hρ
        refine pow_le_pow_left₀ (div_nonneg (le_of_lt R_pos) (le_of_lt r_pos)) ?_ _
        refine div_le_div_of_nonneg_left (le_of_lt R_pos) (norm_pos_iff.mpr ?_) (hρ_mem.1)
        rintro rfl
        exact hf0_ne_zero hρ_mem.2
    _ ≤ B := by
      rw[← blaschke_eq]
      exact DiskBound r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
        hf0_ne_zero fz_bound (Metric.mem_closedBall_self (le_of_lt R_pos))
noncomputable def JBlaschke {r' r R : ℝ} {f : ℂ → ℂ}
  (r'_pos : 0 < r') (r'_lt_r : r' < r) (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
  (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
  (finiteZeros : (SetOfZeros 1 f).Finite)
  (z : ℂ) : ℂ := (LogOfAnalyticFunction' r'_pos r'_lt_r r_lt_R
    (BlaschkeAnalytic
      r_pos r_lt_R R_lt_one finiteZeros hfAnalytic (hf0_eq_one ▸ one_ne_zero))
    (BlaschkeNonzero
      r_pos r_lt_R R_lt_one finiteZeros hfAnalytic (hf0_eq_one ▸ one_ne_zero))).choose z
theorem JBlaschkeDerivBound {B r' r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (one_lt_B : 1 < B)
    (r'_pos : 0 < r') (r'_lt_r : r' < r) (r_pos : 0 < r) (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r') :
    ‖deriv (JBlaschke r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic hf0_eq_one finiteZeros) z‖
      ≤ 16 * Real.log (B) * r ^ 2 / (r - r') ^ 3 := by
  have r_pos : 0 < r := lt_trans r'_pos r'_lt_r
  let blaschkeAnalytic := BlaschkeAnalytic r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
    (hf0_eq_one ▸ one_ne_zero)
  let blaschkeNonzero := BlaschkeNonzero r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
    (hf0_eq_one ▸ one_ne_zero)
  let logOfAnalytic := LogOfAnalyticFunction' r'_pos r'_lt_r r_lt_R blaschkeAnalytic blaschkeNonzero
  set JB := logOfAnalytic.choose with JB_def
  obtain ⟨JB_Analytic, JB_0_eq_0, deriv_JB_eq, JB_re⟩ := logOfAnalytic.choose_spec
  rw [← JB_def] at JB_Analytic JB_0_eq_0 deriv_JB_eq JB_re
  have JB_def' : JB =
    (JBlaschke r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic hf0_eq_one finiteZeros) := by
    unfold JBlaschke
    rw [← JB_def]
  rw[← JB_def']
  refine BorelCaratheodoryDeriv (Real.log_pos one_lt_B) r'_pos r'_lt_r (JB_Analytic.analyticOn)
    JB_0_eq_0 ?_ hz
  intro w hw
  rw[← JB_re w hw]
  have hwr : w ∈ Metric.closedBall (0 : ℂ) r := by exact Metric.ball_subset_closedBall hw
  have hlog : 0 ≤ Real.log ‖BlaschkeB r R f 0‖ := by
    rw [← Real.log_one]
    apply Real.log_le_log zero_lt_one
    rw [← norm_one (α := ℂ), ← hf0_eq_one]
    exact norm_fOfZero_le_norm_BlaschkeOfZero r_pos r_lt_R R_lt_one finiteZeros
      (hf0_eq_one ▸ one_ne_zero)
  suffices h : Real.log ‖BlaschkeB r R f w‖ ≤ Real.log B by linarith
  exact Real.log_le_log (norm_pos_iff.mpr (blaschkeNonzero w hwr))
    (DiskBound r_pos r_lt_R R_lt_one finiteZeros hfAnalytic (hf0_eq_one ▸ one_ne_zero) fz_bound
      (Metric.closedBall_subset_closedBall r_lt_R.le hwr))
theorem FinalBound {B r' r R' R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (one_lt_B : 1 < B) (r'_pos : 0 < r') (r'_lt_r : r' < r) (r_lt_one : r < 1) (r_lt_R' : r < R')
    (R'_lt_R : R' < R) (R_lt_one : R < 1)
    (hfAnalytic : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1)) (hf0_eq_one : f 0 = 1)
    (finiteZeros : (SetOfZeros 1 f).Finite) (fz_bound : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' f) :
    ‖(deriv f z / f z) - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      analyticOrderNatAt f ρ / (z - ρ)‖ ≤
      (16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))) * Real.log B := by
  have r'_lt_one : r' < 1 := lt_trans r'_lt_r r_lt_one
  have r_pos : 0 < r := lt_trans r'_pos r'_lt_r
  have R'_pos : 0 < R' := lt_trans r_pos r_lt_R'
  have R_pos : 0 < R := lt_trans R'_pos R'_lt_R
  have r_lt_R : r < R := lt_trans r_lt_R' R'_lt_R
  have r'_lt_R : r' < R := lt_trans r'_lt_r r_lt_R
  have rFiniteZeros: (SetOfZeros r f).Finite := finiteSetOfZeros_mono r_lt_one finiteZeros
  have zNotInZeros : ¬(z ∈ SetOfZeros r f) := (fun hmem => hz.2 ⟨hmem.1.trans r_lt_R'.le, hmem.2⟩)
  have z_norm : ‖z‖ ≤ r' := by simpa [Metric.mem_closedBall, _root_.dist_zero_right] using hz.1
  have ρ_mem : ∀ ρ ∈ rFiniteZeros.toFinset, ‖ρ‖ ≤ r ∧ f ρ = 0 :=
    fun ρ hρ => rFiniteZeros.mem_toFinset.mp hρ
  have ρ_ne_zero : ∀ ρ ∈ rFiniteZeros.toFinset, ρ ≠ 0 :=
    fun ρ hρ h => one_ne_zero (hf0_eq_one ▸ h ▸ (ρ_mem ρ hρ).2)
  have blaschke_sub_ne : ∀ ρ ∈ rFiniteZeros.toFinset,
    (↑R : ℂ) - z * (starRingEnd ℂ) ρ / ↑R ≠ 0 := by
    intro ρ hρ h
    have : ‖z * (starRingEnd ℂ) ρ / (↑R : ℂ)‖ < R := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos R_pos, div_lt_iff₀ R_pos,
        norm_mul, norm_conj]
      exact mul_lt_mul (z_norm.trans_lt r'_lt_R) ((ρ_mem ρ hρ).1.trans_lt r_lt_R).le
        (norm_pos_iff.mpr (ρ_ne_zero ρ hρ)) R_pos.le
    rw [← sub_eq_zero.mp h] at this
    simp [Complex.norm_real, abs_of_pos R_pos] at this
  have fz_ne : f z ≠ 0 := fun h => zNotInZeros ⟨z_norm.trans r'_lt_r.le, h⟩
  have blaschke_prod_ne : ∀ ρ ∈ rFiniteZeros.toFinset,
    ((↑R : ℂ) - z * (starRingEnd ℂ) ρ / ↑R) ^ analyticOrderNatAt f ρ ≠ 0 :=
      fun ρ hρ => pow_ne_zero _ (blaschke_sub_ne ρ hρ)
  have hDiff_blaschke : ∀ ρ ∈ rFiniteZeros.toFinset,
    DifferentiableAt ℂ
      (fun w => ((↑R : ℂ) - w * (starRingEnd ℂ) ρ / ↑R) ^ analyticOrderNatAt f ρ) z := fun ρ _ =>
        ((differentiableAt_const _).sub ((differentiableAt_id.mul_const _).div_const _)).pow _
  have hDiff_sub : ∀ ρ ∈ rFiniteZeros.toFinset,
    DifferentiableAt ℂ (fun w => (w - (ρ : ℂ)) ^ analyticOrderNatAt f ρ) z := fun ρ _ =>
      (differentiableAt_id.sub (differentiableAt_const _)).pow _
  have hpos : 0 < R ^ 2 / R' - R' := by
    rw [sub_pos, lt_div_iff₀ R'_pos, ← sq]
    apply pow_lt_pow_left₀ R'_lt_R R'_pos.le two_ne_zero
  have LfBound := JBlaschkeDerivBound one_lt_B r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic
    hf0_eq_one finiteZeros fz_bound hz.1
  have zerosBound : ↑(∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
    analyticOrderNatAt f ρ) ≤ 1 / Real.log (R / R') * Real.log B := by
    apply (ZerosBound r_pos r_lt_one r_lt_R R_lt_one hfAnalytic
      hf0_eq_one finiteZeros fz_bound).trans
    refine mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le ?_ ?_)
      (Real.log_nonneg (le_of_lt one_lt_B))
    · rw [← Real.log_one, Real.log_lt_log_iff zero_lt_one (div_pos R_pos R'_pos), one_lt_div R'_pos]
      exact R'_lt_R
    · rw [Real.log_le_log_iff (div_pos R_pos R'_pos) (div_pos R_pos r_pos)]
      exact div_le_div_of_nonneg_left (le_of_lt R_pos) r_pos (le_of_lt r_lt_R')
  suffices h1 : ‖deriv f z / f z - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
    ↑(analyticOrderNatAt f ρ) / (z - ρ)‖ ≤
      ‖deriv (JBlaschke r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic hf0_eq_one finiteZeros) z‖
    + 1 / (R ^ 2 / R' - R') * ↑(∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      analyticOrderNatAt f ρ) by
    calc ‖deriv f z / f z - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ↑(analyticOrderNatAt f ρ) / (z - ρ)‖
      ≤ ‖deriv (JBlaschke r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic hf0_eq_one finiteZeros) z‖
        + 1 / (R ^ 2 / R' - R') * ↑(∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
          analyticOrderNatAt f ρ) := h1
    _ ≤ 16 * Real.log B * r ^ 2 / (r - r') ^ 3
        + 1 / (R ^ 2 / R' - R') * (1 / Real.log (R / R') * Real.log B) := by
      linarith [mul_le_mul_of_nonneg_left zerosBound (div_nonneg zero_le_one (le_of_lt hpos))]
    _ = (16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))) * Real.log B := by
      field_simp
  suffices h2 : deriv f z / f z - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
    ↑(analyticOrderNatAt f ρ) / (z - ρ) =
    deriv (JBlaschke r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic hf0_eq_one finiteZeros) z
    - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ↑(analyticOrderNatAt f ρ) / (z - R ^ 2 / conj ρ) by
    rw [h2, sub_eq_add_neg]
    apply norm_add_le_of_le (le_rfl)
    simp only [norm_neg, cast_sum, Finset.mul_sum, one_div_mul_eq_div]
    apply (norm_sum_le _ _).trans (Finset.sum_le_sum (fun ρ hρ => ?_))
    rw [norm_div, RCLike.norm_natCast]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos
    simp only [Set.mem_sdiff, Metric.mem_closedBall, _root_.dist_zero_right, SetOfZeros,
      Finite.mem_toFinset, mem_ofPred_eq] at hρ hz
    rw [norm_sub_rev]
    calc R ^ 2 / R' - R'
        ≤ ‖↑R ^ 2 / conj ρ‖ - ‖z‖ := by
          refine sub_le_sub ?_ (hz.1.trans (r'_lt_r.le.trans r_lt_R'.le))
          rw [norm_div, norm_pow, norm_real, norm_eq_abs, abs_of_nonneg (le_of_lt R_pos)]
          apply div_le_div_of_nonneg_left (sq_nonneg R)
            (norm_pos_iff.mpr (star_ne_zero.mpr (fun h => one_ne_zero (hf0_eq_one ▸ h ▸ hρ.2))))
          rw [norm_star]
          linarith [hρ.1]
      _ ≤ ‖↑R ^ 2 / conj ρ - z‖ := norm_sub_norm_le _ _
  suffices h3 : deriv (BlaschkeB r R f) z / BlaschkeB r R f z = deriv f z / f z
    + ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ↑(analyticOrderNatAt f ρ) / (z - R ^ 2 / conj ρ)
    - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ↑(analyticOrderNatAt f ρ) / (z - ρ) by
    let blaschkeAnalytic := BlaschkeAnalytic r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
      (hf0_eq_one ▸ one_ne_zero)
    let blaschkeNonzero := BlaschkeNonzero r_pos r_lt_R R_lt_one finiteZeros hfAnalytic
      (hf0_eq_one ▸ one_ne_zero)
    let logAnalytic := LogOfAnalyticFunction' r'_pos r'_lt_r r_lt_R blaschkeAnalytic blaschkeNonzero
    set JB := logAnalytic.choose with JB_def
    obtain ⟨JB_Analytic, JB_0_eq_0, deriv_JB_eq, JB_re⟩ := logAnalytic.choose_spec
    rw [← JB_def] at JB_Analytic JB_0_eq_0 deriv_JB_eq JB_re
    have JB_def' : JB =
      (JBlaschke r'_pos r'_lt_r r_pos r_lt_R R_lt_one hfAnalytic hf0_eq_one finiteZeros) := by
      unfold JBlaschke
      rw [JB_def]
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← h3, ← JB_def', eq_comm]
    exact deriv_JB_eq z hz.1
  suffices h4 : BlaschkeB r R f z = f z *
    ∏ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ((R - z * conj ρ / R) / (z - ρ)) ^ (analyticOrderNatAt f ρ) by
    have sum1 : ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      logDeriv (fun z ↦ (R - z * conj ρ / R) ^ ↑(analyticOrderNatAt f ρ)) z =
      ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ↑(analyticOrderNatAt f ρ) / (z - R ^ 2 / conj ρ) := by
      refine Finset.sum_congr rfl (fun ρ hρ => ?_)
      rw [← logDeriv_pow, logDeriv_fun_pow, logDeriv_fun_pow, logDeriv_id', mul_eq_mul_left_iff]
      · left
        simp only [logDeriv, Pi.div_apply]
        rw [deriv_fun_sub (differentiableAt_const _) ?_, deriv_div_const,
          deriv_mul_const (differentiableAt_fun_id)]
        · simp only [deriv_const', deriv_id'', one_mul, zero_sub]
          rw [div_eq_div_iff (blaschke_sub_ne ρ hρ), one_mul, neg_mul, mul_sub, mul_div, neg_sub,
            mul_comm _ z, ← mul_div_assoc, sub_left_inj]
          · field_simp
            exact mul_div_cancel_left₀ _ (star_ne_zero.mpr (ρ_ne_zero ρ hρ))
          · intro h; apply blaschke_sub_ne ρ hρ
            have hconj : (starRingEnd ℂ) ρ ≠ 0 := star_ne_zero.mpr (ρ_ne_zero ρ hρ)
            have hR : (↑R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt R_pos)
            rw [sub_eq_zero.mp h, div_mul_cancel₀ _ hconj, sq, mul_div_cancel_right₀ _ hR, sub_self]
        · simp only [differentiableAt_fun_id, differentiableAt_const, DifferentiableAt.fun_mul,
          DifferentiableAt.div_const]
      · simp only [differentiableAt_fun_id]
      · simp only [differentiableAt_const, DifferentiableAt.fun_sub_iff_right,
          differentiableAt_fun_id, DifferentiableAt.fun_mul, DifferentiableAt.div_const]
    have sum2 : ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      logDeriv (fun z ↦ (z - ρ) ^ ↑(analyticOrderNatAt f ρ)) z =
      ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      ↑(analyticOrderNatAt f ρ) / (z - ρ) := by
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      have : (fun z ↦ (z - ρ) ^ analyticOrderNatAt f ρ) =
        (fun x ↦ x ^ analyticOrderNatAt f ρ) ∘ (fun z ↦ z - ρ) := by rfl
      rw[← logDeriv_pow, this, logDeriv_comp]
      · simp only [logDeriv_pow, differentiableAt_fun_id, differentiableAt_const, deriv_fun_sub,
          deriv_id'', deriv_const', sub_zero, mul_one]
      · simp only [differentiableAt_fun_id, DifferentiableAt.fun_pow]
      · simp only [differentiableAt_fun_id, differentiableAt_const, DifferentiableAt.fun_sub]
    unfold BlaschkeB Cf
    simp only [rFiniteZeros, ↓reduceDIte, dite_eq_ite, ite_mul, ← logDeriv_apply, ← sum1, ← sum2]
    rw [← logDeriv_prod blaschke_prod_ne hDiff_blaschke,
      ← logDeriv_prod ?_ hDiff_sub,
      ← logDeriv_mul _ fz_ne (Finset.prod_ne_zero_iff.mpr blaschke_prod_ne)
        ((hfAnalytic z (Metric.closedBall_subset_closedBall r'_lt_one.le hz.1)).differentiableAt)
        (DifferentiableAt.fun_finsetProd hDiff_blaschke),
      ← logDeriv_div _ ?_ ?_ ?_ (DifferentiableAt.fun_finsetProd hDiff_sub)]
    · have h_eq : ∀ᶠ w in nhds z, (if w ∈ SetOfZeros r f then
        (ZeroFactor f w / ∏ ρ ∈ rFiniteZeros.toFinset \ {w}, (w - ρ) ^ analyticOrderNatAt f ρ) *
        ∏ ρ ∈ rFiniteZeros.toFinset, (R - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ
        else (f w / ∏ ρ ∈ rFiniteZeros.toFinset, (w - ρ) ^ analyticOrderNatAt f ρ) *
        ∏ ρ ∈ rFiniteZeros.toFinset, (R - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ) =
        (f w * ∏ ρ ∈ rFiniteZeros.toFinset,
        (R - w * (starRingEnd ℂ) ρ / R) ^ analyticOrderNatAt f ρ) / ∏ ρ ∈ rFiniteZeros.toFinset,
        (w - ρ) ^ analyticOrderNatAt f ρ := by
        filter_upwards [(isOpen_compl_iff.mpr rFiniteZeros.isClosed).mem_nhds zNotInZeros]
          with w hw using by rw [if_neg hw]; ring
      simp only [logDeriv, Pi.div_apply]
      congr 1
      · apply Filter.EventuallyEq.deriv_eq h_eq
      · convert h_eq.self_of_nhds using 1
    · exact mul_ne_zero fz_ne (Finset.prod_ne_zero_iff.mpr blaschke_prod_ne)
    · simp only [ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
        sub_eq_zero, ↓existsAndEq, zNotInZeros, true_and, false_and, not_false_eq_true]
    · exact DifferentiableAt.mul
        (hfAnalytic z (Metric.closedBall_subset_closedBall r'_lt_one.le hz.1)).differentiableAt
        (DifferentiableAt.fun_finsetProd hDiff_blaschke)
    · exact (fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr fun h =>
        zNotInZeros (h ▸ rFiniteZeros.mem_toFinset.mp hρ)))
  simp only [BlaschkeB, Cf, rFiniteZeros, ↓reduceDIte, zNotInZeros, div_mul_eq_mul_div,
    mul_div_assoc, ← Finset.prod_div_distrib, div_pow]
variable {α R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
 {f : α → R} {x : R}
lemma HasProd.nnnorm (hfx : HasProd f x) : HasProd (‖f ·‖₊) ‖x‖₊ := by
  simp only [HasProd, ← nnnorm_prod, SummationFilter.unconditional_filter] at ⊢ hfx
  exact hfx.nnnorm
theorem Multipliable.nnnorm (hf : Multipliable f) : Multipliable (‖f ·‖₊) :=
  let ⟨x, hx⟩ := hf; ⟨‖x‖₊, hx.nnnorm⟩
lemma Multipliable.nnnorm_tprod (hf : Multipliable f) : ‖∏' i, f i‖₊ = ∏' i, ‖f i‖₊ :=
  hf.hasProd.nnnorm.tprod_eq.symm
lemma ZetaFixedLowerBound (t : ℝ) :
    ‖riemannZeta (3/2 + I * t)‖₊ ≥ ‖riemannZeta 3 / riemannZeta (3 / 2)‖₊ := by
  have mp : ∀ {s : ℂ}, 1 < s.re → Multipliable fun p : Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro s hs
    exact ⟨riemannZeta s, riemannZeta_eulerProduct_hasProd hs⟩
  have h₁ : 1 < ((3 : ℂ) / 2).re := by norm_num
  have h₂ : 1 < (3 : ℂ).re := by norm_num
  have h₃ : 1 < (3 / 2 + I * (t : ℂ)).re := by norm_num
  rw [nnnorm_div, ge_iff_le,
    div_le_iff₀ (nnnorm_pos.mpr (riemannZeta_ne_zero_of_one_le_re (by norm_num))),
    ← riemannZeta_eulerProduct_tprod h₁, ← riemannZeta_eulerProduct_tprod h₂,
    ← riemannZeta_eulerProduct_tprod h₃, (mp h₁).nnnorm_tprod, (mp h₂).nnnorm_tprod,
    (mp h₃).nnnorm_tprod, ← (mp h₃).nnnorm.tprod_mul (mp h₁).nnnorm]
  refine (mp h₂).nnnorm.tprod_le_tprod (fun p ↦ ?_) ((mp h₃).nnnorm.mul (mp h₁).nnnorm)
  simp only [nnnorm_inv, ← mul_inv]
  have hfact : ‖1 - (p : ℂ) ^ (-3 : ℂ)‖₊ =
      ‖1 + (p : ℂ) ^ ((-3 : ℂ) / 2)‖₊ * ‖1 - (p : ℂ) ^ (-((3 : ℂ) / 2))‖₊ := by
    rw [← nnnorm_mul]; congr 1; ring_nf; rw [← Complex.cpow_nat_mul]; ring_nf
  have hne : ∀ {s : ℂ}, 1 < s.re → (1 - (p : ℂ) ^ (-s)) ≠ 0 :=
    fun hs ↦ Complex.one_sub_prime_cpow_ne_zero p.2 hs
  rw [inv_le_inv₀, hfact]
  · apply _root_.mul_le_mul_left
    rw [← norm_toNNReal, ← norm_toNNReal]
    apply Real.toNNReal_le_toNNReal
    calc ‖1 - (p : ℂ) ^ (-(3 / 2 + I * ↑t))‖
        ≤ 1 + ‖(p : ℂ) ^ (-(3 / 2 + I * ↑t))‖ := by
          rw [← Complex.norm_of_nonneg zero_le_one]; exact norm_sub_le _ _
      _ = ‖1 + (p : ℂ) ^ (-(3 : ℂ) / 2)‖ := by
          have : 0 ≤ 1 + (p : ℝ) ^ (-(3 : ℝ) / 2) :=
            by linarith [Real.rpow_nonneg (cast_nonneg' ↑p) (-3 / 2)]
          simp only [Complex.norm_natCast_cpow_of_pos (Nat.Prime.pos p.2), add_re, neg_re, mul_re,
            I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, div_ofNat_re, re_ofNat,
            neg_div', add_zero]
          rw [← Real.norm_of_nonneg this, ← Complex.norm_real, Complex.ofReal_add,
            Complex.ofReal_cpow (cast_nonneg' ↑p)]
          push_cast; rfl
  · exact norm_pos_iff.mpr (hne h₂)
  · exact mul_pos (norm_pos_iff.mpr (hne h₃)) (norm_pos_iff.mpr (hne h₁))
noncomputable def riemannZeta1 (s : ℂ) := 1 + 1 / (s - 1) - s * ∫ u in Ioi (1 : ℝ),
  (Int.fract u : ℝ) * (u : ℂ) ^ (-s - 1)
lemma Zeta1AltFormula {s : ℂ} (hs : 0 < s.re) :
    riemannZeta1 s = riemannZeta0 1 s := by
  have := Int.self_sub_floor (R := ℝ)
  have s_ne_zero : s ≠ 0 := by
    intro h; have : s.re = 0 := by simp only [h, zero_re]
    linarith
  simp only [riemannZeta1, riemannZeta0, Finset.sum_range_succ, Finset.sum_range_zero, div_zero,
    CharP.cast_eq_zero, zero_add, cast_one, one_cpow, ne_eq, one_ne_zero, not_false_eq_true,
    div_self, Complex.zero_cpow s_ne_zero, zero_add, ← div_neg_eq_neg_div', neg_sub, Int.fract]
  rw [sub_eq_add_neg, ← mul_neg, ← MeasureTheory.integral_neg]
  nth_rewrite 2 [add_assoc]
  rw [add_left_cancel_iff, neg_sub_left, add_comm 1 s]
  simp only [← neg_mul, ← Complex.ofReal_neg, neg_sub, div_eq_mul_inv, one_mul, add_sub_right_comm,
    add_mul, ← Complex.cpow_neg, neg_add, ← sub_eq_add_neg]
  rw [MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
    integral_Ioi_cpow_of_lt _ zero_lt_one]
  · push_cast; simp only [inv_neg, sub_add_cancel, one_cpow,
      neg_div_neg_eq, one_div, mul_add, ← mul_assoc, mul_right_comm, mul_inv_cancel₀ s_ne_zero]
    norm_num
  · simp only [neg_re, one_re, sub_re]
    linarith
  · refine MeasureTheory.Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith))
      ?_ ?_ (g := fun u => u ^ ( -s.re - 1 ))
    · apply Measurable.aestronglyMeasurable
      refine Measurable.mul ?_ (Complex.measurable_ofReal.pow_const _)
      exact (Measurable.of_discrete.comp Int.measurable_floor).sub Complex.measurable_ofReal
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      norm_num [Complex.norm_cpow_eq_rpow_re_of_pos ( zero_lt_one.trans hx )]
      apply mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [hx.out]) _)
      norm_cast; rw [← norm_neg, neg_sub, ← Int.fract, Real.norm_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
  · refine MeasureTheory.Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith))
      ?_ ?_ (g := fun u => u ^ ( -s.re - 1 ))
    · apply Measurable.aestronglyMeasurable
      exact measurable_const.mul (Complex.measurable_ofReal.pow_const _)
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      norm_num [Complex.norm_cpow_eq_rpow_re_of_pos ( zero_lt_one.trans hx )]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith [hx.out]) _) (one_half_lt_one).le
lemma ZetaAltFormula {s : ℂ} (hs : 0 < s.re) (hs' : s ≠ 1) :
    riemannZeta s = riemannZeta1 s:= by
  rw [Zeta1AltFormula hs, ← Zeta0EqZeta zero_lt_one hs hs']
theorem GlobalBound
    {s : ℂ} (hs : ‖s‖ ≤ 1) {t : ℝ} (ht : |t| ≥ 2) :
    ‖riemannZeta (s + 3 / 2 + I * t)‖ ≤ 7 + 2 * |t| := by
  have sReLB : -1 ≤ s.re := by linarith [abs_le.mp ((Complex.abs_re_le_norm s).trans hs)]
  have hz : s + 3 / 2 + I * ↑t ∈ {s | 0 < s.re ∧ s ≠ 1} := by
    simp only [ne_eq, Complex.ext_iff, one_re, one_im, not_and, mem_ofPred_eq, add_re, div_ofNat_re,
      re_ofNat, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero,
      add_im, div_ofNat_im, im_ofNat, zero_div, mul_im, one_mul, zero_add]
    refine ⟨by linarith, fun hs => ?_⟩
    cases abs_cases t <;>  linarith [abs_le.mp (Complex.abs_re_le_norm s),
      abs_le.mp (Complex.abs_im_le_norm s)]
  have leadingTerms : ‖1 + 1 / (s + 3 / 2 + I * ↑t - 1)‖ ≤ 2 := by
    rw [← one_add_one_eq_two (R := ℝ)]
    apply norm_add_le_of_le (norm_one.le)
    rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2))]
    simp only [norm_def, normSq, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, sqrt_le_one, sub_re,
      add_re, div_ofNat_re, re_ofNat, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, one_re, sub_im, add_im, div_ofNat_im, im_ofNat, zero_div, mul_im, one_mul,
      zero_add, one_im, sub_zero, one_le_sqrt] at ⊢ hs
    cases abs_cases t <;> nlinarith [sq_nonneg (s.re + 1 / 2), sq_nonneg (s.im + t - 1),
      sq_nonneg (s.im + t + 1)]
  have domBound {x : ℝ} (hu : x ∈ Ioi 1) : |Int.fract x| * ‖(x : ℂ) ^ (-(s + 3 / 2 + I * ↑t) - 1)‖
    ≤ x ^ (-(s.re + 3 / 2) - 1) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [neg_add_rev, sub_re, add_re, neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, one_re,
      ofReal_im, mul_zero, sub_self, neg_zero, div_ofNat_re, re_ofNat, zero_add, Int.abs_fract]
    refine mul_le_of_le_one_left (by apply Real.rpow_nonneg (by linarith)) ((Int.fract_lt_one x).le)
  have domIntegral : Integrable (fun x : ℝ => x ^ (-(s.re + 3 / 2) - 1))
    (volume.restrict (Set.Ioi 1)) := integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint : ‖∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-(s + 3 / 2 + I * ↑t) - 1)‖
    ≤ 1 / (s.re + 3 / 2) := by
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    have hI := integral_Ioi_rpow_of_lt (a := -(s.re + 3 / 2) - 1) (by linarith) one_pos
    simp only [sub_add_cancel, one_rpow, neg_div_neg_eq] at hI
    simp only [Complex.norm_mul, norm_real, norm_eq_abs, ← hI]
    refine integral_mono_ae (domIntegral.mono' (((measurable_fract.abs).mul
      ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
      (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx using domBound hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [norm_mul, norm_eq_abs, abs_abs, norm_norm]
    exact domBound hx
  have z_norm : ‖s + 3 / 2 + I * ↑t‖ ≤ 5 / 2 + |t| := by
    have It_norm : ‖I * (↑t : ℂ)‖ = |t| :=
      by rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have threeHalves_norm : ‖(3 / 2 : ℂ)‖ = 3 / 2 :=
      by rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    apply le_trans
      (norm_add_le_of_le (norm_add_le_of_le hs (le_of_eq threeHalves_norm)) (le_of_eq It_norm))
    linarith
  have hmul : ‖(s + 3 / 2 + I * ↑t) * ∫ (u : ℝ) in Ioi 1,
    (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-(s + 3 / 2 + I * ↑t) - 1)‖ ≤ 5 + 2 * |t| := by
    rw [norm_mul]
    have hinv : (1 : ℝ) / (s.re + 3 / 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    apply le_trans
      (mul_le_mul z_norm (hint.trans hinv) (norm_nonneg _) (by linarith [abs_nonneg t]))
    linarith
  rw [ZetaAltFormula hz.1 hz.2]
  exact (norm_sub_le_of_le leadingTerms hmul).trans (by linarith)
lemma norm_zeta_strict_mono_ofReal {a b : ℝ} (hb : 1 < b) (hab : b < a) :
    ‖riemannZeta a‖ < ‖riemannZeta b‖ := by
  have zeta_rw {c : ℝ} (hc : 1 < c) : riemannZeta c = ((∑' (n : ℕ), (1 : ℝ) / (n + 1 : ℝ).rpow c) : ℝ) := by
    simp only [rpow_eq_pow]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num [hc])]
    push_cast; congr; funext n
    rw [Complex.ofReal_cpow (by linarith)]
    push_cast; rfl
  have hsum {c : ℝ} (hc : 1 < c) : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ c)⁻¹) := by
    exact_mod_cast (summable_nat_add_iff 2).2 (Real.summable_nat_rpow_inv.2 hc)
  simp only [zeta_rw (hb.trans hab), rpow_eq_pow, one_div, norm_real, norm_eq_abs, zeta_rw hb,
    gt_iff_lt]
  repeat rw [abs_of_nonneg]
  · rw [tsum_eq_zero_add' (f := fun n : ℕ => (_ ^ a)⁻¹),
        tsum_eq_zero_add' (f := fun n : ℕ => (_ ^ b)⁻¹)]
    · simp only [CharP.cast_eq_zero, zero_add, one_rpow, inv_one, cast_add, cast_one,
        add_lt_add_iff_left, add_assoc, one_add_one_eq_two]
      have h : ∀ n : ℕ, ((n + 2 : ℝ) ^ a)⁻¹ < ((n + 2 : ℝ) ^ b)⁻¹ := fun _ =>
        inv_strictAnti₀ (Real.rpow_pos_of_pos (by positivity) b)
          (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hab)
      exact Summable.tsum_strict_mono (hsum (hb.trans hab)) (hsum hb)
        (Pi.lt_def.mpr ⟨fun n => (h n).le, 0, h 0⟩)
    · push_cast; simpa [add_assoc, one_add_one_eq_two] using hsum hb
    · push_cast; simpa [add_assoc, one_add_one_eq_two] using hsum (hb.trans hab)
  all_goals exact tsum_nonneg fun n => inv_nonneg.mpr (rpow_nonneg (by positivity) _)
lemma analyticOrderNatAt_fun_div_const {c z : ℂ} {f : ℂ → ℂ}
  (hc : c ≠ 0) (hfAnalytic : AnalyticAt ℂ f z) :
    analyticOrderNatAt (fun z => f z / c) z = analyticOrderNatAt f z := by
  simp only [analyticOrderNatAt, div_eq_inv_mul, ← Pi.mul_def]
  rw [analyticOrderAt_mul analyticAt_const hfAnalytic, analyticOrderAt_eq_zero.mpr, zero_add]
  exact .inr (inv_ne_zero hc)
theorem LogDerivZetaFinalBound {r' r R' R : ℝ} (r'_pos : 0 < r') (r'_lt_r : r' < r)
    (r_lt_one : r < 1) (r_lt_R' : r < R') (R'_lt_R : R' < R) (R_lt_one : R < 1) :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (t : ℝ), |t| ≥ 2 →
        let f : ℂ → ℂ := fun z ↦ riemannZeta (z + 3 / 2 + I * (t : ℂ));
          (finiteZeros : (SetOfZeros 1 f).Finite) →
            ∀ (z : ℂ), z ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' f →
    ‖(deriv f z / f z) - ∑ ρ ∈ (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset,
      analyticOrderNatAt f ρ / (z - ρ)‖ ≤ (16 * r ^ 2 / (r - r') ^ 3 +
      1 / ((R ^ 2 / R' - R') * Real.log (R / R'))) * (C * Real.log |t|) := by
  have one_lt_zeta_div : (1 : ℝ) < ‖riemannZeta ((3 / 2) : ℝ)‖₊ / ‖riemannZeta (3 : ℝ)‖₊ := by
    rw [coe_nnnorm, coe_nnnorm,
      one_lt_div (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num)))]
    exact norm_zeta_strict_mono_ofReal (by linarith) (by linarith)
  have hzd : (1 : ℝ) < (‖riemannZeta (3 / 2)‖₊ / ‖riemannZeta 3‖₊ : ℝ) := by
    simpa only [ofReal_div, ofReal_ofNat] using one_lt_zeta_div
  set C : ℝ := 1 + Real.log (11 * (‖riemannZeta (3 / 2)‖₊ / ‖riemannZeta 3‖₊)) / Real.log 2 with C_def
  refine ⟨C, ?_, ?_⟩
  · rw [C_def, Real.log_mul (Ne.symm (OfNat.zero_ne_ofNat 11)) (by linarith)]
    exact add_pos zero_lt_one
      (div_pos (add_pos (Real.log_pos one_lt_ofNat) (Real.log_pos hzd)) (Real.log_pos one_lt_two))
  · intro t ht f finiteZeros z hz
    set g : ℂ → ℂ := f / (fun z ↦ f 0) with g_def
    have g_def' : g = fun z ↦ f z / f 0 := rfl
    set B : ℝ := (7 + 2 * |t|) * (‖riemannZeta (3 / 2)‖₊ / ‖riemannZeta 3‖₊) with B_def
    have one_lt_B : 1 < B := one_lt_mul (by linarith) hzd
    have one_le_C : (1 : ℝ) ≤ 11 * (‖riemannZeta (3 / 2)‖₊ / ‖riemannZeta 3‖₊) := (one_lt_mul (by linarith) hzd).le
    have f0nonzero : ¬f 0 = 0 := by
      simp only [f, zero_add]
      exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
    have ifInStripNotOne {z : ℂ} (hnorm: ‖z‖ ≤ 1) : (z.re + 3 / 2 = 1 → ¬z.im + t = 0) := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply] at hnorm
      intro hre him
      have hre' : z.re = -(1/2 : ℝ) := by linarith
      have him' : z.im = -t := by linarith
      simp only [hre', him', neg_mul_neg] at hnorm
      rw [← abs_two, ge_iff_le, ← sq_le_sq] at ht
      nlinarith [hnorm, ht]
    have gAnalytic : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) 1) := by
      simp only [g_def, f, zero_add]
      intro z hz; rw [Metric.mem_closedBall, _root_.dist_zero_right] at hz
      refine AnalyticAt.div_const
        (AnalyticAt.comp (AnalyticAt.comp (analyticAt_riemannZeta ?_) analyticAt_id)
          (AnalyticAt.add (AnalyticAt.add analyticAt_id analyticAt_const) analyticAt_const))
      simp only [Pi.add_apply, id_eq, ne_eq, Complex.ext_iff, add_re, div_ofNat_re, re_ofNat,
        mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self, add_zero, one_re,
        add_im, div_ofNat_im, im_ofNat, zero_div, mul_im, one_mul, zero_add, one_im, not_and]
      exact ifInStripNotOne hz
    have g0_eq_one : g 0 = 1 := by
      simp only [g_def, Pi.div_apply, ne_eq, f0nonzero, not_false_eq_true, div_self]
    have gFiniteZeros : (SetOfZeros 1 g).Finite := by
      simp only [SetOfZeros, g_def, Pi.div_apply, div_eq_zero_iff,
        or_iff_left f0nonzero] at ⊢ finiteZeros
      exact finiteZeros
    have gBound : ∀ z : ℂ, ‖z‖ ≤ R → ‖g z‖ ≤ B := by
      intro z' hz'
      simp only [B_def, g_def, f, zero_add, Pi.div_apply, Complex.norm_div]
      rw [div_eq_mul_one_div]
      refine mul_le_mul (GlobalBound (le_trans hz' R_lt_one.le) ht) ?_
        (one_div_nonneg.mpr (norm_nonneg _)) (by linarith)
      rw [one_div_le (norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))), one_div,
        inv_div, ← toReal_coe_nnnorm, ENNReal.coe_toReal, ← NNReal.coe_div, ← nnnorm_div]
      · exact_mod_cast ZetaFixedLowerBound t
      · simp only [coe_nnnorm, ← norm_div, norm_pos_iff, div_ne_zero_iff]
        exact ⟨riemannZeta_ne_zero_of_one_lt_re (by norm_num),
          riemannZeta_ne_zero_of_one_lt_re (by norm_num)⟩
    have ghz : z ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' g := by
      simp only [Set.mem_sdiff, Metric.mem_closedBall, _root_.dist_zero_right, SetOfZeros,
        mem_ofPred_eq, not_and, g_def, Pi.div_apply, div_eq_zero_iff, not_or] at ⊢ hz
      exact ⟨hz.1, fun hz' => ⟨hz.2 hz', f0nonzero⟩⟩
    have gFinalBound := FinalBound one_lt_B r'_pos r'_lt_r r_lt_one r_lt_R' R'_lt_R R_lt_one
      gAnalytic g0_eq_one gFiniteZeros gBound ghz
    have gFiniteZeros' : (finiteSetOfZeros_mono r_lt_one gFiniteZeros).toFinset =
      (finiteSetOfZeros_mono r_lt_one finiteZeros).toFinset := by
      simp only [SetOfZeros, g_def, Pi.div_apply, div_eq_zero_iff, or_iff_left f0nonzero]
    suffices h1 : Real.log B ≤ C * Real.log |t| by
      refine le_trans (le_of_eq ?_) (gFinalBound.trans ?_)
      · apply congrArg norm
        rw [gFiniteZeros']
        congr 1
        · simp only [g_def', deriv_div_const, div_div_div_cancel_right₀ f0nonzero]
        · refine Finset.sum_congr rfl fun ρ hρ => ?_
          rw [div_left_inj', Nat.cast_inj, g_def', analyticOrderNatAt_fun_div_const f0nonzero]
          · simp only [f]
            refine AnalyticAt.comp (analyticAt_riemannZeta ?_)
              (AnalyticAt.add (AnalyticAt.add analyticAt_id analyticAt_const)
                (AnalyticAt.mul analyticAt_const analyticAt_const))
            simp only [SetOfZeros, Complex.ext_iff, zero_re, zero_im, Finite.mem_toFinset, add_re,
              mem_ofPred_eq, ne_eq, div_ofNat_re, re_ofNat, mul_re, I_re, ofReal_re, zero_mul,
              I_im, ofReal_im, mul_zero, sub_self, add_zero, one_re, add_im, div_ofNat_im, im_ofNat,
              zero_div, mul_im, one_mul, zero_add, one_im, not_and] at ⊢ hρ
            exact ifInStripNotOne (le_trans hρ.1 r_lt_one.le)
          · simp only [SetOfZeros, Set.mem_sdiff, Metric.mem_closedBall, _root_.dist_zero_right,
              mem_ofPred_eq, not_and, Finite.mem_toFinset] at hz hρ
            intro h; rw [sub_eq_zero] at h; rw [h] at hz
            exact (hz.2 (le_trans hρ.1 r_lt_R'.le)) hρ.2
      · refine mul_le_mul (by rfl) h1 (Real.log_nonneg one_lt_B.le)
          (add_nonneg (div_nonneg (mul_nonneg (ofNat_nonneg' _) (sq_nonneg _))
              (pow_nonneg (sub_nonneg.mpr r'_lt_r.le) _))
            (div_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ?_)
                (Real.log_nonneg ((one_le_div (by linarith)).mpr R'_lt_R.le)))))
        rw [le_div_iff₀ (by linarith)]; nlinarith
    rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc]
    suffices h2 : Real.log B ≤ Real.log |t| + Real.log (11 * (↑‖riemannZeta (3 / 2)‖₊ / ↑‖riemannZeta 3‖₊)) by
      exact le_trans h2 ((add_le_add_iff_left _).mpr (le_mul_of_one_le_right
        (Real.log_nonneg one_le_C) ((one_le_div (Real.log_pos one_lt_two)).mpr
        (log_le_log zero_lt_two (RCLike.ofReal_le_ofReal.mp ht)))))
    rw [← Real.log_mul (by linarith) (by linarith),
      log_le_log_iff (by linarith) (mul_pos (by linarith) (by linarith))]
    simp only [← mul_assoc, B_def, coe_nnnorm]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (norm_nonneg _) (norm_nonneg _))
lemma ZetaShiftFiniteZeros {t : ℝ} (ht : |t| ≥ 2)
    {f : ℂ → ℂ} (hf : f = fun z ↦ riemannZeta (z + 3 / 2 + I * t)) : (SetOfZeros 1 f).Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  have zerosSubset : SetOfZeros 1 f ⊆ Metric.closedBall (0 : ℂ) 1 := fun _ hx => by
    simpa only [Metric.mem_closedBall, _root_.dist_zero_right] using hx.1
  obtain ⟨x, hxK, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) zerosSubset
  have hfAnalytic : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 2) := by
    intro z hz; simp only [Metric.mem_ball, Complex.dist_eq, sub_zero] at hz
    simp only [hf, add_assoc]
    refine AnalyticAt.fun_comp (analyticAt_riemannZeta fun h => ?_)
      (analyticAt_id.fun_add analyticAt_const)
    have him : z.im = -t := by
      have := congr_arg Complex.im h; simp only [add_im, div_ofNat_im, im_ofNat, zero_div, mul_im,
        I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add, one_im] at this
      linarith
    have abs_z_im := Complex.abs_im_le_norm z
    rw [him, abs_neg] at abs_z_im
    linarith
  have hfeq : Set.EqOn f 0 (Metric.ball (0 : ℂ) 2) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hfAnalytic
      Metric.isPreconnected_ball (z₀ := x) ?_ ?_
    · simp only [Metric.mem_ball, Metric.mem_closedBall, _root_.dist_zero_right] at hxK ⊢
      linarith
    · simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      exact hacc.mono (principal_mono.mpr fun _ h => h.2)
  have hne : f 0 ≠ 0 := by
    simp only [hf, zero_add, ne_eq]
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  exact hne (hfeq (Metric.mem_ball_self (by linarith)))
def ZeroWindow (t : ℝ) : Set ℂ := {ρ : ℂ | riemannZeta ρ = 0 ∧ ‖ρ - (3 / 2 + I * t)‖ ≤ 3 / 4}
lemma analyticOrderNatAt_fun_comp_add_left (g : ℂ → ℂ) (c z : ℂ) :
    analyticOrderNatAt (fun z : ℂ => g (c + z)) z = analyticOrderNatAt g (c + z) := by
  have asComp : analyticOrderAt (g ∘ fun z : ℂ => c + z) z = analyticOrderAt g (c + z) := by
    apply analyticOrderAt_comp_of_deriv_ne_zero (AnalyticAt.add analyticAt_const analyticAt_id)
    simp only [differentiableAt_const, differentiableAt_id, deriv_add, deriv_const', deriv_id',
      zero_add, ne_eq, one_ne_zero, not_false_eq_true]
  simp only [analyticOrderNatAt, ← asComp, comp_def]
lemma SumBoundI :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        ∀ (t : ℝ), |t| ≥ 2 →
          ∀ (finiteZeros : (ZeroWindow t).Finite),
    ‖(deriv riemannZeta) (1 + δ + I * t) / riemannZeta (1 + δ + I * t) - ∑ ρ ∈ finiteZeros.toFinset,
      analyticOrderNatAt riemannZeta ρ / (1 + δ + I * t - ρ)‖ ≤ C * Real.log |t| := by
  let r' : ℝ := 2 / 3
  let r : ℝ := 3 / 4
  let R' : ℝ := 4 / 5
  let R : ℝ := 5 / 6
  have r'_pos : 0 < r' := by norm_num
  have r'_lt_r : r' < r := by norm_num
  have r_lt_one : r < 1 := by norm_num
  have r_lt_R' : r < R' := by norm_num
  have R'_lt_R : R' < R := by norm_num
  have R_lt_one : R < 1 := by norm_num
  obtain ⟨C, hC, LogDerivBound⟩ :=
    LogDerivZetaFinalBound r'_pos r'_lt_r r_lt_one r_lt_R' R'_lt_R R_lt_one
  refine ⟨(16 * r ^ 2 / (r - r') ^ 3 + 1 / ((R ^ 2 / R' - R') * Real.log (R / R'))) * C,
    by positivity, ?_⟩
  intro δ hd t ht finiteZeros
  have LogDerivBound := LogDerivBound t ht
  extract_lets f at LogDerivBound
  have finiteZeros' : (SetOfZeros 1 f).Finite := by
    apply ZetaShiftFiniteZeros ht
    simp only [f]
  have hd' : ‖(δ : ℂ) - 1 / 2‖ < 1 / 2 := by
    obtain ⟨d0, d1⟩ := hd
    simp only [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  set z : ℂ := δ - 1 / 2 with hz
  have hz' : z ∈ Metric.closedBall (0 : ℂ) r' \ SetOfZeros R' f := by
    simp only [SetOfZeros, f, Set.mem_sdiff, Metric.mem_closedBall, _root_.dist_zero_right, mem_ofPred_eq,
      not_and]
    refine ⟨le_of_lt (lt_trans hd' (by linarith)), fun _ => riemannZeta_ne_zero_of_one_lt_re ?_⟩
    simp only [add_re, div_ofNat_re, re_ofNat, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im,
      mul_zero, sub_self, add_zero]
    linarith [abs_lt.mp (lt_of_le_of_lt (Complex.abs_re_le_norm z) hd')]
  have LogDerivBound := LogDerivBound finiteZeros' z hz'
  refine le_trans (le_of_eq ?_) (LogDerivBound.trans (by rw [mul_assoc]))
  apply congrArg norm
  congr 1
  · simp only [f, hz, add_assoc, deriv_comp_add_const]
    ring_nf
  · simp only [f, hz]
    refine Finset.sum_nbij' (fun ρ => ρ - (3 / 2 + I * t)) (fun ρ => ρ + (3 / 2 + I * t))
      (fun ρ hρ => ?_) (fun ρ hρ => ?_) (fun ρ hρ => by ring_nf) (fun ρ hρ => by ring_nf)
      (fun ρ hρ => ?_)
    · simp only [Set.Finite.mem_toFinset, SetOfZeros, ZeroWindow, Set.mem_ofPred_eq] at hρ ⊢
      refine ⟨?_, ?_⟩
      · simp only [r, hρ.2]
      · simp only [add_assoc, sub_add_cancel, hρ.1]
    · simp only [Set.Finite.mem_toFinset, SetOfZeros, ZeroWindow, Set.mem_ofPred_eq] at hρ ⊢
      refine ⟨?_, ?_⟩
      · simp only [← add_assoc, hρ.2]
      · simp only [add_sub_cancel_right, r, hρ.1]
    · ring_nf
      rw [mul_comm, analyticOrderNatAt_fun_comp_add_left]
      ring_nf
lemma ShiftTwoBound :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        ∀ (t : ℝ), |t| ≥ 2 →
          (ZeroWindow (2 * t)).Finite →
    -((deriv riemannZeta) (1 + δ + 2 * I * t) / riemannZeta (1 + δ + 2 * I * t)).re ≤ C * log |t| := by
  obtain ⟨C, hC, SumBound⟩ := SumBoundI
  refine ⟨C * 2, by positivity, ?_⟩
  intro δ hd t ht finiteZeros
  suffices h1 : -((deriv riemannZeta) (1 + δ + 2 * I * t) / riemannZeta (1 + δ + 2 * I * t)).re ≤ C * log |2 * t| by
    refine le_trans h1 ?_
    rw [mul_assoc C, abs_mul, Real.log_mul (by norm_num) (by linarith [ht]), two_mul]
    exact mul_le_mul (by rfl) (add_le_add (log_le_log (by norm_num) (by norm_num [ht])) (by rfl))
      (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by linarith [ht]))) hC.le
  have ht' : |2 * t| ≥ 2 := by
    simp only [abs_mul, abs_ofNat, ofNat_pos, le_mul_iff_one_le_right]
    linarith
  have SumBound := SumBound δ hd _ ht' finiteZeros; rw [← Complex.norm_neg', neg_sub] at SumBound
  refine le_trans ?_ (le_trans (Complex.re_le_norm _) SumBound)
  simp only [ofReal_mul, ofReal_ofNat, sub_re, re_sum, ← mul_assoc, mul_comm]
  rw [sub_eq_add_neg, le_add_iff_nonneg_left]
  refine Finset.sum_nonneg (fun ρ hρ => ?_); simp only [ZeroWindow, ofReal_mul, ofReal_ofNat,
    Finite.mem_toFinset, mem_ofPred_eq] at hρ
  have hρ_re: ρ.re ≤ 1 := by
    by_contra hre; simp only [not_le] at hre
    exact riemannZeta_ne_zero_of_one_lt_re hre hρ.1
  simp only [div_re, natCast_re, sub_re, add_re, one_re, ofReal_re, mul_re, I_re, zero_mul, I_im,
    ofReal_im, mul_zero, sub_self, re_ofNat, mul_im, ← sq, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul, zero_add, im_ofNat, add_zero, normSq_apply, sub_im,
    add_im, one_im, natCast_im, zero_div]
  exact div_nonneg (mul_nonneg (cast_nonneg' _) (by linarith [hd.1]))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
lemma ShiftZeroBound :
    ∃ (C : ℝ), C ≥ 1 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
  have zetaAnalyticOnNhd : AnalyticOnNhd ℂ riemannZeta {(1 : ℂ)}ᶜ := DifferentiableOn.analyticOnNhd
    (fun _ hs => (differentiableAt_riemannZeta hs).differentiableWithinAt) isOpen_compl_singleton
  have oneAddContinuous : Continuous (fun x : ℝ => (1 + (x : ℂ))) :=
    Continuous.add continuous_const continuous_ofReal
  have ShiftZeroBoundNear :
      ∃ (C r : ℝ), r ∈ Ioo 0 1 ∧
        ∀ (δ : ℝ), δ ∈ Ioo 0 r →
          -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
    rcases Metric.mem_nhdsWithin_iff.mp hC with ⟨ε, εpos, hε⟩
    refine ⟨C, min ε (1 / 2), ⟨?_, fun δ δrange => ?_⟩⟩
    · simp only [one_div, mem_Ioo, lt_inf_iff, inv_pos, ofNat_pos, and_true, inf_lt_iff]
      exact ⟨εpos, Or.inr two_inv_lt_one⟩
    · have δin : ((1 : ℂ) + δ) ∈ Metric.ball 1 ε ∩ {1}ᶜ := by
        simp only [mem_inter_iff, Metric.mem_ball, dist_self_add_left, norm_real, norm_eq_abs,
          mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero, abs_lt]
        exact ⟨⟨by linarith [δrange.1], by linarith [δrange.2, min_le_left ε (1 / 2)]⟩,
          by linarith [δrange.1]⟩
      have reBound := (Complex.re_le_norm _).trans (hε δin)
      simp only [Pi.sub_apply, Pi.div_apply, Pi.neg_apply, add_sub_cancel_left, sub_re, inv_re,
        ofReal_re, normSq_ofReal, div_self_mul_self', Pi.one_apply, norm_one, mul_one,
        tsub_le_iff_right] at reBound
      simp only [one_div, ← Complex.neg_re, ← neg_div, add_comm _ C, reBound]
  obtain ⟨C₀, r, rIn, boundNear⟩ := ShiftZeroBoundNear
  have ShiftZeroBoundCompact :
      ∃ (C : ℝ), ∀ (δ : ℝ), δ ∈ Icc r 1 →
        -((deriv riemannZeta) (1 + δ) / riemannZeta (1 + δ)).re ≤ 1 / δ + C := by
    simp only [← sub_le_iff_le_add', ← Complex.neg_re]
    refine ⟨_, fun δ hδ => le_csSup (IsCompact.bddAbove (isCompact_Icc.image_of_continuousOn ?_))
      (Set.mem_image_of_mem _ hδ)⟩
    refine ContinuousOn.add (Complex.continuous_re.comp_continuousOn
      (ContinuousOn.neg (ContinuousOn.div (ContinuousOn.comp zetaAnalyticOnNhd.deriv.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (ContinuousOn.comp zetaAnalyticOnNhd.continuousOn
        (by apply fun x hx => oneAddContinuous.continuousOn) ?_)
      (fun x hx => riemannZeta_ne_zero_of_one_lt_re ?_)))) (ContinuousOn.neg
        (ContinuousOn.div continuousOn_const continuousOn_id ?_))
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [MapsTo, mem_Icc, mem_compl_iff, mem_singleton_iff, add_eq_left,
        ofReal_eq_zero, and_imp]
      exact fun x hx _ => by linarith [rIn.1, hx]
    · simp only [add_re, one_re, ofReal_re, lt_add_iff_pos_right]
      linarith [rIn.1, hx.1]
    · simp only [ne_eq]
      exact fun x hx => by linarith [rIn.1, hx.1]
  obtain ⟨C₁, boundCompact⟩ := ShiftZeroBoundCompact
  refine ⟨1 + max |C₀| |C₁|, ?_, fun δ δrange => ?_⟩
  · simp only [ge_iff_le, le_add_iff_nonneg_right, le_sup_iff, abs_nonneg, or_self]
  · by_cases δ_lt_r : δ < r
    · have δIn : δ ∈ Ioo 0 r := by simp only [mem_Ioo, δrange.1, δ_lt_r, and_self]
      apply le_trans (boundNear δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₀, le_max_left |C₀| |C₁|]
    · have δIn : δ ∈ Icc r 1 := by
        simp only [mem_Icc, δrange.2.le, ← not_lt, δ_lt_r, not_false_eq_true, and_self]
      apply le_trans (boundCompact δ δIn)
      simp only [one_div, add_le_add_iff_left]
      linarith [le_abs_self C₁, le_max_right |C₀| |C₁|]
lemma ZeroWindowFinite {t : ℝ} (ht : |t| ≥ 2) : (ZeroWindow t).Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  have zerosSubset : ZeroWindow t ⊆ Metric.closedBall (3 / 2 + I * t) (3 / 4) := fun _ hx => by
    simpa only [dist_eq_norm, Metric.mem_closedBall, ge_iff_le] using hx.2
  obtain ⟨x, hxK, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall (3 / 2 + I * t) (3 / 4)) zerosSubset
  have hfAnalytic : AnalyticOnNhd ℂ riemannZeta (Metric.ball (3 / 2 + I * t) 1) := by
    intro z hz; simp only [Metric.mem_ball, Complex.dist_eq] at hz
    have him : |z.im| > 1 := by
      have := abs_lt.mp (lt_of_le_of_lt (Complex.abs_im_le_norm (z - (3 / 2 + I * ↑t))) hz)
      simp only [sub_im, add_im, div_ofNat_im, im_ofNat, zero_div, mul_im, I_re, ofReal_im,
        mul_zero, I_im, ofReal_re, one_mul, zero_add, neg_lt_sub_iff_lt_add] at this
      simp only [gt_iff_lt, lt_abs]
      by_cases tpos : 0 < t
      · rw [abs_of_pos tpos] at ht
        exact Or.inl (by linarith)
      · rw [abs_of_nonpos (not_lt.mp tpos)] at ht
        exact Or.inr (by linarith)
    refine analyticAt_riemannZeta (fun h => ?_)
    simp only [h, one_im, gt_iff_lt, abs_zero] at him
    linarith
  have hfeq : Set.EqOn riemannZeta 0 (Metric.ball (3 / 2 + I * t) 1) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hfAnalytic
      Metric.isPreconnected_ball (z₀ := x) ?_ ?_
    · simp only [Metric.mem_ball, Metric.mem_closedBall] at hxK ⊢
      linarith
    · simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      refine hacc.mono (principal_mono.mpr fun _ h => h.1)
  have hne : riemannZeta (3 / 2 + I * t) ≠ 0 := by
    exact riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  exact hne (hfeq (Metric.mem_ball_self (by linarith)))
end
/-! ## LeanLab.PNTPort.DirichletZF.LogDeriv -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Metric
open scoped ArithmeticFunction.Moebius
variable {N : ℕ} [NeZero N]
noncomputable def Z : ℝ := ∑' n : ℕ, ‖LSeries.term 1 ((3 : ℂ) / 2) n‖
lemma summable_Z : Summable fun n : ℕ ↦ ‖LSeries.term 1 ((3 : ℂ) / 2) n‖ :=
  (LSeriesSummable_one_iff.mpr (by norm_num)).norm
lemma one_le_Z : 1 ≤ Z := by
  have h1 : ‖LSeries.term 1 ((3 : ℂ) / 2) 1‖ = 1 := by simp [LSeries.term]
  rw [← h1]
  exact summable_Z.le_tsum 1 (fun n _ ↦ norm_nonneg _)
lemma Z_pos : 0 < Z := lt_of_lt_of_le one_pos one_le_Z
lemma norm_LSeries_le_Z {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (t : ℝ) :
    ‖LSeries f ((3 : ℂ) / 2 + I * t)‖ ≤ Z := by
  set s : ℂ := (3 : ℂ) / 2 + I * t
  have hb : ∀ n, ‖LSeries.term f s n‖ ≤ ‖LSeries.term 1 ((3 : ℂ) / 2) n‖ := fun n ↦
    (LSeries.norm_term_le s (g := 1) (by simpa using hf n)).trans
      (LSeries.norm_term_le_of_re_le_re _ (by simp [s]) n)
  have hs : Summable fun n ↦ ‖LSeries.term f s n‖ :=
    summable_Z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖LSeries f s‖ = ‖∑' n, LSeries.term f s n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ Z := hs.tsum_le_tsum hb summable_Z
lemma re_c (t : ℝ) : ((3 : ℂ) / 2 + I * t).re = 3 / 2 := by simp
lemma norm_LFunction_ge (χ : DirichletCharacter ℂ N) (t : ℝ) :
    1 / Z ≤ ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
  have hs : 1 < ((3 : ℂ) / 2 + I * t).re := by rw [re_c]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hb : ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) ((3 : ℂ) / 2 + I * t)‖ ≤ Z := by
    refine norm_LSeries_le_Z (fun n ↦ ?_) t
    simp only [Pi.mul_apply, norm_mul]
    have h1 := χ.norm_le_one n
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [norm_nonneg (χ n), norm_nonneg ((μ n : ℤ) : ℂ)]
  have hprod : ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) ((3 : ℂ) / 2 + I * t)‖ *
      ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) ((3 : ℂ) / 2 + I * t)‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  rw [div_le_iff₀ Z_pos]
  nlinarith [norm_nonneg (LSeries (fun n : ℕ ↦ (χ n : ℂ)) ((3 : ℂ) / 2 + I * t))]
lemma LFunction_c_ne_zero (χ : DirichletCharacter ℂ N) (t : ℝ) :
    DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t) ≠ 0 := by
  intro h
  have := norm_LFunction_ge χ t
  rw [h, norm_zero] at this
  have := Z_pos
  have : 0 < 1 / Z := by positivity
  linarith
lemma norm_LFunction_disc {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 5 / 6) :
    ‖DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t))‖ ≤ 2 * N * (|t| + 3) := by
  set s := z + ((3 : ℂ) / 2 + I * t) with hs
  have hzre : |z.re| ≤ 5 / 6 := (Complex.abs_re_le_norm z).trans hz
  have hre : 2 / 3 ≤ s.re := by
    rw [hs, add_re, re_c]; linarith [(abs_le.mp hzre).1]
  have hnorm : ‖s‖ ≤ |t| + 3 := by
    have h1 : ‖(3 : ℂ) / 2‖ = 3 / 2 := by
      rw [norm_div]; simp
    have h2 : ‖I * (t : ℂ)‖ = |t| := by simp
    calc ‖s‖ ≤ ‖z‖ + (‖(3 : ℂ) / 2‖ + ‖I * (t : ℂ)‖) :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ |t| + 3 := by rw [h1, h2]; linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re :=
        norm_LFunction_le hχ (by linarith)
    _ ≤ N * (|t| + 3) / (2 / 3) := by
        apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm hN) (by norm_num) hre
    _ ≤ 2 * N * (|t| + 3) := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg t]
noncomputable def fShift (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ → ℂ :=
  fun z ↦ DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t))
lemma fShift_differentiable {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    Differentiable ℂ (fShift χ t) :=
  (DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.add_const _)
lemma fShift_analyticAt {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) (z : ℂ) :
    AnalyticAt ℂ (fShift χ t) z :=
  (fShift_differentiable hχ t).analyticAt z
lemma fShift_zero_ne (χ : DirichletCharacter ℂ N) (t : ℝ) : fShift χ t 0 ≠ 0 := by
  simpa [fShift] using LFunction_c_ne_zero χ t
lemma fShift_finite_zeros {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    (SetOfZeros 1 (fShift χ t)).Finite := by
  by_contra hinf; rw [Set.not_finite] at hinf
  have zerosSubset : SetOfZeros 1 (fShift χ t) ⊆ closedBall (0 : ℂ) 1 := fun _ hx ↦ by
    simpa only [mem_closedBall, _root_.dist_zero_right] using hx.1
  obtain ⟨x, hxK, hacc⟩ :=
    hinf.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) zerosSubset
  have hfAnalytic : AnalyticOnNhd ℂ (fShift χ t) (ball (0 : ℂ) 2) :=
    fun z _ ↦ fShift_analyticAt hχ t z
  have hfeq : Set.EqOn (fShift χ t) 0 (ball (0 : ℂ) 2) := by
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure hfAnalytic
      isPreconnected_ball (z₀ := x) ?_ ?_
    · simp only [mem_ball, mem_closedBall, _root_.dist_zero_right] at hxK ⊢
      linarith
    · simp only [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]
      exact hacc.mono (principal_mono.mpr fun _ h ↦ h.2)
  exact fShift_zero_ne χ t (hfeq (mem_ball_self (by norm_num)))
noncomputable def K0 : ℝ :=
  16 * (3 / 4 : ℝ) ^ 2 / (3 / 4 - 2 / 3) ^ 3 +
    1 / (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) * Real.log ((5 / 6) / (4 / 5)))
lemma K0_pos : 0 < K0 := by
  unfold K0
  have : 0 < Real.log ((5 / 6 : ℝ) / (4 / 5)) := Real.log_pos (by norm_num)
  have : (0 : ℝ) < (5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5 := by norm_num
  positivity
noncomputable def Bt (N : ℕ) (t : ℝ) : ℝ := 2 * N * (|t| + 3) * Z
lemma one_lt_Bt (t : ℝ) : 1 < Bt N t := by
  unfold Bt
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ := one_le_Z
  have ht := abs_nonneg t
  have h1 : (1 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
  nlinarith
theorem logDeriv_sub_sum_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) (fShift χ t)) :
    ‖deriv (fShift χ t) z / fShift χ t z -
      ∑ ρ ∈ (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
        (fShift_finite_zeros hχ t)).toFinset,
        analyticOrderNatAt (fShift χ t) ρ / (z - ρ)‖ ≤ K0 * Real.log (Bt N t) := by
  set f := fShift χ t with hf
  have f0 : f 0 ≠ 0 := fShift_zero_ne χ t
  have hfz : f z ≠ 0 := by
    intro h
    exact hz.2 ⟨(mem_closedBall_zero_iff.mp hz.1).trans (by norm_num), h⟩
  set g : ℂ → ℂ := fun z ↦ f z / f 0 with hg
  have gAnalytic : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) :=
    fun z _ ↦ (fShift_analyticAt hχ t z).div_const
  have g0 : g 0 = 1 := by simp [hg, f0]
  have hzeros : ∀ R, SetOfZeros R g = SetOfZeros R f := by
    intro R; ext ρ; simp [SetOfZeros, hg, f0]
  have gFinite : (SetOfZeros 1 g).Finite := by
    rw [hzeros]; exact fShift_finite_zeros hχ t
  have gBound : ∀ w : ℂ, ‖w‖ ≤ 5 / 6 → ‖g w‖ ≤ Bt N t := by
    intro w hw
    have h1 := norm_LFunction_disc hχ t hw
    have h2 := norm_LFunction_ge χ t
    have hf0 : ‖f 0‖ = ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
      simp [hf, fShift]
    have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr f0
    rw [hg, norm_div, div_le_iff₀ hpos]
    have hZ := Z_pos
    have : 1 ≤ Z * ‖f 0‖ := by
      rw [hf0]; rw [div_le_iff₀ hZ] at h2; linarith
    unfold Bt
    have hb : 0 ≤ 2 * (N : ℝ) * (|t| + 3) := by positivity
    calc ‖f w‖ ≤ 2 * N * (|t| + 3) := h1
      _ ≤ 2 * N * (|t| + 3) * (Z * ‖f 0‖) := le_mul_of_one_le_right hb this
      _ = 2 * N * (|t| + 3) * Z * ‖f 0‖ := by ring
  have ghz : z ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) g := by
    rw [hzeros]; exact hz
  have key := FinalBound (one_lt_Bt t) (by norm_num : (0 : ℝ) < 2 / 3)
    (by norm_num : (2 / 3 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (3 / 4 : ℝ) < 4 / 5) (by norm_num : (4 / 5 : ℝ) < 5 / 6)
    (by norm_num : (5 / 6 : ℝ) < 1) gAnalytic g0 gFinite gBound ghz
  have hset : (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) gFinite).toFinset =
      (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
        (fShift_finite_zeros hχ t)).toFinset := by
    simp only [Set.Finite.toFinset_inj]; exact hzeros _
  rw [hset] at key
  have hderiv : deriv g z / g z = deriv f z / f z := by
    have : deriv g z = deriv f z / f 0 := by
      simp only [hg]; rw [deriv_div_const]
    rw [this]; simp only [hg]; field_simp
  have hord : ∀ ρ, analyticOrderNatAt g ρ = analyticOrderNatAt f ρ := fun ρ ↦
    analyticOrderNatAt_fun_div_const f0 (fShift_analyticAt hχ t ρ)
  simp only [hderiv, hord] at key
  convert key using 2
  rfl
lemma re_natCast_div_nonneg (n : ℕ) {w : ℂ} (hw : 0 ≤ w.re) : 0 ≤ ((n : ℂ) / w).re := by
  rw [Complex.div_re]
  simp only [natCast_re, natCast_im, zero_mul, add_zero, zero_div]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) hw) (normSq_nonneg w)
lemma one_le_order {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {ρ : ℂ}
    (hρ : fShift χ t ρ = 0) : 1 ≤ analyticOrderNatAt (fShift χ t) ρ := by
  simp only [Nat.one_le_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero,
    analyticOrderAt_eq_zero, analyticOrderAt_eq_top, not_or, not_not]
  refine ⟨⟨fShift_analyticAt hχ t ρ, hρ⟩, fun h ↦ ?_⟩
  have hU : AnalyticOnNhd ℂ (fShift χ t) univ := fun z _ ↦ fShift_analyticAt hχ t z
  have := hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ)
    (by simpa [EventuallyEq] using h) (mem_univ 0)
  exact fShift_zero_ne χ t this
lemma shift_setup {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ} (hd0 : d ∈ Ioo 0 1) :
    ((d : ℂ) - 1 / 2) ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) (fShift χ t) ∧
    ((d : ℂ) - 1 / 2) + ((3 : ℂ) / 2 + I * t) = 1 + d + I * t := by
  have hn : ‖(d : ℂ) - 1 / 2‖ ≤ 1 / 2 := by
    have : (d : ℂ) - 1 / 2 = ((d - 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hd0.1, hd0.2]
  have he : ((d : ℂ) - 1 / 2) + ((3 : ℂ) / 2 + I * t) = 1 + d + I * t := by ring
  refine ⟨⟨mem_closedBall_zero_iff.mpr (hn.trans (by norm_num)), fun h ↦ ?_⟩, he⟩
  have h2 := h.2
  simp only [fShift, he] at h2
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) ?_ h2
  simp; linarith [hd0.1]
theorem shiftAny_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
        DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤ K0 * Real.log (Bt N t) := by
  obtain ⟨hz, he⟩ := shift_setup hχ t hd0
  have key := logDeriv_sub_sum_le hχ t hz
  set z : ℂ := (d : ℂ) - 1 / 2
  set T := (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
    (fShift_finite_zeros hχ t)).toFinset
  have hd : deriv (fShift χ t) z = deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) := by
    show deriv (fun w ↦ DirichletCharacter.LFunction χ (w + ((3 : ℂ) / 2 + I * t))) z = _
    rw [deriv_comp_add_const, he]
  have hv : fShift χ t z = DirichletCharacter.LFunction χ (1 + d + I * t) := by
    show DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t)) = _
    rw [he]
  rw [hd, hv] at key
  have hS : 0 ≤ (∑ ρ ∈ T, (analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun ρ hρ ↦ re_natCast_div_nonneg _ ?_
    have hρ' := (Set.Finite.mem_toFinset _).mp hρ
    have hL : ρ + ((3 : ℂ) / 2 + I * t) ∈ {s : ℂ | s.re < 1} := by
      by_contra hc
      simp only [mem_ofPred_eq, not_lt] at hc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ'.2
    simp only [mem_ofPred_eq] at hL
    rw [add_re, re_c] at hL
    simp [z]; linarith [hd0.1]
  have := (Complex.re_le_norm _).trans
    ((norm_neg (_ : ℂ)).le.trans key)
  rw [neg_sub, sub_re] at this
  linarith
theorem shiftOne_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * ρ.im) /
        DirichletCharacter.LFunction χ (1 + d + I * ρ.im)).re ≤
      K0 * Real.log (Bt N ρ.im) + 4 - 1 / (1 + d - ρ.re) := by
  set t := ρ.im with ht
  have hβ : ρ.re < 1 := by
    by_contra hc; push Not at hc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
  have hpos : 0 < 1 + d - ρ.re := by linarith [hd0.1]
  obtain ⟨hz, he⟩ := shift_setup hχ t hd0
  have key := logDeriv_sub_sum_le hχ t hz
  set z : ℂ := (d : ℂ) - 1 / 2
  set c : ℂ := (3 : ℂ) / 2 + I * t
  set T := (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1)
    (fShift_finite_zeros hχ t)).toFinset
  have hd : deriv (fShift χ t) z = deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) := by
    show deriv (fun w ↦ DirichletCharacter.LFunction χ (w + ((3 : ℂ) / 2 + I * t))) z = _
    rw [deriv_comp_add_const, he]
  have hv : fShift χ t z = DirichletCharacter.LFunction χ (1 + d + I * t) := by
    show DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t)) = _
    rw [he]
  rw [hd, hv] at key
  have hterm : ∀ ρ' ∈ T, 0 ≤ ((analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')).re := by
    intro ρ' hρ'
    refine re_natCast_div_nonneg _ ?_
    have hρ'' := (Set.Finite.mem_toFinset _).mp hρ'
    have hL : (ρ' + c).re < 1 := by
      by_contra hc
      push Not at hc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ''.2
    rw [add_re, re_c] at hL
    simp [z]; linarith [hd0.1]
  have hmain := (Complex.re_le_norm _).trans ((norm_neg (_ : ℂ)).le.trans key)
  rw [neg_sub, sub_re] at hmain
  have hlog : 0 ≤ K0 * Real.log (Bt N t) :=
    mul_nonneg K0_pos.le (Real.log_nonneg (one_lt_Bt t).le)
  have hρc : ρ - c = ((ρ.re - 3 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [c, ht]
  by_cases hin : ‖ρ - c‖ ≤ 3 / 4
  · have hmem : ρ - c ∈ T := by
      rw [Set.Finite.mem_toFinset]
      refine ⟨hin, ?_⟩
      show DirichletCharacter.LFunction χ (ρ - c + c) = 0
      rw [sub_add_cancel]; exact hρ
    have hsplit := Finset.add_sum_erase T
      (fun ρ' ↦ (analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')) hmem
    have hrest : 0 ≤ (∑ ρ' ∈ T.erase (ρ - c),
        (analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg fun ρ' h ↦ hterm ρ' (Finset.mem_of_mem_erase h)
    have hzr : z - (ρ - c) = ((1 + d - ρ.re : ℝ) : ℂ) := by
      rw [hρc]; simp only [z]; push_cast; ring
    have hone : 1 / (1 + d - ρ.re) ≤
        ((analyticOrderNatAt (fShift χ t) (ρ - c) : ℂ) / (z - (ρ - c))).re := by
      have h0 : fShift χ t (ρ - c) = 0 := by
        show DirichletCharacter.LFunction χ (ρ - c + c) = 0
        rw [sub_add_cancel]; exact hρ
      have h1 : (1 : ℝ) ≤ analyticOrderNatAt (fShift χ t) (ρ - c) := by
        exact_mod_cast one_le_order hχ t h0
      rw [hzr, ← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.ofReal_re]
      exact div_le_div_of_nonneg_right h1 hpos.le
    rw [← hsplit, add_re] at hmain
    linarith
  · push Not at hin
    rw [hρc, Complex.norm_real, Real.norm_eq_abs] at hin
    have hβ' : ρ.re < 3 / 4 := by
      rcases lt_abs.mp hin with h | h <;> linarith
    have h4 : 1 / (1 + d - ρ.re) ≤ 4 := by
      rw [div_le_iff₀ hpos]; linarith [hd0.1]
    have hS : 0 ≤ (∑ ρ' ∈ T, (analyticOrderNatAt (fShift χ t) ρ' : ℂ) / (z - ρ')).re := by
      rw [Complex.re_sum]; exact Finset.sum_nonneg hterm
    linarith
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.ThreeFourOne -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex LSeries ArithmeticFunction DirichletCharacter
lemma three_four_one_unit {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * z.re + (z ^ 2).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have h2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [pow_two, Complex.mul_re]; ring
  rw [h2]
  nlinarith [sq_nonneg (z.re + 1)]
lemma term_comb_nonneg {N : ℕ} (χ : DirichletCharacter ℂ N) (σ : ℝ) (t : ℝ)
    (n : ℕ) :
    0 ≤ 3 * (term ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) σ n).re
      + 4 * (term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ + t * I) n).re
      + (term ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ + 2 * t * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsplit : ∀ u : ℝ, ((n : ℂ) ^ ((σ : ℂ) + u * I)) =
      ((n : ℝ) ^ σ : ℝ) * (n : ℂ) ^ ((u : ℂ) * I) := by
    intro u
    rw [Complex.cpow_add _ _ (by exact_mod_cast hn), ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow hn0.le]
  set a : ℝ := (n : ℝ) ^ σ with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hn0 σ
  set w : ℂ := (n : ℂ) ^ ((t : ℂ) * I) with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    simp
  have hw0 : w ≠ 0 := by
    intro h; rw [h] at hw1; simp at hw1
  have hw2 : (n : ℂ) ^ (((2 * t : ℝ) : ℂ) * I) = w ^ 2 := by
    rw [hw, ← Complex.cpow_nat_mul]
    push_cast; ring_nf
  set Lv : ℝ := Λ n with hL
  have hL0 : 0 ≤ Lv := vonMangoldt_nonneg
  have e1 : (n : ℂ) ^ (σ : ℂ) = (a : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  have e2 : (n : ℂ) ^ ((σ : ℂ) + t * I) = (a : ℂ) * w := hsplit t
  have e3 : (n : ℂ) ^ ((σ : ℂ) + 2 * t * I) = (a : ℂ) * w ^ 2 := by
    have := hsplit (2 * t); push_cast at this; rw [this]
    congr 1; rw [← hw2]; push_cast; ring_nf
  rw [e1, e2, e3]
  by_cases hu : IsUnit (n : ZMod N)
  · have h1 : (1 : DirichletCharacter ℂ N) n = 1 := by
      simp [MulChar.one_apply hu]
    have hχ : ‖χ n‖ = 1 := by
      have := χ.unit_norm_eq_one hu.unit
      rwa [IsUnit.unit_spec] at this
    have hχ2 : (χ ^ 2) n = (χ n) ^ 2 := by simp [pow_two]
    rw [h1, hχ2]
    set z : ℂ := χ n * w⁻¹ with hz
    have hz1 : ‖z‖ = 1 := by simp [hz, hχ, hw1]
    have key := three_four_one_unit hz1
    have r1 : (1 * (Lv : ℂ) / (a : ℂ)).re = Lv / a := by
      rw [one_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    have r2 : (χ n * (Lv : ℂ) / ((a : ℂ) * w)).re = Lv / a * z.re := by
      rw [hz]
      have : χ n * (Lv : ℂ) / ((a : ℂ) * w) = ((Lv / a : ℝ) : ℂ) * (χ n * w⁻¹) := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul]
    have r3 : ((χ n) ^ 2 * (Lv : ℂ) / ((a : ℂ) * w ^ 2)).re = Lv / a * (z ^ 2).re := by
      rw [hz]
      have : (χ n) ^ 2 * (Lv : ℂ) / ((a : ℂ) * w ^ 2) = ((Lv / a : ℝ) : ℂ) * (χ n * w⁻¹) ^ 2 := by
        push_cast; field_simp
      rw [this, Complex.re_ofReal_mul]
    rw [r1, r2, r3]
    have hLa : 0 ≤ Lv / a := div_nonneg hL0 ha0.le
    nlinarith [mul_nonneg hLa key]
  · have h0 : ∀ ψ : DirichletCharacter ℂ N, ψ n = 0 := fun ψ ↦ ψ.map_nonunit hu
    simp [h0]
theorem three_four_one_LSeries {N : ℕ} (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    0 ≤ 3 * (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) σ).re
      + 4 * (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ + t * I)).re
      + (LSeries ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ + 2 * t * I)).re := by
  have s1 : LSeriesSummable ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) σ :=
    LSeriesSummable_twist_vonMangoldt _ (by simpa using hσ)
  have s2 : LSeriesSummable ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ + t * I) :=
    LSeriesSummable_twist_vonMangoldt _ (by simpa using hσ)
  have s3 : LSeriesSummable ((fun n : ℕ ↦ ((χ ^ 2) n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) (σ + 2 * t * I) :=
    LSeriesSummable_twist_vonMangoldt _ (by simpa using hσ)
  simp only [LSeries]
  rw [Complex.re_tsum s1, Complex.re_tsum s2, Complex.re_tsum s3,
    ← tsum_mul_left, ← tsum_mul_left]
  have r1 := (Complex.reCLM.summable s1).mul_left 3
  have r2 := (Complex.reCLM.summable s2).mul_left 4
  have r3 := Complex.reCLM.summable s3
  simp only [Complex.reCLM_apply] at r1 r2 r3
  rw [← r1.tsum_add r2, ← (r1.add r2).tsum_add r3]
  exact tsum_nonneg fun n ↦ term_comb_nonneg χ σ t n
theorem three_four_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ
          / LFunction (1 : DirichletCharacter ℂ N) σ).re
      + 4 * (-deriv (LFunction χ) (σ + t * I) / LFunction χ (σ + t * I)).re
      + (-deriv (LFunction (χ ^ 2)) (σ + 2 * t * I) / LFunction (χ ^ 2) (σ + 2 * t * I)).re := by
  have key := three_four_one_LSeries χ hσ t
  have hre : ∀ u : ℝ, 1 < ((σ : ℂ) + u * I).re := fun u ↦ by simpa using hσ
  have conv : ∀ (ψ : DirichletCharacter ℂ N) (s : ℂ), 1 < s.re →
      -deriv (LFunction ψ) s / LFunction ψ s = LSeries ((fun n : ℕ ↦ (ψ n : ℂ)) * (fun n : ℕ ↦ (Λ n : ℂ))) s := by
    intro ψ s hs
    rw [LSeries_twist_vonMangoldt_eq ψ hs, LFunction_eq_LSeries ψ hs]
    congr 2
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact LFunction_eq_LSeries ψ hz
  rw [conv _ _ (by simpa using hσ), conv _ _ (by simpa using hre t),
    conv _ _ (by simpa using hre (2 * t))]
  · exact key
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.ZeroFree -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter
lemma neg_logDeriv_eq_LSeries {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      LSeries ((fun n : ℕ ↦ (ψ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) s := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs,
    DirichletCharacter.LFunction_eq_LSeries ψ hs]
  congr 2
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact DirichletCharacter.LFunction_eq_LSeries ψ hz
lemma term_principal_le {N : ℕ} (σ : ℝ) (n : ℕ) :
    (LSeries.term ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) σ n).re ≤
      (LSeries.term (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  rw [e1]
  have ha : 0 < (n : ℝ) ^ σ := Real.rpow_pos_of_pos hn0 σ
  have hL : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  have r2 : ((ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ)).re =
      ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [r2]
  by_cases hu : IsUnit (n : ZMod N)
  · have h1 : (1 : DirichletCharacter ℂ N) n = 1 := by simp [MulChar.one_apply hu]
    rw [h1, one_mul, r2]
  · have h0 : (1 : DirichletCharacter ℂ N) n = 0 := MulChar.map_nonunit _ hu
    rw [h0, zero_mul, zero_div, zero_re]
    exact div_nonneg hL ha.le
theorem principal_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N] (d : ℝ), d ∈ Ioo 0 1 →
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (1 + d) /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (1 + d)).re ≤ 1 / d + A := by
  obtain ⟨C, hC, h⟩ := ShiftZeroBound
  refine ⟨C, hC, fun N _ d hd ↦ ?_⟩
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd.1]
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + d := by push_cast; ring
  have e := neg_logDeriv_eq_LSeries (1 : DirichletCharacter ℂ N) hs
  rw [hcast] at e
  rw [e]
  have hz := h d hd
  have hζ : LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ) =
      -deriv riemannZeta (1 + d) / riemannZeta (1 + d) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, hcast]
  have s1 : LSeriesSummable ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)))
      ((1 + d : ℝ) : ℂ) := DirichletCharacter.LSeriesSummable_twist_vonMangoldt _ hs
  have s2 : LSeriesSummable (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have hle : (LSeries ((fun n : ℕ ↦ ((1 : DirichletCharacter ℂ N) n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)))
      ((1 + d : ℝ) : ℂ)).re ≤ (LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ)).re := by
    simp only [LSeries]
    rw [Complex.re_tsum s1, Complex.re_tsum s2]
    exact (Complex.reCLM.summable s1).tsum_le_tsum (fun n ↦ term_principal_le (1 + d) n)
      (Complex.reCLM.summable s2)
  rw [hζ, hcast] at hle
  rw [neg_div, neg_re] at hle
  linarith
lemma neg_div_re_eq (a b : ℂ) : (-a / b).re = -(a / b).re := by rw [neg_div, neg_re]
lemma log_Bt_two_mul_le {N : ℕ} [NeZero N] (t : ℝ) :
    Real.log (Bt N (2 * t)) ≤ 2 * Real.log (Bt N t) := by
  have h1 := one_lt_Bt (N := N) t
  have hB2 : Bt N (2 * t) ≤ 2 * Bt N t := by
    unfold Bt
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hZ := Z_pos
    rw [abs_mul, abs_two]
    have : 2 * |t| + 3 ≤ 2 * (|t| + 3) := by linarith
    have hNZ : 0 ≤ 2 * (N : ℝ) * Z := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hNZ]
  have h6 : 2 ≤ Bt N t := by
    unfold Bt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hZ := one_le_Z
    have ht := abs_nonneg t
    have : (6 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
    nlinarith
  calc Real.log (Bt N (2 * t)) ≤ Real.log (2 * Bt N t) :=
        Real.log_le_log (by linarith [one_lt_Bt (N := N) (2 * t)]) hB2
    _ = Real.log 2 + Real.log (Bt N t) := Real.log_mul (by norm_num) (by linarith)
    _ ≤ Real.log (Bt N t) + Real.log (Bt N t) := by
        gcongr
    _ = 2 * Real.log (Bt N t) := by ring
lemma one_le_log_Bt {N : ℕ} [NeZero N] (t : ℝ) : 1 ≤ Real.log (Bt N t) := by
  have h6 : Real.exp 1 ≤ Bt N t := by
    unfold Bt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hZ := one_le_Z
    have ht := abs_nonneg t
    have : (6 : ℝ) ≤ 2 * N * (|t| + 3) := by nlinarith
    have he := Real.exp_one_lt_d9
    nlinarith
  rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
  exact h6
theorem zero_free_complex : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ^ 2 ≠ 1 → ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) := by
  obtain ⟨A, hA, hprin⟩ := principal_bound
  set M : ℝ := 6 * K0 + 3 * A + 16 with hM
  have hK := K0_pos
  have hMpos : 1 < M := by rw [hM]; linarith
  refine ⟨3 / (52 * M), by positivity, fun N _ χ hχ2 ρ hρ ↦ ?_⟩
  have hχ : χ ≠ 1 := by rintro rfl; exact hχ2 (one_pow 2)
  set t := ρ.im with ht
  set Lg := Real.log (Bt N t) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_Bt t
  set D := M * Lg with hD
  have hD1 : 1 < D := by rw [hD]; nlinarith
  set d : ℝ := 1 / (4 * D) with hd
  have hd0 : d ∈ Ioo 0 1 := by
    rw [hd]; constructor
    · positivity
    · rw [div_lt_one (by linarith)]; linarith
  have hβ1 : ρ.re < 1 := by
    by_contra hc; push Not at hc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
  have hpos : 0 < 1 + d - ρ.re := by linarith [hd0.1]
  have b0 := hprin N d hd0
  have b1 := shiftOne_bound hχ hd0 hρ
  have b2 := shiftAny_bound (by exact hχ2 : χ ^ 2 ≠ 1) (2 * t) hd0
  have hlog2 := log_Bt_two_mul_le (N := N) t
  have key := three_four_one χ (show 1 < 1 + d by linarith [hd0.1]) t
  simp only [Complex.ofReal_add, Complex.ofReal_one] at key
  have c1 : (1 : ℂ) + d + t * I = 1 + d + I * t := by ring
  have c2 : (1 : ℂ) + d + 2 * t * I = 1 + d + I * ((2 * t : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2] at key
  simp only [neg_div_re_eq] at key b0
  rw [← ht] at b1
  rw [← hLg] at b1 hlog2
  have hcomb : 4 / (1 + d - ρ.re) ≤ 3 / d + D := by
    have hKL : 0 ≤ K0 * Lg := mul_nonneg hK.le (by linarith)
    have e4 : 4 / (1 + d - ρ.re) = 4 * (1 / (1 + d - ρ.re)) := by ring
    have e3 : 3 / d = 3 * (1 / d) := by ring
    have hA' : A ≤ A * Lg := le_mul_of_one_le_right (by linarith) hL1
    have h2 := mul_le_mul_of_nonneg_left hlog2 hK.le
    rw [e4, e3, hD, hM]
    nlinarith
  have h3d : 3 / d = 12 * D := by rw [hd]; field_simp; ring
  rw [h3d] at hcomb
  have h13 : 4 ≤ 13 * D * (1 + d - ρ.re) := by
    rw [div_le_iff₀ hpos] at hcomb; linarith
  have hfinal : ρ.re ≤ 1 - 3 / (52 * D) := by
    have hDpos : 0 < D := by linarith
    have : 4 / (13 * D) ≤ 1 + d - ρ.re := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e : 1 + d - 4 / (13 * D) = 1 - 3 / (52 * D) := by
      rw [hd]; field_simp; ring
    linarith
  have e : 3 / (52 * M) / Lg = 3 / (52 * D) := by
    rw [hD]; field_simp
  rw [e]; exact hfinal
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.Page -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Metric Classical
variable {N : ℕ} [NeZero N]
noncomputable def Tset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) : Finset ℂ :=
  (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) (fShift_finite_zeros hχ t)).toFinset
lemma mem_Tset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ} :
    ρ ∈ Tset hχ t ↔ ‖ρ‖ ≤ 3 / 4 ∧ fShift χ t ρ = 0 := by
  simp [Tset, SetOfZeros]
lemma re_lt_of_mem_Tset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ Tset hχ t) : ρ.re + 3 / 2 < 1 := by
  have h := (mem_Tset.mp hρ).2
  by_contra hc; push Not at hc
  refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) ?_ h
  rw [add_re, re_c]; exact hc
lemma shift_with_sum {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {d : ℝ}
    (hd0 : d ∈ Ioo 0 1) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) /
        DirichletCharacter.LFunction χ (1 + d + I * t)).re ≤ K0 * Real.log (Bt N t) -
      (∑ ρ ∈ Tset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)).re := by
  obtain ⟨hz, he⟩ := shift_setup hχ t hd0
  have key := logDeriv_sub_sum_le hχ t hz
  set z : ℂ := (d : ℂ) - 1 / 2
  have hd : deriv (fShift χ t) z = deriv (DirichletCharacter.LFunction χ) (1 + d + I * t) := by
    show deriv (fun w ↦ DirichletCharacter.LFunction χ (w + ((3 : ℂ) / 2 + I * t))) z = _
    rw [deriv_comp_add_const, he]
  have hv : fShift χ t z = DirichletCharacter.LFunction χ (1 + d + I * t) := by
    show DirichletCharacter.LFunction χ (z + ((3 : ℂ) / 2 + I * t)) = _
    rw [he]
  rw [hd, hv] at key
  have := (Complex.re_le_norm _).trans ((norm_neg (_ : ℂ)).le.trans key)
  rw [neg_sub, sub_re] at this
  unfold Tset
  linarith
omit [NeZero N] in
lemma zeta_plus_L_nonneg (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ).re +
      (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) σ).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have s1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  simp only [LSeries]
  rw [Complex.re_tsum s1, Complex.re_tsum s2]
  have r1 := Complex.reCLM.summable s1
  have r2 := Complex.reCLM.summable s2
  simp only [Complex.reCLM_apply] at r1 r2
  rw [← r1.tsum_add r2]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  rw [e1]
  set a : ℝ := (n : ℝ) ^ σ
  have ha : 0 < a := Real.rpow_pos_of_pos hn0 σ
  set Lv : ℝ := ArithmeticFunction.vonMangoldt n
  have hL : 0 ≤ Lv := ArithmeticFunction.vonMangoldt_nonneg
  have r1 : ((Lv : ℂ) / (a : ℂ)).re = Lv / a := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  have r2 : (χ n * (Lv : ℂ) / (a : ℂ)).re = Lv / a * (χ n).re := by
    have : χ n * (Lv : ℂ) / (a : ℂ) = ((Lv / a : ℝ) : ℂ) * χ n := by
      push_cast; field_simp
    rw [this, Complex.re_ofReal_mul]
  rw [r1, r2]
  have hre : -1 ≤ (χ n).re := by
    have h1 := Complex.abs_re_le_norm (χ n)
    have h2 := χ.norm_le_one n
    linarith [(abs_le.mp (h1.trans h2)).1]
  have : 0 ≤ Lv / a := div_nonneg hL ha.le
  nlinarith
theorem page_count : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 31 ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1),
      ∑ ρ ∈ (Tset hχ 0).filter (fun ρ ↦ 1 - c / Real.log (Bt N 0) ≤ ρ.re + 3 / 2 ∧
          |ρ.im| ≤ c / Real.log (Bt N 0)),
        analyticOrderNatAt (fShift χ 0) ρ ≤ 1 := by
  obtain ⟨C, hC, hz⟩ := ShiftZeroBound
  have hK := K0_pos
  set c : ℝ := 1 / (31 * (K0 + C + 1)) with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  refine ⟨c, hcpos, ?_, fun N _ χ hχ ↦ ?_⟩
  · rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set Lg := Real.log (Bt N 0) with hLdef
  have hL1 : 1 ≤ Lg := one_le_log_Bt 0
  set η : ℝ := c / Lg with hη
  have hηpos : 0 < η := by positivity
  have hη31 : η ≤ 1 / 31 := by
    rw [hη, div_le_iff₀ (by linarith)]
    have : c ≤ 1 / 31 := by rw [hc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith
  set d : ℝ := 2 * η with hd
  have hd0 : d ∈ Ioo 0 1 := ⟨by positivity, by linarith⟩
  set F := (Tset hχ 0).filter (fun ρ ↦ 1 - c / Real.log (Bt N 0) ≤ ρ.re + 3 / 2 ∧
    |ρ.im| ≤ c / Real.log (Bt N 0))
  by_contra hcon
  push Not at hcon
  have hm : (2 : ℝ) ≤ ∑ ρ ∈ F, (analyticOrderNatAt (fShift χ 0) ρ : ℝ) := by
    have : 2 ≤ ∑ ρ ∈ F, analyticOrderNatAt (fShift χ 0) ρ := hcon
    exact_mod_cast this
  set w : ℂ → ℂ := fun ρ ↦ (analyticOrderNatAt (fShift χ 0) ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)
  have hterm : ∀ ρ ∈ Tset hχ 0, 0 ≤ (w ρ).re := by
    intro ρ hρ
    refine re_natCast_div_nonneg _ ?_
    have := re_lt_of_mem_Tset hρ
    simp; linarith [hd0.1]
  have hbig : ∀ ρ ∈ F, (analyticOrderNatAt (fShift χ 0) ρ : ℝ) * (4 / (15 * η)) ≤ (w ρ).re := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hT, hβ, hγ⟩ := hρ
    have hβ1 := re_lt_of_mem_Tset hT
    set a : ℝ := d - 1 / 2 - ρ.re
    have ha1 : 2 * η < a := by simp only [a]; linarith
    have ha2 : a ≤ 3 * η := by simp only [a]; rw [← hLdef, ← hη] at hβ; linarith
    have hγ' : |ρ.im| ≤ η := by rw [← hLdef, ← hη] at hγ; exact hγ
    have hb2 : ρ.im ^ 2 ≤ a ^ 2 / 4 := by
      have : |ρ.im| ≤ a / 2 := by linarith
      have h0 := abs_nonneg ρ.im
      nlinarith [sq_abs ρ.im]
    have hw : (w ρ).re = (analyticOrderNatAt (fShift χ 0) ρ : ℝ) * a / (a ^ 2 + ρ.im ^ 2) := by
      simp only [w, Complex.div_re, natCast_re, natCast_im, zero_mul, add_zero, Complex.normSq_apply]
      simp [a]
      ring
    rw [hw]
    have hapos : 0 < a := by linarith
    have hden : 0 < a ^ 2 + ρ.im ^ 2 := by positivity
    have hm0 : (0 : ℝ) ≤ analyticOrderNatAt (fShift χ 0) ρ := Nat.cast_nonneg _
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hm0
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith
  have hSF : (∑ ρ ∈ F, (analyticOrderNatAt (fShift χ 0) ρ : ℝ)) * (4 / (15 * η)) ≤
      (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    rw [Complex.re_sum, Finset.sum_mul]
    calc ∑ ρ ∈ F, (analyticOrderNatAt (fShift χ 0) ρ : ℝ) * (4 / (15 * η))
        ≤ ∑ ρ ∈ F, (w ρ).re := Finset.sum_le_sum hbig
      _ ≤ ∑ ρ ∈ Tset hχ 0, (w ρ).re :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ρ hρ _ ↦ hterm ρ hρ)
  have hS8 : 8 / (15 * η) ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    have : 8 / (15 * η) = 2 * (4 / (15 * η)) := by ring
    rw [this]
    have h4 : 0 ≤ 4 / (15 * η) := by positivity
    nlinarith
  have b1 := shift_with_sum hχ 0 hd0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at b1
  have b0 := hz d hd0
  have hpos := zeta_plus_L_nonneg χ (show 1 < 1 + d by linarith [hd0.1])
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd0.1]
  rw [← neg_logDeriv_eq_LSeries χ hs,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hpos
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + d := by push_cast; ring
  rw [hcast, neg_div_re_eq, neg_div_re_eq] at hpos
  have hmain : 8 / (15 * η) ≤ K0 * Lg + 1 / d + C := by
    change _ ≤ K0 * Real.log (Bt N 0) - (∑ ρ ∈ Tset hχ 0, w ρ).re at b1
    linarith
  have e1 : 8 / (15 * η) - 1 / d = Lg / (30 * c) := by
    rw [hd, hη]; field_simp; ring
  have e2 : Lg / (30 * c) = 31 * (K0 + C + 1) * Lg / 30 := by
    rw [hc]; field_simp
  have : 31 * (K0 + C + 1) * Lg / 30 ≤ K0 * Lg + C := by linarith
  nlinarith
theorem page_two_zeros : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ ρ₁ ρ₂ : ℂ,
      DirichletCharacter.LFunction χ ρ₁ = 0 → DirichletCharacter.LFunction χ ρ₂ = 0 →
      1 - c / Real.log (Bt N 0) ≤ ρ₁.re → |ρ₁.im| ≤ c / Real.log (Bt N 0) →
      1 - c / Real.log (Bt N 0) ≤ ρ₂.re → |ρ₂.im| ≤ c / Real.log (Bt N 0) → ρ₁ = ρ₂ := by
  obtain ⟨c, hc, hc31, h⟩ := page_count
  refine ⟨c, hc, fun N _ χ hχ ρ₁ ρ₂ h1 h2 hb1 hg1 hb2 hg2 ↦ ?_⟩
  by_contra hne
  have hL1 : 1 ≤ Real.log (Bt N 0) := one_le_log_Bt 0
  have hη : c / Real.log (Bt N 0) ≤ 1 / 31 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hT : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 - c / Real.log (Bt N 0) ≤ ρ.re →
      |ρ.im| ≤ c / Real.log (Bt N 0) →
      ρ - 3 / 2 ∈ (Tset hχ 0).filter (fun ρ ↦ 1 - c / Real.log (Bt N 0) ≤ ρ.re + 3 / 2 ∧
          |ρ.im| ≤ c / Real.log (Bt N 0)) := by
    intro ρ hρ hb hg
    have hβ1 : ρ.re < 1 := by
      by_contra hcc; push Not at hcc
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcc hρ
    rw [Finset.mem_filter, mem_Tset]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have e : ρ - 3 / 2 = ((ρ.re - 3 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [e]
      calc ‖((ρ.re - 3 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖
          ≤ ‖((ρ.re - 3 / 2 : ℝ) : ℂ)‖ + ‖(ρ.im : ℂ) * I‖ := norm_add_le _ _
        _ = |ρ.re - 3 / 2| + |ρ.im| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
              Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 / 4 := by
            rw [abs_of_neg (by linarith)]; linarith
    · show DirichletCharacter.LFunction χ (ρ - 3 / 2 + ((3 : ℂ) / 2 + I * ((0 : ℝ) : ℂ))) = 0
      simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel]; exact hρ
    · simp only [sub_re]; norm_num; linarith
    · simpa using hg
  have hm1 := hT ρ₁ h1 hb1 hg1
  have hm2 := hT ρ₂ h2 hb2 hg2
  have hord : ∀ ρ, DirichletCharacter.LFunction χ ρ = 0 →
      1 ≤ analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) := by
    intro ρ hρ
    refine one_le_order hχ 0 ?_
    show DirichletCharacter.LFunction χ (ρ - 3 / 2 + ((3 : ℂ) / 2 + I * ((0 : ℝ) : ℂ))) = 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel]; exact hρ
  have hsub : ({ρ₁ - 3 / 2, ρ₂ - 3 / 2} : Finset ℂ) ⊆ (Tset hχ 0).filter
      (fun ρ ↦ 1 - c / Real.log (Bt N 0) ≤ ρ.re + 3 / 2 ∧ |ρ.im| ≤ c / Real.log (Bt N 0)) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hm1
    · rw [Finset.mem_singleton.mp hx]; exact hm2
  have hne' : ρ₁ - 3 / 2 ≠ ρ₂ - 3 / 2 := fun h ↦ hne (sub_left_injective h)
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun ρ ↦ analyticOrderNatAt (fShift χ 0) ρ) (fun _ _ _ ↦ Nat.zero_le _)
  rw [Finset.sum_pair hne'] at this
  have := h N χ hχ
  have := hord ρ₁ h1
  have := hord ρ₂ h2
  omega
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.ZeroFreeReal -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter
noncomputable def Ef (p : ℕ) (s : ℂ) : ℂ := 1 - (p : ℂ) ^ (-s)
lemma hasDerivAt_Ef {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    HasDerivAt (Ef p) ((p : ℂ) ^ (-s) * Complex.log p) s := by
  have h := ((hasDerivAt_id s).neg).const_cpow (c := (p : ℂ)) (Or.inl (by exact_mod_cast hp))
  have h2 := h.const_sub 1
  show HasDerivAt (fun x ↦ 1 - (p : ℂ) ^ (-x)) _ s
  convert h2 using 1 <;> try rfl
  show _ = -((p : ℂ) ^ (-s) * Complex.log p * -1)
  ring
lemma norm_cpow_neg {p : ℕ} (hp : p ≠ 0) (s : ℂ) :
    ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0, neg_re]
lemma rpow_neg_le_half {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 ≤ σ) :
    (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc (p : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / p := by rw [Real.rpow_neg_one]; ring
    _ ≤ 1 / 2 := by gcongr
lemma Ef_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) : Ef p s ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := by unfold Ef at h; linear_combination -h
  have := norm_cpow_neg hp.ne_zero s
  rw [h1, norm_one] at this
  have := rpow_neg_le_half hp hs
  linarith
lemma norm_logDeriv_euler_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖logDeriv (Ef p) s‖ ≤ Real.log p := by
  rw [logDeriv_apply, (hasDerivAt_Ef hp.ne_zero s).deriv]
  set x : ℝ := (p : ℝ) ^ (-s.re)
  have hx : ‖(p : ℂ) ^ (-s)‖ = x := norm_cpow_neg hp.ne_zero s
  have hxh : x ≤ 1 / 2 := rpow_neg_le_half hp hs
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg p) _
  have hlog : Complex.log (p : ℂ) = (Real.log p : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg p)]
  have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hden : 1 - x ≤ ‖Ef p s‖ := by
    unfold Ef
    have := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one, hx] at this
    linarith
  have hpos : 0 < 1 - x := by linarith
  rw [norm_div, norm_mul, hx, hlog, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlp,
    div_le_iff₀ (lt_of_lt_of_le hpos hden)]
  nlinarith
noncomputable def Pfac (N : ℕ) : ℂ → ℂ := ∏ p ∈ N.primeFactors, Ef p
lemma Pfac_apply (N : ℕ) (s : ℂ) : Pfac N s = ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s)) := by
  simp [Pfac, Finset.prod_apply, Ef]
lemma norm_logDeriv_Pfac_le {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 ≤ s.re) :
    ‖logDeriv (Pfac N) s‖ ≤ Real.log N := by
  have hpr : ∀ p ∈ N.primeFactors, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hfac : Pfac N = fun z => ∏ p ∈ N.primeFactors, Ef p z := by
    funext z
    rw [Pfac, Finset.prod_apply]
  rw [hfac, logDeriv_prod (fun p hp ↦ Ef_ne_zero (hpr p hp) hs)
    (fun p hp ↦ (hasDerivAt_Ef (hpr p hp).ne_zero s).differentiableAt)]
  calc ‖∑ p ∈ N.primeFactors, logDeriv (Ef p) s‖
      ≤ ∑ p ∈ N.primeFactors, ‖logDeriv (Ef p) s‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ N.primeFactors, Real.log p :=
        Finset.sum_le_sum fun p hp ↦ norm_logDeriv_euler_le (hpr p hp) hs
    _ = Real.log (∏ p ∈ N.primeFactors, (p : ℝ)) := by
        rw [Real.log_prod]
        intro p hp; exact_mod_cast (hpr p hp).ne_zero
    _ ≤ Real.log N := by
        have hd := Nat.prod_primeFactors_dvd N
        have hle : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd
          (Nat.pos_of_ne_zero (NeZero.ne N)) hd
        apply Real.log_le_log
        · apply Finset.prod_pos; intro p hp; exact_mod_cast (hpr p hp).pos
        · rw [← Nat.cast_prod]; exact_mod_cast hle
lemma diffAt_prod {ι : Type*} (u : Finset ι) (f : ι → ℂ → ℂ) (s : ℂ)
    (h : ∀ i ∈ u, DifferentiableAt ℂ (f i) s) : DifferentiableAt ℂ (∏ i ∈ u, f i) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
lemma Pfac_differentiableAt (N : ℕ) (s : ℂ) : DifferentiableAt ℂ (Pfac N) s := by
  rw [Pfac]
  refine diffAt_prod _ _ _ ?_
  intro p hp
  exact (hasDerivAt_Ef (Nat.prime_of_mem_primeFactors hp).ne_zero s).differentiableAt
lemma Pfac_ne_zero (N : ℕ) {s : ℂ} (hs : 1 ≤ s.re) : Pfac N s ≠ 0 := by
  rw [Pfac, Finset.prod_apply]
  exact Finset.prod_ne_zero_iff.mpr fun p hp ↦
    Ef_ne_zero (Nat.prime_of_mem_primeFactors hp) hs
theorem logDeriv_trivChar_sub_zeta {N : ℕ} [NeZero N] {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s -
      deriv riemannZeta s / riemannZeta s‖ ≤ Real.log N := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hev : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) =ᶠ[nhds s]
      Pfac N * riemannZeta := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz
    rw [Pi.mul_apply, Pfac_apply]
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hval := hev.eq_of_nhds
  have hld : deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
      logDeriv (Pfac N * riemannZeta) s := by
    rw [logDeriv_apply, hev.deriv_eq, hval]
  rw [hld, show Pfac N * riemannZeta = fun z => Pfac N z * riemannZeta z from rfl,
    logDeriv_mul s (Pfac_ne_zero N hs.le) (riemannZeta_ne_zero_of_one_lt_re hs)
    (Pfac_differentiableAt N s) (differentiableAt_riemannZeta hs1),
    show logDeriv riemannZeta s = deriv riemannZeta s / riemannZeta s from logDeriv_apply _ _,
    add_sub_cancel_right]
  exact norm_logDeriv_Pfac_le hs.le
theorem trivChar_shiftTwo_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (d : ℝ),
    d ∈ Ioo 0 1 → ∀ t : ℝ, 2 ≤ |t| →
      -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) (1 + d + 2 * I * t) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) (1 + d + 2 * I * t)).re ≤
        C * Real.log |t| + Real.log N := by
  obtain ⟨C, hC, h⟩ := ShiftTwoBound
  refine ⟨C, hC, fun N _ d hd t ht ↦ ?_⟩
  have hfin : (ZeroWindow (2 * t)).Finite :=
    ZeroWindowFinite (by rw [abs_mul, abs_two]; linarith)
  have hz := h d hd t ht hfin
  have hs : 1 < (1 + d + 2 * I * t : ℂ).re := by simp; linarith [hd.1]
  have hdiff := logDeriv_trivChar_sub_zeta (N := N) hs
  have h1 := Complex.re_le_norm (-(deriv (DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ N)) (1 + d + 2 * I * t) / DirichletCharacter.LFunction
    (1 : DirichletCharacter ℂ N) (1 + d + 2 * I * t) - deriv riemannZeta (1 + d + 2 * I * t) /
    riemannZeta (1 + d + 2 * I * t)))
  rw [norm_neg, neg_re, sub_re] at h1
  have h2 : -(deriv riemannZeta (1 + d + 2 * I * t) / riemannZeta (1 + d + 2 * I * t)).re ≤
      C * Real.log |t| := hz
  linarith
lemma beta_le_of_comb {D β : ℝ} (hD : 1 < D)
    (h : 4 / (1 + 1 / (4 * D) - β) ≤ 3 / (1 / (4 * D)) + D) (hpos : 0 < 1 + 1 / (4 * D) - β) :
    β ≤ 1 - 3 / (52 * D) := by
  have hDpos : 0 < D := by linarith
  have h3d : 3 / (1 / (4 * D)) = 12 * D := by field_simp; ring
  rw [h3d] at h
  have h13 : 4 ≤ 13 * D * (1 + 1 / (4 * D) - β) := by
    rw [div_le_iff₀ hpos] at h; linarith
  have : 4 / (13 * D) ≤ 1 + 1 / (4 * D) - β := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e : 1 + 1 / (4 * D) - 4 / (13 * D) = 1 - 3 / (52 * D) := by
    field_simp; ring
  linarith
lemma log_le_log_Bt {N : ℕ} [NeZero N] (t : ℝ) (ht : 2 ≤ |t|) :
    Real.log |t| + Real.log N ≤ 2 * Real.log (Bt N t) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ := one_le_Z
  have ht0 := abs_nonneg t
  have a : |t| + 3 ≤ N * (|t| + 3) := le_mul_of_one_le_left (by positivity) hN
  have a' : (N : ℝ) ≤ N * (|t| + 3) := le_mul_of_one_le_right (by positivity) (by linarith)
  have b : N * (|t| + 3) ≤ N * (|t| + 3) * Z := le_mul_of_one_le_right (by positivity) hZ
  have e : Bt N t = 2 * (N * (|t| + 3) * Z) := by unfold Bt; ring
  have hB1 : |t| ≤ Bt N t := by rw [e]; linarith
  have hB2 : (N : ℝ) ≤ Bt N t := by rw [e]; linarith
  have := Real.log_le_log (by linarith) hB1
  have := Real.log_le_log (by linarith) hB2
  linarith
theorem zero_free_real : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ≠ 1 → χ ^ 2 = 1 → ∀ ρ : ℂ,
      DirichletCharacter.LFunction χ ρ = 0 → 2 ≤ |ρ.im| →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) := by
  obtain ⟨A, hA, hprin⟩ := principal_bound
  obtain ⟨C, hC, htwo⟩ := trivChar_shiftTwo_bound
  set M : ℝ := 4 * K0 + 2 * C + 2 + 3 * A + 16 with hM
  have hK := K0_pos
  have hMpos : 1 < M := by rw [hM]; linarith
  refine ⟨3 / (52 * M), by positivity, fun N _ χ hχ hχ2 ρ hρ hγ ↦ ?_⟩
  set t := ρ.im with ht
  set Lg := Real.log (Bt N t) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_Bt t
  set D := M * Lg with hD
  have hD1 : 1 < D := by rw [hD]; nlinarith
  set d : ℝ := 1 / (4 * D) with hd
  have hd0 : d ∈ Ioo 0 1 := by
    rw [hd]; constructor
    · positivity
    · rw [div_lt_one (by linarith)]; linarith
  have hβ1 : ρ.re < 1 := by
    by_contra hc; push Not at hc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
  have hpos : 0 < 1 + d - ρ.re := by linarith [hd0.1]
  have b0 := hprin N d hd0
  have b1 := shiftOne_bound hχ hd0 hρ
  have b2 := htwo N d hd0 t hγ
  have hlogs := log_le_log_Bt (N := N) t hγ
  have key := three_four_one χ (show 1 < 1 + d by linarith [hd0.1]) t
  rw [hχ2] at key
  simp only [Complex.ofReal_add, Complex.ofReal_one] at key
  have c1 : (1 : ℂ) + d + t * I = 1 + d + I * t := by ring
  have c2 : (1 : ℂ) + d + 2 * t * I = 1 + d + 2 * I * t := by ring
  rw [c1, c2] at key
  simp only [neg_div_re_eq] at key b0
  rw [← ht] at b1
  rw [← hLg] at b1 hlogs
  have hcomb : 4 / (1 + d - ρ.re) ≤ 3 / d + D := by
    have e4 : 4 / (1 + d - ρ.re) = 4 * (1 / (1 + d - ρ.re)) := by ring
    have e3 : 3 / d = 3 * (1 / d) := by ring
    have hA' : A ≤ A * Lg := le_mul_of_one_le_right (by linarith) hL1
    have hlt : Real.log |t| ≤ 2 * Lg := by
      have : 0 ≤ Real.log N := Real.log_natCast_nonneg N
      linarith
    have h2 := mul_le_mul_of_nonneg_left hlt hC.le
    have hlt0 : 0 ≤ Real.log |t| := Real.log_nonneg (by linarith)
    have hlN : Real.log N ≤ 2 * Lg := by linarith
    rw [e4, e3, hD, hM]
    linarith
  have e : 3 / (52 * M) / Lg = 3 / (52 * D) := by rw [hD]; field_simp
  rw [e]
  exact beta_le_of_comb hD1 hcomb hpos
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.ZeroFreeAll -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Metric
theorem zeta_near_pole : ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, 1 < s.re → s.re ≤ 2 → |s.im| ≤ 4 →
    (-deriv riemannZeta s / riemannZeta s).re ≤ (1 / (s - 1)).re + A := by
  set g : ℂ → ℂ := -deriv riemannZeta / riemannZeta - fun z ↦ (z - 1)⁻¹ with hg
  obtain ⟨C, hC⟩ := riemannZetaLogDerivResidueBigO.bound
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hC
  set K : Set ℂ := {s | 1 ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| ≤ 4 ∧ ε / 2 ≤ ‖s - 1‖} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · refine IsClosed.inter (isClosed_le continuous_const continuous_re) ?_
      refine IsClosed.inter (isClosed_le continuous_re continuous_const) ?_
      refine IsClosed.inter (isClosed_le (continuous_abs.comp continuous_im) continuous_const) ?_
      exact isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 6)).subset ?_
      intro s hs
      obtain ⟨h1, h2, h3, -⟩ := hs
      rw [mem_closedBall, _root_.dist_zero_right]
      calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
        _ ≤ 6 := by rw [abs_of_nonneg (by linarith)]; linarith
  have hne1 : ∀ s ∈ K, s ≠ 1 := by
    intro s hs h; rw [h] at hs
    have := hs.2.2.2; simp at this; linarith
  have hcont : ContinuousOn g K := by
    have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz ↦
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hder : ContinuousOn (deriv riemannZeta) {1}ᶜ :=
      ((hdiff.analyticOnNhd hopen).deriv).continuousOn
    intro s hs
    have hs1 := hne1 s hs
    have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.1
    refine ContinuousAt.continuousWithinAt ?_
    have c1 : ContinuousAt (deriv riemannZeta) s := hder.continuousAt (hopen.mem_nhds hs1)
    have c2 : ContinuousAt riemannZeta s := (differentiableAt_riemannZeta hs1).continuousAt
    have c3 : ContinuousAt (fun z : ℂ ↦ (z - 1)⁻¹) s :=
      (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hs1)
    exact ((c1.neg).div c2 hz).sub c3
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max (max C M) 0, le_max_right _ _, fun s hs1 hs2 hs3 ↦ ?_⟩
  have hsne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
  have hgs : ‖g s‖ ≤ max (max C M) 0 := by
    by_cases hnear : ‖s - 1‖ < ε / 2
    · have hmem : s ∈ ball (1 : ℂ) ε ∩ {1}ᶜ := ⟨by rw [mem_ball, dist_eq_norm]; linarith, hsne⟩
      have := hball hmem
      simp only [mem_ofPred_eq, Pi.one_apply, norm_one, mul_one] at this
      exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hnear
      exact (hM s ⟨hs1.le, hs2, hs3, hnear⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  have he : -deriv riemannZeta s / riemannZeta s = g s + 1 / (s - 1) := by
    simp only [hg, Pi.sub_apply, Pi.div_apply, Pi.neg_apply, one_div]; ring
  rw [he, add_re]
  have := (Complex.re_le_norm (g s)).trans hgs
  linarith
lemma Bt_mono {N : ℕ} {s t : ℝ} (h : |s| ≤ |t|) : Bt N s ≤ Bt N t := by
  unfold Bt
  have hZ := Z_pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : 2 * (N : ℝ) * (|s| + 3) ≤ 2 * N * (|t| + 3) := by nlinarith
  nlinarith
lemma log_Bt_mono {N : ℕ} [NeZero N] {s t : ℝ} (h : |s| ≤ |t|) :
    Real.log (Bt N s) ≤ Real.log (Bt N t) :=
  Real.log_le_log (by linarith [one_lt_Bt (N := N) s]) (Bt_mono h)
lemma log_N_le_log_Bt {N : ℕ} [NeZero N] (t : ℝ) : Real.log N ≤ Real.log (Bt N t) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ := one_le_Z
  have ht0 := abs_nonneg t
  have a' : (N : ℝ) ≤ N * (|t| + 3) := le_mul_of_one_le_right (by positivity) (by linarith)
  have b : N * (|t| + 3) ≤ N * (|t| + 3) * Z := le_mul_of_one_le_right (by positivity) hZ
  have e : Bt N t = 2 * (N * (|t| + 3) * Z) := by unfold Bt; ring
  exact Real.log_le_log (by linarith) (by rw [e]; linarith)
lemma beta_le_of_comb' {D β : ℝ} (hD : 1 < D)
    (h : 4 / (1 + 1 / (4 * D) - β) ≤ (16 / 5) / (1 / (4 * D)) + D)
    (hpos : 0 < 1 + 1 / (4 * D) - β) :
    β ≤ 1 - 11 / (276 * D) := by
  have hDpos : 0 < D := by linarith
  have h3d : (16 / 5) / (1 / (4 * D)) = 64 / 5 * D := by field_simp; ring
  rw [h3d] at h
  have h13 : 4 ≤ 69 / 5 * D * (1 + 1 / (4 * D) - β) := by
    rw [div_le_iff₀ hpos] at h; linarith
  have : 4 / (69 / 5 * D) ≤ 1 + 1 / (4 * D) - β := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have e : 1 + 1 / (4 * D) - 4 / (69 / 5 * D) = 1 - 11 / (276 * D) := by
    field_simp; ring
  linarith
theorem zero_free_real_small : ∃ M₀ : ℝ, 1 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ≠ 1 → χ ^ 2 = 1 → ∀ ρ : ℂ,
      DirichletCharacter.LFunction χ ρ = 0 → |ρ.im| ≤ 2 →
      1 / (4 * (M * Real.log (Bt N ρ.im))) ≤ |ρ.im| →
        ρ.re ≤ 1 - 11 / (276 * M) / Real.log (Bt N ρ.im) := by
  obtain ⟨A, hA, hprin⟩ := principal_bound
  obtain ⟨A', hA', hzeta⟩ := zeta_near_pole
  have hK := K0_pos
  refine ⟨4 * K0 + 3 * A + A' + 18, by linarith, fun M hM N _ χ hχ hχ2 ρ hρ hγ2 hγd ↦ ?_⟩
  set t := ρ.im with ht
  set Lg := Real.log (Bt N t) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_Bt t
  set D := M * Lg with hD
  have hMpos : 1 < M := by linarith
  have hD1 : 1 < D := by rw [hD]; nlinarith
  set d : ℝ := 1 / (4 * D) with hd
  have hd0 : d ∈ Ioo 0 1 := by
    rw [hd]; constructor
    · positivity
    · rw [div_lt_one (by linarith)]; linarith
  have hβ1 : ρ.re < 1 := by
    by_contra hc; push Not at hc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hc hρ
  have hpos : 0 < 1 + d - ρ.re := by linarith [hd0.1]
  have b0 := hprin N d hd0
  have b1 := shiftOne_bound hχ hd0 hρ
  set s2 : ℂ := 1 + d + 2 * I * t with hs2
  have hs2re : s2.re = 1 + d := by simp [hs2]
  have hs2im : s2.im = 2 * t := by simp [hs2]
  have hz := hzeta s2 (by rw [hs2re]; linarith [hd0.1]) (by rw [hs2re]; linarith [hd0.2])
    (by rw [hs2im, abs_mul, abs_two]; linarith)
  have hdiff := logDeriv_trivChar_sub_zeta (N := N) (show 1 < s2.re by rw [hs2re]; linarith [hd0.1])
  have h3 : -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s2 /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s2).re ≤
      (1 / (s2 - 1)).re + A' + Real.log N := by
    have h1 := Complex.re_le_norm (-(deriv (DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ N)) s2 / DirichletCharacter.LFunction
      (1 : DirichletCharacter ℂ N) s2 - deriv riemannZeta s2 / riemannZeta s2))
    rw [norm_neg, neg_re, sub_re] at h1
    rw [neg_div_re_eq] at hz
    linarith
  have htd : d ≤ |t| := hγd
  have hre : (1 / (s2 - 1)).re ≤ 1 / (5 * d) := by
    have e : s2 - 1 = (d : ℂ) + ((2 * t : ℝ) : ℂ) * I := by rw [hs2]; push_cast; ring
    rw [e, one_div, Complex.inv_re, Complex.normSq_add_mul_I]
    simp only [ofReal_re, add_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, sub_zero,
      zero_mul, add_zero]
    have hdpos := hd0.1
    have ht2 : d ^ 2 ≤ t ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg t, neg_abs_le t] : -|t| ≤ d) htd
      rwa [sq_abs] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlN := log_N_le_log_Bt (N := N) t
  rw [← hLg] at hlN
  have key := three_four_one χ (show 1 < 1 + d by linarith [hd0.1]) t
  rw [hχ2] at key
  simp only [Complex.ofReal_add, Complex.ofReal_one] at key
  have c1 : (1 : ℂ) + d + t * I = 1 + d + I * t := by ring
  have c2 : (1 : ℂ) + d + 2 * t * I = s2 := by rw [hs2]; ring
  rw [c1, c2] at key
  simp only [neg_div_re_eq] at key b0
  rw [← ht] at b1
  rw [← hLg] at b1
  have hcomb : 4 / (1 + d - ρ.re) ≤ (16 / 5) / d + D := by
    have e4 : 4 / (1 + d - ρ.re) = 4 * (1 / (1 + d - ρ.re)) := by ring
    have e3 : (16 / 5) / d = 3 * (1 / d) + 1 / (5 * d) := by field_simp; ring
    have hA1 : A ≤ A * Lg := le_mul_of_one_le_right (by linarith) hL1
    have hA2 : A' ≤ A' * Lg := le_mul_of_one_le_right hA' hL1
    have hML : (4 * K0 + 3 * A + A' + 18) * Lg ≤ M * Lg :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    rw [e4, e3, hD]
    nlinarith
  have e : 11 / (276 * M) / Lg = 11 / (276 * D) := by rw [hD]; field_simp
  rw [e]
  exact beta_le_of_comb' hD1 hcomb hpos
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.Exceptional -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Metric Classical
variable {N : ℕ} [NeZero N]
lemma mem_Tset_of_box {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {η : ℝ} (hη : η ≤ 1 / 31)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) (hb : 1 - η ≤ ρ.re) (hg : |ρ.im| ≤ η) :
    ρ - 3 / 2 ∈ Tset hχ 0 := by
  have hβ1 : ρ.re < 1 := by
    by_contra hcc; push Not at hcc
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcc hρ
  rw [mem_Tset]
  refine ⟨?_, ?_⟩
  · have e : ρ - 3 / 2 = ((ρ.re - 3 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [e]
    calc ‖((ρ.re - 3 / 2 : ℝ) : ℂ) + (ρ.im : ℂ) * I‖
        ≤ ‖((ρ.re - 3 / 2 : ℝ) : ℂ)‖ + ‖(ρ.im : ℂ) * I‖ := norm_add_le _ _
      _ = |ρ.re - 3 / 2| + |ρ.im| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 3 / 4 := by rw [abs_of_neg (by linarith)]; linarith
  · show DirichletCharacter.LFunction χ (ρ - 3 / 2 + ((3 : ℂ) / 2 + I * ((0 : ℝ) : ℂ))) = 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel]; exact hρ
theorem box_zero_bound {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η)
    (hη : η ≤ 1 / 31) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) (hb : 1 - η ≤ ρ.re)
    (hg : |ρ.im| ≤ η) :
    -(deriv (DirichletCharacter.LFunction χ) (1 + 2 * η) /
        DirichletCharacter.LFunction χ (1 + 2 * η)).re ≤
      K0 * Real.log (Bt N 0) - 4 / (15 * η) := by
  set d : ℝ := 2 * η with hd
  have hd0 : d ∈ Ioo 0 1 := ⟨by positivity, by linarith⟩
  have b1 := shift_with_sum hχ 0 hd0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at b1
  set w : ℂ → ℂ := fun ρ ↦ (analyticOrderNatAt (fShift χ 0) ρ : ℂ) / ((d : ℂ) - 1 / 2 - ρ)
  have hterm : ∀ ρ ∈ Tset hχ 0, 0 ≤ (w ρ).re := by
    intro ρ hρ
    refine re_natCast_div_nonneg _ ?_
    have := re_lt_of_mem_Tset hρ
    simp; linarith [hd0.1]
  have hmem := mem_Tset_of_box hχ hη hρ hb hg
  have hord : 1 ≤ analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) := by
    refine one_le_order hχ 0 ?_
    show DirichletCharacter.LFunction χ (ρ - 3 / 2 + ((3 : ℂ) / 2 + I * ((0 : ℝ) : ℂ))) = 0
    simp only [Complex.ofReal_zero, mul_zero, add_zero, sub_add_cancel]; exact hρ
  have hβ1 := re_lt_of_mem_Tset hmem
  have hone : 4 / (15 * η) ≤ (w (ρ - 3 / 2)).re := by
    set a : ℝ := d - 1 / 2 - (ρ - 3 / 2).re
    have hre : (ρ - 3 / 2).re = ρ.re - 3 / 2 := by simp
    have him : (ρ - 3 / 2).im = ρ.im := by simp
    have ha1 : 2 * η < a := by simp only [a]; rw [hre] at hβ1 ⊢; linarith
    have ha2 : a ≤ 3 * η := by simp only [a]; rw [hre]; linarith
    have hb2 : ρ.im ^ 2 ≤ a ^ 2 / 4 := by
      have : |ρ.im| ≤ a / 2 := by linarith
      nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
    have hw : (w (ρ - 3 / 2)).re =
        (analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) : ℝ) * a / (a ^ 2 + ρ.im ^ 2) := by
      simp only [w, Complex.div_re, natCast_re, natCast_im, zero_mul, add_zero,
        Complex.normSq_apply]
      simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, div_ofNat_re,
        div_ofNat_im, zero_sub, zero_div, re_ofNat, im_ofNat, a, hre, him]
      ring
    rw [hw]
    have hapos : 0 < a := by linarith
    have hm1 : (1 : ℝ) ≤ analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) := by exact_mod_cast hord
    have hden : 0 < a ^ 2 + ρ.im ^ 2 := by positivity
    have h1 : 4 / (15 * η) ≤ a / (a ^ 2 + ρ.im ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden]; nlinarith
    have h2 : a / (a ^ 2 + ρ.im ^ 2) ≤
        (analyticOrderNatAt (fShift χ 0) (ρ - 3 / 2) : ℝ) * a / (a ^ 2 + ρ.im ^ 2) := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_left (div_nonneg hapos.le hden.le) hm1
    linarith
  have hsum : 4 / (15 * η) ≤ (∑ ρ ∈ Tset hχ 0, w ρ).re := by
    rw [Complex.re_sum]
    exact hone.trans (Finset.single_le_sum (f := fun ρ ↦ (w ρ).re) hterm hmem)
  have hc : (1 : ℂ) + 2 * (η : ℂ) = 1 + (d : ℂ) := by rw [hd]; push_cast; ring
  rw [hc]
  change _ ≤ K0 * Real.log (Bt N 0) - (∑ ρ ∈ Tset hχ 0, w ρ).re at b1
  linarith
lemma im_eq_zero_of_sq {N : ℕ} {χ : DirichletCharacter ℂ N} (hχ2 : χ ^ 2 = 1) (n : ℕ) :
    (χ n).im = 0 := by
  have h : (χ n) ^ 2 = (1 : DirichletCharacter ℂ N) n := by
    rw [← hχ2]; simp [pow_two]
  set z := χ n
  have hz : z ^ 2 = 0 ∨ z ^ 2 = 1 := by
    rw [h]
    by_cases hu : IsUnit (n : ZMod N)
    · right; exact MulChar.one_apply hu
    · left; exact MulChar.map_nonunit _ hu
  have hre : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by rw [pow_two, mul_re]; ring
  have him : (z ^ 2).im = 2 * z.re * z.im := by rw [pow_two, mul_im]; ring
  rcases hz with h0 | h1
  · rw [h0] at hre him
    simp at hre him
    rcases him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg z.im]
    · exact h
  · rw [h1] at hre him
    simp at hre him
    rcases him with h | h
    · rw [h] at hre; nlinarith [sq_nonneg z.im]
    · exact h
omit [NeZero N] in
lemma four_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) σ).re +
      (LSeries ((fun n : ℕ ↦ (χ₁ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) σ).re +
      (LSeries ((fun n : ℕ ↦ (χ₂ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) σ).re +
      (LSeries ((fun n : ℕ ↦ ((χ₁ * χ₂) n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) σ).re := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  have s0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  have s1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs
  have s2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hs
  have s3 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hs
  simp only [LSeries]
  rw [Complex.re_tsum s0, Complex.re_tsum s1, Complex.re_tsum s2, Complex.re_tsum s3]
  have r0 := Complex.reCLM.summable s0
  have r1 := Complex.reCLM.summable s1
  have r2 := Complex.reCLM.summable s2
  have r3 := Complex.reCLM.summable s3
  simp only [Complex.reCLM_apply] at r0 r1 r2 r3
  rw [← r0.tsum_add r1, ← (r0.add r1).tsum_add r2, ← ((r0.add r1).add r2).tsum_add r3]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hn0.le]
  rw [e1]
  set a : ℝ := (n : ℝ) ^ σ
  have ha : 0 < a := Real.rpow_pos_of_pos hn0 σ
  set Lv : ℝ := ArithmeticFunction.vonMangoldt n
  have hL : 0 ≤ Lv := ArithmeticFunction.vonMangoldt_nonneg
  have r : ∀ z : ℂ, (z * (Lv : ℂ) / (a : ℂ)).re = Lv / a * z.re := by
    intro z
    have : z * (Lv : ℂ) / (a : ℂ) = ((Lv / a : ℝ) : ℂ) * z := by push_cast; field_simp
    rw [this, Complex.re_ofReal_mul]
  have r0' : ((Lv : ℂ) / (a : ℂ)).re = Lv / a := by
    rw [← Complex.ofReal_div, Complex.ofReal_re]
  rw [r0', r, r, r]
  have hmul : ((χ₁ * χ₂) n).re = (χ₁ n).re * (χ₂ n).re := by
    rw [MulChar.mul_apply, mul_re, im_eq_zero_of_sq h1, im_eq_zero_of_sq h2]; ring
  rw [hmul]
  have hb1 : -1 ≤ (χ₁ n).re := by
    have := (Complex.abs_re_le_norm (χ₁ n)).trans (χ₁.norm_le_one n)
    linarith [(abs_le.mp this).1]
  have hb2 : -1 ≤ (χ₂ n).re := by
    have := (Complex.abs_re_le_norm (χ₂ n)).trans (χ₂.norm_le_one n)
    linarith [(abs_le.mp this).1]
  have hLa : 0 ≤ Lv / a := div_nonneg hL ha.le
  have : 0 ≤ (1 + (χ₁ n).re) * (1 + (χ₂ n).re) := mul_nonneg (by linarith) (by linarith)
  nlinarith
lemma log_Bt_le_two_log_Bt_zero {t : ℝ} (ht : |t| ≤ 1) :
    Real.log (Bt N t) ≤ 2 * Real.log (Bt N 0) := by
  have h0 := one_le_log_Bt (N := N) 0
  have hB : Bt N t ≤ 2 * Bt N 0 := by
    unfold Bt
    have hZ := Z_pos
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    simp only [abs_zero, zero_add]
    have : 2 * (N : ℝ) * (|t| + 3) ≤ 2 * (2 * N * 3) := by nlinarith
    nlinarith
  have h2 : Real.log 2 ≤ Real.log (Bt N 0) := by
    have := one_lt_Bt (N := N) 0
    have h6 : (2 : ℝ) ≤ Bt N 0 := by
      unfold Bt
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      have hZ := one_le_Z
      simp only [abs_zero, zero_add]; nlinarith
    exact Real.log_le_log (by norm_num) h6
  calc Real.log (Bt N t) ≤ Real.log (2 * Bt N 0) :=
        Real.log_le_log (by linarith [one_lt_Bt (N := N) t]) hB
    _ = Real.log 2 + Real.log (Bt N 0) := Real.log_mul (by norm_num)
          (by linarith [one_lt_Bt (N := N) 0])
    _ ≤ 2 * Real.log (Bt N 0) := by linarith
lemma neg_logDeriv_re_eq_LSeries {χ : DirichletCharacter ℂ N} {σ : ℝ} (hσ : 1 < σ) :
    -(deriv (DirichletCharacter.LFunction χ) (σ : ℂ) /
      DirichletCharacter.LFunction χ (σ : ℂ)).re =
      (LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) σ).re := by
  rw [← neg_logDeriv_eq_LSeries χ (by simpa using hσ), neg_div_re_eq]
theorem one_exceptional : ∃ c₅ : ℝ, 0 < c₅ ∧ c₅ ≤ 1 / 31 ∧ ∀ (N : ℕ) [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₂ ≠ 1 → ∀ ρ₁ ρ₂ : ℂ,
      DirichletCharacter.LFunction χ₁ ρ₁ = 0 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
      1 - c₅ / Real.log (Bt N 0) ≤ ρ₁.re → |ρ₁.im| ≤ c₅ / Real.log (Bt N 0) →
      1 - c₅ / Real.log (Bt N 0) ≤ ρ₂.re → |ρ₂.im| ≤ c₅ / Real.log (Bt N 0) → χ₁ = χ₂ := by
  obtain ⟨C, hC, hz⟩ := ShiftZeroBound
  obtain ⟨c1, hc1, hcx⟩ := zero_free_complex
  have hK := K0_pos
  set c₅ : ℝ := min (1 / (31 * (3 * K0 + C + 1))) (c1 / 3) with hc5
  have hc5pos : 0 < c₅ := lt_min (by positivity) (by positivity)
  have hc531 : c₅ ≤ 1 / 31 := by
    refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  refine ⟨c₅, hc5pos, hc531, fun N _ χ₁ χ₂ h1 h2 ρ₁ ρ₂ hz1 hz2 hb1 hg1 hb2 hg2 ↦ ?_⟩
  set Lg := Real.log (Bt N 0) with hLg
  have hL1 : 1 ≤ Lg := one_le_log_Bt 0
  set η := c₅ / Lg with hη
  have hη0 : 0 < η := by positivity
  have hη31 : η ≤ 1 / 31 := by
    rw [hη, div_le_iff₀ (by linarith)]; nlinarith
  have hη1 : η ≤ 1 := by linarith
  have noComplex : ∀ χ : DirichletCharacter ℂ N, ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      1 - η ≤ ρ.re → |ρ.im| ≤ η → χ ^ 2 = 1 := by
    intro χ ρ hρ hb hg
    by_contra hsq
    have h := hcx N χ hsq ρ hρ
    have hle := log_Bt_le_two_log_Bt_zero (N := N) (hg.trans hη1)
    have hpos : 0 < Real.log (Bt N ρ.im) := by linarith [one_le_log_Bt (N := N) ρ.im]
    have : c1 / (2 * Lg) ≤ c1 / Real.log (Bt N ρ.im) :=
      div_le_div_of_nonneg_left hc1.le hpos hle
    have h3 : c₅ ≤ c1 / 3 := min_le_right _ _
    have : η < c1 / (2 * Lg) := by
      rw [hη, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  have hr1 := noComplex χ₁ ρ₁ hz1 hb1 hg1
  have hr2 := noComplex χ₂ ρ₂ hz2 hb2 hg2
  by_contra hne
  have h12 : χ₁ * χ₂ ≠ 1 := by
    intro h
    apply hne
    have : χ₂ = χ₂⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_two, hr2]
    rw [this, eq_inv_iff_mul_eq_one, h]
  set d := 2 * η with hd
  have hd0 : d ∈ Ioo 0 1 := ⟨by positivity, by linarith⟩
  have b0 := hz d hd0
  have B1 := box_zero_bound h1 hη0 hη31 hz1 hb1 hg1
  have B2 := box_zero_bound h2 hη0 hη31 hz2 hb2 hg2
  have B3 := shiftAny_bound h12 0 hd0
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at B3
  have hpos := four_nonneg hr1 hr2 (show 1 < 1 + d by linarith [hd0.1])
  have hs : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd0.1]
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    ← neg_logDeriv_re_eq_LSeries (show 1 < 1 + d by linarith [hd0.1]),
    ← neg_logDeriv_re_eq_LSeries (show 1 < 1 + d by linarith [hd0.1]),
    ← neg_logDeriv_re_eq_LSeries (show 1 < 1 + d by linarith [hd0.1])] at hpos
  have hcast : ((1 + d : ℝ) : ℂ) = 1 + d := by push_cast; ring
  rw [hcast, neg_div_re_eq] at hpos
  have hcast2 : (1 : ℂ) + 2 * (η : ℂ) = 1 + (d : ℂ) := by rw [hd]; push_cast; ring
  rw [hcast2] at B1 B2
  rw [← hLg] at B1 B2 B3
  have h8 : 8 / (15 * η) = 2 * (4 / (15 * η)) := by ring
  have hmain : 8 / (15 * η) ≤ 1 / d + C + 3 * K0 * Lg := by rw [h8]; linarith
  have e1 : 8 / (15 * η) - 1 / d = Lg / (30 * c₅) := by
    rw [hd, hη]; field_simp; ring
  have h5 : c₅ ≤ 1 / (31 * (3 * K0 + C + 1)) := min_le_left _ _
  have e2 : 31 * (3 * K0 + C + 1) * Lg / 30 ≤ Lg / (30 * c₅) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h5
    nlinarith
  nlinarith
theorem zero_free_region_all : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) ∨
        (1 - c / Real.log (Bt N 0) ≤ ρ.re ∧ |ρ.im| ≤ c' / Real.log (Bt N 0))) ∧
      (∀ (χ₂ : DirichletCharacter ℂ N), χ₂ ≠ 1 → ∀ ρ₁ ρ₂ : ℂ,
        DirichletCharacter.LFunction χ ρ₁ = 0 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - c / Real.log (Bt N 0) ≤ ρ₁.re → |ρ₁.im| ≤ c' / Real.log (Bt N 0) →
        1 - c / Real.log (Bt N 0) ≤ ρ₂.re → |ρ₂.im| ≤ c' / Real.log (Bt N 0) →
          χ = χ₂ ∧ ρ₁ = ρ₂) := by
  obtain ⟨cp, hcp, hpage⟩ := page_two_zeros
  obtain ⟨c₅, hc₅, -, hexc⟩ := one_exceptional
  set c0 := min cp c₅ with hc0def
  have hc0 : 0 < c0 := lt_min hcp hc₅
  obtain ⟨c1, hc1, hcx⟩ := zero_free_complex
  obtain ⟨c2, hc2, hre⟩ := zero_free_real
  obtain ⟨M₀, hM₀, hsmall⟩ := zero_free_real_small
  set M : ℝ := M₀ + 1 / c0 with hMdef
  have hMM : M₀ ≤ M := by rw [hMdef]; linarith [one_div_pos.mpr hc0]
  have hMpos : 0 < M := by linarith
  set c3 : ℝ := 11 / (276 * M)
  have hc3 : 0 < c3 := by positivity
  set c := min (min c1 c2) (min c3 c0) with hc
  set c' : ℝ := 1 / (4 * M) with hc'
  have hcpos : 0 < c := lt_min (lt_min hc1 hc2) (lt_min hc3 hc0)
  have hc'pos : 0 < c' := by positivity
  have hcc0 : c ≤ c0 := (min_le_right _ _).trans (min_le_right _ _)
  have hc'c0 : c' ≤ c0 := by
    rw [hc', div_le_iff₀ (by positivity)]
    have : 1 ≤ c0 * M := by
      rw [hMdef, mul_add, mul_one_div_cancel hc0.ne']; nlinarith
    linarith
  refine ⟨c, c', hcpos, hc'pos, fun N _ χ hχ ↦ ⟨fun ρ hρ ↦ ?_, ?_⟩⟩
  · have hL := one_le_log_Bt (N := N) ρ.im
    have hLp : 0 < Real.log (Bt N ρ.im) := by linarith
    have mono : ∀ c₁ : ℝ, c ≤ c₁ → ρ.re ≤ 1 - c₁ / Real.log (Bt N ρ.im) →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) := by
      intro c₁ h h'
      have := div_le_div_of_nonneg_right h hLp.le
      linarith
    by_cases hsq : χ ^ 2 = 1
    · by_cases hbig : 2 ≤ |ρ.im|
      · exact Or.inl (mono c2 ((min_le_left _ _).trans (min_le_right _ _))
          (hre N χ hχ hsq ρ hρ hbig))
      · push Not at hbig
        by_cases hfar : 1 / (4 * (M * Real.log (Bt N ρ.im))) ≤ |ρ.im|
        · exact Or.inl (mono c3 ((min_le_right _ _).trans (min_le_left _ _))
            (hsmall M hMM N χ hχ hsq ρ hρ hbig.le hfar))
        · push Not at hfar
          have hL0 := one_le_log_Bt (N := N) 0
          have hmono : Real.log (Bt N 0) ≤ Real.log (Bt N ρ.im) :=
            log_Bt_mono (by simp)
          have hγ : |ρ.im| ≤ c' / Real.log (Bt N 0) := by
            rw [hc']
            have : 1 / (4 * (M * Real.log (Bt N ρ.im))) ≤ 1 / (4 * M) / Real.log (Bt N 0) := by
              rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
              nlinarith
            linarith
          by_cases hβ : 1 - c / Real.log (Bt N 0) ≤ ρ.re
          · exact Or.inr ⟨hβ, hγ⟩
          · push Not at hβ
            left
            have : c / Real.log (Bt N ρ.im) ≤ c / Real.log (Bt N 0) :=
              div_le_div_of_nonneg_left hcpos.le (by linarith) hmono
            linarith
    · exact Or.inl (mono c1 ((min_le_left _ _).trans (min_le_left _ _))
        (hcx N χ hsq ρ hρ))
  · intro χ₂ hχ₂ ρ₁ ρ₂ h1 h2 hb1 hg1 hb2 hg2
    have hL0 := one_le_log_Bt (N := N) 0
    have hLp : 0 < Real.log (Bt N 0) := by linarith
    have hh : c / Real.log (Bt N 0) ≤ c0 / Real.log (Bt N 0) :=
      div_le_div_of_nonneg_right hcc0 hLp.le
    have hw : c' / Real.log (Bt N 0) ≤ c0 / Real.log (Bt N 0) :=
      div_le_div_of_nonneg_right hc'c0 hLp.le
    have hp : c0 / Real.log (Bt N 0) ≤ cp / Real.log (Bt N 0) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hLp.le
    have h5 : c0 / Real.log (Bt N 0) ≤ c₅ / Real.log (Bt N 0) :=
      div_le_div_of_nonneg_right (min_le_right _ _) hLp.le
    have heq : χ = χ₂ := hexc N χ χ₂ hχ hχ₂ ρ₁ ρ₂ h1 h2 (by linarith) (by linarith)
      (by linarith) (by linarith)
    subst heq
    exact ⟨rfl, hpage N χ hχ ρ₁ ρ₂ h1 h2 (by linarith) (by linarith) (by linarith)
      (by linarith)⟩
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.RealZero -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter
open scoped ComplexConjugate
variable {N : ℕ} [NeZero N]
theorem LFunction_conj {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1) (s : ℂ) :
    DirichletCharacter.LFunction χ (conj s) = conj (DirichletCharacter.LFunction χ s) := by
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z))) univ :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (differentiableAt_conj_conj_iff.mpr (hL (conj z))).differentiableWithinAt)
      isOpen_univ
  have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) univ :=
    hL.differentiableOn.analyticOnNhd isOpen_univ
  have hgz (z : ℂ) (hz : 1 < z.re) :
      conj (DirichletCharacter.LFunction χ (conj z)) = DirichletCharacter.LFunction χ z := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rwa [conj_re]),
      DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries, LSeries, conj_tsum]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast]
    congr 1
    have him := im_eq_zero_of_sq h2 n
    apply Complex.ext <;> simp [him]
  have heq : EqOn (fun z ↦ conj (DirichletCharacter.LFunction χ (conj z)))
      (DirichletCharacter.LFunction χ) univ := by
    refine hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an isPreconnected_univ (mem_univ 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hgz z hz
  have := heq (mem_univ (conj s))
  simp only [conj_conj] at this
  exact this.symm
theorem zero_free_region_real : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) ∨
        (1 - c / Real.log (Bt N 0) ≤ ρ.re ∧ |ρ.im| ≤ c' / Real.log (Bt N 0) ∧
          χ ^ 2 = 1 ∧ ρ.im = 0)) ∧
      (∀ (χ₂ : DirichletCharacter ℂ N), χ₂ ≠ 1 → ∀ ρ₁ ρ₂ : ℂ,
        DirichletCharacter.LFunction χ ρ₁ = 0 → DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - c / Real.log (Bt N 0) ≤ ρ₁.re → |ρ₁.im| ≤ c' / Real.log (Bt N 0) →
        1 - c / Real.log (Bt N 0) ≤ ρ₂.re → |ρ₂.im| ≤ c' / Real.log (Bt N 0) →
          χ = χ₂ ∧ ρ₁ = ρ₂) := by
  obtain ⟨c, c', hc, hc', h⟩ := zero_free_region_all
  obtain ⟨c1, hc1, hcx⟩ := zero_free_complex
  set c'' := min c c1 with hc''
  have hc''pos : 0 < c'' := lt_min hc hc1
  refine ⟨c'', c', hc''pos, hc', fun N _ χ hχ ↦ ⟨fun ρ hρ ↦ ?_, ?_⟩⟩
  · have hL0 := one_le_log_Bt (N := N) 0
    have hLp0 : 0 < Real.log (Bt N 0) := by linarith
    have hLp : 0 < Real.log (Bt N ρ.im) := by linarith [one_le_log_Bt (N := N) ρ.im]
    have hmono : Real.log (Bt N 0) ≤ Real.log (Bt N ρ.im) := log_Bt_mono (by simp)
    have hdiv : ∀ c₁ : ℝ, c'' ≤ c₁ → c₁ / Real.log (Bt N ρ.im) ≥ c'' / Real.log (Bt N ρ.im) :=
      fun c₁ hle ↦ div_le_div_of_nonneg_right hle hLp.le
    have hdiv0 : c'' / Real.log (Bt N ρ.im) ≤ c'' / Real.log (Bt N 0) :=
      div_le_div_of_nonneg_left hc''pos.le hLp0 hmono
    rcases (h N χ hχ).1 ρ hρ with hr | ⟨hb, hg⟩
    · left; have := hdiv c (min_le_left _ _); linarith
    · by_cases hsq : χ ^ 2 = 1
      · by_cases hb'' : 1 - c'' / Real.log (Bt N 0) ≤ ρ.re
        · right
          refine ⟨hb'', hg, hsq, ?_⟩
          have hz' : DirichletCharacter.LFunction χ (conj ρ) = 0 := by
            rw [LFunction_conj hχ hsq, hρ, map_zero]
          have := ((h N χ hχ).2 χ hχ ρ (conj ρ) hρ hz' hb hg (by rwa [conj_re])
            (by rwa [conj_im, abs_neg])).2
          have him := congrArg Complex.im this
          rw [conj_im] at him
          linarith
        · left; push Not at hb''; linarith
      · left
        have := hcx N χ hsq ρ hρ
        have := hdiv c1 (min_le_right _ _)
        linarith
  · intro χ₂ hχ₂ ρ₁ ρ₂ h1 h2 hb1 hg1 hb2 hg2
    have hL0 := one_le_log_Bt (N := N) 0
    have hLp0 : 0 < Real.log (Bt N 0) := by linarith
    have : c'' / Real.log (Bt N 0) ≤ c / Real.log (Bt N 0) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hLp0.le
    exact (h N χ hχ).2 χ₂ hχ₂ ρ₁ ρ₂ h1 h2 (by linarith) hg1 (by linarith) hg2
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelSign -/
section
namespace LeanLab.PNTPort.DirichletZF
open Filter Topology
open scoped ComplexOrder
theorem sign_of_logDeriv {F Q : ℂ → ℂ} {x : ℂ} (hF : AnalyticAt ℂ F x) (hQ : AnalyticAt ℂ Q x)
    (hd : deriv F =ᶠ[𝓝 x] fun z ↦ -(F z * Q z)) (h0 : 0 ≤ F x)
    (hQs : ∀ j : ℕ, 0 ≤ (-1) ^ j * iteratedDeriv j Q x) :
    ∀ m : ℕ, 0 ≤ (-1) ^ m * iteratedDeriv m F x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | m
    · simpa using h0
    have hstep : iteratedDeriv (m + 1) F x = -iteratedDeriv m (fun z ↦ F z * Q z) x := by
      rw [iteratedDeriv_succ', (hd.iteratedDeriv m).eq_of_nhds]
      rw [show (fun z ↦ -(F z * Q z)) = -(fun z ↦ F z * Q z) by rfl, iteratedDeriv_neg]
    have hmul : iteratedDeriv m (fun z ↦ F z * Q z) x = ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i F x * iteratedDeriv (m - i) Q x := by
      have := iteratedDeriv_mul (n := m) (hF.contDiffAt) (hQ.contDiffAt)
      simpa [Pi.mul_def] using this
    rw [hstep, hmul]
    have : (-1 : ℂ) ^ (m + 1) * -∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℂ) * iteratedDeriv i F x * iteratedDeriv (m - i) Q x =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) * ((-1) ^ i * iteratedDeriv i F x) *
          ((-1) ^ (m - i) * iteratedDeriv (m - i) Q x) := by
      rw [show ∀ a : ℂ, (-1 : ℂ) ^ (m + 1) * -a = (-1) ^ m * a from fun a ↦ by ring, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have : (-1 : ℂ) ^ m = (-1) ^ i * (-1) ^ (m - i) := by
        rw [← pow_add, Nat.add_sub_cancel' him]
      rw [this]; ring
    rw [this]
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le _) (ih i (by omega))) (hQs _)
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelTaylor -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Topology LSeries
open scoped ComplexOrder
variable {N : ℕ} [NeZero N]
noncomputable def Fq (χ₁ χ₂ : DirichletCharacter ℂ N) : ℂ → ℂ := fun s ↦
  riemannZeta s * DirichletCharacter.LFunction χ₁ s * DirichletCharacter.LFunction χ₂ s *
    DirichletCharacter.LFunction (χ₁ * χ₂) s
lemma real_char_eq {M : ℕ} {χ : DirichletCharacter ℂ M} (h : χ ^ 2 = 1) (n : ℕ) :
    χ n = ((χ n).re : ℂ) := by
  apply Complex.ext <;> simp [im_eq_zero_of_sq h n]
lemma real_char_bound {M : ℕ} (χ : DirichletCharacter ℂ M) (n : ℕ) :
    -1 ≤ (χ n).re ∧ (χ n).re ≤ 1 := by
  have := (Complex.abs_re_le_norm (χ n)).trans (χ.norm_le_one n)
  exact abs_le.mp this
lemma LFunction_real_nonneg {M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ M} (h : χ ^ 2 = 1)
    {σ : ℝ} (hσ : 1 < σ) : 0 ≤ DirichletCharacter.LFunction χ σ := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  refine (DirichletCharacter.LSeries_eulerProduct_hasProd χ hs).nonneg fun p ↦ ?_
  have hp0 : (0 : ℝ) < (p : ℕ) := by exact_mod_cast (p.prop).pos
  have e1 : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = (((p : ℕ) : ℝ) ^ (-σ) : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow hp0.le]
  have hx : ((p : ℕ) : ℝ) ^ (-σ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast (p.prop).two_le
    calc ((p : ℕ) : ℝ) ^ (-σ) ≤ ((p : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 / (p : ℕ) := by rw [Real.rpow_neg_one]; ring
      _ ≤ 1 / 2 := by gcongr
  have hx0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_nonneg hp0.le _
  obtain ⟨hb1, hb2⟩ := real_char_bound χ p
  have e : (1 - χ ((p : ℕ) : ZMod M) * ((p : ℕ) : ℂ) ^ (-(σ : ℂ)))⁻¹ =
      (((1 - (χ (p : ℕ)).re * ((p : ℕ) : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    rw [e1, real_char_eq h (p : ℕ)]; push_cast; rfl
  rw [e]
  refine Complex.zero_le_real.mpr (inv_nonneg.mpr ?_)
  nlinarith
lemma riemannZeta_real_nonneg {σ : ℝ} (hσ : 1 < σ) : 0 ≤ riemannZeta σ := by
  have := LFunction_real_nonneg (M := 1) (χ := 1) (by norm_num) hσ
  rwa [DirichletCharacter.LFunction_modOne_eq] at this
noncomputable def cq (χ₁ χ₂ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) + (fun n : ℕ ↦ (χ₁ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) +
    (fun n : ℕ ↦ (χ₂ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) + (fun n : ℕ ↦ ((χ₁ * χ₂) n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))
omit [NeZero N] in
lemma cq_eq_real {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) (n : ℕ) :
    cq χ₁ χ₂ n = ((ArithmeticFunction.vonMangoldt n * ((1 + (χ₁ n).re) * (1 + (χ₂ n).re)) : ℝ) :
      ℂ) := by
  simp only [cq, Pi.add_apply, Pi.mul_apply, MulChar.mul_apply]
  apply Complex.ext <;>
    simp [im_eq_zero_of_sq h1 n, im_eq_zero_of_sq h2 n, Complex.mul_re, Complex.mul_im]
  ring
omit [NeZero N] in
lemma cq_real_nonneg (χ₁ χ₂ : DirichletCharacter ℂ N) (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n * ((1 + (χ₁ n).re) * (1 + (χ₂ n).re)) := by
  obtain ⟨a1, -⟩ := real_char_bound χ₁ n
  obtain ⟨a2, -⟩ := real_char_bound χ₂ n
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (by linarith) (by linarith))
lemma logMul_iter_apply (f : ℕ → ℂ) (j n : ℕ) :
    (LSeries.logMul)^[j] f n = (Complex.log n) ^ j * f n := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih]
    simp only [LSeries.logMul]; ring
omit [NeZero N] in
lemma summable_cq {χ₁ χ₂ : DirichletCharacter ℂ N} {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (cq χ₁ χ₂) s := by
  unfold cq
  exact LSeriesSummable.add (LSeriesSummable.add (LSeriesSummable.add
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hs))
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hs))
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hs)
lemma abscissa_cq_le (χ₁ χ₂ : DirichletCharacter ℂ N) : abscissaOfAbsConv (cq χ₁ χ₂) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
    summable_cq (by simpa using hy)
lemma Q_signs {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1) (j : ℕ) :
    0 ≤ (-1) ^ j * iteratedDeriv j (LSeries (cq χ₁ χ₂)) 2 := by
  have hab : abscissaOfAbsConv (cq χ₁ χ₂) < (2 : ℂ).re :=
    lt_of_le_of_lt (abscissa_cq_le χ₁ χ₂) (by simp only [Complex.re_ofNat]; exact_mod_cast (show (1 : ℝ) < 2 by norm_num))
  rw [LSeries_iteratedDeriv j hab, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  simp only [neg_one_sq, one_pow, one_mul]
  unfold LSeries
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, logMul_iter_apply, cq_eq_real h1 h2]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e1 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_ofNat, Complex.ofReal_cpow hn0.le]
  have e2 : Complex.log n = (Real.log n : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [e1, e2]
  have : 0 ≤ Real.log n ^ j * (ArithmeticFunction.vonMangoldt n *
      ((1 + (χ₁ n).re) * (1 + (χ₂ n).re))) / (n : ℝ) ^ (2 : ℝ) :=
    div_nonneg (mul_nonneg (pow_nonneg (Real.log_natCast_nonneg n) _) (cq_real_nonneg χ₁ χ₂ n))
      (Real.rpow_nonneg hn0.le _)
  have h := Complex.zero_le_real.mpr this
  push_cast at h ⊢
  exact h
theorem Fq_taylor_nonneg {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ^ 2 = 1) (h2 : χ₂ ^ 2 = 1)
    (m : ℕ) : 0 ≤ (-1) ^ m * iteratedDeriv m (Fq χ₁ χ₂) 2 := by
  set U : Set ℂ := {z | 1 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h2U : (2 : ℂ) ∈ U := by show (1 : ℝ) < (2 : ℂ).re; norm_num
  have hne : ∀ z ∈ U, z ≠ 1 := by intro z hz h; simp [U, h] at hz
  have hdL : ∀ (ψ : DirichletCharacter ℂ N), ∀ z ∈ U,
      DifferentiableAt ℂ (DirichletCharacter.LFunction ψ) z :=
    fun ψ z hz ↦ DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl (hne z hz))
  have hdZ : ∀ z ∈ U, DifferentiableAt ℂ riemannZeta z :=
    fun z hz ↦ differentiableAt_riemannZeta (hne z hz)
  have hdF : DifferentiableOn ℂ (Fq χ₁ χ₂) U := fun z hz ↦
    ((((hdZ z hz).mul (hdL χ₁ z hz)).mul (hdL χ₂ z hz)).mul (hdL (χ₁ * χ₂) z hz)).differentiableWithinAt
  have hFan : AnalyticAt ℂ (Fq χ₁ χ₂) 2 := hdF.analyticAt (hUo.mem_nhds h2U)
  have hQan : AnalyticAt ℂ (LSeries (cq χ₁ χ₂)) 2 :=
    LSeries_analyticOnNhd _ 2 (lt_of_le_of_lt (abscissa_cq_le χ₁ χ₂)
      (by simp only [Complex.re_ofNat]; exact_mod_cast (show (1 : ℝ) < 2 by norm_num)))
  refine sign_of_logDeriv hFan hQan ?_ ?_ (Q_signs h1 h2) m
  · filter_upwards [hUo.mem_nhds h2U] with z hz
    have hz1 : 1 < z.re := hz
    have nZ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz1
    have nL : ∀ ψ : DirichletCharacter ℂ N, DirichletCharacter.LFunction ψ z ≠ 0 :=
      fun ψ ↦ DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr (hne z hz)) hz1.le
    have hlog : logDeriv (Fq χ₁ χ₂) z = -LSeries (cq χ₁ χ₂) z := by
      have e : Fq χ₁ χ₂ = riemannZeta * DirichletCharacter.LFunction χ₁ *
          DirichletCharacter.LFunction χ₂ * DirichletCharacter.LFunction (χ₁ * χ₂) := rfl
      have a1 : (riemannZeta * DirichletCharacter.LFunction χ₁) z ≠ 0 := by
        simp only [Pi.mul_apply]; exact mul_ne_zero nZ (nL _)
      have a2 : (riemannZeta * DirichletCharacter.LFunction χ₁ *
          DirichletCharacter.LFunction χ₂) z ≠ 0 := by
        simp only [Pi.mul_apply]; exact mul_ne_zero (mul_ne_zero nZ (nL _)) (nL _)
      erw [e, logDeriv_mul z a2 (nL _)
          (((hdZ z hz).mul (hdL χ₁ z hz)).mul (hdL χ₂ z hz)) (hdL (χ₁ * χ₂) z hz),
        logDeriv_mul z a1 (nL _) ((hdZ z hz).mul (hdL χ₁ z hz)) (hdL χ₂ z hz),
        logDeriv_mul z nZ (nL _) (hdZ z hz) (hdL χ₁ z hz)]
      simp only [logDeriv_apply]
      have eZ : deriv riemannZeta z / riemannZeta z =
          -LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) z := by
        rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1]; ring
      have eL : ∀ ψ : DirichletCharacter ℂ N,
          deriv (DirichletCharacter.LFunction ψ) z / DirichletCharacter.LFunction ψ z =
          -LSeries ((fun n : ℕ ↦ (ψ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) z := by
        intro ψ; rw [← neg_logDeriv_eq_LSeries ψ hz1]; ring
      rw [eZ, eL, eL, eL]
      have s1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hz1
      have s2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ hz1
      have s3 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ hz1
      have s4 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁ * χ₂) hz1
      have eQ : LSeries (cq χ₁ χ₂) z = LSeries (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) z +
          LSeries ((fun n : ℕ ↦ (χ₁ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) z +
          LSeries ((fun n : ℕ ↦ (χ₂ n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) z +
          LSeries ((fun n : ℕ ↦ ((χ₁ * χ₂) n : ℂ)) * (fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ))) z := by
        unfold cq
        rw [LSeries_add ((s1.add s2).add s3) s4, LSeries_add (s1.add s2) s3, LSeries_add s1 s2]
      rw [eQ]; ring
    have hFz : Fq χ₁ χ₂ z ≠ 0 := by
      simp only [Fq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero nZ (nL _)) (nL _)) (nL _)
    rw [logDeriv_apply] at hlog
    rw [show deriv (Fq χ₁ χ₂) z = Fq χ₁ χ₂ z * (deriv (Fq χ₁ χ₂) z / Fq χ₁ χ₂ z) by
      field_simp, hlog]
    ring
  · have e2 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_cast
    simp only [Fq]
    rw [e2]
    exact mul_nonneg (mul_nonneg (mul_nonneg (riemannZeta_real_nonneg (by norm_num))
      (LFunction_real_nonneg h1 (by norm_num))) (LFunction_real_nonneg h2 (by norm_num)))
      (LFunction_real_nonneg (by rw [mul_pow, h1, h2, one_mul]) (by norm_num))
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelG -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Topology Nat
variable {N : ℕ} [NeZero N]
noncomputable def zetaOne : ℂ → ℂ :=
  Function.update (fun s ↦ (s - 1) * riemannZeta s) 1 1
lemma zetaOne_differentiable : Differentiable ℂ zetaOne := by
  rw [← differentiableOn_univ]
  refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem).mp ⟨?_, ?_⟩
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    refine (DifferentiableAt.differentiableWithinAt ?_)
    have hev : (fun s ↦ (s - 1) * riemannZeta s) =ᶠ[𝓝 z] zetaOne := by
      filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
      simp [zetaOne, Function.update_of_ne hw]
    exact (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1))).congr_of_eventuallyEq
      hev.symm
  · unfold zetaOne
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one
lemma zetaOne_of_ne {s : ℂ} (hs : s ≠ 1) : zetaOne s = (s - 1) * riemannZeta s := by
  simp [zetaOne, Function.update_of_ne hs]
noncomputable def Pq (χ₁ χ₂ : DirichletCharacter ℂ N) : ℂ → ℂ := fun s ↦
  DirichletCharacter.LFunction χ₁ s * DirichletCharacter.LFunction χ₂ s *
    DirichletCharacter.LFunction (χ₁ * χ₂) s
lemma Pq_differentiable {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (h12 : χ₁ * χ₂ ≠ 1) : Differentiable ℂ (Pq χ₁ χ₂) := fun z ↦
  (((DirichletCharacter.differentiable_LFunction h1 z).mul
    (DirichletCharacter.differentiable_LFunction h2 z)).mul
    (DirichletCharacter.differentiable_LFunction h12 z))
noncomputable def Gq (χ₁ χ₂ : DirichletCharacter ℂ N) : ℂ → ℂ :=
  dslope (fun s ↦ zetaOne s * Pq χ₁ χ₂ s) 1
lemma Gq_differentiable {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (h12 : χ₁ * χ₂ ≠ 1) : Differentiable ℂ (Gq χ₁ χ₂) := by
  rw [← differentiableOn_univ]
  unfold Gq
  rw [differentiableOn_dslope univ_mem]
  exact (zetaOne_differentiable.mul (Pq_differentiable h1 h2 h12)).differentiableOn
lemma Gq_eq (χ₁ χ₂ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    Gq χ₁ χ₂ s = Fq χ₁ χ₂ s - Pq χ₁ χ₂ 1 / (s - 1) := by
  have hs' : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  unfold Gq
  rw [dslope_of_ne _ hs, slope_def_field, zetaOne_of_ne hs]
  have h1 : zetaOne 1 = 1 := by simp [zetaOne]
  rw [h1]
  simp only [Fq, Pq]
  field_simp
lemma iteratedDeriv_inv_sub_one (m : ℕ) {s : ℂ} (hs : s ≠ 1) :
    iteratedDeriv m (fun z : ℂ ↦ (z - 1)⁻¹) s = (-1) ^ m * (m ! : ℂ) * (s - 1) ^ (-(m + 1 : ℤ)) := by
  induction m generalizing s with
  | zero => simp [zpow_neg_one]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv m (fun z : ℂ ↦ (z - 1)⁻¹) =ᶠ[𝓝 s]
        fun z ↦ (-1) ^ m * (m ! : ℂ) * (z - 1) ^ (-(m + 1 : ℤ)) := by
      filter_upwards [isOpen_ne.mem_nhds hs] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun z : ℂ ↦ (z - 1) ^ (-(m + 1 : ℤ)))
        ((-(m + 1 : ℤ) : ℂ) * (s - 1) ^ (-(m + 1 : ℤ) - 1)) s := by
      have := (hasDerivAt_zpow (-(m + 1 : ℤ)) (s - 1) (Or.inl (sub_ne_zero.mpr hs))).comp s
        ((hasDerivAt_id s).sub_const 1)
      convert this using 1 <;> try rfl
      push_cast
      ring
    rw [(hd.const_mul ((-1) ^ m * (m ! : ℂ))).deriv]
    rw [show -((m + 1 : ℕ) + 1 : ℤ) = -(m + 1 : ℤ) - 1 by push_cast; ring]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    ring
lemma iteratedDeriv_Gq_two {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1) (h2 : χ₂ ≠ 1)
    (h12 : χ₁ * χ₂ ≠ 1) (m : ℕ) :
    iteratedDeriv m (Gq χ₁ χ₂) 2 =
      iteratedDeriv m (Fq χ₁ χ₂) 2 - Pq χ₁ χ₂ 1 * ((-1) ^ m * (m ! : ℂ)) := by
  have hne : ∀ᶠ z in 𝓝 (2 : ℂ), z ≠ 1 := isOpen_ne.mem_nhds (by norm_num)
  have hev : Gq χ₁ χ₂ =ᶠ[𝓝 (2 : ℂ)]
      fun z ↦ Fq χ₁ χ₂ z - Pq χ₁ χ₂ 1 * (z - 1)⁻¹ := by
    filter_upwards [hne] with z hz
    rw [Gq_eq χ₁ χ₂ hz, div_eq_mul_inv]
  rw [(hev.iteratedDeriv m).eq_of_nhds]
  set U : Set ℂ := {z | 1 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h2U : (2 : ℂ) ∈ U := by show (1 : ℝ) < (2 : ℂ).re; norm_num
  have hneU : ∀ z ∈ U, z ≠ 1 := by intro z hz h; simp [U, h] at hz
  have hdF : DifferentiableOn ℂ (Fq χ₁ χ₂) U := fun z hz ↦
    ((((differentiableAt_riemannZeta (hneU z hz)).mul
      (DirichletCharacter.differentiable_LFunction h1 z)).mul
      (DirichletCharacter.differentiable_LFunction h2 z)).mul
      (DirichletCharacter.differentiable_LFunction h12 z)).differentiableWithinAt
  have hFc : ContDiffAt ℂ m (Fq χ₁ χ₂) 2 :=
    (hdF.analyticAt (hUo.mem_nhds h2U)).contDiffAt
  have hdI : DifferentiableOn ℂ (fun z : ℂ ↦ (z - 1)⁻¹) U := fun z hz ↦
    (DifferentiableAt.inv (h := fun z : ℂ ↦ z - 1) (by fun_prop)
      (sub_ne_zero.mpr (hneU z hz))).differentiableWithinAt
  have hIc : ContDiffAt ℂ m (fun z : ℂ ↦ Pq χ₁ χ₂ 1 * (z - 1)⁻¹) 2 :=
    contDiffAt_const.mul (hdI.analyticAt (hUo.mem_nhds h2U)).contDiffAt
  rw [iteratedDeriv_fun_sub hFc hIc, iteratedDeriv_const_mul_field,
    iteratedDeriv_inv_sub_one m (by norm_num)]
  norm_num
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelBounds -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Topology Metric Nat
open scoped ArithmeticFunction.Moebius Real
variable {N : ℕ} [NeZero N]
lemma tsum_norm_term_one_two :
    ∑' n : ℕ, ‖LSeries.term 1 (2 : ℂ) n‖ = π ^ 2 / 6 := by
  refine (HasSum.tsum_eq ?_)
  convert hasSum_zeta_two using 1
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.norm_term_eq]
  simp only [hn, ite_false, Pi.one_apply, norm_one]
  simp
lemma norm_LSeries_le_zeta_two {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖LSeries f 2‖ ≤ π ^ 2 / 6 := by
  have hs1 : Summable fun n : ℕ ↦ ‖LSeries.term 1 (2 : ℂ) n‖ :=
    (LSeriesSummable_one_iff.mpr (by norm_num)).norm
  have hb : ∀ n, ‖LSeries.term f 2 n‖ ≤ ‖LSeries.term 1 (2 : ℂ) n‖ := fun n ↦
    LSeries.norm_term_le 2 (g := 1) (by simpa using hf n)
  have hs : Summable fun n ↦ ‖LSeries.term f 2 n‖ :=
    hs1.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  calc ‖LSeries f 2‖ = ‖∑' n, LSeries.term f 2 n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term f 2 n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, ‖LSeries.term 1 (2 : ℂ) n‖ := hs.tsum_le_tsum hb hs1
    _ = π ^ 2 / 6 := tsum_norm_term_one_two
lemma pi_sq_div_six_lt_two : π ^ 2 / 6 < 2 := by
  have := Real.pi_lt_d2
  have := Real.pi_pos
  nlinarith
lemma norm_LFunction_two_ge {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :
    6 / π ^ 2 ≤ ‖DirichletCharacter.LFunction χ 2‖ := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  have hb : ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) 2‖ ≤ π ^ 2 / 6 := by
    refine norm_LSeries_le_zeta_two (fun n ↦ ?_)
    simp only [Pi.mul_apply, norm_mul]
    have h1 := χ.norm_le_one n
    have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [norm_nonneg (χ n), norm_nonneg ((μ n : ℤ) : ℂ)]
  have hprod : ‖LSeries (fun n : ℕ ↦ (χ n : ℂ)) 2‖ * ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (μ n : ℂ))) 2‖ = 1 := by
    rw [← norm_mul, h, norm_one]
  have hpi : 0 < π ^ 2 := by positivity
  rw [div_le_iff₀ hpi]
  nlinarith [norm_nonneg (LSeries (fun n : ℕ ↦ (χ n : ℂ)) 2)]
lemma Fq_two_ge (χ₁ χ₂ : DirichletCharacter ℂ N) : 1 / 4 ≤ ‖Fq χ₁ χ₂ 2‖ := by
  have hz : ‖riemannZeta 2‖ = π ^ 2 / 6 := by
    rw [riemannZeta_two, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  have a1 := norm_LFunction_two_ge χ₁
  have a2 := norm_LFunction_two_ge χ₂
  have a3 := norm_LFunction_two_ge (χ₁ * χ₂)
  simp only [Fq, norm_mul, hz]
  have hpi : 0 < π ^ 2 := by positivity
  have hlt := pi_sq_div_six_lt_two
  set x := 6 / π ^ 2 with hx
  have hx0 : 0 < x := by positivity
  have hxy : π ^ 2 / 6 = 1 / x := by rw [hx]; field_simp
  rw [hxy]
  have hx2 : 1 / 2 ≤ x := by
    rw [hx, le_div_iff₀ hpi]; linarith
  calc 1 / 4 ≤ 1 / x * x ^ 3 := by
        rw [show 1 / x * x ^ 3 = x ^ 2 by field_simp]
        nlinarith
    _ ≤ 1 / x * ‖DirichletCharacter.LFunction χ₁ 2‖ * ‖DirichletCharacter.LFunction χ₂ 2‖ *
          ‖DirichletCharacter.LFunction (χ₁ * χ₂) 2‖ := by
        have h3 : x * x * x ≤ ‖DirichletCharacter.LFunction χ₁ 2‖ *
            ‖DirichletCharacter.LFunction χ₂ 2‖ * ‖DirichletCharacter.LFunction (χ₁ * χ₂) 2‖ :=
          mul_le_mul (mul_le_mul a1 a2 hx0.le (norm_nonneg _)) a3 hx0.le
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        rw [pow_three, mul_assoc (1 / x), mul_assoc (1 / x), ← mul_assoc x x x]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
lemma sphere_facts {s : ℂ} (hs : s ∈ sphere (2 : ℂ) (3 / 2)) :
    s ≠ 1 ∧ 1 / 2 ≤ ‖s - 1‖ ∧ 1 / 2 ≤ s.re ∧ ‖s‖ ≤ 7 / 2 := by
  rw [mem_sphere, dist_eq_norm] at hs
  have h1 : 1 / 2 ≤ ‖s - 1‖ := by
    have := norm_sub_norm_le (s - 2) (s - 1)
    rw [show s - 2 - (s - 1) = -1 by ring, norm_neg, norm_one, hs] at this
    linarith
  refine ⟨fun h ↦ ?_, h1, ?_, ?_⟩
  · rw [h] at h1; simp at h1; linarith
  · have := (Complex.abs_re_le_norm (s - 2)).trans hs.le
    rw [sub_re] at this
    have h2 : (2 : ℂ).re = 2 := by norm_num
    rw [h2] at this
    linarith [(abs_le.mp this).1]
  · calc ‖s‖ = ‖(s - 2) + 2‖ := by ring_nf
      _ ≤ ‖s - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = 7 / 2 := by rw [hs]; norm_num
theorem norm_Gq_sphere_le : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ * χ₂ ≠ 1 →
      ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖Gq χ₁ χ₂ s‖ ≤ C * (N : ℝ) ^ 3 := by
  have hcont : ContinuousOn riemannZeta (sphere (2 : ℂ) (3 / 2)) := fun s hs ↦
    (differentiableAt_riemannZeta (sphere_facts hs).1).continuousAt.continuousWithinAt
  obtain ⟨Cz, hCz⟩ := (isCompact_sphere (2 : ℂ) (3 / 2)).exists_bound_of_continuousOn hcont
  refine ⟨343 * max Cz 0 + 2, by positivity, fun N _ χ₁ χ₂ h1 h2 h12 s hs ↦ ?_⟩
  obtain ⟨hs1, hsd, hsre, hsn⟩ := sphere_facts hs
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hL : ∀ ψ : DirichletCharacter ℂ N, ψ ≠ 1 →
      ‖DirichletCharacter.LFunction ψ s‖ ≤ 7 * N := by
    intro ψ hψ
    have := norm_LFunction_le hψ (s := s) (by linarith)
    calc _ ≤ N * ‖s‖ / s.re := this
      _ ≤ N * (7 / 2) / (1 / 2) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by norm_num) hsre
      _ = 7 * N := by ring
  have hL1 : ∀ ψ : DirichletCharacter ℂ N, ψ ≠ 1 →
      ‖DirichletCharacter.LFunction ψ 1‖ ≤ N := by
    intro ψ hψ
    have := norm_LFunction_le hψ (s := 1) (by norm_num)
    simpa using this
  rw [Gq_eq χ₁ χ₂ hs1]
  have hF : ‖Fq χ₁ χ₂ s‖ ≤ max Cz 0 * (7 * N) ^ 3 := by
    simp only [Fq, norm_mul]
    have hz := (hCz s hs).trans (le_max_left Cz 0)
    calc ‖riemannZeta s‖ * ‖DirichletCharacter.LFunction χ₁ s‖ *
          ‖DirichletCharacter.LFunction χ₂ s‖ * ‖DirichletCharacter.LFunction (χ₁ * χ₂) s‖
        ≤ max Cz 0 * (7 * N) * (7 * N) * (7 * N) := by
          gcongr
          · exact hL χ₁ h1
          · exact hL χ₂ h2
          · exact hL _ h12
      _ = _ := by ring
  have hP : ‖Pq χ₁ χ₂ 1‖ ≤ (N : ℝ) ^ 3 := by
    simp only [Pq, norm_mul]
    calc _ ≤ (N : ℝ) * N * N := by
          gcongr
          · exact hL1 χ₁ h1
          · exact hL1 χ₂ h2
          · exact hL1 _ h12
      _ = _ := by ring
  have hpos : 0 < ‖s - 1‖ := by linarith
  have hQ : ‖Pq χ₁ χ₂ 1 / (s - 1)‖ ≤ 2 * (N : ℝ) ^ 3 := by
    rw [norm_div, div_le_iff₀ hpos]
    nlinarith [norm_nonneg (Pq χ₁ χ₂ 1)]
  calc ‖Fq χ₁ χ₂ s - Pq χ₁ χ₂ 1 / (s - 1)‖
      ≤ ‖Fq χ₁ χ₂ s‖ + ‖Pq χ₁ χ₂ 1 / (s - 1)‖ := norm_sub_le _ _
    _ ≤ max Cz 0 * (7 * N) ^ 3 + 2 * (N : ℝ) ^ 3 := add_le_add hF hQ
    _ = (343 * max Cz 0 + 2) * (N : ℝ) ^ 3 := by ring
lemma norm_iteratedDeriv_Gq_le {C : ℝ} {χ₁ χ₂ : DirichletCharacter ℂ N} (h1 : χ₁ ≠ 1)
    (h2 : χ₂ ≠ 1) (h12 : χ₁ * χ₂ ≠ 1)
    (hC : ∀ s ∈ sphere (2 : ℂ) (3 / 2), ‖Gq χ₁ χ₂ s‖ ≤ C * (N : ℝ) ^ 3) (m : ℕ) :
    ‖iteratedDeriv m (Gq χ₁ χ₂) 2‖ ≤ m ! * (C * (N : ℝ) ^ 3) / (3 / 2) ^ m :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m (by norm_num)
    (Gq_differentiable h1 h2 h12).diffContOnCl hC
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.Estermann -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Topology Metric Nat
open scoped ComplexOrder
theorem estermann : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ * χ₂ ≠ 1 → χ₁ ^ 2 = 1 →
      χ₂ ^ 2 = 1 → ∀ σ : ℝ, 7 / 8 ≤ σ → σ < 1 → ∀ K : ℕ, 1 ≤ K →
        1 / 4 - ‖Pq χ₁ χ₂ 1‖ * (2 - σ) ^ K / (1 - σ) - 4 * (C * (N : ℝ) ^ 3) * (3 / 4) ^ K ≤
          (Fq χ₁ χ₂ σ).re := by
  obtain ⟨C, hC, hCb⟩ := norm_Gq_sphere_le
  refine ⟨C, hC, fun N _ χ₁ χ₂ h1 h2 h12 r1 r2 σ hσ hσ1 K hK1 ↦ ?_⟩
  set B := C * (N : ℝ) ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  set lam := Pq χ₁ χ₂ 1 with hlam
  set x : ℝ := 2 - σ with hx
  have hx1 : 1 < x := by rw [hx]; linarith
  have hx98 : x ≤ 9 / 8 := by rw [hx]; linarith
  have hGd := Gq_differentiable h1 h2 h12
  have hT := Complex.hasSum_taylorSeries_of_entire hGd 2 (σ : ℂ)
  set g : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ • ((σ : ℂ) - 2) ^ n • iteratedDeriv n (Gq χ₁ χ₂) 2
    with hg
  set b : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * ((-1) ^ n * iteratedDeriv n (Fq χ₁ χ₂) 2) with hb
  have hbn : ∀ n, 0 ≤ b n := fun n ↦
    mul_nonneg (by
      have : (0 : ℂ) ≤ (n ! : ℂ) := by exact_mod_cast Nat.zero_le _
      exact inv_nonneg.mpr this) (Fq_taylor_nonneg r1 r2 n)
  have hgform : ∀ n, g n = (x : ℂ) ^ n * b n - lam * (x : ℂ) ^ n := by
    intro n
    simp only [hg, hb, smul_eq_mul]
    rw [iteratedDeriv_Gq_two h1 h2 h12 n]
    have hs : (σ : ℂ) - 2 = -(x : ℂ) := by rw [hx]; push_cast; ring
    rw [hs, neg_pow]
    have hf : (n ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    have h11 : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    have hinv : (n ! : ℂ)⁻¹ * (n ! : ℂ) = 1 := inv_mul_cancel₀ hf
    linear_combination (-lam * (x : ℂ) ^ n) * h11 +
      (-lam * (x : ℂ) ^ n * ((-1) ^ n * (-1) ^ n)) * hinv
  have hgn : ∀ n, ‖g n‖ ≤ B * (3 / 4) ^ n := by
    intro n
    have hc := norm_iteratedDeriv_Gq_le h1 h2 h12 (hCb N χ₁ χ₂ h1 h2 h12) n
    simp only [hg, smul_eq_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    have hs : ‖(σ : ℂ) - 2‖ = x := by
      rw [show (σ : ℂ) - 2 = ((σ - 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith), hx]; ring
    rw [hs]
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    calc (n ! : ℝ)⁻¹ * (x ^ n * ‖iteratedDeriv n (Gq χ₁ χ₂) 2‖)
        ≤ (n ! : ℝ)⁻¹ * (x ^ n * (n ! * B / (3 / 2) ^ n)) := by gcongr
      _ = B * (x * (2 / 3)) ^ n := by
          have h32 : ((3 : ℝ) / 2) ^ n * (2 / 3) ^ n = 1 := by rw [← mul_pow]; norm_num
          have h32' : ((3 : ℝ) / 2) ^ n ≠ 0 := by positivity
          rw [mul_pow]
          field_simp
          linear_combination (-B) * h32
      _ ≤ B * (3 / 4) ^ n := by
          gcongr
          linarith
  have hsum_norm : Summable fun n ↦ ‖g n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hgn
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)
  have hsum : Summable g := hsum_norm.of_norm
  have hsplit := (hsum.sum_add_tsum_nat_add K).symm
  rw [hT.tsum_eq] at hsplit
  have htail : ‖∑' n, g (n + K)‖ ≤ 4 * B * (3 / 4) ^ K := by
    have hs2 : Summable fun n ↦ ‖g (n + K)‖ := (summable_nat_add_iff K).mpr hsum_norm
    calc ‖∑' n, g (n + K)‖ ≤ ∑' n, ‖g (n + K)‖ := norm_tsum_le_tsum_norm hs2
      _ ≤ ∑' n, B * (3 / 4) ^ K * (3 / 4) ^ n := by
          refine hs2.tsum_le_tsum (fun n ↦ ?_) ?_
          · have := hgn (n + K); rw [pow_add] at this; linarith
          · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      _ = 4 * B * (3 / 4) ^ K := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have hhead : ∑ n ∈ Finset.range K, g n =
      ∑ n ∈ Finset.range K, (x : ℂ) ^ n * b n - lam * ∑ n ∈ Finset.range K, (x : ℂ) ^ n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ hgform n
  have hgeom : ∑ n ∈ Finset.range K, (x : ℂ) ^ n = ((x : ℂ) ^ K - 1) / ((x : ℂ) - 1) :=
    geom_sum_eq (by exact_mod_cast hx1.ne') K
  have hF : Fq χ₁ χ₂ σ = Gq χ₁ χ₂ σ + lam / ((σ : ℂ) - 1) := by
    rw [Gq_eq χ₁ χ₂ (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
    ring
  have hx1c : (x : ℂ) - 1 = -((σ : ℂ) - 1) := by rw [hx]; push_cast; ring
  have hσc : (σ : ℂ) - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hkey : Fq χ₁ χ₂ σ = ∑ n ∈ Finset.range K, (x : ℂ) ^ n * b n -
      lam * (x : ℂ) ^ K / (1 - σ) + ∑' n, g (n + K) := by
    rw [hF, hsplit, hhead, hgeom, hx1c]
    have h1σ : (1 : ℂ) - σ ≠ 0 := by
      intro h; apply hσc; linear_combination -h
    field_simp
    ring
  have hpos : 0 < 1 - σ := by linarith
  have hb0 : 1 / 4 ≤ (b 0).re := by
    have h0 := hbn 0
    have hn := Fq_two_ge χ₁ χ₂
    simp only [hb, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] at h0 ⊢
    have hre : (iteratedDeriv 0 (Fq χ₁ χ₂) 2).im = 0 := by
      have := (Complex.nonneg_iff.mp h0).2; simp at this ⊢; linarith
    rw [iteratedDeriv_zero] at hre ⊢
    have hzr : Fq χ₁ χ₂ 2 = ((Fq χ₁ χ₂ 2).re : ℂ) := by
      apply Complex.ext <;> simp [hre]
    rw [hzr, Complex.norm_real, Real.norm_eq_abs] at hn
    have hre0 : 0 ≤ (Fq χ₁ χ₂ 2).re := by
      have := (Complex.nonneg_iff.mp h0).1; simpa using this
    rwa [abs_of_nonneg hre0] at hn
  have hheadre : 1 / 4 ≤ (∑ n ∈ Finset.range K, (x : ℂ) ^ n * b n).re := by
    have hK : 0 < K := hK1
    rw [Complex.re_sum]
    have hterm : ∀ n ∈ Finset.range K, 0 ≤ ((x : ℂ) ^ n * b n).re := by
      intro n _
      have : (0 : ℂ) ≤ (x : ℂ) ^ n * b n :=
        mul_nonneg (pow_nonneg (by exact_mod_cast (by linarith : (0 : ℝ) ≤ x)) n) (hbn n)
      exact (Complex.nonneg_iff.mp this).1
    have h0 : 0 ∈ Finset.range K := Finset.mem_range.mpr hK
    calc 1 / 4 ≤ ((x : ℂ) ^ 0 * b 0).re := by simpa using hb0
      _ ≤ _ := Finset.single_le_sum hterm h0
  have hmid : -(‖lam‖ * x ^ K / (1 - σ)) ≤ (-(lam * (x : ℂ) ^ K / (1 - σ))).re := by
    have := Complex.re_le_norm (lam * (x : ℂ) ^ K / (1 - σ))
    have hn : ‖lam * (x : ℂ) ^ K / (1 - σ)‖ = ‖lam‖ * x ^ K / (1 - σ) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith : (0 : ℝ) < x)]
      rw [show ((1 : ℂ) - σ) = ((1 - σ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpos]
    rw [neg_re]; linarith
  have htailre : -(4 * B * (3 / 4) ^ K) ≤ (∑' n, g (n + K)).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm (∑' n, g (n + K))).trans htail)).1
    linarith
  rw [neg_re] at hmid
  rw [hkey, add_re, sub_re]
  linarith
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.NearOne -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Finset Filter Asymptotics MeasureTheory Set
variable {N : ℕ}
lemma norm_A_le_floor (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 0 ≤ t) : ‖A χ t‖ ≤ t := by
  unfold A
  calc ‖∑ k ∈ Icc 1 ⌊t⌋₊, χ k‖ ≤ ∑ k ∈ Icc 1 ⌊t⌋₊, ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Icc 1 ⌊t⌋₊, (1 : ℝ) := sum_le_sum fun k _ ↦ DirichletCharacter.norm_le_one χ k
    _ = ⌊t⌋₊ := by simp
    _ ≤ t := Nat.floor_le ht
lemma norm_A_le_interp [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {t : ℝ} (ht : 1 ≤ t) :
    ‖A χ t‖ ≤ t ^ θ * (N : ℝ) ^ (1 - θ) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht0 : 0 < t := by linarith
  rcases le_total t N with h | h
  · calc ‖A χ t‖ ≤ t := norm_A_le_floor χ ht0.le
      _ = t ^ θ * t ^ (1 - θ) := by
          rw [← Real.rpow_add ht0]; simp
      _ ≤ t ^ θ * (N : ℝ) ^ (1 - θ) := by
          gcongr
  · calc ‖A χ t‖ ≤ N := norm_A_le hχ t
      _ = (N : ℝ) ^ θ * (N : ℝ) ^ (1 - θ) := by
          rw [← Real.rpow_add (by linarith)]; simp
      _ ≤ t ^ θ * (N : ℝ) ^ (1 - θ) := by
          gcongr
lemma one_le_log_half {N : ℕ} (hN : 8 ≤ N) : 2 ≤ Real.log N := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))]
  have h8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  nlinarith
lemma integral_bound [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hN : 8 ≤ N)
    {s : ℂ} (hσ : 1 - 1 / Real.log N ≤ s.re) (hσ1 : s.re ≤ 1) :
    ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      Real.exp 1 * Real.exp 1 * Real.log N := by
  set ℓ := Real.log N with hℓ
  have hl2 : 2 ≤ ℓ := one_le_log_half hN
  have hl : 0 < ℓ := by linarith
  set θ := s.re - 1 / ℓ with hθ
  have hinv : 1 / ℓ ≤ 1 / 2 := by rw [div_le_div_iff₀ hl (by norm_num)]; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [one_div_pos.mpr hl]
  set K := (N : ℝ) ^ (1 - θ) with hK
  have hint : IntegrableOn (fun t : ℝ ↦ K * t ^ (θ - s.re - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by rw [hθ]; linarith [one_div_pos.mpr hl]) zero_lt_one).const_mul _
  have hle : ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), K * t ^ (θ - s.re - 1) := norm_integral_le_of_norm_le hint (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [this]
    calc ‖A χ t‖ * t ^ (-(s.re + 1)) ≤ (t ^ θ * K) * t ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right (norm_A_le_interp hχ hθ0 hθ1 (le_of_lt ht))
            (Real.rpow_nonneg ht0.le _)
      _ = K * t ^ (θ - s.re - 1) := by
          rw [mul_comm (t ^ θ) K, mul_assoc, ← Real.rpow_add ht0]; ring_nf)
  have hval : ∫ t in Ioi (1 : ℝ), K * t ^ (θ - s.re - 1) = K * ℓ := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by rw [hθ]; linarith [one_div_pos.mpr hl])
      zero_lt_one, Real.one_rpow]
    congr 1
    rw [show θ - s.re - 1 + 1 = -(1 / ℓ) by rw [hθ]; ring]
    field_simp
  have hKe : K ≤ Real.exp 1 * Real.exp 1 := by
    rw [hK, hθ]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : ℓ * (1 - (s.re - 1 / ℓ)) = ℓ * (1 - s.re) + 1 := by field_simp; ring
    rw [← hℓ, this]
    have h := mul_le_mul_of_nonneg_left (show 1 - s.re ≤ 1 / ℓ by linarith) hl.le
    rw [mul_one_div_cancel hl.ne'] at h
    linarith
  rw [hval] at hle
  calc _ ≤ K * ℓ := hle
    _ ≤ Real.exp 1 * Real.exp 1 * ℓ := mul_le_mul_of_nonneg_right hKe hl.le
theorem norm_LFunction_le_log [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hN : 8 ≤ N) {s : ℂ} (hσ : 1 - 1 / Real.log N ≤ s.re) (hσ1 : s.re ≤ 1) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ Real.exp 1 * Real.exp 1 * ‖s‖ * Real.log N := by
  have hl2 : 2 ≤ Real.log N := one_le_log_half hN
  have hpos : 0 < s.re := by
    have : 1 / Real.log N ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  rw [LFunction_eq_integral hχ hpos, norm_mul]
  have := integral_bound hχ hN hσ hσ1
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (Real.exp 1 * Real.exp 1 * Real.log N) :=
        mul_le_mul_of_nonneg_left this (norm_nonneg _)
    _ = _ := by ring
lemma hasDerivAt_mellin_g [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    HasDerivAt (mellin (g χ)) (mellin (fun t ↦ Real.log t • g χ t) (-s)) (-s) := by
  have hmeas : Measurable (g χ) := (measurable_A χ).indicator measurableSet_Ioi
  have hbdd : ∀ t, ‖g χ t‖ ≤ N := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht]; exact norm_A_le hχ t
    · simp [g, indicator_of_notMem ht]
  refine (mellin_hasDerivAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) ?_ ?_ ?_ ?_ ?_).2
  · intro x hx
    refine ⟨Ioi 0 ∩ Iio (x + 1), inter_mem_nhdsWithin _ (Iio_mem_nhds (by linarith)), ?_⟩
    refine Measure.integrableOn_of_bounded (M := N) ?_ hmeas.aestronglyMeasurable
      (Eventually.of_forall hbdd)
    rw [Ioi_inter_Iio, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  · refine IsBigO.of_bound N (Eventually.of_forall fun t ↦ ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]; exact hbdd t
  · simpa using hs
  · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have : t ∉ Ioi (1 : ℝ) := fun h ↦ by
      rw [Set.mem_Ioi] at h; linarith [ht.2]
    simp only [g, indicator_of_notMem this]
  · simp
lemma mellin_log_g_eq (χ : DirichletCharacter ℂ N) (s : ℂ) :
    mellin (fun t ↦ Real.log t • g χ t) (-s) =
      ∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * A χ t * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin]
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • (Real.log t • g χ t) =
      (Ioi (1 : ℝ)).indicator (fun t ↦ (Real.log t : ℂ) * A χ t * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [g, indicator_of_mem ht, smul_eq_mul, Complex.real_smul]
      rw [show -s - 1 = -(s + 1) by ring]; ring
    · simp [g, indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi]
  simp
lemma integral_log_bound [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (hN : 8 ≤ N)
    {s : ℂ} (hσ : 1 - 1 / Real.log N ≤ s.re) (hσ1 : s.re ≤ 1) :
    ‖∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      4 * (Real.exp 1 * Real.exp 1) * Real.log N ^ 2 := by
  set ℓ := Real.log N with hℓ
  have hl2 : 2 ≤ ℓ := one_le_log_half hN
  have hl : 0 < ℓ := by linarith
  set θ := s.re - 1 / ℓ with hθ
  have hinv : 1 / ℓ ≤ 1 / 2 := by rw [div_le_div_iff₀ hl (by norm_num)]; linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith [one_div_pos.mpr hl]
  set v := 1 / (2 * ℓ) with hv
  have hvpos : 0 < v := by positivity
  set K := (N : ℝ) ^ (1 - θ) with hK
  have hexp : θ + v - s.re - 1 < -1 := by
    rw [hθ, hv]
    have : 1 / (2 * ℓ) < 1 / ℓ := by
      rw [div_lt_div_iff₀ (by positivity) hl]; linarith
    linarith
  have hint : IntegrableOn (fun t : ℝ ↦ K / v * t ^ (θ + v - s.re - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  have hle : ‖∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * A χ t * (t : ℂ) ^ (-(s + 1))‖ ≤
      ∫ t in Ioi (1 : ℝ), K / v * t ^ (θ + v - s.re - 1) :=
    norm_integral_le_of_norm_le hint (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht)
      have hlogle : Real.log t ≤ t ^ v / v := by
        rw [le_div_iff₀ hvpos, mul_comm, ← Real.log_rpow ht0]
        have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 v)
        linarith
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hlog0]
      have : (-(s + 1)).re = -(s.re + 1) := by simp
      rw [this]
      have hA := norm_A_le_interp hχ hθ0 hθ1 (le_of_lt ht)
      have hr : 0 ≤ t ^ (-(s.re + 1)) := Real.rpow_nonneg ht0.le _
      calc Real.log t * ‖A χ t‖ * t ^ (-(s.re + 1))
          ≤ (t ^ v / v) * (t ^ θ * K) * t ^ (-(s.re + 1)) := by
            gcongr
      _ = K / v * t ^ (θ + v - s.re - 1) := by
            rw [show θ + v - s.re - 1 = v + θ + (-(s.re + 1)) by ring,
              Real.rpow_add ht0, Real.rpow_add ht0]
            ring)
  have hval : ∫ t in Ioi (1 : ℝ), K / v * t ^ (θ + v - s.re - 1) = K * (4 * ℓ ^ 2) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp zero_lt_one, Real.one_rpow]
    rw [show θ + v - s.re - 1 + 1 = -(1 / (2 * ℓ)) by rw [hθ, hv]; ring, hv]
    field_simp
    ring
  have hKe : K ≤ Real.exp 1 * Real.exp 1 := by
    rw [hK, hθ]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : ℓ * (1 - (s.re - 1 / ℓ)) = ℓ * (1 - s.re) + 1 := by field_simp; ring
    rw [← hℓ, this]
    have h := mul_le_mul_of_nonneg_left (show 1 - s.re ≤ 1 / ℓ by linarith) hl.le
    rw [mul_one_div_cancel hl.ne'] at h
    linarith
  rw [hval] at hle
  calc _ ≤ K * (4 * ℓ ^ 2) := hle
    _ ≤ (Real.exp 1 * Real.exp 1) * (4 * ℓ ^ 2) :=
        mul_le_mul_of_nonneg_right hKe (by positivity)
    _ = _ := by ring
theorem norm_deriv_LFunction_le_log [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hN : 8 ≤ N) {s : ℂ} (hσ : 1 - 1 / Real.log N ≤ s.re) (hσ1 : s.re ≤ 1) :
    ‖deriv (DirichletCharacter.LFunction χ) s‖ ≤
      Real.exp 1 * Real.exp 1 * Real.log N +
        4 * (Real.exp 1 * Real.exp 1) * ‖s‖ * Real.log N ^ 2 := by
  have hl2 : 2 ≤ Real.log N := one_le_log_half hN
  have hpos : 0 < s.re := by
    have : 1 / Real.log N ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  set U : Set ℂ := {z | 0 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds s] fun z ↦ z * mellin (g χ) (-z) := by
    filter_upwards [hUo.mem_nhds hpos] with z hz
    rw [LFunction_eq_integral hχ hz, integral_eq_mellin]
  have hM := hasDerivAt_mellin_g hχ hpos
  have hD : HasDerivAt (fun z ↦ z * mellin (g χ) (-z))
      (1 * mellin (g χ) (-s) + s * (mellin (fun t ↦ Real.log t • g χ t) (-s) * -1)) s :=
    (hasDerivAt_id s).mul (hM.comp s (hasDerivAt_neg s))
  rw [hev.deriv_eq, hD.deriv, ← integral_eq_mellin, mellin_log_g_eq]
  have h1 := integral_bound hχ hN hσ hσ1
  have h2 := integral_log_bound hχ hN hσ hσ1
  calc _ ≤ ‖1 * ∫ t in Ioi (1 : ℝ), A χ t * (t : ℂ) ^ (-(s + 1))‖ +
        ‖s * ((∫ t in Ioi (1 : ℝ), (Real.log t : ℂ) * A χ t * (t : ℂ) ^ (-(s + 1))) * -1)‖ :=
        norm_add_le _ _
    _ ≤ Real.exp 1 * Real.exp 1 * Real.log N +
        ‖s‖ * (4 * (Real.exp 1 * Real.exp 1) * Real.log N ^ 2) := by
        rw [one_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
        gcongr
    _ = _ := by ring
theorem norm_LFunction_one_le_of_zero [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (hN : 8 ≤ N) {β : ℝ} (hβ : 1 - 1 / Real.log N ≤ β) (hβ1 : β ≤ 1)
    (hz : DirichletCharacter.LFunction χ β = 0) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤
      5 * (Real.exp 1 * Real.exp 1) * Real.log N ^ 2 * (1 - β) := by
  have hl2 : 2 ≤ Real.log N := one_le_log_half hN
  have hL := DirichletCharacter.differentiable_LFunction hχ
  set C := 5 * (Real.exp 1 * Real.exp 1) * Real.log N ^ 2
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (a := β) (b := 1) (C := C)
    (f := fun x : ℝ ↦ DirichletCharacter.LFunction χ x)
    (f' := fun x : ℝ ↦ deriv (DirichletCharacter.LFunction χ) x)
    (fun x _ ↦ ((hL x).hasDerivAt.comp_ofReal).hasDerivWithinAt) (fun x hx ↦ ?_) 1
    ⟨hβ1, le_rfl⟩
  · simp only [Complex.ofReal_one, hz, sub_zero] at hmv
    exact hmv
  · have hx1 : 1 - 1 / Real.log N ≤ (x : ℂ).re := by
      rw [Complex.ofReal_re]; linarith [hx.1]
    have hx2 : (x : ℂ).re ≤ 1 := by simp; linarith [hx.2]
    have hb := norm_deriv_LFunction_le_log hχ hN hx1 hx2
    have hxn : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      have : 1 / Real.log N ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      constructor <;> linarith [hx.1, hx.2]
    have he : 0 ≤ Real.exp 1 * Real.exp 1 := by positivity
    have hlsq : Real.log N ≤ Real.log N ^ 2 := by nlinarith
    calc ‖deriv (DirichletCharacter.LFunction χ) (x : ℂ)‖
        ≤ Real.exp 1 * Real.exp 1 * Real.log N +
          4 * (Real.exp 1 * Real.exp 1) * ‖(x : ℂ)‖ * Real.log N ^ 2 := hb
      _ ≤ Real.exp 1 * Real.exp 1 * Real.log N ^ 2 +
          4 * (Real.exp 1 * Real.exp 1) * 1 * Real.log N ^ 2 := by gcongr
      _ = C := by ring
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelPair -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Real
lemma log_four_thirds_ge : 1 / 4 ≤ Real.log (4 / 3) := by
  have h := Real.add_one_le_exp (-(1 / 4) : ℝ)
  have h2 : Real.exp (-(1 / 4) : ℝ) * Real.exp (1 / 4) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he : 0 < Real.exp (-(1 / 4) : ℝ) := Real.exp_pos _
  nlinarith [Real.exp_pos (1 / 4 : ℝ)]
theorem siegel_pair_le : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N], 8 ≤ N →
    ∀ (χ₁ χ₂ : DirichletCharacter ℂ N), χ₁ ≠ 1 → χ₂ ≠ 1 → χ₁ * χ₂ ≠ 1 → χ₁ ^ 2 = 1 →
      χ₂ ^ 2 = 1 → ∀ β : ℝ, 7 / 8 ≤ β → β < 1 → (Fq χ₁ χ₂ β).re ≤ 0 →
        c * (1 - β) * (N : ℝ) ^ (-(12 * (1 - β))) / Real.log N ^ 2 ≤
          ‖DirichletCharacter.LFunction χ₂ 1‖ := by
  obtain ⟨C₀, hC₀, hest⟩ := estermann
  set C := max C₀ 1 with hCdef
  have hC1 : 1 ≤ C := le_max_right _ _
  set E := Real.exp 1 * Real.exp 1 with hE
  have hEpos : 0 < E := by positivity
  refine ⟨1 / (8 * Real.exp 1 * (32 * C) * E ^ 2), by positivity,
    fun N _ hN χ₁ χ₂ h1 h2 h12 r1 r2 β hβ hβ1 hz ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl2 : 2 ≤ Real.log N := one_le_log_half hN
  set A := 32 * C * (N : ℝ) ^ 3 with hA
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by linarith [(show (8 : ℝ) ≤ N by exact_mod_cast hN)])
    rw [hA]; nlinarith
  have hApos : 0 < A := by linarith
  set K : ℕ := ⌈Real.log A / Real.log (4 / 3)⌉₊ with hK
  have hl43 := log_four_thirds_ge
  have hl43p : 0 < Real.log (4 / 3) := by linarith
  have hK1 : 1 ≤ K := by
    have h32 : (32 : ℝ) ≤ A := by
      have : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by
        linarith [(show (8 : ℝ) ≤ N by exact_mod_cast hN)])
      rw [hA]; nlinarith
    have hpos : 0 < Real.log A / Real.log (4 / 3) := div_pos (Real.log_pos (by linarith)) hl43p
    have : (0 : ℝ) < K := lt_of_lt_of_le hpos (Nat.le_ceil _)
    exact_mod_cast this
  have hKge : Real.log A / Real.log (4 / 3) ≤ K := Nat.le_ceil _
  have hKle : (K : ℝ) ≤ Real.log A / Real.log (4 / 3) + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.log A / Real.log (4 / 3) by
      exact div_nonneg (Real.log_nonneg hA1) hl43p.le)
    rw [← hK] at this; linarith
  have h34 : (3 / 4 : ℝ) ^ K ≤ 1 / A := by
    rw [le_div_iff₀ hApos]
    have : Real.log A ≤ K * Real.log (4 / 3) := by
      rwa [div_le_iff₀ hl43p] at hKge
    have e1 : (3 / 4 : ℝ) ^ K = Real.exp (-(K * Real.log (4 / 3))) := by
      rw [show (3 / 4 : ℝ) = (4 / 3)⁻¹ by norm_num, inv_pow, ← Real.exp_log
        (show (0 : ℝ) < (4 / 3) ^ K by positivity), Real.log_pow, Real.exp_neg]
    rw [e1]
    calc Real.exp (-(K * Real.log (4 / 3))) * A
        = Real.exp (-(K * Real.log (4 / 3))) * Real.exp (Real.log A) := by
          rw [Real.exp_log hApos]
      _ = Real.exp (Real.log A - K * Real.log (4 / 3)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      _ = 1 := Real.exp_zero
  set u := 1 - β with hu
  have hu0 : 0 < u := by rw [hu]; linarith
  have hu8 : u ≤ 1 / 8 := by rw [hu]; linarith
  have hxK : (2 - β) ^ K ≤ Real.exp 1 * (32 * C) * (N : ℝ) ^ (12 * u) := by
    have hx : (2 - β) = 1 + u := by rw [hu]; ring
    rw [hx]
    have h1 : (1 + u) ^ K ≤ Real.exp (u * K) := by
      rw [← Real.exp_log (show (0 : ℝ) < (1 + u) ^ K by positivity), Real.log_pow]
      apply Real.exp_le_exp.mpr
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + u by linarith)
      nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    have h2 : u * K ≤ u + 4 * u * Real.log A := by
      have : (K : ℝ) ≤ 4 * Real.log A + 1 := by
        have : Real.log A / Real.log (4 / 3) ≤ 4 * Real.log A := by
          rw [div_le_iff₀ hl43p]
          nlinarith [Real.log_nonneg hA1]
        linarith
      nlinarith
    have h3 : Real.exp (u + 4 * u * Real.log A) ≤ Real.exp 1 * (32 * C) * (N : ℝ) ^ (12 * u) := by
      rw [Real.exp_add]
      have hlogA : Real.log A = Real.log (32 * C) + 3 * Real.log N := by
        rw [hA, Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
      have e2 : Real.exp (4 * u * Real.log A) =
          Real.exp (4 * u * Real.log (32 * C)) * (N : ℝ) ^ (12 * u) := by
        rw [hlogA, Real.rpow_def_of_pos hN0, ← Real.exp_add]; ring_nf
      rw [e2]
      have hC32 : 0 ≤ Real.log (32 * C) := Real.log_nonneg (by linarith)
      have e3 : Real.exp (4 * u * Real.log (32 * C)) ≤ 32 * C := by
        calc Real.exp (4 * u * Real.log (32 * C)) ≤ Real.exp (Real.log (32 * C)) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ = 32 * C := Real.exp_log (by positivity)
      have e4 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      have hNu : 0 < (N : ℝ) ^ (12 * u) := Real.rpow_pos_of_pos hN0 _
      calc Real.exp u * (Real.exp (4 * u * Real.log (32 * C)) * (N : ℝ) ^ (12 * u))
          ≤ Real.exp 1 * ((32 * C) * (N : ℝ) ^ (12 * u)) := by
            gcongr
      _ = _ := by ring
    exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
  have hest' := hest N χ₁ χ₂ h1 h2 h12 r1 r2 β hβ hβ1 K hK1
  have hest' := hest'.trans hz
  set lam := ‖Pq χ₁ χ₂ 1‖ with hlam
  have hB : 4 * (C₀ * (N : ℝ) ^ 3) * (3 / 4) ^ K ≤ 1 / 8 := by
    have : C₀ ≤ C := le_max_left _ _
    have h3 : 0 ≤ (3 / 4 : ℝ) ^ K := by positivity
    calc 4 * (C₀ * (N : ℝ) ^ 3) * (3 / 4) ^ K ≤ 4 * (C * (N : ℝ) ^ 3) * (1 / A) := by
          gcongr
      _ = 1 / 8 := by rw [hA]; field_simp; ring
  have hlam_ge : u / (8 * (2 - β) ^ K) ≤ lam := by
    have hxpos : 0 < (2 - β) ^ K := pow_pos (by linarith) K
    rw [div_le_iff₀ (mul_pos (by norm_num) hxpos)]
    have : 1 / 8 ≤ lam * (2 - β) ^ K / u := by
      have h4 : 1 / 4 - lam * (2 - β) ^ K / (1 - β) ≤ 1 / 8 := by linarith
      rw [← hu] at h4
      linarith
    rw [le_div_iff₀ hu0] at this
    linarith
  have hL1 : ‖DirichletCharacter.LFunction χ₁ 1‖ ≤ E * Real.log N := by
    have := norm_LFunction_le_log h1 hN (s := 1) (by simp; positivity) (by simp)
    simpa using this
  have hL12 : ‖DirichletCharacter.LFunction (χ₁ * χ₂) 1‖ ≤ E * Real.log N := by
    have := norm_LFunction_le_log h12 hN (s := 1) (by simp; positivity) (by simp)
    simpa using this
  have hlam_le : lam ≤ (E * Real.log N) ^ 2 * ‖DirichletCharacter.LFunction χ₂ 1‖ := by
    rw [hlam]
    simp only [Pq, norm_mul]
    calc ‖DirichletCharacter.LFunction χ₁ 1‖ * ‖DirichletCharacter.LFunction χ₂ 1‖ *
          ‖DirichletCharacter.LFunction (χ₁ * χ₂) 1‖
        ≤ (E * Real.log N) * ‖DirichletCharacter.LFunction χ₂ 1‖ * (E * Real.log N) := by
          gcongr
      _ = _ := by ring
  have hNu : 0 < (N : ℝ) ^ (12 * u) := Real.rpow_pos_of_pos hN0 _
  have hneg : (N : ℝ) ^ (-(12 * u)) = 1 / (N : ℝ) ^ (12 * u) := by
    rw [Real.rpow_neg hN0.le, one_div]
  rw [hneg]
  have hlog2 : 0 < Real.log N ^ 2 := by positivity
  have hD : 0 < 8 * Real.exp 1 * (32 * C) * E ^ 2 := by positivity
  have key : u / (8 * (Real.exp 1 * (32 * C) * (N : ℝ) ^ (12 * u))) ≤
      (E * Real.log N) ^ 2 * ‖DirichletCharacter.LFunction χ₂ 1‖ := by
    refine le_trans ?_ (hlam_ge.trans hlam_le)
    apply div_le_div_of_nonneg_left hu0.le (mul_pos (by norm_num) (pow_pos (by linarith) K))
    linarith
  rw [div_le_iff₀ (by positivity)] at key
  rw [div_le_iff₀ hlog2]
  have e : 1 / (8 * Real.exp 1 * (32 * C) * E ^ 2) * u * (1 / (N : ℝ) ^ (12 * u)) =
      u / (8 * (Real.exp 1 * (32 * C) * (N : ℝ) ^ (12 * u))) / E ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  calc u / (8 * (Real.exp 1 * (32 * C) * (N : ℝ) ^ (12 * u)))
      ≤ (E * Real.log N) ^ 2 * ‖DirichletCharacter.LFunction χ₂ 1‖ := by
        rw [div_le_iff₀ (by positivity)]; exact key
    _ = ‖DirichletCharacter.LFunction χ₂ 1‖ * Real.log N ^ 2 * E ^ 2 := by ring
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelSigns -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder
theorem riemannZeta_real_neg {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    (riemannZeta σ).im = 0 ∧ (riemannZeta σ).re < 0 := by
  have hre : 0 < (σ : ℂ).re := by simpa using h0
  have hne : (σ : ℂ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hconj : conj (riemannZeta σ) = riemannZeta σ := by
    rw [← riemannZeta_conj, Complex.conj_ofReal]
  have him : (riemannZeta σ).im = 0 := by
    have := congrArg Complex.im hconj
    rw [Complex.conj_im] at this; linarith
  refine ⟨him, ?_⟩
  rw [ZetaAltFormula hre hne, riemannZeta1]
  have hint : (∫ u in Ioi (1 : ℝ), (Int.fract u : ℝ) * (u : ℂ) ^ (-(σ : ℂ) - 1)) =
      ((∫ u in Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : (0 : ℝ) ≤ u := le_of_lt (lt_trans zero_lt_one hu)
    rw [show (-(σ : ℂ) - 1) = ((-σ - 1 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow hu0]
    push_cast; ring
  have hnn : 0 ≤ ∫ u in Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Int.fract_nonneg u) (Real.rpow_nonneg (le_of_lt (lt_trans zero_lt_one hu)) _)
  rw [hint]
  set I := ∫ u in Ioi (1 : ℝ), Int.fract u * u ^ (-σ - 1)
  have e : (1 + 1 / ((σ : ℂ) - 1) - (σ : ℂ) * (I : ℂ)) = ((1 + 1 / (σ - 1) - σ * I : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.ofReal_re]
  have hσ1 : σ - 1 < 0 := by linarith
  have : 1 + 1 / (σ - 1) = σ / (σ - 1) := by
    have : σ - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [this]
  have : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 hσ1
  nlinarith
lemma LFunction_real_axis_im {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (h2 : χ ^ 2 = 1) (σ : ℝ) : (DirichletCharacter.LFunction χ σ).im = 0 := by
  have := LFunction_conj hχ h2 (σ : ℂ)
  rw [Complex.conj_ofReal] at this
  have := congrArg Complex.im this
  rw [Complex.conj_im] at this; linarith
theorem LFunction_nonneg_of_no_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (h2 : χ ^ 2 = 1) {σ₀ : ℝ} (hσ₀ : σ₀ < 1)
    (hnz : ∀ σ : ℝ, σ₀ ≤ σ → σ < 1 → DirichletCharacter.LFunction χ σ ≠ 0) :
    0 ≤ DirichletCharacter.LFunction χ σ₀ := by
  set f : ℝ → ℝ := fun σ ↦ (DirichletCharacter.LFunction χ σ).re
  have hf : Continuous f :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
      Complex.continuous_ofReal)
  have hreal : ∀ σ : ℝ, DirichletCharacter.LFunction χ σ = (f σ : ℂ) := fun σ ↦ by
    apply Complex.ext <;> simp [f, LFunction_real_axis_im hχ h2 σ]
  have hnz' : ∀ σ : ℝ, σ₀ ≤ σ → f σ ≠ 0 := by
    intro σ hσ h
    have hz : DirichletCharacter.LFunction χ σ = 0 := by rw [hreal σ, h]; simp
    rcases lt_or_ge σ 1 with hl | hl
    · exact hnz σ hσ hl hz
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simpa using hl) hz
  have h2pos : 0 ≤ f 2 := by
    have := LFunction_real_nonneg h2 (show (1 : ℝ) < 2 by norm_num)
    have : 0 ≤ (DirichletCharacter.LFunction χ (2 : ℝ)).re := (Complex.nonneg_iff.mp this).1
    simpa [f] using this
  have hf0 : 0 ≤ f σ₀ := by
    by_contra hneg
    push Not at hneg
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (show σ₀ ≤ 2 by linarith) hf.continuousOn
      ⟨hneg.le, h2pos⟩
    exact hnz' c hc.1 hc0
  rw [hreal σ₀]
  exact Complex.zero_le_real.mpr hf0
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.SiegelLift -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Finset
noncomputable def chi8 : DirichletCharacter ℂ 8 := ZMod.χ₈.ringHomComp (Int.castRingHom ℂ)
lemma chi8_sq : chi8 ^ 2 = 1 := ((ZMod.isQuadratic_χ₈).comp _).sq_eq_one
lemma chi8_ne_one : chi8 ≠ 1 := by
  have u3 : IsUnit ((3 : ℕ) : ZMod 8) := by decide
  have e1 : chi8 (3 : ℕ) = -1 := by
    show (ZMod.χ₈ (3 : ℕ) : ℂ) = -1
    rw [ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
  intro h
  rw [h, MulChar.one_apply u3] at e1
  norm_num at e1
variable {d M : ℕ}
lemma lift_sq [NeZero M] (h : d ∣ M) {ψ : DirichletCharacter ℂ d} (h2 : ψ ^ 2 = 1) :
    (DirichletCharacter.changeLevel h ψ) ^ 2 = 1 := by
  rw [← map_pow, h2, map_one]
lemma lift_ne_one [NeZero M] (h : d ∣ M) {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1) :
    DirichletCharacter.changeLevel h ψ ≠ 1 := fun e ↦
  hψ ((DirichletCharacter.changeLevel_eq_one_iff h).mp e)
noncomputable def Efac (ψ : DirichletCharacter ℂ d) (M : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ M.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s))
lemma L_lift [NeZero d] [NeZero M] (h : d ∣ M) {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1)
    (s : ℂ) : DirichletCharacter.LFunction (DirichletCharacter.changeLevel h ψ) s =
      DirichletCharacter.LFunction ψ s * Efac ψ M s :=
  DirichletCharacter.LFunction_changeLevel h ψ (Or.inl hψ)
lemma factor_one (ψ : DirichletCharacter ℂ d) (p : ℕ) :
    (1 - ψ p * (p : ℂ) ^ (-(1 : ℂ))) = 1 - ψ p / p := by
  rw [Complex.cpow_neg_one, div_eq_mul_inv]
lemma norm_factor_le (ψ : DirichletCharacter ℂ d) {p : ℕ} (hp : p.Prime) :
    ‖1 - ψ p / (p : ℂ)‖ ≤ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  calc ‖1 - ψ p / (p : ℂ)‖ ≤ 1 + ‖ψ p / (p : ℂ)‖ := by
        have := norm_sub_le (1 : ℂ) (ψ p / p); rwa [norm_one] at this
    _ ≤ 2 := by
        rw [norm_div, Complex.norm_natCast]
        have := ψ.norm_le_one p
        have : ‖ψ p‖ / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
lemma norm_factor_ge (ψ : DirichletCharacter ℂ d) {p : ℕ} (hp : p.Prime) :
    1 - 1 / (p : ℝ) ≤ ‖1 - ψ p / (p : ℂ)‖ := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have := norm_sub_norm_le (1 : ℂ) (ψ p / p)
  rw [norm_one, norm_div, Complex.norm_natCast] at this
  have h1 : ‖ψ p‖ / p ≤ 1 / p := div_le_div_of_nonneg_right (ψ.norm_le_one p) (by linarith)
  linarith
lemma prod_one_sub_inv_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    1 / ((S.card : ℝ) + 1) ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : 2 ≤ a := hS a (mem_insert_self a s)
    have hs : ∀ p ∈ s, 2 ≤ p := fun p hp ↦ hS p (mem_insert_of_mem hp)
    have hna : a ∉ s := fun h ↦ lt_irrefl a (hlt a h)
    rw [prod_insert hna, card_insert_of_notMem hna]
    have ih := ih hs
    have hsub : s ⊆ Ico 2 a := fun x hx ↦ mem_Ico.mpr ⟨hs x hx, hlt x hx⟩
    have hcard : s.card ≤ a - 2 := by
      have := card_le_card hsub; simpa using this
    have hk : (s.card : ℝ) + 2 ≤ a := by
      have : s.card + 2 ≤ a := by omega
      exact_mod_cast this
    have ha0 : (0 : ℝ) < a := by linarith
    have hfac : 0 ≤ 1 - 1 / (a : ℝ) := by
      rw [sub_nonneg, div_le_one ha0]; linarith
    push_cast
    calc 1 / ((s.card : ℝ) + 1 + 1) ≤ (1 - 1 / (a : ℝ)) * (1 / ((s.card : ℝ) + 1)) := by
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
      _ ≤ (1 - 1 / (a : ℝ)) * ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left ih hfac
lemma card_primeFactors_le_log (M : ℕ) [NeZero M] :
    (M.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log M := by
  have h1 : 2 ^ M.primeFactors.card ≤ ∏ p ∈ M.primeFactors, p :=
    pow_card_le_prod _ _ _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ M.primeFactors, p ≤ M :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) (Nat.prod_primeFactors_dvd M)
  have h3 : ((2 : ℝ) ^ M.primeFactors.card) ≤ M := by exact_mod_cast h1.trans h2
  have := Real.log_le_log (by positivity) h3
  rwa [Real.log_pow] at this
lemma norm_Efac_one_le {N A : ℕ} [NeZero N] [NeZero A] (χ : DirichletCharacter ℂ N) :
    ‖Efac χ (A * N) 1‖ ≤ 2 ^ (A + 1) := by
  classical
  unfold Efac
  rw [norm_prod]
  simp_rw [factor_one]
  rw [← prod_filter_mul_prod_filter_not (A * N).primeFactors (fun p ↦ p ∣ N)]
  have h1 : ∏ p ∈ (A * N).primeFactors with p ∣ N, ‖1 - χ p / (p : ℂ)‖ = 1 := by
    refine prod_eq_one fun p hp ↦ ?_
    rw [mem_filter] at hp
    have hnu : ¬ IsUnit ((p : ℕ) : ZMod N) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      have hp' := Nat.prime_of_mem_primeFactors hp.1
      exact hp'.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hc hp.2)
    rw [χ.map_nonunit hnu, zero_div, sub_zero, norm_one]
  rw [h1, one_mul]
  have hsub : (A * N).primeFactors.filter (fun p ↦ ¬ p ∣ N) ⊆ range (A + 1) := by
    intro p hp
    rw [mem_filter] at hp
    have hp' := Nat.prime_of_mem_primeFactors hp.1
    have hdvd := Nat.dvd_of_mem_primeFactors hp.1
    have hA : p ∣ A := ((Nat.Prime.dvd_mul hp').mp hdvd).resolve_right hp.2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne A)) hA))
  calc ∏ p ∈ (A * N).primeFactors with ¬ p ∣ N, ‖1 - χ p / (p : ℂ)‖
      ≤ ∏ _p ∈ (A * N).primeFactors.filter (fun p ↦ ¬ p ∣ N), (2 : ℝ) :=
        Finset.prod_le_prod (fun _ _ ↦ norm_nonneg _)
          (fun p hp ↦ norm_factor_le χ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
    _ = 2 ^ ((A * N).primeFactors.filter (fun p ↦ ¬ p ∣ N)).card := by rw [prod_const]
    _ ≤ 2 ^ (A + 1) := by
        have := card_le_card hsub
        rw [card_range] at this
        exact pow_le_pow_right₀ (by norm_num) this
lemma norm_Efac_one_ge (ψ : DirichletCharacter ℂ d) (M : ℕ) :
    1 / ((M.primeFactors.card : ℝ) + 1) ≤ ‖Efac ψ M 1‖ := by
  unfold Efac
  rw [norm_prod]
  simp_rw [factor_one]
  calc 1 / ((M.primeFactors.card : ℝ) + 1) ≤ ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) :=
        prod_one_sub_inv_ge _ fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ ∏ p ∈ M.primeFactors, ‖1 - ψ p / (p : ℂ)‖ := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦
          norm_factor_ge ψ (Nat.prime_of_mem_primeFactors hp))
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.Siegel -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter
open scoped ComplexOrder
lemma rpow_neg_mul {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * b) ^ (-x) = a ^ (-x) * b ^ (-x) := Real.mul_rpow ha hb
theorem siegel_core {N₁ : ℕ} [NeZero N₁] (ψ : DirichletCharacter ℂ N₁) (hψ : ψ ≠ 1)
    {β : ℝ} (hβ : 7 / 8 ≤ β) (hβ1 : β < 1)
    (hF : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → χ ^ 2 = 1 →
      ∀ (h₁ : N₁ ∣ (8 * N₁) * N) (h₂ : N ∣ (8 * N₁) * N),
        DirichletCharacter.changeLevel h₁ ψ * DirichletCharacter.changeLevel h₂ χ ≠ 1 →
        (Fq (DirichletCharacter.changeLevel h₁ ψ) (DirichletCharacter.changeLevel h₂ χ) β).re ≤ 0)
    (hψ2 : ψ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) (hεβ : 12 * (1 - β) ≤ ε / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → χ ^ 2 = 1 →
      c * (N : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖ := by
  obtain ⟨c₀, hc₀, hpair⟩ := siegel_pair_le
  set A : ℕ := 8 * N₁ with hA
  have hA8 : 8 ≤ A := by have := Nat.pos_of_ne_zero (NeZero.ne N₁); omega
  haveI : NeZero A := ⟨by omega⟩
  set D : ℝ := 2 ^ (A + 1) with hD
  have hDpos : 0 < D := by positivity
  have hLψ : 0 < ‖DirichletCharacter.LFunction ψ 1‖ :=
    norm_pos_iff.mpr (DirichletCharacter.LFunction_apply_one_ne_zero hψ)
  set κ := min (c₀ * (1 - β) * (ε ^ 2 / 16)) (‖DirichletCharacter.LFunction ψ 1‖ * (ε / 6))
    with hκ
  have h1β : 0 < 1 - β := by linarith
  have hκpos : 0 < κ := lt_min (by positivity) (by positivity)
  have hApos : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  refine ⟨κ * (A : ℝ) ^ (-ε) / D, by positivity, fun N _ χ hχ hχ2 ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set M : ℕ := A * N with hM
  haveI : NeZero M := ⟨Nat.mul_ne_zero (NeZero.ne A) (NeZero.ne N)⟩
  have hM8 : 8 ≤ M := le_trans hA8 (Nat.le_mul_of_pos_right A (Nat.pos_of_ne_zero (NeZero.ne N)))
  have hMr : (M : ℝ) = A * N := by rw [hM]; push_cast; ring
  have hM0 : (0 : ℝ) < M := by rw [hMr]; positivity
  have hM1 : (1 : ℝ) ≤ M := by
    have : (8 : ℝ) ≤ M := by exact_mod_cast hM8
    linarith
  have h₁ : N₁ ∣ A * N := Dvd.dvd.mul_right (Dvd.intro_left 8 rfl) N
  have h₂ : N ∣ A * N := Dvd.intro_left A rfl
  set ψ' := DirichletCharacter.changeLevel h₁ ψ
  set χ' := DirichletCharacter.changeLevel h₂ χ
  have hχlift : ‖DirichletCharacter.LFunction χ' 1‖ ≤ ‖DirichletCharacter.LFunction χ 1‖ * D := by
    rw [L_lift h₂ hχ, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_Efac_one_le χ) (norm_nonneg _)
  have hMpow : (M : ℝ) ^ (-ε) = (A : ℝ) ^ (-ε) * (N : ℝ) ^ (-ε) := by
    rw [hMr, rpow_neg_mul hApos.le hN0.le]
  have hlogM : 0 < Real.log M := Real.log_pos (by
    have : (8 : ℝ) ≤ M := by exact_mod_cast hM8
    linarith)
  suffices hmain : κ * (M : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ' 1‖ by
    rw [hMpow] at hmain
    have := hmain.trans hχlift
    rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
    linarith
  by_cases h12 : ψ' * χ' ≠ 1
  ·
    have hb := hpair M hM8 ψ' χ' (lift_ne_one h₁ hψ) (lift_ne_one h₂ hχ) h12 (lift_sq h₁ hψ2)
      (lift_sq h₂ hχ2) β hβ hβ1 (hF N χ hχ hχ2 h₁ h₂ h12)
    have hp1 : (M : ℝ) ^ (-(ε / 2)) ≤ (M : ℝ) ^ (-(12 * (1 - β))) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hlog : Real.log M ≤ (M : ℝ) ^ (ε / 4) / (ε / 4) :=
      Real.log_le_rpow_div hM0.le (by positivity)
    have hlog2 : Real.log M ^ 2 ≤ (16 / ε ^ 2) * (M : ℝ) ^ (ε / 2) := by
      have h0 : 0 ≤ Real.log M := hlogM.le
      calc Real.log M ^ 2 ≤ ((M : ℝ) ^ (ε / 4) / (ε / 4)) ^ 2 := pow_le_pow_left₀ h0 hlog 2
        _ = (16 / ε ^ 2) * (M : ℝ) ^ (ε / 2) := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hM0.le]
            field_simp
            ring_nf
    have hhalf : (M : ℝ) ^ (-ε) * (M : ℝ) ^ (ε / 2) = (M : ℝ) ^ (-(ε / 2)) := by
      rw [← Real.rpow_add hM0]; congr 1; ring
    have hMeps : 0 < (M : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hM0 _
    have key : (ε ^ 2 / 16) * (M : ℝ) ^ (-ε) * Real.log M ^ 2 ≤ (M : ℝ) ^ (-(12 * (1 - β))) := by
      calc (ε ^ 2 / 16) * (M : ℝ) ^ (-ε) * Real.log M ^ 2
          ≤ (ε ^ 2 / 16) * (M : ℝ) ^ (-ε) * ((16 / ε ^ 2) * (M : ℝ) ^ (ε / 2)) := by gcongr
        _ = (M : ℝ) ^ (-ε) * (M : ℝ) ^ (ε / 2) := by field_simp
        _ = (M : ℝ) ^ (-(ε / 2)) := hhalf
        _ ≤ _ := hp1
    have hl2 : 0 < Real.log M ^ 2 := by positivity
    calc κ * (M : ℝ) ^ (-ε) ≤ c₀ * (1 - β) * (ε ^ 2 / 16) * (M : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hMeps.le
      _ = c₀ * (1 - β) * ((ε ^ 2 / 16) * (M : ℝ) ^ (-ε) * Real.log M ^ 2) / Real.log M ^ 2 := by
          field_simp
      _ ≤ c₀ * (1 - β) * (M : ℝ) ^ (-(12 * (1 - β))) / Real.log M ^ 2 := by gcongr
      _ ≤ _ := hb
  · push Not at h12
    have hψ'2 := lift_sq h₁ hψ2
    have hinv : ψ'⁻¹ = ψ' := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hψ'2)
    have hχψ : χ' = ψ' := by rw [eq_inv_of_mul_eq_one_right h12, hinv]
    rw [hχψ, L_lift h₁ hψ, norm_mul]
    have hE := norm_Efac_one_ge ψ M
    have hω := card_primeFactors_le_log M
    have hlog2 := Real.log_two_gt_d9
    have hlog8 : 2 ≤ Real.log M := one_le_log_half hM8
    have hω3 : (M.primeFactors.card : ℝ) + 1 ≤ 3 * Real.log M := by
      have : (M.primeFactors.card : ℝ) ≤ Real.log M / Real.log 2 := by
        rw [le_div_iff₀ (by linarith)]; exact hω
      have : Real.log M / Real.log 2 ≤ 2 * Real.log M := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    have hlog : Real.log M ≤ (M : ℝ) ^ (ε / 2) / (ε / 2) :=
      Real.log_le_rpow_div hM0.le (by positivity)
    have hω6 : (M.primeFactors.card : ℝ) + 1 ≤ (6 / ε) * (M : ℝ) ^ (ε / 2) := by
      have : 3 * Real.log M ≤ 3 * ((M : ℝ) ^ (ε / 2) / (ε / 2)) := by linarith
      calc _ ≤ 3 * Real.log M := hω3
        _ ≤ 3 * ((M : ℝ) ^ (ε / 2) / (ε / 2)) := this
        _ = (6 / ε) * (M : ℝ) ^ (ε / 2) := by field_simp; ring
    have hMh : 0 < (M : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hM0 _
    have hpe : (M : ℝ) ^ (-ε) ≤ (M : ℝ) ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
    have hMm : (M : ℝ) ^ (-(ε / 2)) = 1 / (M : ℝ) ^ (ε / 2) := by
      rw [Real.rpow_neg hM0.le, one_div]
    have hEge : (ε / 6) * (M : ℝ) ^ (-(ε / 2)) ≤ ‖Efac ψ M 1‖ := by
      refine le_trans ?_ hE
      rw [hMm, le_div_iff₀ (by positivity)]
      calc ε / 6 * (1 / (M : ℝ) ^ (ε / 2)) * ((M.primeFactors.card : ℝ) + 1)
          ≤ ε / 6 * (1 / (M : ℝ) ^ (ε / 2)) * ((6 / ε) * (M : ℝ) ^ (ε / 2)) := by gcongr
        _ = 1 := by field_simp
    calc κ * (M : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction ψ 1‖ * (ε / 6) * (M : ℝ) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hM0.le _)
      _ ≤ ‖DirichletCharacter.LFunction ψ 1‖ * (ε / 6) * (M : ℝ) ^ (-(ε / 2)) := by gcongr
      _ = ‖DirichletCharacter.LFunction ψ 1‖ * ((ε / 6) * (M : ℝ) ^ (-(ε / 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hEge (norm_nonneg _)
lemma Fq_re_nonpos {N : ℕ} [NeZero N] {χ₁ χ₂ : DirichletCharacter ℂ N} {β : ℝ} (h0 : 0 < β)
    (h1 : β < 1) (a : 0 ≤ DirichletCharacter.LFunction χ₁ β)
    (b : 0 ≤ DirichletCharacter.LFunction χ₂ β)
    (c : 0 ≤ DirichletCharacter.LFunction (χ₁ * χ₂) β) : (Fq χ₁ χ₂ β).re ≤ 0 := by
  obtain ⟨hzi, hzr⟩ := riemannZeta_real_neg h0 h1
  have hP : 0 ≤ DirichletCharacter.LFunction χ₁ β * DirichletCharacter.LFunction χ₂ β *
      DirichletCharacter.LFunction (χ₁ * χ₂) β := mul_nonneg (mul_nonneg a b) c
  obtain ⟨hPr, hPi⟩ := Complex.nonneg_iff.mp hP
  have e : Fq χ₁ χ₂ β = riemannZeta β * (DirichletCharacter.LFunction χ₁ β *
      DirichletCharacter.LFunction χ₂ β * DirichletCharacter.LFunction (χ₁ * χ₂) β) := by
    simp only [Fq]; ring
  rw [e, Complex.mul_re, hzi, ← hPi]
  nlinarith
theorem siegel : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N), χ ≠ 1 → χ ^ 2 = 1 →
      c * (N : ℝ) ^ (-ε) ≤ ‖DirichletCharacter.LFunction χ 1‖ := by
  intro ε hε
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  set δ := ε' / 24 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ8 : δ ≤ 1 / 8 := by rw [hδ]; linarith
  have hεβ : 12 * (1 - (1 - δ)) ≤ ε' / 2 := by rw [hδ]; linarith
  suffices h : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      χ ^ 2 = 1 → c * (N : ℝ) ^ (-ε') ≤ ‖DirichletCharacter.LFunction χ 1‖ by
    obtain ⟨c, hc, h⟩ := h
    refine ⟨c, hc, fun N _ χ hχ hχ2 ↦ le_trans ?_ (h N χ hχ hχ2)⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left ε 1])) hc.le
  by_cases hA : ∃ (N₁ : ℕ) (_ : NeZero N₁) (ψ : DirichletCharacter ℂ N₁), ψ ≠ 1 ∧ ψ ^ 2 = 1 ∧
      ∃ β : ℝ, 1 - δ ≤ β ∧ β < 1 ∧ DirichletCharacter.LFunction ψ β = 0
  · obtain ⟨N₁, _, ψ, hψ, hψ2, β, hβ, hβ1, hz⟩ := hA
    have hεβ' : 12 * (1 - β) ≤ ε' / 2 := by linarith
    refine siegel_core ψ hψ (by linarith) hβ1 ?_ hψ2 hε'0 hεβ'
    intro N _ χ hχ hχ2 h₁ h₂ _
    haveI : NeZero ((8 * N₁) * N) := ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num)
      (NeZero.ne N₁)) (NeZero.ne N)⟩
    have : DirichletCharacter.LFunction (DirichletCharacter.changeLevel h₁ ψ) β = 0 := by
      rw [L_lift h₁ hψ, hz, zero_mul]
    simp [Fq, this]
  · push Not at hA
    refine siegel_core chi8 chi8_ne_one (β := 1 - δ) (by linarith) (by linarith) ?_ chi8_sq
      hε'0 hεβ
    intro N _ χ hχ hχ2 h₁ h₂ h12
    haveI : NeZero ((8 * 8) * N) := ⟨Nat.mul_ne_zero (by norm_num) (NeZero.ne N)⟩
    have hnz : ∀ φ : DirichletCharacter ℂ ((8 * 8) * N), φ ≠ 1 → φ ^ 2 = 1 →
        0 ≤ DirichletCharacter.LFunction φ ((1 - δ : ℝ)) := by
      intro φ hφ hφ2
      exact LFunction_nonneg_of_no_zero hφ hφ2 (by linarith) fun σ hσ hσ1 ↦
        hA ((8 * 8) * N) inferInstance φ hφ hφ2 σ hσ hσ1
    have s1 := lift_sq h₁ chi8_sq
    have s2 := lift_sq h₂ hχ2
    refine Fq_re_nonpos (by linarith) (by linarith) (hnz _ (lift_ne_one h₁ chi8_ne_one) s1)
      (hnz _ (lift_ne_one h₂ hχ) s2) (hnz _ h12 (by rw [mul_pow, s1, s2, one_mul]))
theorem siegel_zero : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) [NeZero N], 8 ≤ N →
    ∀ (χ : DirichletCharacter ℂ N), χ ≠ 1 → χ ^ 2 = 1 → ∀ β : ℝ, β ≤ 1 →
      DirichletCharacter.LFunction χ β = 0 → β ≤ 1 - c * (N : ℝ) ^ (-ε) := by
  intro ε hε
  obtain ⟨c₁, hc₁, hs⟩ := siegel (ε / 2) (by positivity)
  set E := Real.exp 1 * Real.exp 1
  have hE : 0 < E := by positivity
  refine ⟨min (c₁ * (ε / 4) ^ 2 / (5 * E)) ε, lt_min (by positivity) hε,
    fun N _ hN χ hχ hχ2 β hβ1 hz ↦ ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hl2 : 2 ≤ Real.log N := one_le_log_half hN
  have hNe : 0 < (N : ℝ) ^ (-ε) := Real.rpow_pos_of_pos hN0 _
  have hNe1 : (N : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  by_cases hfar : β < 1 - 1 / Real.log N
  ·
    have hlog : Real.log N ≤ (N : ℝ) ^ ε / ε := Real.log_le_rpow_div hN0.le hε
    have hlp : 0 < Real.log N := by linarith
    have hNε : (N : ℝ) ^ (-ε) * (N : ℝ) ^ ε = 1 := by
      rw [← Real.rpow_add hN0]; simp
    have h1 : min (c₁ * (ε / 4) ^ 2 / (5 * E)) ε * (N : ℝ) ^ (-ε) ≤ 1 / Real.log N := by
      rw [le_div_iff₀ hlp]
      calc min (c₁ * (ε / 4) ^ 2 / (5 * E)) ε * (N : ℝ) ^ (-ε) * Real.log N
          ≤ ε * (N : ℝ) ^ (-ε) * ((N : ℝ) ^ ε / ε) := by
            gcongr
            exact min_le_right _ _
        _ = 1 := by field_simp; linarith [hNε]
    linarith
  · push Not at hfar
    have hb := norm_LFunction_one_le_of_zero hχ hN hfar hβ1 hz
    have hL := hs N χ hχ hχ2
    have hlog : Real.log N ≤ (N : ℝ) ^ (ε / 4) / (ε / 4) :=
      Real.log_le_rpow_div hN0.le (by positivity)
    have hlp : 0 ≤ Real.log N := by linarith
    have hlog2 : Real.log N ^ 2 ≤ (N : ℝ) ^ (ε / 2) / (ε / 4) ^ 2 := by
      calc Real.log N ^ 2 ≤ ((N : ℝ) ^ (ε / 4) / (ε / 4)) ^ 2 := pow_le_pow_left₀ hlp hlog 2
        _ = (N : ℝ) ^ (ε / 2) / (ε / 4) ^ 2 := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 2; push_cast; ring
    have hNh : 0 < (N : ℝ) ^ (ε / 2) := Real.rpow_pos_of_pos hN0 _
    have hsplit : (N : ℝ) ^ (-(ε / 2)) = (N : ℝ) ^ (-ε) * (N : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add hN0]; congr 1; ring
    have h1β : 0 ≤ 1 - β := by linarith
    have key : c₁ * (N : ℝ) ^ (-(ε / 2)) ≤ 5 * E * ((N : ℝ) ^ (ε / 2) / (ε / 4) ^ 2) * (1 - β) := by
      calc c₁ * (N : ℝ) ^ (-(ε / 2)) ≤ ‖DirichletCharacter.LFunction χ 1‖ := hL
        _ ≤ 5 * E * Real.log N ^ 2 * (1 - β) := hb
        _ ≤ _ := by gcongr
    rw [hsplit] at key
    have : c₁ * (ε / 4) ^ 2 / (5 * E) * (N : ℝ) ^ (-ε) ≤ 1 - β := by
      have hε4 : 0 < (ε / 4) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have e : c₁ * ((N : ℝ) ^ (-ε) * (N : ℝ) ^ (ε / 2)) * (ε / 4) ^ 2 ≤
          5 * E * (N : ℝ) ^ (ε / 2) * (1 - β) := by
        have := mul_le_mul_of_nonneg_right key hε4.le
        calc _ ≤ 5 * E * ((N : ℝ) ^ (ε / 2) / (ε / 4) ^ 2) * (1 - β) * (ε / 4) ^ 2 := this
          _ = _ := by field_simp
      nlinarith
    have hm : min (c₁ * (ε / 4) ^ 2 / (5 * E)) ε * (N : ℝ) ^ (-ε) ≤
        c₁ * (ε / 4) ^ 2 / (5 * E) * (N : ℝ) ^ (-ε) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hNe.le
    linarith
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.DirichletZF.LogDerivStrip -/
section
namespace LeanLab.PNTPort.DirichletZF
open Complex Set Filter Metric
variable {N : ℕ} [NeZero N]
noncomputable def zset {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) : Finset ℂ :=
  (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) (fShift_finite_zeros hχ t)).toFinset
lemma mem_zset {χ : DirichletCharacter ℂ N} {hχ : χ ≠ 1} {t : ℝ} {ρ : ℂ} :
    ρ ∈ zset hχ t ↔ ‖ρ‖ ≤ 3 / 4 ∧ fShift χ t ρ = 0 := by
  unfold zset; rw [Set.Finite.mem_toFinset]; rfl
noncomputable def gNorm (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ → ℂ :=
  fun z ↦ fShift χ t z / fShift χ t 0
lemma gNorm_setup {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    AnalyticOnNhd ℂ (gNorm χ t) (closedBall (0 : ℂ) 1) ∧ gNorm χ t 0 = 1 ∧
    (∀ R, SetOfZeros R (gNorm χ t) = SetOfZeros R (fShift χ t)) ∧
    (∀ w : ℂ, ‖w‖ ≤ 5 / 6 → ‖gNorm χ t w‖ ≤ Bt N t) := by
  set f := fShift χ t with hf
  have f0 : f 0 ≠ 0 := fShift_zero_ne χ t
  refine ⟨fun z _ ↦ (fShift_analyticAt hχ t z).div_const, by simp [gNorm, ← hf, f0], ?_, ?_⟩
  · intro R; ext ρ; simp [SetOfZeros, gNorm, ← hf, f0]
  · intro w hw
    have h1 := norm_LFunction_disc hχ t hw
    have h2 := norm_LFunction_ge χ t
    have hf0 : ‖f 0‖ = ‖DirichletCharacter.LFunction χ ((3 : ℂ) / 2 + I * t)‖ := by
      simp [hf, fShift]
    have hpos : 0 < ‖f 0‖ := norm_pos_iff.mpr f0
    simp only [gNorm, ← hf]
    rw [norm_div, div_le_iff₀ hpos]
    have hZ := Z_pos
    have : 1 ≤ Z * ‖f 0‖ := by
      rw [hf0]; rw [div_le_iff₀ hZ] at h2; linarith
    unfold Bt
    have hb : 0 ≤ 2 * (N : ℝ) * (|t| + 3) := by positivity
    calc ‖f w‖ ≤ 2 * N * (|t| + 3) := h1
      _ ≤ 2 * N * (|t| + 3) * (Z * ‖f 0‖) := le_mul_of_one_le_right hb this
      _ = 2 * N * (|t| + 3) * Z * ‖f 0‖ := by ring
theorem zero_count_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    (∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℝ)) ≤
      Real.log (Bt N t) / Real.log (10 / 9) := by
  obtain ⟨gA, g0, hz, gB⟩ := gNorm_setup hχ t
  have gFinite : (SetOfZeros 1 (gNorm χ t)).Finite := by
    rw [hz]; exact fShift_finite_zeros hχ t
  have key := ZerosBound (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (by norm_num : (3 / 4 : ℝ) < 5 / 6) (by norm_num : (5 / 6 : ℝ) < 1) gA g0 gFinite gB
  have hset : (finiteSetOfZeros_mono (by norm_num : (3 / 4 : ℝ) < 1) gFinite).toFinset =
      zset hχ t := by
    unfold zset; simp only [Set.Finite.toFinset_inj]; exact hz _
  have hord : ∀ ρ, analyticOrderNatAt (gNorm χ t) ρ = analyticOrderNatAt (fShift χ t) ρ :=
    fun ρ ↦ analyticOrderNatAt_fun_div_const (fShift_zero_ne χ t) (fShift_analyticAt hχ t ρ)
  rw [hset] at key
  simp only [hord] at key
  have e : (5 / 6 : ℝ) / (3 / 4) = 10 / 9 := by norm_num
  rw [e] at key
  push_cast at key
  calc (∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℝ))
      ≤ 1 / Real.log (10 / 9) * Real.log (Bt N t) := key
    _ = Real.log (Bt N t) / Real.log (10 / 9) := by ring
theorem fShift_logDeriv_le_of_dist {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {z : ℂ}
    (hz : ‖z‖ ≤ 2 / 3) (hfz : fShift χ t z ≠ 0) {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ ∈ zset hχ t, η ≤ ‖z - ρ‖) :
    ‖deriv (fShift χ t) z / fShift χ t z‖ ≤
      K0 * Real.log (Bt N t) + Real.log (Bt N t) / Real.log (10 / 9) / η := by
  have hz' : z ∈ closedBall (0 : ℂ) (2 / 3) \ SetOfZeros (4 / 5) (fShift χ t) :=
    ⟨mem_closedBall_zero_iff.mpr hz, fun h ↦ hfz h.2⟩
  have key := logDeriv_sub_sum_le hχ t hz'
  set S := ∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ) with hS
  have key' : ‖deriv (fShift χ t) z / fShift χ t z - S‖ ≤ K0 * Real.log (Bt N t) := key
  have hSle : ‖S‖ ≤ Real.log (Bt N t) / Real.log (10 / 9) / η := by
    calc ‖S‖ ≤ ∑ ρ ∈ zset hχ t, ‖(analyticOrderNatAt (fShift χ t) ρ : ℂ) / (z - ρ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℝ) / η := by
          apply Finset.sum_le_sum; intro ρ hρ
          rw [norm_div, Complex.norm_natCast]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hη (hd ρ hρ)
      _ = (∑ ρ ∈ zset hχ t, (analyticOrderNatAt (fShift χ t) ρ : ℝ)) / η := by
          rw [Finset.sum_div]
      _ ≤ _ := div_le_div_of_nonneg_right (zero_count_le hχ t) hη.le
  calc ‖deriv (fShift χ t) z / fShift χ t z‖
      = ‖(deriv (fShift χ t) z / fShift χ t z - S) + S‖ := by rw [sub_add_cancel]
    _ ≤ ‖deriv (fShift χ t) z / fShift χ t z - S‖ + ‖S‖ := norm_add_le _ _
    _ ≤ _ := add_le_add key' hSle
theorem logDeriv_le_of_dist {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) {s : ℂ}
    (hs : ‖s - ((3 : ℂ) / 2 + I * t)‖ ≤ 2 / 3) (hLs : DirichletCharacter.LFunction χ s ≠ 0)
    {η : ℝ} (hη : 0 < η)
    (hd : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ‖ρ - ((3 : ℂ) / 2 + I * t)‖ ≤ 3 / 4 →
      η ≤ ‖s - ρ‖) :
    ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
      K0 * Real.log (Bt N t) + Real.log (Bt N t) / Real.log (10 / 9) / η := by
  set c : ℂ := (3 : ℂ) / 2 + I * t with hc
  set z := s - c with hzdef
  have he : z + c = s := by rw [hzdef, sub_add_cancel]
  have hv : fShift χ t z = DirichletCharacter.LFunction χ s := by
    show DirichletCharacter.LFunction χ (z + c) = _
    rw [he]
  have hdv : deriv (fShift χ t) z = deriv (DirichletCharacter.LFunction χ) s := by
    show deriv (fun w ↦ DirichletCharacter.LFunction χ (w + c)) z = _
    rw [deriv_comp_add_const, he]
  have key := fShift_logDeriv_le_of_dist hχ t (z := z) hs (by rw [hv]; exact hLs) hη
    (fun ρ hρ ↦ by
      obtain ⟨h1, h2⟩ := mem_zset.mp hρ
      have h0 : DirichletCharacter.LFunction χ (ρ + c) = 0 := h2
      have := hd (ρ + c) h0 (by rw [add_sub_cancel_right]; exact h1)
      have e : s - (ρ + c) = z - ρ := by rw [hzdef]; ring
      rwa [e] at this)
  rwa [hdv, hv] at key
lemma log_Bt_shift_le (t γ : ℝ) (h : |γ - t| ≤ 3 / 4) :
    Real.log (Bt N γ) ≤ 5 / 4 * Real.log (Bt N t) := by
  have hL := one_le_log_Bt (N := N) t
  have hBt : 0 < Bt N t := lt_trans one_pos (one_lt_Bt t)
  have hle : Bt N γ ≤ 5 / 4 * Bt N t := by
    unfold Bt
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hZ := Z_pos
    have hγ : |γ| ≤ |t| + 3 / 4 := by
      have := abs_sub_abs_le_abs_sub γ t; linarith
    have ht := abs_nonneg t
    have : |γ| + 3 ≤ 5 / 4 * (|t| + 3) := by linarith
    have h2 : 0 ≤ 2 * (N : ℝ) * Z := by positivity
    calc 2 * (N : ℝ) * (|γ| + 3) * Z = (2 * N * Z) * (|γ| + 3) := by ring
      _ ≤ (2 * N * Z) * (5 / 4 * (|t| + 3)) := mul_le_mul_of_nonneg_left this h2
      _ = 5 / 4 * (2 * N * (|t| + 3) * Z) := by ring
  have hpos : 0 < Bt N γ := lt_trans one_pos (one_lt_Bt γ)
  calc Real.log (Bt N γ) ≤ Real.log (5 / 4 * Bt N t) := Real.log_le_log hpos hle
    _ = Real.log (5 / 4) + Real.log (Bt N t) := Real.log_mul (by norm_num) hBt.ne'
    _ ≤ 1 / 4 + Real.log (Bt N t) := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4); linarith
    _ ≤ 5 / 4 * Real.log (Bt N t) := by linarith
theorem logDeriv_strip_le_L {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 5 / 12) (t σ L : ℝ) (hL : Real.log (Bt N t) ≤ L)
    (hzf : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ‖ρ - ((3 : ℂ) / 2 + I * t)‖ ≤ 3 / 4 →
      ρ.re ≤ 1 - c₀ / Real.log (Bt N ρ.im) ∨ 2 * c₀ / 5 / L ≤ ‖((σ : ℂ) + I * t) - ρ‖)
    (hσ1 : 1 - 2 * c₀ / 5 / L ≤ σ) (hσ2 : σ ≤ 2) :
    ‖deriv (DirichletCharacter.LFunction χ) (σ + I * t) /
        DirichletCharacter.LFunction χ (σ + I * t)‖ ≤
      (K0 + 5 / (2 * c₀ * Real.log (10 / 9))) * L ^ 2 := by
  set Lt := Real.log (Bt N t) with hLtdef
  have hLt : 1 ≤ Lt := one_le_log_Bt t
  have hL1 : 1 ≤ L := hLt.trans hL
  have hLpos : 0 < L := by linarith
  set c : ℂ := (3 : ℂ) / 2 + I * t with hc
  set s : ℂ := σ + I * t with hsdef
  have hsc : s - c = ((σ - 3 / 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hsdef, hc]
  have hσ56 : 5 / 6 ≤ σ := by
    have : 2 * c₀ / 5 / L ≤ 1 / 6 := by
      rw [div_le_iff₀ hLpos]; nlinarith
    linarith
  have hs : ‖s - c‖ ≤ 2 / 3 := by
    rw [hsc, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  set η := 2 * c₀ / 5 / L with hη
  have hηpos : 0 < η := by positivity
  have hdist : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ‖ρ - c‖ ≤ 3 / 4 →
      η ≤ ‖s - ρ‖ := by
    intro ρ hρ hρc
    rcases hzf ρ hρ hρc with hβ | hfar
    · have him : |ρ.im - t| ≤ 3 / 4 := by
        have := Complex.abs_im_le_norm (ρ - c)
        have e : (ρ - c).im = ρ.im - t := by simp [hc]
        rw [e] at this; linarith
      have hlog := log_Bt_shift_le (N := N) t ρ.im him
      have hLγ : 0 < Real.log (Bt N ρ.im) := by linarith [one_le_log_Bt (N := N) ρ.im]
      have h1 : 4 * c₀ / 5 / L ≤ c₀ / Real.log (Bt N ρ.im) := by
        rw [div_le_div_iff₀ hLpos hLγ]; nlinarith
      have h2 : 4 * c₀ / 5 / L = 2 * η := by rw [hη]; ring
      have e : (s - ρ).re = σ - ρ.re := by simp [hsdef]
      have := Complex.re_le_norm (s - ρ)
      linarith
    · exact hfar
  have hLs : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro h0
    have := hdist s h0 (hs.trans (by norm_num))
    rw [sub_self, norm_zero] at this; linarith
  have key := logDeriv_le_of_dist hχ t hs hLs hηpos hdist
  have hK0 := K0_pos
  have hl109 : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  have e2 : L / Real.log (10 / 9) / η = 5 / (2 * c₀ * Real.log (10 / 9)) * L ^ 2 := by
    rw [hη]; field_simp
  have hmono : Lt / Real.log (10 / 9) / η ≤ L / Real.log (10 / 9) / η := by
    gcongr
  calc _ ≤ K0 * Lt + Lt / Real.log (10 / 9) / η := key
    _ ≤ K0 * L + L / Real.log (10 / 9) / η := by
        have : K0 * Lt ≤ K0 * L := mul_le_mul_of_nonneg_left hL hK0.le
        linarith
    _ = K0 * L + 5 / (2 * c₀ * Real.log (10 / 9)) * L ^ 2 := by rw [e2]
    _ ≤ K0 * L ^ 2 + 5 / (2 * c₀ * Real.log (10 / 9)) * L ^ 2 := by
        have : K0 * L ≤ K0 * L ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hK0.le
        linarith
    _ = _ := by ring
lemma log_Bt_mono_strip {t T : ℝ} (h : |t| ≤ |T|) : Real.log (Bt N t) ≤ Real.log (Bt N T) := by
  apply Real.log_le_log (lt_trans one_pos (one_lt_Bt t))
  unfold Bt
  have hZ := Z_pos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have : 2 * (N : ℝ) * (|t| + 3) ≤ 2 * N * (|T| + 3) := by nlinarith
  exact mul_le_mul_of_nonneg_right this hZ.le
end LeanLab.PNTPort.DirichletZF
end
/-! ## LeanLab.PNTPort.PsiChi.SmoothedDirichlet -/
section
open Set Function Filter Complex Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
namespace LeanLab.PNTPort.PsiChi
noncomputable abbrev SmoothedIntegrand (a : ℕ → ℂ) (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) :
    ℂ → ℂ :=
  fun s ↦ LSeries a s * mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s
noncomputable def SmoothedSum (a : ℕ → ℂ) (SmoothingF : ℝ → ℝ) (ε : ℝ) (X : ℝ) : ℂ :=
  VerticalIntegral' (SmoothedIntegrand a SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹)
lemma a_zero {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ vonMangoldt n) : a 0 = 0 := by
  have := ha 0
  simp only [ArithmeticFunction.map_zero] at this
  exact norm_le_zero_iff.mp this
lemma LSeries_eq_tsum {a : ℕ → ℂ} (ha0 : a 0 = 0) (s : ℂ) :
    LSeries a s = ∑' n : ℕ, a n / (n : ℂ) ^ s := by
  unfold LSeries
  congr 1; ext n
  rcases n with _ | n
  · simp [ha0]
  · simp [LSeries.term]
lemma summable_norm_div {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ vonMangoldt n) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ σ := by
  have hΛ := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := σ)
    (by simp only [ofReal_re]; linarith)).norm
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hΛ
  rcases n with _ | n
  · simp [a_zero ha]
  · rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      norm_natCast_cpow_of_pos (Nat.succ_pos n)]
    simp only [ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact div_le_div_of_nonneg_right (ha _) (by positivity)
lemma smoothedSum_aux_tsum_integral {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ vonMangoldt n)
    {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, SmoothingF x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), a n / (n : ℂ) ^ (σ + t * I) *
        mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), a n / (n : ℂ) ^ (σ + ↑t * I) *
        mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * (X : ℂ) ^ (σ + t * I) := by
  have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
      mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (σ + ↑a * I) := by
    rw [← continuousOn_univ]
    refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re })
    · refine continuousOn_of_forall_continuousAt ?_
      intro z hz
      exact (Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one hz).continuousAt
    · fun_prop
    · simp only [mapsTo_univ_iff, mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]; linarith
  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero, a_zero ha] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      have hc : Continuous (fun t : ℝ ↦ (σ : ℂ) + (t : ℂ) * I) := by fun_prop
      have hi : (i : ℂ) ≠ 0 := by exact_mod_cast i_eq_zero
      have hx : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr x_neq_zero
      have hnum : Continuous (fun _ : ℝ ↦ a i) :=
        continuous_const
      exact ((hnum.div₀ (hc.const_cpow (Or.inl hi))
        (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hi))).mul cont_mellin_smooth).mul
          (hc.const_cpow (Or.inl hx))
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert summable_norm_div ha σ_gt using 2 with n
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral
theorem smoothedSum_eq {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ vonMangoldt n) {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (X_gt : 3 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    SmoothedSum a SmoothingF ε X = ∑' n, a n * Smooth1 SmoothingF ε (n / X) := by
  dsimp [SmoothedSum, SmoothedIntegrand, VerticalIntegral', VerticalIntegral]
  set σ : ℝ := 1 + (Real.log X)⁻¹
  have log_gt : 1 < Real.log X := logt_gt_one X_gt.le
  have σ_gt : 1 < σ := by
    simp only [σ]
    have : 0 < (Real.log X)⁻¹ := by
      simp only [inv_pos]
      linarith
    linarith
  have σ_le : σ ≤ 2 := by
    simp only [σ]
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t : ℝ), ∑' n, a n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, ∫ (t : ℝ), a n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, a n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π) * (∑' n, a n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, a n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, a n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 SmoothingF ε x)) (σ + ↑t * I) *
        ((n : ℂ) / X) ^ (-(σ + ↑t * I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [LSeries_eq_tsum (a_zero ha)]
    rw [← tsum_mul_right, ← tsum_mul_right]
  · congr
    exact smoothedSum_aux_tsum_integral ha diffSmoothingF SmoothingFpos
      suppSmoothingF mass_one (by linarith) εpos ε_lt_one σ_gt σ_le
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0
    · simp [n_ne_zero, a_zero ha]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this, div_mul_cancel₀]
        · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
      · apply div_nonneg (by linarith : 0 ≤ X); simp
      · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, n_ne_zero, false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
    have hn (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
    have (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
      simp [Complex.log_im, arg_eq_zero_iff, div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ X)]
    have h (n : ℕ) (t : ℝ) : ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1 : ℂ)) ^ (σ + ↑t * I) := by
      rw [cpow_mul] <;> {rw [this n]; simp [Real.pi_pos, Real.pi_nonneg]}
    conv => rhs; lhs; intro n; rhs; rhs; rhs; intro t; rhs; rw [ht t, h n t]; lhs; rw [hn]
  · congr
    ext n
    by_cases n_zero : n = 0
    · simp [n_zero, a_zero ha]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    have := mellinInv_mellin_eq σ (f := fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [mellinInv, VerticalIntegral] at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) (by linarith : 0 < X)
    · apply Smooth1MellinConvergent diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
        SmoothingFpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply SmoothedChebyshevDirichlet_aux_integrable diffSmoothingF SmoothingFpos
        suppSmoothingF mass_one εpos ε_lt_one σ_gt σ_le
    · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact Smooth1ContinuousAt diffSmoothingF SmoothingFpos suppSmoothingF
        εpos (by positivity)
section Chi
variable {N : ℕ} [NeZero N]
lemma norm_chi_vonMangoldt_le (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖(((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) n : ℂ)‖ ≤ vonMangoldt n := by
  simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
lemma LSeries_chi_vonMangoldt_eq (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s =
      -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  congr 2
  refine (Filter.EventuallyEq.deriv_eq ?_).symm
  have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [ho.mem_nhds hs] with z hz
  exact DirichletCharacter.LFunction_eq_LSeries χ hz
noncomputable abbrev SmoothedChiIntegrand (χ : DirichletCharacter ℂ N) (SmoothingF : ℝ → ℝ)
    (ε : ℝ) (X : ℝ) : ℂ → ℂ :=
  fun s ↦ -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s *
    mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s * (X : ℂ) ^ s
theorem smoothedChebyshevChi_eq (χ : DirichletCharacter ℂ N) {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X : ℝ} (X_gt : 3 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) :
    VerticalIntegral' (SmoothedChiIntegrand χ SmoothingF ε X) ((1 : ℝ) + (Real.log X)⁻¹) =
      ∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 SmoothingF ε (n / X) := by
  have h := smoothedSum_eq (norm_chi_vonMangoldt_le χ) diffSmoothingF SmoothingFpos
    suppSmoothingF mass_one X_gt εpos ε_lt_one
  have log_gt : 1 < Real.log X := logt_gt_one X_gt.le
  have hσ : 1 < (1 : ℝ) + (Real.log X)⁻¹ := by
    have : 0 < (Real.log X)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  refine Eq.trans ?_ h
  dsimp [SmoothedSum, VerticalIntegral', VerticalIntegral]
  congr 3; ext t
  simp only [SmoothedChiIntegrand, SmoothedIntegrand]
  rw [LSeries_chi_vonMangoldt_eq χ (by simpa using hσ)]
end Chi
end LeanLab.PNTPort.PsiChi
end
/-! ## LeanLab.PNTPort.PsiChi.Contour -/
section
open Set Function Filter Complex Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
namespace LeanLab.PNTPort.PsiChi
lemma norm_cpow_real {X : ℝ} (hX : 0 < X) (s : ℂ) : ‖(X : ℂ) ^ s‖ = X ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hX s
lemma normSq_line (σ t : ℝ) : ‖(σ : ℂ) + t * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp; ring
lemma inv_normSq_le_t (σ t : ℝ) (ht : t ≠ 0) : (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ ≤ 1 / t ^ 2 := by
  rw [normSq_line, one_div]
  exact inv_anti₀ (by positivity) (by nlinarith)
lemma inv_normSq_le_one_add (σ t : ℝ) (hσ : 1 / 2 ≤ σ) :
    (‖(σ : ℂ) + t * I‖ ^ 2)⁻¹ ≤ 4 * (1 + t ^ 2)⁻¹ := by
  rw [normSq_line]
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have h2 : (1 + t ^ 2) / 4 ≤ σ ^ 2 + t ^ 2 := by nlinarith
  calc (σ ^ 2 + t ^ 2)⁻¹ ≤ ((1 + t ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) h2
    _ = 4 * (1 + t ^ 2)⁻¹ := by field_simp
lemma tail_le {g : ℝ → ℂ} {K T : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hg : ∀ t, T ≤ t → ‖g t‖ ≤ K * t ^ (-2 : ℝ)) :
    ‖∫ t in Ioi T, g t‖ ≤ K / T := by
  have hint : IntegrableOn (fun t : ℝ ↦ K * t ^ (-2 : ℝ)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have h := norm_integral_le_of_norm_le hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ hg t (le_of_lt ht)))
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT] at h
  calc _ ≤ _ := h
    _ = K / T := by
      have : T ^ ((-2 : ℝ) + 1) = T⁻¹ := by
        rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
      rw [this]; field_simp; ring
section Chi
variable {N : ℕ} [NeZero N]
lemma integrand_differentiableAt {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {X ε : ℝ} (hX : 0 < X) (εpos : 0 < ε) (ε_lt_one : ε < 1) {s : ℂ} (hs : 0 < s.re)
    (hL : DirichletCharacter.LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (SmoothedChiIntegrand χ SmoothingF ε X) s := by
  have hLd : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hχ
  have hD : DifferentiableAt ℂ (deriv (DirichletCharacter.LFunction χ)) s :=
    (hLd.analyticAt s).deriv.differentiableAt
  have hM := Smooth1MellinDifferentiable diffSmoothingF suppSmoothingF ⟨εpos, ε_lt_one⟩
    SmoothingFpos mass_one hs
  have hXs : DifferentiableAt ℂ (fun s : ℂ ↦ (X : ℂ) ^ s) s :=
    DifferentiableAt.const_cpow differentiableAt_id (Or.inl (by exact_mod_cast hX.ne'))
  exact ((hD.neg.div (hLd s) hL).mul hM).mul hXs
lemma integrand_norm_le (χ : DirichletCharacter ℂ N) {SmoothingF : ℝ → ℝ} {ε X : ℝ}
    (hX : 0 < X) {s : ℂ} {C : ℝ}
    (hC : ‖mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹) {B : ℝ}
    (hB : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤ B) :
    ‖SmoothedChiIntegrand χ SmoothingF ε X s‖ ≤ B * (C * (ε * ‖s‖ ^ 2)⁻¹) * X ^ s.re := by
  simp only [SmoothedChiIntegrand, norm_mul, neg_div, norm_neg]
  rw [norm_cpow_real hX]
  have h0 : 0 ≤ X ^ s.re := by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  gcongr
lemma rpow_sigma0 {X : ℝ} (hX : 3 < X) : X ^ (1 + (Real.log X)⁻¹) = Real.exp 1 * X := by
  have hX0 : 0 < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  rw [Real.rpow_add hX0, Real.rpow_one, Real.rpow_def_of_pos hX0, mul_inv_cancel₀ hl.ne']
  ring
theorem contour_bound {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      ∀ X ε σ₁ T M₀ M : ℝ, 3 < X → 0 < ε → ε < 1 → 1 / 2 ≤ σ₁ → σ₁ < 1 → 1 ≤ T →
      0 ≤ M₀ → 0 ≤ M →
      (∀ s ∈ Rectangle ((σ₁ : ℂ) - I * T) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + I * T),
        DirichletCharacter.LFunction χ s ≠ 0) →
      (∀ t : ℝ, ‖deriv (DirichletCharacter.LFunction χ) (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I) /
        DirichletCharacter.LFunction χ (((1 + (Real.log X)⁻¹ : ℝ) : ℂ) + t * I)‖ ≤ M₀) →
      (∀ t : ℝ, |t| ≤ T → ‖deriv (DirichletCharacter.LFunction χ) ((σ₁ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ₁ : ℂ) + t * I)‖ ≤ M) →
      (∀ σ : ℝ, σ₁ ≤ σ → σ ≤ 1 + (Real.log X)⁻¹ →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + T * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + T * I)‖ ≤ M ∧
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + (-T) * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + (-T) * I)‖ ≤ M) →
      ‖∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 SmoothingF ε (n / X)‖ ≤
        C / (2 * π * ε) * (2 * Real.exp 1 * M₀ * X / T + 4 * π * M * X ^ σ₁ +
          3 * Real.exp 1 * M * X / T ^ 2) := by
  obtain ⟨C, Cpos, hC⟩ := MellinOfSmooth1b diffSmoothingF suppSmoothingF
  refine ⟨C, Cpos, fun N _ χ hχ X ε σ₁ T M₀ M hX εpos ε1 hσ₁ hσ₁1 hT hM₀0 hM0 hzero hM₀ hleft
    hhor ↦ ?_⟩
  set σ₀ : ℝ := 1 + (Real.log X)⁻¹ with hσ₀
  have hX0 : 0 < X := by linarith
  have log_gt : 1 < Real.log X := logt_gt_one hX.le
  have hσ₀1 : 1 < σ₀ := by
    have : 0 < (Real.log X)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hσ₀2 : σ₀ ≤ 2 := by
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ log_gt
    linarith
  have hXσ₀ : X ^ σ₀ = Real.exp 1 * X := rpow_sigma0 hX
  set f := SmoothedChiIntegrand χ SmoothingF ε X with hf
  have hT0 : 0 < T := by linarith
  have hMel : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
      ‖mellin (fun x ↦ (Smooth1 SmoothingF ε x : ℂ)) s‖ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ :=
    fun s h1 h2 ↦ hC (1 / 2) (by norm_num) s h1 h2 ε εpos ε1
  have re_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).re = σ := by intro σ t; simp
  have im_line : ∀ σ t : ℝ, ((σ : ℂ) + t * I).im = t := by intro σ t; simp
  have hline : ∀ t : ℝ, ‖f ((σ₀ : ℂ) + t * I)‖ ≤
      M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X) := by
    intro t
    have h := integrand_norm_le χ hX0 (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith))
      (hM₀ t)
    rw [re_line, hXσ₀] at h
    calc _ ≤ _ := h
      _ = _ := by rw [mul_inv]; ring
  have hLne : ∀ t : ℝ, DirichletCharacter.LFunction χ ((σ₀ : ℂ) + t * I) ≠ 0 := fun t ↦
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by rw [re_line]; linarith)
  have hcont : Continuous fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    rw [continuous_iff_continuousAt]; intro t
    have hd := integrand_differentiableAt hχ diffSmoothingF SmoothingFpos suppSmoothingF mass_one
      hX0 εpos ε1 (s := (σ₀ : ℂ) + t * I) (by rw [re_line]; linarith) (hLne t)
    exact ContinuousAt.comp (g := f) hd.continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ ↦ (σ₀ : ℂ) + t * I) t)
  have hint : Integrable fun t : ℝ ↦ f ((σ₀ : ℂ) + t * I) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul
      (M₀ * C * ε⁻¹ * 4 * (Real.exp 1 * X))) hcont.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    refine (hline t).trans ?_
    have h4 := inv_normSq_le_one_add σ₀ t (by linarith)
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
        ≤ M₀ * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * (Real.exp 1 * X) := by gcongr
      _ = _ := by ring
  have hσ₁σ₀ : σ₁ ≤ σ₀ := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hholo : HolomorphicOn f (Rectangle ((σ₁ : ℂ) - I * T) ((σ₀ : ℂ) + I * T)) := by
    intro s hs
    have hs' := hs
    simp only [Rectangle, Complex.mem_reProdIm] at hs'
    have hre : σ₁ ≤ s.re := by
      have h1 := hs'.1
      simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero,
        add_re, one_mul, sub_self, add_zero] at h1
      rw [Set.uIcc_of_le hσ₁σ₀] at h1
      exact h1.1
    exact (integrand_differentiableAt hχ diffSmoothingF SmoothingFpos suppSmoothingF mass_one
      hX0 εpos ε1 (by linarith) (hzero s hs)).differentiableWithinAt
  have hrect := HolomorphicOn.vanishesOnRectangle hholo subset_rfl
  simp only [RectangleIntegral, sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul,
    mul_zero, sub_zero, add_re, one_mul, sub_self, add_zero, sub_im, mul_im, add_im, zero_add,
    zero_sub] at hrect
  have hsplit := verticalIntegral_split_three (f := f) (σ := σ₀) (-T) T hint
  have hV : VerticalIntegral f σ₀ =
      I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
        HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I) := by
    rw [hsplit]
    have : VIntegral f σ₀ (-T) T =
        VIntegral f σ₁ (-T) T - HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T := by
      linear_combination hrect
    rw [this]; abel
  set K := M₀ * C * ε⁻¹ * (Real.exp 1 * X) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t : ℝ, 0 < t → ‖f ((σ₀ : ℂ) + t * I)‖ ≤ K * t ^ (-2 : ℝ) ∧
      ‖f ((σ₀ : ℂ) + (-t) * I)‖ ≤ K * t ^ (-2 : ℝ) := by
    intro t ht
    have e : t ^ (-2 : ℝ) = 1 / t ^ 2 := by
      rw [Real.rpow_neg ht.le, one_div]; norm_cast
    have hk : 0 ≤ M₀ * C * ε⁻¹ := by positivity
    have hk2 : 0 ≤ Real.exp 1 * X := by positivity
    constructor
    · refine (hline t).trans ?_
      have := inv_normSq_le_t σ₀ t ht.ne'
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + t * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / t ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    · have h1 := hline (-t)
      push_cast at h1
      refine h1.trans ?_
      have := inv_normSq_le_t σ₀ (-t) (by linarith)
      push_cast at this
      rw [e, hK]
      calc M₀ * C * ε⁻¹ * (‖(σ₀ : ℂ) + -(t : ℂ) * I‖ ^ 2)⁻¹ * (Real.exp 1 * X)
          ≤ M₀ * C * ε⁻¹ * (1 / (-t) ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
  have htail1 : ‖∫ t in Ici T, f (σ₀ + t * I)‖ ≤ K / T := by
    rw [integral_Ici_eq_integral_Ioi]
    exact tail_le hT0 hK0 fun t ht ↦ (hpt t (by linarith)).1
  have htail2 : ‖∫ t in Iic (-T), f (σ₀ + t * I)‖ ≤ K / T := by
    rw [← integral_comp_neg_Ioi]
    refine tail_le hT0 hK0 fun t ht ↦ ?_
    have := (hpt t (by linarith)).2
    push_cast at this ⊢
    exact this
  set KL := M * C * ε⁻¹ * 4 * X ^ σ₁ with hKL
  have hKL0 : 0 ≤ KL := by positivity
  have hleft' : ‖VIntegral f σ₁ (-T) T‖ ≤ KL * π := by
    simp only [VIntegral, norm_smul, Complex.norm_I, one_mul]
    have hb : ∀ᵐ t, t ∈ Ioc (-T) T → ‖f ((σ₁ : ℂ) + t * I)‖ ≤ KL * (1 + t ^ 2)⁻¹ := by
      refine Eventually.of_forall fun t ht ↦ ?_
      have habs : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith) (by rw [re_line]; linarith)) (hleft t habs)
      rw [re_line] at h
      refine h.trans ?_
      have h4 := inv_normSq_le_one_add σ₁ t hσ₁
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      have hXs : 0 ≤ X ^ σ₁ := by positivity
      rw [hKL, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹)) * X ^ σ₁
          = M * C * ε⁻¹ * (‖(σ₁ : ℂ) + t * I‖ ^ 2)⁻¹ * X ^ σ₁ := by ring
        _ ≤ M * C * ε⁻¹ * (4 * (1 + t ^ 2)⁻¹) * X ^ σ₁ := by gcongr
        _ = _ := by ring
    have hii : IntervalIntegrable (fun t : ℝ ↦ KL * (1 + t ^ 2)⁻¹) volume (-T) T :=
      (integrable_inv_one_add_sq.const_mul KL).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith) hb hii).trans ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_univ_inv_one_add_sq,
      ← integral_const_mul]
    exact setIntegral_le_integral (integrable_inv_one_add_sq.const_mul KL)
      (Eventually.of_forall fun t ↦ by positivity)
  set KH := M * C * ε⁻¹ * (T ^ 2)⁻¹ * (Real.exp 1 * X) with hKH
  have hhor' : ∀ y : ℝ, (y = T ∨ y = -T) → ‖HIntegral f σ₁ σ₀ y‖ ≤ KH * (3 / 2) := by
    intro y hy
    simp only [HIntegral]
    have hb : ∀ x ∈ Set.uIoc σ₁ σ₀, ‖f ((x : ℂ) + y * I)‖ ≤ KH := by
      intro x hx
      rw [Set.uIoc_of_le hσ₁σ₀] at hx
      have hM' : ‖deriv (DirichletCharacter.LFunction χ) ((x : ℂ) + y * I) /
          DirichletCharacter.LFunction χ ((x : ℂ) + y * I)‖ ≤ M := by
        rcases hy with rfl | rfl
        · exact (hhor x hx.1.le hx.2).1
        · have := (hhor x hx.1.le hx.2).2
          push_cast; exact this
      have h := integrand_norm_le χ hX0
        (hMel _ (by rw [re_line]; linarith [hx.1]) (by rw [re_line]; linarith [hx.2])) hM'
      rw [re_line] at h
      refine h.trans ?_
      have hy0 : y ≠ 0 := by rcases hy with rfl | rfl <;> [exact hT0.ne'; linarith]
      have h4 := inv_normSq_le_t x y hy0
      have hy2 : y ^ 2 = T ^ 2 := by rcases hy with rfl | rfl <;> ring
      rw [hy2] at h4
      have hXx : X ^ x ≤ Real.exp 1 * X := by
        rw [← hXσ₀]; exact Real.rpow_le_rpow_of_exponent_le hX1 hx.2
      have hk : 0 ≤ M * C * ε⁻¹ := by positivity
      rw [hKH, mul_inv]
      calc M * (C * (ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹)) * X ^ x
          = M * C * ε⁻¹ * (‖(x : ℂ) + y * I‖ ^ 2)⁻¹ * X ^ x := by ring
        _ ≤ M * C * ε⁻¹ * (1 / T ^ 2) * (Real.exp 1 * X) := by gcongr
        _ = _ := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    have hKH0 : 0 ≤ KH := by positivity
    have : |σ₀ - σ₁| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    exact mul_le_mul_of_nonneg_left this hKH0
  have hS := smoothedChebyshevChi_eq χ diffSmoothingF SmoothingFpos suppSmoothingF mass_one hX
    εpos ε1
  rw [← hS]
  simp only [VerticalIntegral']
  rw [norm_smul, hV]
  have hnorm : ‖(1 / (2 * π * I) : ℂ)‖ = 1 / (2 * π) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hnorm]
  have htot : ‖I • (∫ t in Iic (-T), f (σ₀ + t * I)) + VIntegral f σ₁ (-T) T -
      HIntegral f σ₁ σ₀ (-T) + HIntegral f σ₁ σ₀ T + I • ∫ t in Ici T, f (σ₀ + t * I)‖ ≤
      K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ (hhor' T (Or.inl rfl)))
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hhor' (-T) (Or.inr rfl)))
      refine (norm_add_le _ _).trans (add_le_add ?_ hleft')
      rw [norm_smul, Complex.norm_I, one_mul]; exact htail2
    · rw [norm_smul, Complex.norm_I, one_mul]; exact htail1
  have hpi : 0 < 2 * π := by positivity
  calc 1 / (2 * π) * ‖_‖ ≤ 1 / (2 * π) * (K / T + KL * π + KH * (3 / 2) + KH * (3 / 2) + K / T) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by
        rw [hK, hKL, hKH]
        field_simp
        ring
end Chi
end LeanLab.PNTPort.PsiChi
end
/-! ## LeanLab.PNTPort.PsiChi.Assembly -/
section
open Set Function Filter Complex Real MeasureTheory
open ArithmeticFunction (vonMangoldt)
namespace LeanLab.PNTPort.PsiChi
open LeanLab.PNTPort.DirichletZF
lemma norm_term_vonMangoldt_real (σ : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n ↦ (vonMangoldt n : ℂ)) (σ : ℂ) n‖ =
      (LSeries.term (fun n ↦ (vonMangoldt n : ℂ)) (σ : ℂ) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e : ((n : ℂ) ^ (σ : ℂ)) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hn0]; norm_cast
  rw [e, ← Complex.ofReal_div, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))]
theorem logDeriv_right_le : ∃ A : ℝ, 1 ≤ A ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)
    (d t : ℝ), d ∈ Ioo 0 1 →
    ‖deriv (DirichletCharacter.LFunction χ) (((1 + d : ℝ) : ℂ) + t * I) /
      DirichletCharacter.LFunction χ (((1 + d : ℝ) : ℂ) + t * I)‖ ≤ 1 / d + A := by
  obtain ⟨C, hC, h⟩ := ShiftZeroBound
  refine ⟨C, hC, fun N _ χ d t hd ↦ ?_⟩
  set s : ℂ := ((1 + d : ℝ) : ℂ) + t * I with hsdef
  have hsre : s.re = 1 + d := by simp [hsdef]
  have hs : 1 < s.re := by rw [hsre]; linarith [hd.1]
  have hσ : 1 < ((1 + d : ℝ) : ℂ).re := by simp; linarith [hd.1]
  have e := LSeries_chi_vonMangoldt_eq χ hs
  have hn : ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ =
      ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s‖ := by rw [e, neg_div, norm_neg]
  rw [hn]
  have s1 := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).norm
  have s2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ).norm
  have hterm : ∀ n, ‖LSeries.term ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s n‖ ≤
      ‖LSeries.term (fun n ↦ (vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ := by
    intro n
    refine (LSeries.norm_term_le s (g := fun n ↦ (vonMangoldt n : ℂ)) ?_).trans
      (LSeries.norm_term_le_of_re_le_re _ (by rw [hsre]; simp) n)
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
  have hle : ‖LSeries ((fun n : ℕ ↦ (χ n : ℂ)) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s‖ ≤
      ∑' n, ‖LSeries.term (fun n ↦ (vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ :=
    (norm_tsum_le_tsum_norm s1).trans (s1.tsum_le_tsum hterm s2)
  have hre : ∑' n, ‖LSeries.term (fun n ↦ (vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ) n‖ =
      (LSeries (fun n ↦ (vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ)).re := by
    simp only [LSeries]
    rw [Complex.re_tsum (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ)]
    congr 1; ext n; exact norm_term_vonMangoldt_real (1 + d) n
  have hζ : LSeries (fun n ↦ (vonMangoldt n : ℂ)) ((1 + d : ℝ) : ℂ) =
      -deriv riemannZeta (1 + d) / riemannZeta (1 + d) := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσ]; push_cast; ring_nf
  have hz := h d hd
  rw [hre, hζ, neg_div, neg_re] at hle
  linarith
theorem smoothed_psiChi_bound {SmoothingF : ℝ → ℝ}
    (diffSmoothingF : ContDiff ℝ 1 SmoothingF)
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1) (c : ℝ) (hc : 0 < c) :
    ∃ κ K A C : ℝ, 0 < κ ∧ 0 < K ∧ 1 ≤ A ∧ 0 < C ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ X ε T : ℝ,
      3 < X → 0 < ε → ε < 1 → 1 ≤ T →
      (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) ∨ ρ.re ≤ 1 - 2 * κ / Real.log (Bt N T)) →
      ‖∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 SmoothingF ε (n / X)‖ ≤
        C / (2 * π * ε) * (2 * Real.exp 1 * (Real.log X + A) * X / T +
          4 * π * (K * Real.log (Bt N T) ^ 2) * X ^ (1 - κ / Real.log (Bt N T)) +
          3 * Real.exp 1 * (K * Real.log (Bt N T) ^ 2) * X / T ^ 2) := by
  obtain ⟨A, hA, hright⟩ := logDeriv_right_le
  obtain ⟨C, hCpos, hcont⟩ := contour_bound diffSmoothingF SmoothingFpos suppSmoothingF mass_one
  set c₀ := min c (5 / 12) with hc₀
  have hc₀pos : 0 < c₀ := lt_min hc (by norm_num)
  have hc₀le : c₀ ≤ 5 / 12 := min_le_right _ _
  have hc₀c : c₀ ≤ c := min_le_left _ _
  set κ := 2 * c₀ / 5 with hκ
  have hκpos : 0 < κ := by positivity
  have hl109 : 0 < Real.log (10 / 9) := Real.log_pos (by norm_num)
  set K := K0 + 5 / (2 * c₀ * Real.log (10 / 9)) with hK
  have hKpos : 0 < K := by have := K0_pos; positivity
  refine ⟨κ, K, A, C, hκpos, hKpos, hA, hCpos,
    fun N _ χ hχ X ε T hX εpos ε1 hT hfar ↦ ?_⟩
  set LT := Real.log (Bt N T) with hLdef
  have hL1 : 1 ≤ LT := one_le_log_Bt T
  have hLpos : 0 < LT := by linarith
  set σ₁ := 1 - κ / LT with hσ₁
  have hκLT : κ / LT ≤ 1 / 6 := by
    rw [div_le_iff₀ hLpos]; rw [hκ]; nlinarith
  have hκL0 : 0 < κ / LT := by positivity
  have log_gt : 1 < Real.log X := logt_gt_one hX.le
  have hd : (Real.log X)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ log_gt⟩
  have hσ₀le : 1 + (Real.log X)⁻¹ ≤ 2 := by linarith [hd.2]
  have hlogt : ∀ t : ℝ, |t| ≤ T → Real.log (Bt N t) ≤ LT := fun t ht ↦
    log_Bt_mono (by rw [abs_of_pos (by linarith : (0 : ℝ) < T)]; exact ht)
  have hstrip : ∀ σ t : ℝ, |t| ≤ T → σ₁ ≤ σ → σ ≤ 2 →
      ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ ≤ K * LT ^ 2 := by
    intro σ t ht h1 h2
    have e : (σ : ℂ) + t * I = (σ : ℂ) + I * t := by ring
    rw [e]
    refine logDeriv_strip_le_L hχ hc₀pos hc₀le t σ LT (hlogt t ht) (fun ρ hρ _ ↦ ?_)
      (by rw [← hκ]; exact h1) h2
    rcases hfar ρ hρ with h | h
    · left
      have hLγ : 0 < Real.log (Bt N ρ.im) := by linarith [one_le_log_Bt (N := N) ρ.im]
      have : c₀ / Real.log (Bt N ρ.im) ≤ c / Real.log (Bt N ρ.im) :=
        div_le_div_of_nonneg_right hc₀c hLγ.le
      linarith
    · right
      have e2 : ((σ : ℂ) + I * t - ρ).re = σ - ρ.re := by simp
      have := Complex.re_le_norm ((σ : ℂ) + I * t - ρ)
      have h2κ : 2 * κ / LT = 2 * (κ / LT) := by ring
      rw [← hκ]
      linarith
  have hmain := hcont N χ hχ X ε σ₁ T (Real.log X + A) (K * LT ^ 2) hX εpos ε1
    (by linarith) (by linarith) hT (by linarith) (by positivity)
    (fun s hs h0 ↦ ?_)
    (fun t ↦ ?_)
    (fun t ht ↦ hstrip σ₁ t ht le_rfl (by linarith))
    (fun σ h1 h2 ↦ ⟨hstrip σ T (by rw [abs_of_pos (by linarith)]) h1 (by linarith),
      by have := hstrip σ (-T) (by rw [abs_neg, abs_of_pos (by linarith)]) h1 (by linarith)
         push_cast at this; exact this⟩)
  · exact hmain
  ·
    have hs' := hs
    simp only [Rectangle, Complex.mem_reProdIm] at hs'
    obtain ⟨hre, him⟩ := hs'
    simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, zero_mul, mul_zero, sub_zero,
      add_re, sub_self, add_zero, sub_im, mul_im, add_im, zero_add, zero_sub, one_mul] at hre him
    rw [Set.uIcc_of_le (by linarith [hd.1])] at hre
    rw [Set.uIcc_of_le (by linarith)] at him
    have habs : |s.im| ≤ T := abs_le.mpr ⟨him.1, him.2⟩
    rcases hfar s h0 with h | h
    · have hLγ : 0 < Real.log (Bt N s.im) := by linarith [one_le_log_Bt (N := N) s.im]
      have h1 : c / LT ≤ c / Real.log (Bt N s.im) :=
        div_le_div_of_nonneg_left hc.le hLγ (hlogt s.im habs)
      have h2 : κ / LT < c / LT := by
        apply div_lt_div_of_pos_right _ hLpos
        rw [hκ]; linarith
      linarith [hre.1]
    · have : 2 * κ / LT = 2 * (κ / LT) := by ring
      linarith [hre.1]
  · have h := hright N χ (Real.log X)⁻¹ t hd
    rw [one_div, inv_inv] at h
    exact h
end LeanLab.PNTPort.PsiChi
end
/-! ## LeanLab.PNTPort.PsiChi.ZeroHyp -/
section
open Complex
namespace LeanLab.PNTPort.PsiChi
open LeanLab.PNTPort.DirichletZF
theorem zeros_classical_or_siegel (ε : ℝ) (hε : 0 < ε) : ∃ c cS : ℝ, 0 < c ∧ 0 < cS ∧
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ ρ : ℂ,
      DirichletCharacter.LFunction χ ρ = 0 →
        ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) ∨ ρ.re ≤ 1 - cS * (N : ℝ) ^ (-ε) := by
  obtain ⟨c, c', hc, hc', hreg⟩ := zero_free_region_real
  obtain ⟨cs, hcs, hsieg⟩ := siegel_zero ε hε
  refine ⟨c, cs * (8 : ℝ) ^ (-ε), hc, by positivity, fun N _ χ hχ ρ hρ ↦ ?_⟩
  rcases (hreg N χ hχ).1 ρ hρ with h | ⟨-, -, hsq, him⟩
  · exact Or.inl h
  right
  have hρr : ρ = ((ρ.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [him]
  have hβ1 : ρ.re ≤ 1 := by
    by_contra hcon; push_neg at hcon
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hcon.le hρ
  have hdvd : N ∣ 8 * N := Dvd.intro_left 8 rfl
  haveI : NeZero (8 * N) := ⟨by have := NeZero.ne N; omega⟩
  have h8 : 8 ≤ 8 * N := by have := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N); omega
  have hz : DirichletCharacter.LFunction (DirichletCharacter.changeLevel hdvd χ) (ρ.re : ℂ) = 0 := by
    rw [L_lift hdvd hχ, ← hρr, hρ, zero_mul]
  have key := hsieg (8 * N) h8 (DirichletCharacter.changeLevel hdvd χ) (lift_ne_one hdvd hχ)
    (lift_sq hdvd hsq) ρ.re hβ1 hz
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : ((8 * N : ℕ) : ℝ) ^ (-ε) = (8 : ℝ) ^ (-ε) * (N : ℝ) ^ (-ε) := by
    push_cast; rw [Real.mul_rpow (by norm_num) hN.le]
  rw [e] at key
  linarith
end LeanLab.PNTPort.PsiChi
end
/-! ## LeanLab.PNTPort.PsiChi.Unsmooth -/
section
open Set Function Filter Complex Real Finset
open ArithmeticFunction (vonMangoldt)
namespace LeanLab.PNTPort.PsiChi
lemma psi_sub_eq {a b : ℝ} (hab : a ≤ b) :
    Chebyshev.psi b - Chebyshev.psi a = ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, vonMangoldt n := by
  unfold Chebyshev.psi
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_le_floor hab)]
  ring
theorem unsmooth_le {SmoothingF : ℝ → ℝ}
    (SmoothingFpos : ∀ x > 0, 0 ≤ SmoothingF x)
    (suppSmoothingF : Function.support SmoothingF ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), SmoothingF x / x = 1)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {X ε : ℝ} (hX : 0 < X) (εpos : 0 < ε)
    (ε1 : ε < 1) :
    ‖BV.psiChi X χ - ∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 SmoothingF ε (n / X)‖ ≤
      Chebyshev.psi (X * (1 + 2 * ε)) - Chebyshev.psi (X * (1 - ε)) := by
  obtain ⟨c₁, -, hc₁, hbelow⟩ := Smooth1Properties_below suppSmoothingF mass_one
  obtain ⟨c₂, -, hc₂, habove⟩ := Smooth1Properties_above suppSmoothingF
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set w : ℕ → ℝ := fun n ↦ Smooth1 SmoothingF ε (n / X) with hw
  have w_one : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X * (1 - ε) → w n = 1 := by
    intro n hn h
    refine hbelow ε _ εpos (by positivity) ?_
    have hle : Real.log 2 * ε ≤ ε := by nlinarith
    have := mul_le_mul_of_nonneg_left hle hX.le
    rw [div_le_iff₀ hX, hc₁]; nlinarith
  have w_zero : ∀ n : ℕ, X * (1 + 2 * ε) ≤ n → w n = 0 := by
    intro n h
    refine habove ε _ ⟨εpos, ε1⟩ ?_
    have hle : 2 * Real.log 2 * ε ≤ 2 * ε := by nlinarith
    have := mul_le_mul_of_nonneg_left hle hX.le
    rw [le_div_iff₀ hX, hc₂]; nlinarith
  have w_nonneg : ∀ n : ℕ, 0 < n → 0 ≤ w n := fun n hn ↦
    Smooth1Nonneg SmoothingFpos (by positivity) εpos
  have w_le : ∀ n : ℕ, 0 < n → w n ≤ 1 := fun n hn ↦
    Smooth1LeOne SmoothingFpos mass_one εpos (by positivity)
  set a := ⌊X * (1 - ε)⌋₊ with ha
  set b := ⌊X * (1 + 2 * ε)⌋₊ with hb
  set S := Finset.range (b + ⌊X⌋₊ + 1) with hS
  set f : ℕ → ℂ := fun n ↦ χ (n : ZMod N) * vonMangoldt n * w n with hf
  have htsum : ∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 SmoothingF ε (n / X) = ∑ n ∈ S, f n := by
    apply tsum_eq_sum
    intro n hn
    rw [hS, Finset.mem_range, not_lt] at hn
    have : X * (1 + 2 * ε) ≤ n := by
      have h1 := Nat.lt_floor_add_one (X * (1 + 2 * ε))
      have h2 : ((b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
      push_cast at h2; rw [← hb] at h1; linarith
    show χ (n : ZMod N) * vonMangoldt n * ((w n : ℝ) : ℂ) = 0
    rw [w_zero n this]; simp
  set g : ℕ → ℂ := fun n ↦ if 1 ≤ n ∧ n ≤ ⌊X⌋₊ then (vonMangoldt n : ℂ) * χ (n : ZMod N) else 0 with hg
  have hpsi : BV.psiChi X χ = ∑ n ∈ S, g n := by
    unfold BV.psiChi
    rw [hg, ← Finset.sum_filter]
    congr 1
    ext n; simp only [Finset.mem_Icc, Finset.mem_filter, hS, Finset.mem_range]; omega
  rw [htsum, hpsi, ← Finset.sum_sub_distrib]
  set h : ℕ → ℝ := fun n ↦ if a < n ∧ n ≤ b then vonMangoldt n else 0 with hh
  have hpt : ∀ n ∈ S, ‖g n - f n‖ ≤ h n := by
    intro n _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hg, hf, hh]
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    by_cases h1 : n ≤ a
    · have hnX : (n : ℝ) ≤ X * (1 - ε) := by
        have := Nat.floor_le (show 0 ≤ X * (1 - ε) by nlinarith)
        have h' : (n : ℝ) ≤ a := by exact_mod_cast h1
        rw [← ha] at this; linarith
      have hnX' : n ≤ ⌊X⌋₊ := Nat.le_floor (by nlinarith)
      have : g n - f n = 0 := by
        have hif : (1 ≤ n ∧ n ≤ ⌊X⌋₊) := ⟨hn, hnX'⟩
        simp only [hg, hf, if_pos hif, w_one n hn hnX]; push_cast; ring
      rw [this, norm_zero]
      simp only [hh]; split_ifs <;> linarith
    by_cases h2 : b < n
    · have hnX : X * (1 + 2 * ε) ≤ n := by
        have h1' := Nat.lt_floor_add_one (X * (1 + 2 * ε))
        have h2' : ((b + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : b + 1 ≤ n)
        push_cast at h2'; rw [← hb] at h1'; linarith
      have hnX' : ¬ (1 ≤ n ∧ n ≤ ⌊X⌋₊) := by
        rintro ⟨-, h3⟩
        have h4 : (n : ℝ) ≤ X := (Nat.le_floor_iff hX.le).mp h3
        nlinarith
      have : g n - f n = 0 := by
        simp only [hg, hf, if_neg hnX', w_zero n hnX]; push_cast; ring
      rw [this, norm_zero]
      simp only [hh]; split_ifs <;> linarith
    push_neg at h1 h2
    simp only [hh, if_pos (And.intro h1 h2)]
    have hw0 := w_nonneg n hn
    have hw1 := w_le n hn
    have hχ : ‖χ (n : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    simp only [hg, hf]
    split_ifs
    · have e : (vonMangoldt n : ℂ) * χ (n : ZMod N) - χ (n : ZMod N) * vonMangoldt n * (w n : ℂ) =
          (vonMangoldt n : ℂ) * χ (n : ZMod N) * ((1 - w n : ℝ) : ℂ) := by push_cast; ring
      rw [e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg hΛ, abs_of_nonneg (by linarith)]
      calc vonMangoldt n * ‖χ (n : ZMod N)‖ * (1 - w n) ≤ vonMangoldt n * 1 * 1 := by gcongr <;> linarith
        _ = vonMangoldt n := by ring
    · rw [zero_sub, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hΛ, abs_of_nonneg hw0]
      calc ‖χ (n : ZMod N)‖ * vonMangoldt n * w n ≤ 1 * vonMangoldt n * 1 := by gcongr
        _ = vonMangoldt n := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [psi_sub_eq (by nlinarith), hh, ← Finset.sum_filter]
  apply le_of_eq
  congr 1
  ext n
  simp only [Finset.mem_filter, hS, Finset.mem_range, Finset.mem_Ioc]
  omega
end LeanLab.PNTPort.PsiChi
end
/-! ## LeanLab.PNTPort.PsiChi.Final -/
section
open Set Function Filter Complex Real Finset
open ArithmeticFunction (vonMangoldt)
namespace LeanLab.PNTPort.PsiChi
open LeanLab.PNTPort.DirichletZF
lemma sq_le_exp {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) : u ^ 2 ≤ 2 / a ^ 2 * Real.exp (a * u) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := a * u) (by positivity)
  have hau : 0 ≤ a * u := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith
lemma norm_psiChi_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (x : ℝ) :
    ‖BV.psiChi x χ‖ ≤ Chebyshev.psi x := by
  unfold BV.psiChi Chebyshev.psi
  have e : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext n; simp; omega
  rw [e]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
lemma log_Bt_exp_ge {N : ℕ} [NeZero N] (u : ℝ) : u ≤ Real.log (Bt N (Real.exp u)) := by
  have hB : Real.exp u ≤ Bt N (Real.exp u) := by
    unfold Bt
    have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have hZ := one_le_Z
    have he := Real.exp_pos u
    rw [abs_of_pos he]
    have : Real.exp u ≤ 2 * N * (Real.exp u + 3) := by nlinarith
    nlinarith
  calc u = Real.log (Real.exp u) := (Real.log_exp u).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos u) hB
lemma log_Bt_exp_le {N : ℕ} [NeZero N] {A u x : ℝ} (hA : 0 < A) (hu : 1 ≤ u)
    (hx : Real.log x = u ^ 2) (hN : (N : ℝ) ≤ Real.log x ^ A) :
    Real.log (Bt N (Real.exp u)) ≤ (Real.log (8 * Z) + 2 * A + 1) * u := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hZ := one_le_Z
  have he1 : 1 ≤ Real.exp u := Real.one_le_exp (by linarith)
  have hB : Bt N (Real.exp u) ≤ 8 * Z * N * Real.exp u := by
    unfold Bt
    rw [abs_of_pos (Real.exp_pos u)]
    have h3 : Real.exp u + 3 ≤ 4 * Real.exp u := by linarith
    have hNZ : 0 ≤ 2 * (N : ℝ) * Z := by positivity
    calc 2 * (N : ℝ) * (Real.exp u + 3) * Z = (2 * N * Z) * (Real.exp u + 3) := by ring
      _ ≤ (2 * N * Z) * (4 * Real.exp u) := mul_le_mul_of_nonneg_left h3 hNZ
      _ = 8 * Z * N * Real.exp u := by ring
  have hlx : 0 < Real.log x := by rw [hx]; nlinarith
  have hlogN : Real.log N ≤ 2 * A * u := by
    have h1 : Real.log N ≤ Real.log (Real.log x ^ A) := Real.log_le_log (by linarith) hN
    rw [Real.log_rpow hlx, hx, Real.log_pow] at h1
    have h2 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
    push_cast at h1
    nlinarith
  have hl8 : 0 ≤ Real.log (8 * Z) := Real.log_nonneg (by linarith)
  calc Real.log (Bt N (Real.exp u)) ≤ Real.log (8 * Z * N * Real.exp u) :=
        Real.log_le_log (lt_trans one_pos (one_lt_Bt _)) hB
    _ = Real.log (8 * Z) + Real.log N + u := by
        rw [Real.log_mul (by positivity) (Real.exp_pos u).ne', Real.log_exp,
          Real.log_mul (by positivity) (by linarith)]
    _ ≤ Real.log (8 * Z) * u + 2 * A * u + u := by nlinarith
    _ = _ := by ring
lemma psi_window {cP KP : ℝ} (hcP : 0 < cP)
    (hP : ∀ y : ℝ, 2 ≤ y → |Chebyshev.psi y - y| ≤ KP * y * Real.exp (-cP * Real.sqrt (Real.log y)))
    {x ε : ℝ} (hx : 4 ≤ x) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Chebyshev.psi (x * (1 + 2 * ε)) - Chebyshev.psi (x * (1 - ε)) ≤
      3 * ε * x + 3 * KP * x * Real.exp (-(cP / 2) * Real.sqrt (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hKP : 0 ≤ KP := by
    have h2 := hP 2 le_rfl
    have hψ : Chebyshev.psi 2 = Real.log 2 := by
      rw [Chebyshev.psi, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
      rw [show Finset.Ioc 0 2 = {1, 2} by decide]
      simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    rw [hψ] at h2
    have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have : 0 < |Real.log 2 - 2| := by rw [abs_pos]; linarith
    by_contra hneg; push_neg at hneg
    have : KP * 2 * Real.exp (-cP * Real.sqrt (Real.log 2)) < 0 := by
      have := Real.exp_pos (-cP * Real.sqrt (Real.log 2)); nlinarith
    linarith
  set y₁ := x * (1 + 2 * ε)
  set y₂ := x * (1 - ε)
  have hy₂ : 2 ≤ y₂ := by nlinarith
  have hy₁ : x ≤ y₁ := by nlinarith
  have hy₁2 : 2 ≤ y₁ := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set E := Real.exp (-(cP / 2) * Real.sqrt (Real.log x)) with hE
  have hE1 : Real.exp (-cP * Real.sqrt (Real.log y₁)) ≤ E := by
    rw [hE]; apply Real.exp_le_exp.mpr
    have : Real.sqrt (Real.log x) ≤ Real.sqrt (Real.log y₁) :=
      Real.sqrt_le_sqrt (Real.log_le_log hx0 hy₁)
    have hs := Real.sqrt_nonneg (Real.log x)
    nlinarith
  have hE2 : Real.exp (-cP * Real.sqrt (Real.log y₂)) ≤ E := by
    rw [hE]; apply Real.exp_le_exp.mpr
    have hl2 : Real.log x / 4 ≤ Real.log y₂ := by
      have h1 : x / 2 ≤ y₂ := by nlinarith
      have h2 : Real.log (x / 2) ≤ Real.log y₂ := Real.log_le_log (by positivity) h1
      rw [Real.log_div hx0.ne' (by norm_num)] at h2
      have h3 : 2 * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_rpow (by norm_num)]; exact Real.log_le_log (by norm_num) (by norm_num; linarith)
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      linarith
    have : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log y₂) := by
      have : Real.sqrt (Real.log x / 4) = Real.sqrt (Real.log x) / 2 := by
        rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [← this]; exact Real.sqrt_le_sqrt hl2
    nlinarith
  have h1 := hP y₁ hy₁2
  have h2 := hP y₂ hy₂
  rw [abs_le] at h1 h2
  have hy₁le : y₁ ≤ 2 * x := by nlinarith
  have hy₂le : y₂ ≤ x := by nlinarith
  have hy₂0 : 0 ≤ y₂ := by linarith
  have a1 : KP * y₁ * Real.exp (-cP * Real.sqrt (Real.log y₁)) ≤ KP * (2 * x) * E := by
    gcongr
  have a2 : KP * y₂ * Real.exp (-cP * Real.sqrt (Real.log y₂)) ≤ KP * x * E := by
    gcongr
  have : y₁ - y₂ = 3 * ε * x := by ring
  nlinarith
lemma KP_nonneg {cP KP : ℝ}
    (hP : ∀ y : ℝ, 2 ≤ y → |Chebyshev.psi y - y| ≤ KP * y * Real.exp (-cP * Real.sqrt (Real.log y))) :
    0 ≤ KP := by
  have h2 := hP 2 le_rfl
  have hψ : Chebyshev.psi 2 = Real.log 2 := by
    rw [Chebyshev.psi, show ⌊(2 : ℝ)⌋₊ = 2 by norm_num]
    rw [show Finset.Ioc 0 2 = {1, 2} by decide]
    simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  rw [hψ] at h2
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have : 0 < |Real.log 2 - 2| := by rw [abs_pos]; linarith
  by_contra hneg; push_neg at hneg
  have : KP * 2 * Real.exp (-cP * Real.sqrt (Real.log 2)) < 0 := by
    have := Real.exp_pos (-cP * Real.sqrt (Real.log 2)); nlinarith
  linarith
lemma piece1 {C A₁ a u x cF : ℝ} (hC : 0 < C) (hA₁ : 1 ≤ A₁) (ha24 : a ≤ 1 / 24)
    (hu0 : 0 ≤ u) (hx0 : 0 < x) (hcFa : cF ≤ a) (hcF : 0 < cF) :
    C / (2 * π) * Real.exp (2 * a * u) * (2 * Real.exp 1 * (u ^ 2 + A₁) * x / Real.exp u) ≤
      C * Real.exp 1 / π * (32 + A₁) * x * Real.exp (-cF * u) := by
  have hq : u ^ 2 ≤ 32 * Real.exp (u / 4) := by
    have := sq_le_exp (a := 1 / 4) (by norm_num) hu0
    have e : (2 : ℝ) / (1 / 4) ^ 2 = 32 := by norm_num
    rw [e, show (1 / 4 : ℝ) * u = u / 4 by ring] at this; exact this
  have he4 : 1 ≤ Real.exp (u / 4) := Real.one_le_exp (by positivity)
  have hA₁e : A₁ ≤ A₁ * Real.exp (u / 4) := le_mul_of_one_le_right (by linarith) he4
  have hpoly : u ^ 2 + A₁ ≤ (32 + A₁) * Real.exp (u / 4) := by linarith
  have hexp : Real.exp (2 * a * u) * Real.exp (u / 4) / Real.exp u ≤ Real.exp (-cF * u) := by
    rw [← Real.exp_add, ← Real.exp_sub]; apply Real.exp_le_exp.mpr
    have h1 : 2 * a * u ≤ u / 12 := by nlinarith
    have h2 : cF * u ≤ a * u := mul_le_mul_of_nonneg_right hcFa hu0
    have h3 : a * u ≤ u / 24 := by nlinarith
    linarith
  have hpi := Real.pi_pos
  calc C / (2 * π) * Real.exp (2 * a * u) * (2 * Real.exp 1 * (u ^ 2 + A₁) * x / Real.exp u)
      = C * Real.exp 1 / π * x * ((u ^ 2 + A₁) * (Real.exp (2 * a * u) / Real.exp u)) := by
        field_simp
    _ ≤ C * Real.exp 1 / π * x * ((32 + A₁) * Real.exp (u / 4) *
          (Real.exp (2 * a * u) / Real.exp u)) := by gcongr
    _ = C * Real.exp 1 / π * (32 + A₁) * x *
          (Real.exp (2 * a * u) * Real.exp (u / 4) / Real.exp u) := by ring
    _ ≤ C * Real.exp 1 / π * (32 + A₁) * x * Real.exp (-cF * u) := by gcongr
lemma piece2 {C K Lam a u x cF κ LT : ℝ} (hC : 0 < C) (hK : 0 < K) (ha : 0 < a)
    (hu0 : 0 ≤ u) (hx0 : 0 < x) (hcFa : cF ≤ a) (hLT2 : LT ^ 2 ≤ Lam ^ 2 * (2 / a ^ 2) * Real.exp (a * u))
    (hk : 4 * a * u ≤ κ * u ^ 2 / LT) :
    C / (2 * π) * Real.exp (2 * a * u) * (4 * π * (K * LT ^ 2) * (x * Real.exp (-(κ * u ^ 2 / LT)))) ≤
      4 * C * K * Lam ^ 2 / a ^ 2 * x * Real.exp (-cF * u) := by
  have hexp : Real.exp (2 * a * u) * Real.exp (a * u) * Real.exp (-(κ * u ^ 2 / LT)) ≤
      Real.exp (-cF * u) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have h2 : cF * u ≤ a * u := mul_le_mul_of_nonneg_right hcFa hu0
    linarith
  have hpi := Real.pi_pos
  calc C / (2 * π) * Real.exp (2 * a * u) * (4 * π * (K * LT ^ 2) * (x * Real.exp (-(κ * u ^ 2 / LT))))
      = 2 * C * K * x * (LT ^ 2 * (Real.exp (2 * a * u) * Real.exp (-(κ * u ^ 2 / LT)))) := by
        field_simp; ring
    _ ≤ 2 * C * K * x * (Lam ^ 2 * (2 / a ^ 2) * Real.exp (a * u) *
          (Real.exp (2 * a * u) * Real.exp (-(κ * u ^ 2 / LT)))) := by gcongr
    _ = 4 * C * K * Lam ^ 2 / a ^ 2 * x *
          (Real.exp (2 * a * u) * Real.exp (a * u) * Real.exp (-(κ * u ^ 2 / LT))) := by ring
    _ ≤ 4 * C * K * Lam ^ 2 / a ^ 2 * x * Real.exp (-cF * u) := by gcongr
lemma piece3 {C K Lam a u x cF LT : ℝ} (hC : 0 < C) (hK : 0 < K) (ha : 0 < a) (ha24 : a ≤ 1 / 24)
    (hu0 : 0 ≤ u) (hx0 : 0 < x) (hcFa : cF ≤ a)
    (hLT2 : LT ^ 2 ≤ Lam ^ 2 * (2 / a ^ 2) * Real.exp (a * u)) :
    C / (2 * π) * Real.exp (2 * a * u) * (3 * Real.exp 1 * (K * LT ^ 2) * x / Real.exp u ^ 2) ≤
      3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) * x * Real.exp (-cF * u) := by
  have hexp : Real.exp (2 * a * u) * Real.exp (a * u) / Real.exp u ^ 2 ≤ Real.exp (-cF * u) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_sub]; apply Real.exp_le_exp.mpr
    have h2 : cF * u ≤ a * u := mul_le_mul_of_nonneg_right hcFa hu0
    have h3 : a * u ≤ u / 24 := by nlinarith
    push_cast; linarith
  have hpi := Real.pi_pos
  calc C / (2 * π) * Real.exp (2 * a * u) * (3 * Real.exp 1 * (K * LT ^ 2) * x / Real.exp u ^ 2)
      = 3 * Real.exp 1 * C * K / (2 * π) * x * (LT ^ 2 * (Real.exp (2 * a * u) / Real.exp u ^ 2)) := by
        field_simp
    _ ≤ 3 * Real.exp 1 * C * K / (2 * π) * x * (Lam ^ 2 * (2 / a ^ 2) * Real.exp (a * u) *
          (Real.exp (2 * a * u) / Real.exp u ^ 2)) := by gcongr
    _ = 3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) * x *
          (Real.exp (2 * a * u) * Real.exp (a * u) / Real.exp u ^ 2) := by field_simp
    _ ≤ 3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) * x * Real.exp (-cF * u) := by gcongr
set_option maxHeartbeats 4000000 in
theorem psiChi_nonprincipal_bound (psi_explicit_strong : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) : ∀ A : ℝ, 0 < A → ∃ c K : ℝ, 0 < c ∧
    ∀ x : ℝ, 2 ≤ x → ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 →
      (N : ℝ) ≤ Real.log x ^ A →
      ‖BV.psiChi x χ‖ ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)) := by
  intro A hA
  obtain ⟨ν, hν, hν0, hνs, hνm⟩ := SmoothExistence
  have hν1 : ContDiff ℝ 1 ν := hν.of_le (by simp)
  have hνpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ hν0 x
  have hνm' : ∫ x in Ioi 0, ν x / x = 1 := by rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set ε' := 1 / (4 * A) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨c, cS, hc, hcS, hzer⟩ := zeros_classical_or_siegel ε' hε'0
  obtain ⟨κ, K, A₁, C, hκ, hK, hA₁, hC, hsm⟩ := smoothed_psiChi_bound hν1 hνpos hνs hνm' c hc
  obtain ⟨cP, hcP, KP, hP⟩ := psi_explicit_strong
  have hKP := KP_nonneg hP
  set Lam := Real.log (8 * Z) + 2 * A + 1 with hLamdef
  have hl8 : 0 ≤ Real.log (8 * Z) := Real.log_nonneg (by linarith [one_le_Z])
  have hLam : 1 ≤ Lam := by rw [hLamdef]; linarith
  set a := min (κ / (4 * Lam)) (1 / 24) with hadef
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have ha24 : a ≤ 1 / 24 := min_le_right _ _
  have haκ : a ≤ κ / (4 * Lam) := min_le_left _ _
  set cF := min a (cP / 2) with hcFdef
  have hcF : 0 < cF := lt_min ha (by positivity)
  have hcFa : cF ≤ a := min_le_left _ _
  have hcFP : cF ≤ cP / 2 := min_le_right _ _
  set U₀ := max (max 2 (1 / (2 * a))) ((2 * κ / cS) ^ 2) with hU₀
  have hU₀2 : 2 ≤ U₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  set Kbig := 3 + 3 * KP + C * Real.exp 1 / π * (32 + A₁) + 4 * C * K * Lam ^ 2 / a ^ 2 +
    3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) with hKbig
  have hKbig0 : 0 ≤ Kbig := by positivity
  set Ksmall := (Real.log 4 + 4) * Real.exp (cF * U₀) with hKsmall
  have hKsmall0 : 0 ≤ Ksmall := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨cF, Kbig + Ksmall, hcF, fun x hx N _ χ hχ hN ↦ ?_⟩
  have hx0 : 0 < x := by linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set u := Real.sqrt (Real.log x) with hudef
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : Real.log x = u ^ 2 := (Real.sq_sqrt hlx).symm
  set E := Real.exp (-cF * u) with hE
  have hEpos : 0 < E := Real.exp_pos _
  by_cases hU : u < U₀
  ·
    have h1 := norm_psiChi_le χ x
    have h2 := Chebyshev.psi_le_const_mul_self hx0.le
    have h3 : 1 ≤ Real.exp (cF * U₀) * E := by
      rw [hE, ← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have h4 : 0 ≤ Real.log 4 + 4 := by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); linarith
    calc ‖BV.psiChi x χ‖ ≤ (Real.log 4 + 4) * x := h1.trans h2
      _ ≤ (Real.log 4 + 4) * x * (Real.exp (cF * U₀) * E) := le_mul_of_one_le_right (by positivity) h3
      _ = Ksmall * x * E := by rw [hKsmall]; ring
      _ ≤ (Kbig + Ksmall) * x * E := by
          have : 0 ≤ Kbig * x * E := by positivity
          nlinarith
  push_neg at hU
  have hu2' : 2 ≤ u := hU₀2.trans hU
  have hu1 : 1 ≤ u := by linarith
  have hx4 : 4 ≤ x := by
    have h4 : Real.exp 4 ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (by rw [hu2]; nlinarith)
    have : Real.exp 4 ≤ x := by rwa [Real.exp_log hx0] at h4
    have := Real.add_one_le_exp (4 : ℝ); linarith
  set T := Real.exp u with hT
  have hT1 : 1 ≤ T := Real.one_le_exp hu0
  set ε := Real.exp (-(2 * a) * u) with hεdef
  have hεpos : 0 < ε := Real.exp_pos _
  have hε2 : ε ≤ 1 / 2 := by
    have h2au : 1 ≤ 2 * a * u := by
      have : 1 / (2 * a) ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hU
      rw [div_le_iff₀ (by positivity)] at this; linarith
    have : ε ≤ Real.exp (-1) := by rw [hεdef]; apply Real.exp_le_exp.mpr; nlinarith
    have he : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.exp_one_gt_d9; norm_num; linarith
    linarith
  set LT := Real.log (Bt N T) with hLTdef
  have hLTge : u ≤ LT := log_Bt_exp_ge u
  have hLTle : LT ≤ Lam * u := log_Bt_exp_le hA hu1 hu2 hN
  have hLTpos : 0 < LT := by linarith
  have hfar : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 →
      ρ.re ≤ 1 - c / Real.log (Bt N ρ.im) ∨ ρ.re ≤ 1 - 2 * κ / LT := by
    intro ρ hρ
    rcases hzer N χ hχ ρ hρ with h | h
    · exact Or.inl h
    right
    have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNε : (N : ℝ) ^ ε' ≤ Real.sqrt u := by
      have hlx0 : 0 ≤ Real.log x := hlx
      calc (N : ℝ) ^ ε' ≤ (Real.log x ^ A) ^ ε' := Real.rpow_le_rpow hN0.le hN hε'0.le
        _ = Real.log x ^ (A * ε') := (Real.rpow_mul hlx0 A ε').symm
        _ = Real.log x ^ ((1 : ℝ) / 4) := by rw [hε']; field_simp
        _ = Real.sqrt u := by
            rw [hu2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hu0]; norm_num
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
    have hNε' : 1 / Real.sqrt u ≤ (N : ℝ) ^ (-ε') := by
      rw [Real.rpow_neg hN0.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN0 _) hNε
    have hsq : 2 * κ / cS ≤ Real.sqrt u := by
      apply Real.le_sqrt_of_sq_le
      exact le_trans (le_max_right _ _) hU
    have key : 2 * κ / LT ≤ cS * (N : ℝ) ^ (-ε') := by
      have e1 : 2 * κ / LT ≤ 2 * κ / u := div_le_div_of_nonneg_left (by positivity) (by linarith) hLTge
      have e2 : 2 * κ / u ≤ cS * (1 / Real.sqrt u) := by
        have hsq2 : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu0
        rw [div_le_iff₀ (by linarith), mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hsu]
        rw [div_le_iff₀ hcS] at hsq
        nlinarith
      have e3 : cS * (1 / Real.sqrt u) ≤ cS * (N : ℝ) ^ (-ε') := mul_le_mul_of_nonneg_left hNε' hcS.le
      linarith
    linarith
  have hS := hsm N χ hχ x ε T (by linarith) hεpos (by linarith) hT1 hfar
  have hUn := unsmooth_le hνpos hνs hνm' χ hx0 hεpos (by linarith)
  have hW := psi_window hcP hP hx4 hεpos hε2
  have hεinv : C / (2 * π * ε) = C / (2 * π) * Real.exp (2 * a * u) := by
    rw [hεdef, div_mul_eq_div_div, div_eq_mul_inv (C / (2 * π)), ← Real.exp_neg]; ring_nf
  have hCpi : 0 ≤ C / (2 * π) := by positivity
  have p1 : C / (2 * π * ε) * (2 * Real.exp 1 * (Real.log x + A₁) * x / T) ≤
      C * Real.exp 1 / π * (32 + A₁) * x * E := by
    rw [hεinv, hu2, hT]; exact piece1 hC hA₁ ha24 hu0 hx0 hcFa hcF
  have hLT2 : LT ^ 2 ≤ Lam ^ 2 * (2 / a ^ 2) * Real.exp (a * u) := by
    have h1 : LT ^ 2 ≤ (Lam * u) ^ 2 := by gcongr
    have h2 := sq_le_exp ha hu0
    calc LT ^ 2 ≤ Lam ^ 2 * u ^ 2 := by rw [← mul_pow]; exact h1
      _ ≤ Lam ^ 2 * (2 / a ^ 2 * Real.exp (a * u)) := by gcongr
      _ = _ := by ring
  have hk : 4 * a * u ≤ κ * u ^ 2 / LT := by
    rw [le_div_iff₀ hLTpos]
    have h4 : 4 * a * Lam ≤ κ := by
      have := haκ; rw [le_div_iff₀ (by positivity)] at this; linarith
    have h5 : LT * (4 * a * u) ≤ (Lam * u) * (4 * a * u) :=
      mul_le_mul_of_nonneg_right hLTle (by positivity)
    have h6 : (Lam * u) * (4 * a * u) = (4 * a * Lam) * u ^ 2 := by ring
    have h7 : (4 * a * Lam) * u ^ 2 ≤ κ * u ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
    linarith
  have p2 : C / (2 * π * ε) * (4 * π * (K * LT ^ 2) * x ^ (1 - κ / LT)) ≤
      4 * C * K * Lam ^ 2 / a ^ 2 * x * E := by
    rw [hεinv]
    have hrp : x ^ (1 - κ / LT) = x * Real.exp (-(κ * u ^ 2 / LT)) := by
      rw [Real.rpow_def_of_pos hx0, mul_sub, mul_one, Real.exp_sub, Real.exp_log hx0, hu2,
        Real.exp_neg]
      ring_nf
    rw [hrp]; exact piece2 hC hK ha hu0 hx0 hcFa hLT2 hk
  have p3 : C / (2 * π * ε) * (3 * Real.exp 1 * (K * LT ^ 2) * x / T ^ 2) ≤
      3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) * x * E := by
    rw [hεinv, hT]; exact piece3 hC hK ha ha24 hu0 hx0 hcFa hLT2
  have p4 : 3 * ε * x ≤ 3 * x * E := by
    have hεE : ε ≤ E := by
      rw [hεdef, hE]; apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hcFa hu0
      have : 0 ≤ a * u := by positivity
      linarith
    have h := mul_le_mul_of_nonneg_left hεE (by positivity : (0 : ℝ) ≤ 3 * x)
    linarith
  have p5 : 3 * KP * x * Real.exp (-(cP / 2) * u) ≤ 3 * KP * x * E := by
    have hPE : Real.exp (-(cP / 2) * u) ≤ E := by
      rw [hE]; apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hcFP hu0
      linarith
    exact mul_le_mul_of_nonneg_left hPE (by positivity)
  have htri : ‖BV.psiChi x χ‖ ≤
      ‖BV.psiChi x χ - ∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 ν ε (n / x)‖ +
        ‖∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 ν ε (n / x)‖ := norm_le_norm_sub_add _ _
  rw [mul_add, mul_add] at hS
  have hSb : ‖∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 ν ε (n / x)‖ ≤
      C * Real.exp 1 / π * (32 + A₁) * x * E + 4 * C * K * Lam ^ 2 / a ^ 2 * x * E +
        3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) * x * E := by
    refine hS.trans ?_
    exact add_le_add (add_le_add p1 p2) p3
  have hUb : ‖BV.psiChi x χ - ∑' n : ℕ, χ (n : ZMod N) * vonMangoldt n * Smooth1 ν ε (n / x)‖ ≤
      3 * x * E + 3 * KP * x * E := by
    refine hUn.trans (hW.trans ?_)
    exact add_le_add p4 p5
  have hx1 : 0 ≤ Ksmall * x * E := by positivity
  calc ‖BV.psiChi x χ‖ ≤ (3 * x * E + 3 * KP * x * E) + (C * Real.exp 1 / π * (32 + A₁) * x * E +
        4 * C * K * Lam ^ 2 / a ^ 2 * x * E + 3 * Real.exp 1 * C * K * Lam ^ 2 / (π * a ^ 2) * x * E) :=
        htri.trans (add_le_add hUb hSb)
    _ = Kbig * x * E := by rw [hKbig]; ring
    _ ≤ (Kbig + Ksmall) * x * E := by linarith
end LeanLab.PNTPort.PsiChi
end
/-! ## LeanLab.PNTPort.PsiChi.SiegelWalfisz -/
section
open Real Finset
namespace LeanLab.PNTPort.PsiChi
lemma sqrt_le_exp_sqrt_log {c x : ℝ} (hx1 : 1 ≤ x) :
    Real.sqrt x ≤ Real.exp (c ^ 2 / 2) * (x * Real.exp (-c * Real.sqrt (Real.log x))) := by
  have hx : 0 < x := by linarith
  have h : 0 ≤ Real.log x := Real.log_nonneg hx1
  set u := Real.sqrt (Real.log x)
  have hsx : Real.sqrt x = x * Real.exp (-(Real.log x) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, show Real.log x * (1 / 2) = Real.log x -
      Real.log x / 2 by ring, Real.exp_sub, Real.exp_log hx, neg_div, Real.exp_neg]; ring
  rw [hsx, show Real.exp (c ^ 2 / 2) * (x * Real.exp (-c * u)) = x * Real.exp (c ^ 2 / 2 + -c * u)
    by rw [Real.exp_add]; ring]
  gcongr
  have hu2 : u ^ 2 = Real.log x := Real.sq_sqrt h
  have := sq_nonneg (u - c)
  have e : -Real.log x / 2 = -(u ^ 2) / 2 := by rw [hu2]
  rw [e]; nlinarith
theorem siegelWalfisz (psi_explicit_strong : ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
    |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) : HeathBrown1985.SiegelWalfisz := by
  intro A hA
  obtain ⟨c₁, K₁, hc₁, h₁⟩ := psiChi_nonprincipal_bound psi_explicit_strong A hA
  obtain ⟨cP, hcP, KP, hP⟩ := psi_explicit_strong
  have hKP := KP_nonneg hP
  obtain ⟨K₂, hK₂, h₂⟩ := BV.log_rpow_le_sqrt 2
  set c := min c₁ cP with hcdef
  have hc : 0 < c := lt_min hc₁ hcP
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := max K₁ 0 + KP + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) with hKdef
  refine ⟨c, hc, K, fun x hx k l hk hlk hkx ↦ ?_⟩
  haveI : NeZero k := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  set E := Real.exp (-c * Real.sqrt (Real.log x)) with hE
  have hsq : 0 ≤ Real.sqrt (Real.log x) := Real.sqrt_nonneg _
  have hE₁ : Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤ E := by
    rw [hE]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (min_le_left c₁ cP) hsq; linarith
  have hEP : Real.exp (-cP * Real.sqrt (Real.log x)) ≤ E := by
    rw [hE]; apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right (min_le_right c₁ cP) hsq; linarith
  have hφ : (1 : ℝ) ≤ k.totient := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.totient_pos.2 (by omega)).ne'
  have hcop : l.Coprime k := hlk
  have key := BV.abs_psi_sub_le x hcop
  have hnp : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1, ‖BV.psiChi x χ‖ ≤
      k.totient * (max K₁ 0 * x * E) := by
    have hcard : ((univ : Finset (DirichletCharacter ℂ k)).erase 1).card ≤ k.totient := by
      have h1 := Finset.card_erase_le (s := (univ : Finset (DirichletCharacter ℂ k))) (a := 1)
      have h2 : (univ : Finset (DirichletCharacter ℂ k)).card = k.totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ k
      omega
    have hb : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1,
        ‖BV.psiChi x χ‖ ≤ max K₁ 0 * x * E := by
      intro χ hχ
      have hχ1 : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      refine (h₁ x hx k χ hχ1 hkx).trans ?_
      have : K₁ * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) ≤
          max K₁ 0 * x * Real.exp (-c₁ * Real.sqrt (Real.log x)) := by
        gcongr; exact le_max_left _ _
      refine this.trans ?_
      gcongr
    calc _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1, max K₁ 0 * x * E :=
          Finset.sum_le_sum hb
      _ = ((univ : Finset (DirichletCharacter ℂ k)).erase 1).card * (max K₁ 0 * x * E) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k.totient * (max K₁ 0 * x * E) := by
          have hm : 0 ≤ max K₁ 0 * x * E := by
            have := le_max_right K₁ 0; positivity
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hm
  have hprin : ‖BV.psiChi x (1 : DirichletCharacter ℂ k) - x‖ ≤
      KP * x * E + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) * x * E := by
    have h1 := BV.norm_psiChi_one_sub (q := k) x
    have hbad : ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Coprime n k), ArithmeticFunction.vonMangoldt n
        = BV.psiBad x k := rfl
    rw [hbad] at h1
    have h2 := BV.psiBad_le (by linarith : (1 : ℝ) ≤ x) hk
    have hlogk : Real.log k ≤ A * Real.log x := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
      have := Real.log_le_log hk0 hkx
      rw [Real.log_rpow hlx] at this
      have h3 : Real.log (Real.log x) ≤ Real.log x - 1 := Real.log_le_sub_one_of_pos hlx
      nlinarith
    have h4 : BV.psiBad x k ≤ A / Real.log 2 * Real.log x ^ (2 : ℝ) := by
      refine h2.trans ?_
      rw [Real.rpow_two]
      calc Real.log k / Real.log 2 * Real.log x ≤ A * Real.log x / Real.log 2 * Real.log x := by
            gcongr
        _ = A / Real.log 2 * Real.log x ^ 2 := by ring
    have h5 : Real.log x ^ (2 : ℝ) ≤ K₂ * Real.sqrt x := h₂ x hx
    have h6 := sqrt_le_exp_sqrt_log (c := c) (by linarith : (1 : ℝ) ≤ x)
    have hpsi := hP x hx
    have hψ : ‖((Chebyshev.psi x : ℝ) : ℂ) - (x : ℂ)‖ ≤ KP * x * E := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      refine hpsi.trans ?_
      gcongr
    have hA2 : 0 ≤ A / Real.log 2 := by positivity
    calc ‖BV.psiChi x (1 : DirichletCharacter ℂ k) - x‖
        ≤ ‖BV.psiChi x (1 : DirichletCharacter ℂ k) - Chebyshev.psi x‖ +
            ‖((Chebyshev.psi x : ℝ) : ℂ) - (x : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ BV.psiBad x k + KP * x * E := add_le_add h1 hψ
      _ ≤ A / Real.log 2 * (K₂ * (Real.exp (c ^ 2 / 2) * (x * E))) + KP * x * E := by
          gcongr
          calc BV.psiBad x k ≤ A / Real.log 2 * Real.log x ^ (2 : ℝ) := h4
            _ ≤ A / Real.log 2 * (K₂ * Real.sqrt x) := by gcongr
            _ ≤ A / Real.log 2 * (K₂ * (Real.exp (c ^ 2 / 2) * (x * E))) := by gcongr
      _ = _ := by ring
  refine key.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have hxE : 0 ≤ x * E := by positivity
  calc ‖BV.psiChi x (1 : DirichletCharacter ℂ k) - x‖ +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ k)).erase 1, ‖BV.psiChi x χ‖
      ≤ (KP * x * E + A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) * x * E) +
          k.totient * (max K₁ 0 * x * E) := add_le_add hprin hnp
    _ ≤ K * x * E * k.totient := by
        rw [hKdef]
        have hm : 0 ≤ max K₁ 0 := le_max_right _ _
        have h1 : KP * x * E ≤ KP * x * E * k.totient := le_mul_of_one_le_right (by positivity) hφ
        have h2 : A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) * x * E ≤
            A / Real.log 2 * K₂ * Real.exp (c ^ 2 / 2) * x * E * k.totient :=
          le_mul_of_one_le_right (by positivity) hφ
        nlinarith
end LeanLab.PNTPort.PsiChi
end


theorem OMA.solution : OMA.R_oeis_a353125_R1.H2 :=
  LeanLab.PNTPort.PsiChi.siegelWalfisz

/-
Upstream attribution and license

GoldbachLean
Copyright 2026 Steve Hubbard

This repository includes code ported from PrimeNumberTheoremAnd,
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
c39a751132c88b6e8080b74c74023fd95b3d8be0, Copyright the PrimeNumberTheoremAnd project
contributors, licensed under the Apache License, Version 2.0. The ported files are under entries/heathbrown1985/LeanLab/PNTPort/StrongPNT/, entries/granville2007/LeanLab/PNTPort/StrongPNT/, entries/bombierivinogradov1965/LeanLab/PNTPort/StrongPNT/, entries/renyi1948/LeanLab/PNTPort/StrongPNT/, entries/hardylittlewood1923/LeanLab/PNTPort/StrongPNT/, entries/goldstonyang2016/LeanLab/PNTPort/StrongPNT/, entries/languascozaccagnini2012/LeanLab/PNTPort/StrongPNT/, entries/goldstonsuriajaya2021/LeanLab/PNTPort/StrongPNT/, entries/alsetrishao2024/LeanLab/PNTPort/StrongPNT/ entries/goldbachintervalsrh445/LeanLab/PNTPort/StrongPNT/, entries/dudek2014/LeanLab/PNTPort/StrongPNT/, entries/gallagher1975/LeanLab/PNTPort/StrongPNT/, entries/tolev2009/LeanLab/PNTPort/StrongPNT/, entries/estermann1938/LeanLab/PNTPort/StrongPNT/ entries/kumchevliu2007thm1/LeanLab/PNTPort/StrongPNT/, entries/kadirilumley2014/LeanLab/PNTPort/StrongPNT/, entries/linnik1951/LeanLab/PNTPort/StrongPNT/, entries/bhowmikgrimmelt2026/LeanLab/PNTPort/StrongPNT/, entries/helfgottmajor/LeanLab/PNTPort/StrongPNT/ and entries/languascopintzzaccagnini2007/LeanLab/PNTPort/StrongPNT/, and the Selberg sieve files by Arend Mellendijk under entries/romanov1934/LeanLab/PNTSieve/, entries/brun1919/LeanLab/PNTSieve/, entries/schnirelmann1933/LeanLab/PNTSieve/, entries/hardylittlewood1923/LeanLab/PNTSieve/, entries/alsetrishao2024/LeanLab/PNTSieve/, entries/gallagher1975/LeanLab/PNTSieve/, entries/linnik1951/LeanLab/PNTSieve/, entries/helfgottmajor/LeanLab/PNTSieve/ and entries/languascopintzzaccagnini2007/LeanLab/PNTSieve/, except the lab-written BrunTitchmarshAP.lean, MertensUpper.lean and MertensProduct.lean there; each carries a notice of the port and of its changes.

The files entries/estermann1938/LeanLab/PNTPort/Perron/Sinc.lean and Cauchy.lean are narrow ports
from the same PrimeNumberTheoremAnd commit, files LaplaceInversion.lean and
Mathlib/Topology/MetricSpace/Cauchy.lean, and entries/estermann1938/LeanLab/PNTPort/Perron/Cutoff.lean
copies one lemma from LaplaceInversion.lean; Copyright the PrimeNumberTheoremAnd project
contributors, Apache License, Version 2.0. The same files are in the other entries that carry
LeanLab/PNTPort/Perron/.

The file entries/gallagher1975/LeanLab/Linnik/HilbertCosecant.lean adapts code from
anthropics/zeta-23-lean, https://github.com/anthropics/zeta-23-lean, commit
16a5ce41304fcdaea4e0be7c132e1c361dc26da5, files zeta23/Zeta23/MV/Quadratic, EigenIdentity, Eigen
and Duality, Copyright 2026 Anthropic, PBC, licensed under the Apache License, Version 2.0; the
file carries its copyright and license notice.

The file entries/song2020/LeanLab/BakerHarmanPintz1997/PortedVanDerCorput.lean is ported from
the Prove2Me submission ExponentialSums.vdC_second_derivative, Copyright 2026 Jason Hickey,
licensed under the Apache License, Version 2.0; the file carries its copyright and license notice.

The file entries/bhowmikgrimmelt2026/LeanLab/Ported/Zeta23/RvM/ReZeroCount.lean and two
sections of entries/bhowmikgrimmelt2026/LeanLab/Routes/Decomp1551b.lean port code from
anthropics/formal-math, https://github.com/anthropics/formal-math, commit
e1a4e6508154ea59f030480661590a9fe3018011, files zeta23/Zeta23/RvM/ReZeroCount.lean,
zeta23/Zeta23/GammaFacts/Series.lean and StirlingVert.lean, Copyright 2026 Anthropic, PBC,
licensed under the Apache License, Version 2.0; each carries its copyright and license notice.
The same Prove2Me van der Corput file ported in entries/song2020 is also at
entries/bhowmikgrimmelt2026/LeanLab/BakerHarmanPintz1997/PortedVanDerCorput.lean, with its notice.

The files under entries/goldbachshortc/LeanLab/Vendor/GoldbachRH/ are vendored from
anser-software/goldbach-numbers-in-short-intervals,
https://github.com/anser-software/goldbach-numbers-in-short-intervals, commit
471d1c374c326bb26730940269cca3677e5c0817, folder lean/GoldbachRH, version 0.7,
doi:10.5281/zenodo.24441477, Copyright (c) 2026 Anton Vynohradov, licensed under the MIT License;
the licence text is at entries/goldbachshortc/THIRD_PARTY/GoldbachRH-LICENSE. In them the proof of
the script T row of Proposition 13, the Prop13 files, is by Avinash Bhojanapalli, pull request 2
of that repository, and the first moment refinement of the cover lemma, the CoverFM files, is due
to He Li, issue 1 of that repository. Each file carries a notice of its origin, and
entries/goldbachshortc/PORTING.md lists the changes.


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
