import OMAStatements.S_oeis_a353125
import Mathlib

/- A353125. Quantitative estimates for primes give enough distinct
prime partitions to generate all required sequence values. The last
lemma below classifies which composites allow additional visits. -/
namespace OMA.R_oeis_a353125_R1

open OMA.S_oeis_a353125

-- Strong prime number theorem for the Chebyshev function.
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))

-- From the strong prime number theorem to the Siegel-Walfisz bound.
def H2 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) →
  (∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ A →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          ArithmeticFunction.vonMangoldt n) - x / (Nat.totient k : ℝ)|
        ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x)))

-- From Siegel-Walfisz to a quantitative ternary Goldbach bound.
def H3 : Prop :=
  (∀ A : ℝ, 0 < A → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∀ x : ℝ, 2 ≤ x → ∀ k l : ℕ, 1 ≤ k →
    Nat.Coprime l k → (k : ℝ) ≤ Real.log x ^ A →
      |(∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % k = l % k),
          ArithmeticFunction.vonMangoldt n) - x / (Nat.totient k : ℝ)|
        ≤ K * x * Real.exp (-c * Real.sqrt (Real.log x))) →
  (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    c * (n : ℝ)^2 ≤
      (((((Finset.range (n+1)).filter Nat.Prime) ×ˢ ((Finset.range (n+1)).filter Nat.Prime)).filter
        (fun pq => pq.1 + pq.2 ≤ n ∧ (n - (pq.1 + pq.2)).Prime)).card : ℝ) * (Real.log (n : ℝ))^3)

-- From the ternary bound to a recurrence for visits and prime partition estimates.
def H4 : Prop :=
  (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    c * (n : ℝ)^2 ≤
      (((((Finset.range (n+1)).filter Nat.Prime) ×ˢ ((Finset.range (n+1)).filter Nat.Prime)).filter
        (fun pq => pq.1 + pq.2 ≤ n ∧ (n - (pq.1 + pq.2)).Prime)).card : ℝ) * (Real.log (n : ℝ))^3) →
  ((M 2 = 2 ∧ M 3 = 0) ∧
  (∀ m : ℕ, 4 ≤ m → (A000607 m : ℕ∞) ≤ M m ∧
    ((A000607 m : ℕ∞) < M m ↔
     ∃ x k : ℕ, 2 ≤ x ∧ 2 ≤ k ∧ k*x = m ∧ (k : ℕ∞) ≤ M x)) ∧
  (∀ m : ℕ, 17 ≤ m → m ≤ A000607 m) ∧
  (A000607 2 = 1 ∧ A000607 3 = 1 ∧ A000607 4 = 1 ∧ A000607 5 = 2 ∧
   A000607 6 = 2 ∧ A000607 7 = 3 ∧ A000607 8 = 3 ∧ A000607 9 = 4 ∧
   A000607 10 = 5 ∧ A000607 11 = 6 ∧ A000607 12 = 7 ∧ A000607 13 = 9 ∧
   A000607 14 = 10 ∧ A000607 15 = 12 ∧ A000607 16 = 14))

lemma classify (h :
    (M 2 = 2 ∧ M 3 = 0) ∧
    (∀ m : ℕ, 4 ≤ m → (A000607 m : ℕ∞) ≤ M m ∧
      ((A000607 m : ℕ∞) < M m ↔
       ∃ x k : ℕ, 2 ≤ x ∧ 2 ≤ k ∧ k*x = m ∧ (k : ℕ∞) ≤ M x)) ∧
    (∀ m : ℕ, 17 ≤ m → m ≤ A000607 m) ∧
    (A000607 2 = 1 ∧ A000607 3 = 1 ∧ A000607 4 = 1 ∧ A000607 5 = 2 ∧
     A000607 6 = 2 ∧ A000607 7 = 3 ∧ A000607 8 = 3 ∧ A000607 9 = 4 ∧
     A000607 10 = 5 ∧ A000607 11 = 6 ∧ A000607 12 = 7 ∧ A000607 13 = 9 ∧
     A000607 14 = 10 ∧ A000607 15 = 12 ∧ A000607 16 = 14)) :
    type_of% @OMA.S_oeis_a353125.main := by
  obtain ⟨⟨two, nz⟩, main, bnd, sm⟩ := h
  let smallMult (x : ℕ) : ℕ :=
    [0, 0, 2, 0, 2, 2, 2, 3, 3, 4, 5, 6, 7, 9, 10, 12, 14].getD x 0
  /- In the exceptional cases, each proper divisor above one is a small prime,
  and its multiplicity is strictly less than the complementary factor. -/
  have exceptional_factors :
      ∀ m ∈ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ), ∀ x ∈ Finset.range (m + 1), 2 ≤ x → x ∣ m → 2 ≤ m / x →
        (x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13) ∧ smallMult x < m / x := by
    unfold smallMult
    decide +kernel

  /- Take the cofactor of the least prime factor. For small cofactors it
  already has enough occurrences, unless the product is exceptional. -/
  have small_cofactors :
      ∀ x ∈ Finset.range 17, ∀ p ∈ Finset.range (x + 1), 2 ≤ p → p = (p * x).minFac →
        p * x ∉ ({6, 9, 15, 25, 35, 49, 77, 121, 143, 169} : Finset ℕ) → p ≤ smallMult x := by
    unfold smallMult
    decide +kernel

  obtain ⟨_, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := sm
  -- A prime can never be reached by a repeat step.
  have prime_eq (p : ℕ) (hp : 4 ≤ p) (hpp : p.Prime) : M p = (A000607 p : ℕ∞) := by
    refine le_antisymm (le_of_not_gt ?_) (main p hp).1
    intro h
    obtain ⟨x, k, hx, hk, he, _⟩ := (main p hp).2.mp h
    have hlt : x < p := by
      rw [← he]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hk (show 0 < x by omega)
    have hdiv : x ∣ p := he ▸ Nat.dvd_mul_left x k
    have := (Nat.prime_def_lt.mp hpp).2 x hlt hdiv
    omega
  have exact_small (x : ℕ) (hx : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13) :
      M x = (smallMult x : ℕ∞) := by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [smallMult, List.getD] using two
    · simpa [smallMult, List.getD] using nz
    all_goals
      rw [prime_eq _ (by decide) (by decide)]
      simp [smallMult, List.getD, h5, h7, h11, h13]
  -- Four has an extra occurrence from multiplying the second copy of two.
  have four : (2 : ℕ∞) ≤ M 4 := by
    have h := (main 4 (by decide)).2.mpr
      ⟨2, 2, le_rfl, le_rfl, rfl, by simp [two]⟩
    rw [h4, Nat.cast_one] at h
    simpa only [one_add_one_eq_two] using (ENat.add_one_le_iff ENat.one_ne_top).mpr h
  have lower (x : ℕ) (hx : 2 ≤ x) (hsmall : x < 17) : (smallMult x : ℕ∞) ≤ M x := by
    by_cases hf : 5 ≤ x
    · refine le_trans ?_ (main x (by omega)).1
      apply ENat.natCast_le_natCast.mpr
      interval_cases x <;> simp [smallMult, List.getD, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
    · interval_cases x
      · simp [smallMult, List.getD, two]
      · simp [smallMult, List.getD, nz]
      · simpa [smallMult, List.getD] using four
  intro m hm hn
  have h4m : 4 ≤ m := by
    have h2 : m ≠ 2 := by rintro rfl; exact hn (by decide)
    have h3 : m ≠ 3 := by rintro rfl; exact hn (by decide)
    omega
  obtain ⟨hbase, hstep⟩ := main m h4m
  constructor
  · intro hem
    refine le_antisymm (le_of_not_gt ?_) hbase
    intro h
    obtain ⟨x, k, hx, hk, he, hh⟩ := hstep.mp h
    have hxm : x ≤ m := he ▸ Nat.le_mul_of_pos_left x (show 0 < k by omega)
    have hdiv : x ∣ m := he ▸ Nat.dvd_mul_left x k
    have heq : m / x = k := Nat.div_eq_of_eq_mul_left (by omega) he.symm
    obtain ⟨hx', hlt⟩ := exceptional_factors m hem x
      (Finset.mem_range.mpr (by omega)) hx hdiv (by omega)
    rw [heq] at hlt
    have hk' := hh
    rw [exact_small x hx'] at hk'
    exact (not_le_of_gt hlt) (ENat.natCast_le_natCast.mp hk')
  · intro hem
    let p := m.minFac
    let x := m / p
    have hp : 2 ≤ p := (Nat.minFac_prime (show m ≠ 1 by omega)).two_le
    have hpx : p ≤ x := Nat.minFac_le_div (by omega) hn
    have hx : 2 ≤ x := hp.trans hpx
    have he : p * x = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
    refine hstep.mpr ⟨x, p, hx, hp, he, ?_⟩
    by_cases hlarge : 17 ≤ x
    · exact (ENat.natCast_le_natCast.mpr (hpx.trans (bnd x hlarge))).trans (main x (by omega)).1
    · have hle := small_cofactors x (Finset.mem_range.mpr (by omega)) p
        (Finset.mem_range.mpr (by omega)) hp (by rw [he]) (by rwa [he])
      exact (ENat.natCast_le_natCast.mpr hle).trans (lower x hx (by omega))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a353125.main := by
  intro h₁ h₂ h₃ h₄
  exact classify (h₄ (h₃ (h₂ h₁)))

end OMA.R_oeis_a353125_R1
