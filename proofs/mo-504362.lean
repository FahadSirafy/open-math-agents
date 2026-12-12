import OMAStatements.S_mo_504362

-- Problem: mo-504362
-- Credit: @FahadSirafy

/-!
# An effective lower bound for convolution on the unit interval

Question by Robert A. Vandermeulen, https://mathoverflow.net/questions/504362.
Statement by @deepqntm in lefttosolve2/open-math-agents#259147 (formerly #186821).

Take M = Lf + Lg + 1 and N = 4096 M³. We obtain a lower bound of 2^(-E)
with E = (7N+1) 2^(4N+1). The estimate is deliberately conservative. In
fact the lower bound does not require the two zero-mean hypotheses.

* A peak test with (2 - (x-c)²)^N detects an ordinary moment of order at
  most 2N and magnitude at least 2^(-3N) for each input.
* The moment of order n of the convolution is a binomial convolution of
  the two moment sequences. Its absolute value is at most 2^n times the
  output L¹ norm.
* Isolate the term at a pair of detected moments. If the other terms can
  cancel it, at least one has a sufficiently large input moment of lower
  order on one side. Keep the original moment on the opposite side. This
  strictly decreases the sum of the two indices. Tracking the loss through
  at most 4N decreases gives the exponent above.
-/

namespace QM

open OMA.S_mo_504362 MeasureTheory

private lemma pk_int {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    (c : ℝ) (n i : ℕ) :
    Integrable (fun x : ℝ => x ^ i * (2 - (x - c) ^ 2) ^ n * f x) := by
  have hs : Function.support (fun x : ℝ => x ^ i * (2 - (x - c) ^ 2) ^ n * f x)
      ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    apply hf.2.1
    change f x ≠ 0
    intro hx0
    exact hx (by simp [hx0])
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact ((show Continuous (fun x : ℝ => x ^ i * (2 - (x - c) ^ 2) ^ n)
    from by fun_prop).continuousOn.mul hf.2.2.1.continuousOn).integrableOn_compact isCompact_Icc

private lemma pk_center {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∃ s : ℝ, |s| = 1 ∧ 1/2 ≤ s * f c := by
  have hc : ∃ c ∈ Set.Icc (0 : ℝ) 1, 1/2 ≤ |f c| := by
    by_contra! h
    have hi : Integrable ((Set.Icc (0 : ℝ) 1).indicator (fun _ => (1/2 : ℝ))) :=
      (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    have hle : (fun x => ‖f x‖) ≤ (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1/2 : ℝ)) := by
      intro x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · simpa [Set.indicator_of_mem hx] using (h x hx).le
      · have hfx : f x = 0 := by
          by_contra h'
          exact hx (hf.2.1 h')
        simp [Set.indicator_of_notMem hx, hfx]
    have hq := integral_mono hf.1.norm hi hle
    rw [hf.2.2.2.1, integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc, smul_eq_mul] at hq
    norm_num at hq
  obtain ⟨c,hc,hf'⟩ := hc
  refine ⟨c,hc,?_⟩
  rcases le_total 0 (f c) with hp|hn
  · exact ⟨1, abs_one, by simpa [abs_of_nonneg hp] using hf'⟩
  · exact ⟨-1, by norm_num, by simpa [abs_of_nonpos hn] using hf'⟩

-- Bernoulli amplification compares the central and exterior kernel heights.
private lemma pk_ratio {M N : ℕ} (hM : 0 < M) (hN : N = 4096 * M ^ 3)
    {r : ℝ} (hr : r = 1 / (4 * (M : ℝ))) (hr1 : r ≤ 1) :
    1 ≤ r / 2 * ((2 - r ^ 2 / 4) ^ N / 4) - (2 - r ^ 2) ^ N := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  let A := 2 - r ^ 2
  let B := 2 - r ^ 2 / 4
  have ha : 1 ≤ A := by dsimp [A]; nlinarith
  have hap : 0 < A := by linarith
  have hbase : (1 + r^2/4) * A ≤ B := by
    dsimp [A,B]
    nlinarith [sq_nonneg r,sq_nonneg (r^2)]
  have hfactor : 64 * (M : ℝ) ≤ 1 + (N : ℝ) * (r^2/4) := by
    rw [hr,hN]
    push_cast
    field_simp
    nlinarith
  have hpow : 64 * (M : ℝ) * A ^ N ≤ B ^ N := by
    calc
      _ ≤ (1 + r^2/4) ^ N * A ^ N := by
        gcongr
        exact hfactor.trans (one_add_mul_le_pow (by nlinarith [sq_nonneg r]) N)
      _ = ((1 + r^2/4) * A) ^ N := (mul_pow _ _ _).symm
      _ ≤ B ^ N := pow_le_pow_left₀ (by positivity) hbase N
  change 1 ≤ r / 2 * (B ^ N / 4) - A ^ N
  have h1 := one_le_pow₀ ha (n := N)
  have h2 := mul_le_mul_of_nonneg_left hpow hr0
  have heq : r * (64 * (M : ℝ) * A ^ N) = 16 * A ^ N := by
    rw [hr]
    field_simp
    ring
  rw [heq] at h2
  linarith

-- A fixed-sign interval supplies mass. Negative contributions are confined
-- to the exterior, where the kernel is smaller.
private lemma pk_lower {L M N : ℕ} {f : ℝ → ℝ}
    (hf : admissible L f) (hLM : L < M) (hN : N = 4096 * M ^ 3) :
    ∃ c ∈ Set.Icc (0 : ℝ) 1,
      1 ≤ |∫ x : ℝ, (2 - (x - c) ^ 2) ^ N * f x| := by
  obtain ⟨c,hc,s,hs,hc'⟩ := pk_center hf
  have hM : 0 < M := by omega
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hmp : 0 < (M : ℝ) := by linarith
  let r := 1 / (4 * (M : ℝ))
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let A := 2 - r ^ 2
  let B := 2 - r ^ 2 / 4
  let W := fun x : ℝ => 2 - (x - c) ^ 2
  have ha : 0 ≤ A := by dsimp [A]; nlinarith
  have hb : 0 ≤ B := by dsimp [B]; nlinarith
  have hnear (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hd : |x-c| ≤ r) :
      1 / 4 ≤ s * f x := by
    have hdist : |f c - f x| ≤ (L : ℝ) * |x-c| := by
      simpa only [Real.dist_eq, abs_sub_comm c x, NNReal.coe_natCast] using
        hf.2.2.1.dist_le_mul c hc x hx
    have haux : s * f c - s * f x ≤ 1 / 4 := by
      calc
        _ = s * (f c - f x) := (mul_sub _ _ _).symm
        _ ≤ |s * (f c - f x)| := le_abs_self _
        _ = |f c - f x| := by rw [abs_mul,hs,one_mul]
        _ ≤ (L : ℝ) * |x-c| := hdist
        _ ≤ (M : ℝ) * r := by gcongr
        _ = 1 / 4 := by dsimp [r]; field_simp
    linarith
  obtain ⟨a,b,hlen,hsub,hclose⟩ :
      ∃ a b : ℝ, b - a = r / 2 ∧ Set.Icc a b ⊆ Set.Icc 0 1 ∧
        ∀ x ∈ Set.Icc a b, |x-c| ≤ r/2 := by
    rcases le_total c (1/2) with h|h
    · refine ⟨c,c + r/2, by ring, ?_, ?_⟩
      · exact Set.Icc_subset_Icc hc.1 (by linarith)
      · intro x hx
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · refine ⟨c - r/2,c, by ring, ?_, ?_⟩
      · exact Set.Icc_subset_Icc (by linarith) hc.2
      · intro x hx
        exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hab : a ≤ b := by linarith
  have hW (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ W x := by
    dsimp [W]
    nlinarith [hx.1,hx.2,hc.1,hc.2]
  have hp : (Set.Icc a b).indicator (fun _ => B^N / 4) ≤
      (fun x => s * (W x ^ N * f x) + A ^ N * ‖f x‖) := by
    intro x
    change _ ≤ s * (W x ^ N * f x) + A ^ N * ‖f x‖
    rw [mul_left_comm s]
    by_cases h : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem h]
      have hx := hsub h
      have hd := hclose x h
      have hbx : B ≤ W x := by
        dsimp [B,W]
        nlinarith [sq_abs (x-c),abs_nonneg (x-c)]
      apply le_add_of_le_of_nonneg _ (by positivity)
      rw [div_eq_mul_one_div]
      exact mul_le_mul (pow_le_pow_left₀ hb hbx N) (hnear x hx (by linarith))
        (by norm_num) (pow_nonneg (hW x hx) N)
    rw [Set.indicator_of_notMem h]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have hw := hW x hx
      by_cases hdist : |x-c| ≤ r
      · exact add_nonneg (mul_nonneg (pow_nonneg hw _) (by linarith [hnear x hx hdist]))
          (by positivity)
      have hax : W x ≤ A := by
        dsimp [A,W]
        nlinarith [sq_abs (x-c)]
      have hle : -(W x ^ N * (s * f x)) ≤ A ^ N * ‖f x‖ := by
        calc
          _ ≤ |W x ^ N * (s * f x)| := neg_le_abs _
          _ = W x ^ N * ‖f x‖ := by
            rw [abs_mul,abs_of_nonneg (pow_nonneg hw _),abs_mul,hs,one_mul,Real.norm_eq_abs]
          _ ≤ _ := by gcongr
      linarith
    · have h0 : f x = 0 := by
        by_contra h'
        exact hx (hf.2.1 h')
      simp [h0]
  have hi : Integrable ((Set.Icc a b).indicator (fun _ => B^N / 4)) :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hwf : Integrable (fun x => W x ^ N * f x) := by simpa [W] using pk_int hf c N 0
  have hi1 := hwf.const_mul s
  have hi2 := hf.1.norm.const_mul (A^N)
  have hint := integral_mono hi (hi1.add hi2) hp
  change (∫ x : ℝ, (Set.Icc a b).indicator (fun _ => B^N / 4) x) ≤
    ∫ x, s * (W x ^ N * f x) + A ^ N * ‖f x‖ at hint
  rw [integral_indicator_const _ measurableSet_Icc,Real.volume_real_Icc_of_le hab, smul_eq_mul,
    hlen, integral_add hi1 hi2, integral_const_mul, integral_const_mul, hf.2.2.2.1] at hint
  have hbound : 1 ≤ r / 2 * (B ^ N / 4) - A ^ N := pk_ratio hM hN rfl hr1
  refine ⟨c,hc,?_⟩
  have hres : 1 ≤ s * (∫ x, W x ^ N * f x) := by linarith
  simpa only [abs_mul, hs, one_mul, W] using hres.trans (le_abs_self _)

private lemma pk_step {c a b d t : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (ha : |a| < t) (hb : |b| < t) (hd : |d| < t) :
    |(2 - c^2) * a + (2*c) * b - d| < 5 * t := by
  have h0 : 0 ≤ 2 - c^2 := by nlinarith [hc.1,hc.2]
  have h1 : 0 ≤ 2*c := by linarith [hc.1]
  have ha' : |(2 - c^2) * a| ≤ 2 * t := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul (by nlinarith) ha.le (abs_nonneg a) (by norm_num)
  have hb' : |(2*c)*b| ≤ 2 * t := by
    rw [abs_mul, abs_of_nonneg h1]
    exact mul_le_mul (by linarith [hc.2]) hb.le (abs_nonneg b) (by norm_num)
  rw [abs_le] at ha' hb'
  rw [abs_lt] at hd ⊢
  constructor <;> linarith

-- One additional factor consumes two degrees of the moment budget.
private lemma pk_upper {L D : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    {c δ : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1)
    (hm : ∀ i : ℕ, i ≤ D → |∫ x : ℝ, x ^ i * f x| < δ)
    (n i : ℕ) (h : i + 2*n ≤ D) :
    |∫ x : ℝ, x ^ i * (2 - (x - c) ^ 2) ^ n * f x| < 5 ^ n * δ := by
  induction n generalizing i with
  | zero => simpa using hm i (by omega)
  | succ n ih =>
    let F := fun (j : ℕ) (x : ℝ) => x ^ j * (2 - (x - c) ^ 2) ^ n * f x
    have hi (j : ℕ) : Integrable (F j) := pk_int hf c n j
    have ha := (hi i).const_mul (2 - c^2)
    have hb := (hi (i+1)).const_mul (2*c)
    have hid (x : ℝ) :
        x ^ i * (2 - (x - c) ^ 2) ^ (n+1) * f x =
          (2-c^2) * F i x + (2*c) * F (i+1) x - F (i+2) x := by
      dsimp [F]
      rw [pow_succ _ n, pow_add _ i 1, pow_add _ i 2]
      ring
    simp_rw [hid]
    have hab : Integrable (fun x => (2-c^2) * F i x + (2*c) * F (i+1) x) := ha.add hb
    rw [integral_sub hab (hi (i+2)),integral_add ha hb,
      integral_const_mul, integral_const_mul, pow_succ' (5:ℝ), mul_assoc (5:ℝ)]
    exact pk_step hc (ih i (by omega)) (ih (i+1) (by omega)) (ih (i+2) (by omega))

/-- A Lipschitz unit-mass density in absolute value has a quantitatively
detectable ordinary moment. Test it against a polynomial peaked near an
extremum and expand the polynomial one quadratic factor at a time. -/
theorem peak {L M : ℕ} {f : ℝ → ℝ} (hf : admissible L f) (hLM : L < M) :
    ∃ i : ℕ, i ≤ 2 * (4096 * M ^ 3) ∧
      (1 : ℝ) / (2 : ℝ) ^ (3 * (4096 * M ^ 3)) ≤ |∫ x : ℝ, x ^ i * f x| := by
  let N := 4096 * M ^ 3
  change ∃ i : ℕ, i ≤ 2*N ∧ (1 : ℝ) / (2 : ℝ) ^ (3*N) ≤ |∫ x : ℝ, x ^ i * f x|
  by_contra! h
  obtain ⟨c,hc,hl⟩ := pk_lower (N := N) hf hLM rfl
  have hu := pk_upper hf hc h N 0 (by omega)
  simp only [pow_zero, one_mul] at hu
  have hpow : (5 : ℝ) ^ N * (1 / (2 : ℝ) ^ (3 * N)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul, pow_mul (2:ℝ) 3 N]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5) (by norm_num : (5:ℝ) ≤ 2^3) N
  exact (not_lt_of_ge hl) (hu.trans_le hpow)

end QM


namespace QM
open OMA.S_mo_504362 MeasureTheory
open scoped Pointwise

private theorem unitWeight {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f)
    (i : ℕ) (x : ℝ) : ‖x ^ i * f x‖ ≤ ‖f x‖ := by
  by_cases hx : f x = 0
  · simp [hx]
  have h := hf.2.1 (show x ∈ Function.support f from hx)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg h.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ h.1 h.2)

theorem momBound {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f) (i : ℕ) :
    |∫ x : ℝ, x ^ i * f x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hf.1.norm
    (Filter.Eventually.of_forall (unitWeight hf i))).trans_eq hf.2.2.2.1

private theorem integrableWeighted {L : ℕ} {f : ℝ → ℝ} (hf : admissible L f) (i : ℕ) :
    Integrable (fun x : ℝ => x ^ i * f x) := by
  exact hf.1.norm.mono' ((measurable_id.pow_const i).aestronglyMeasurable.mul
    hf.1.aestronglyMeasurable) (Filter.Eventually.of_forall (unitWeight hf i))

private theorem convolutionMoment {Lf Lg : ℕ} {f g : ℝ → ℝ}
    (hf : admissible Lf f) (hg : admissible Lg g) (n : ℕ) :
    (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      (∫ x : ℝ, x ^ i * f x) * (∫ x : ℝ, x ^ (n-i) * g x)) =
      ∫ t : ℝ, t ^ n * convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t := by
  let M := ContinuousLinearMap.mul ℝ ℝ
  let F (i : ℕ) (x : ℝ) := x ^ i * f x
  let G (i : ℕ) (x : ℝ) := x ^ (n-i) * g x
  have hF (i : ℕ) : Integrable (F i) := integrableWeighted hf i
  have hG (i : ℕ) : Integrable (G i) := integrableWeighted hg (n-i)
  let H (i : ℕ) (t : ℝ) := (n.choose i : ℝ) * convolution (F i) (G i) M volume t
  have hH (i : ℕ) : Integrable (H i) :=
    ((hF i).integrable_convolution M (hG i)).const_mul _
  have hAE : ∀ᵐ t : ℝ, ∀ i : ℕ, ConvolutionExistsAt (F i) (G i) t M volume :=
    ae_all_iff.mpr fun i => (hF i).ae_convolution_exists M (hG i)
  calc
    _ = ∑ i ∈ Finset.range (n+1), ∫ t : ℝ, H i t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold H
      rw [integral_const_mul, integral_convolution M (hF i) (hG i), mul_assoc]
      rfl
    _ = ∫ t : ℝ, ∑ i ∈ Finset.range (n+1), H i t :=
      (integral_finsetSum _ (fun i _ => hH i)).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [hAE] with t ht
      let A (i : ℕ) (x : ℝ) := (n.choose i : ℝ) * M (F i x) (G i (t-x))
      have hA (i : ℕ) : Integrable (A i) := (ht i).integrable.const_mul _
      calc
        _ = ∑ i ∈ Finset.range (n+1), ∫ x : ℝ, A i x := by
          refine Finset.sum_congr rfl fun i _ => ?_
          unfold A
          rw [integral_const_mul]
          rfl
        _ = ∫ x : ℝ, ∑ i ∈ Finset.range (n+1), A i x :=
          (integral_finsetSum _ (fun i _ => hA i)).symm
        _ = _ := by
          rw [convolution_def, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          have hp := add_pow x (t-x) n
          rw [add_sub_cancel] at hp
          simp only [hp, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [A, M, F, G, ContinuousLinearMap.mul_apply']
          ring

theorem convBound {Lf Lg : ℕ} {f g : ℝ → ℝ} (hf : admissible Lf f)
    (hg : admissible Lg g) (n : ℕ) :
    |∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      (∫ x : ℝ, x ^ i * f x) * (∫ x : ℝ, x ^ (n-i) * g x)| ≤
      2^n * (∫ t, ‖convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t‖) := by
  rw [convolutionMoment hf hg, ← integral_const_mul, ← Real.norm_eq_abs]
  let M := ContinuousLinearMap.mul ℝ ℝ
  have h := hf.1.integrable_convolution M hg.1
  refine norm_integral_le_of_norm_le (h.norm.const_mul _) ?_
  filter_upwards with t
  by_cases ht : convolution f g M volume t = 0
  · simp [show convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume t = 0 from ht]
  have hs : t ∈ Function.support f + Function.support g :=
    support_convolution_subset M (show t ∈ Function.support (convolution f g M volume) from ht)
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hs
  have h0 := add_nonneg (hf.2.1 hx).1 (hg.2.1 hy).1
  have h2 : x+y ≤ 2 := by
    linarith only [(hf.2.1 hx).2, (hg.2.1 hy).2]
  rw [norm_mul, norm_pow, Real.norm_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h2 n) (norm_nonneg _)

end QM


namespace QM

open OMA.S_mo_504362 MeasureTheory

noncomputable def δ (e : ℕ) : ℝ := 1 / 2 ^ e

lemma δpos (e : ℕ) : 0 < δ e := by unfold δ; positivity

lemma δanti {e f : ℕ} (h : e ≤ f) : δ f ≤ δ e :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h)

lemma δstep (e d : ℕ) :
    δ e * δ e = 2 * (2 : ℝ) ^ d * δ (2 * e + d + 1) := by
  unfold δ
  rw [two_mul e, pow_add, pow_add, pow_add]
  field_simp

/-- Separate the summand with index a, bounding the aggregate of all remaining
terms using the total mass of the binomial coefficients. -/
lemma isolate (u v : ℕ → ℝ) {a b n : ℕ} (hn : a + b = n)
    (B t : ℝ) (ht : 0 ≤ t)
    (h : |∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * u i * v (n-i)| ≤ 2^n * B)
    (hoff : ∀ i, i ≤ n → i ≠ a → |u i| * |v (n-i)| ≤ t) :
    |u a| * |v b| ≤ (2:ℝ)^n * B + (2:ℝ)^n * t := by
  let s := Finset.range (n+1)
  let w (i : ℕ) := (n.choose i : ℝ) * u i * v (n-i)
  have ha : a ∈ s := Finset.mem_range.mpr (by omega)
  have lower : |u a| * |v b| ≤ |w a| := by
    have hc : (1:ℝ) ≤ n.choose a := by
      exact_mod_cast Nat.choose_pos (show a ≤ n by omega)
    dsimp [w]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.choose a : ℝ)),
      show n - a = b by omega, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hc
  have upper : |∑ i ∈ s.erase a, w i| ≤ (2:ℝ)^n * t := by
    refine (Finset.abs_sum_le_sum_abs w _).trans ?_
    calc
      _ ≤ ∑ i ∈ s.erase a, (n.choose i : ℝ) * t := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hia, his⟩ := Finset.mem_erase.mp hi
        dsimp [w]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n.choose i : ℝ)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hoff i (Nat.le_of_lt_succ (Finset.mem_range.mp his)) hia)
          (by positivity)
      _ ≤ ∑ i ∈ s, (n.choose i : ℝ) * t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
  have tri := abs_sub (∑ i ∈ s, w i) (∑ i ∈ s.erase a, w i)
  have he : (∑ i ∈ s, w i) - (∑ i ∈ s.erase a, w i) = w a := by
    rw [← Finset.sum_erase_add s w ha, add_sub_cancel_left]
  rw [he] at tri
  exact lower.trans (tri.trans (add_le_add h upper))

def cost (D E n : ℕ) := (E + D + 1) * 2 ^ (n + 1)

lemma cost_step (D E k n : ℕ) (hk : k < n) :
    cost D (2*E + D + 1) k ≤ cost D E n := by
  unfold cost
  rw [show 2 * E + D + 1 + D + 1 = (E + D + 1)*2 by omega, mul_assoc,
    ← pow_succ' (2:ℕ) (k+1)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Large moments cannot cancel at every order. If they cancel at a+b, one
smaller index must support a large enough moment to repeat the argument. -/
theorem descend (u v : ℕ → ℝ) (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1)
    (B : ℝ) (bound : ∀ n : ℕ,
      |∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * u i * v (n-i)| ≤ 2^n * B)
    (D n : ℕ) (hn : n ≤ D) (a b E : ℕ) (hab : a+b=n)
    (hau : δ E ≤ |u a|) (hbv : δ E ≤ |v b|) : δ (cost D E n) ≤ B := by
  induction n using Nat.strong_induction_on generalizing a b E with
  | h n ih =>
    by_contra! hsmall
    let F := 2 * E + D + 1
    have hf : δ F ≤ δ E := δanti (by unfold F; omega)
    have hb : B < δ F := by
      refine hsmall.trans_le (δanti ?_)
      have hp : 2 ≤ (2:ℕ)^(n+1) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ n+1 by omega)
      exact le_trans (by unfold F; omega : F ≤ (E+D+1)*2) (Nat.mul_le_mul_left _ hp)
    have hoff (i : ℕ) (hi : i ≤ n) (hia : i ≠ a) : |u i| * |v (n-i)| ≤ δ F := by
      rcases lt_or_gt_of_ne hia with hia | hia
      · have hs : |u i| ≤ δ F := by
          by_contra! hbig
          have hl := ih (i+b) (by omega) (by omega) i b F rfl hbig.le (hf.trans hbv)
          exact not_le_of_gt hsmall ((δanti (cost_step D E (i+b) n (by omega))).trans hl)
        simpa using mul_le_mul hs (hv (n-i)) (abs_nonneg _) (δpos F).le
      · have hs : |v (n-i)| ≤ δ F := by
          by_contra! hbig
          have hl := ih (a+(n-i)) (by omega) (by omega) a (n-i) F rfl (hf.trans hau) hbig.le
          exact not_le_of_gt hsmall ((δanti (cost_step D E (a+(n-i)) n (by omega))).trans hl)
        simpa using mul_le_mul (hu i) hs (abs_nonneg _) (by norm_num)
    have htop := isolate u v hab B (δ F) (δpos F).le (bound n) hoff
    have hbot := mul_le_mul hau hbv (δpos E).le (abs_nonneg _)
    rw [δstep E D] at hbot
    have hp := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn) (δpos F).le
    have hq := mul_lt_mul_of_pos_left hb (by positivity : 0 < (2:ℝ)^n)
    change 2 * (2:ℝ)^D * δ F ≤ _ at hbot
    linarith only [htop, hbot, hp, hq]

def exponent (p : ℕ × ℕ) : ℕ :=
  let N := 4096 * (p.1 + p.2 + 1) ^ 3
  cost (4*N) (3*N) (4*N)

lemma computable_exponent : Computable exponent := by
  have pp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hn : Primrec (fun p : ℕ × ℕ => 4096 * (p.1 + p.2 + 1) ^ 3) :=
    Primrec.nat_mul.comp (Primrec.const 4096) (pp.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1))
      (Primrec.const 3))
  have hD := Primrec.nat_mul.comp (Primrec.const 4) hn
  have hE := Primrec.nat_mul.comp (Primrec.const 3) hn
  exact (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp hE hD) (Primrec.const 1))
    (pp.comp (Primrec.const 2) (Primrec.nat_add.comp hD (Primrec.const 1)))).to_comp

end QM

open OMA.S_mo_504362 QM MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_504362.main := by
  refine ⟨QM.exponent, computable_exponent, ?_⟩
  intro Lf Lg f g hf hg
  let M := Lf + Lg + 1
  let N := 4096 * M ^ 3
  obtain ⟨a,ha,hau⟩ := peak (M := M) hf (by unfold M; omega)
  obtain ⟨b,hb,hbv⟩ := peak (M := M) hg (by unfold M; omega)
  change a ≤ 2 * N at ha
  change b ≤ 2 * N at hb
  have hn : a + b ≤ 4 * N := by omega
  have hcost : cost (4*N) (3*N) (a+b) ≤ cost (4*N) (3*N) (4*N) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hn))
  exact (δanti hcost).trans (descend
    (fun i : ℕ => ∫ x : ℝ, x ^ i * f x) (fun i : ℕ => ∫ x : ℝ, x ^ i * g x)
    (momBound hf) (momBound hg) _ (convBound hf hg) (4*N) (a+b) hn a b (3*N) rfl hau hbv)
