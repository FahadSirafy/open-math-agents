import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3
import Mathlib

/-! Refine the dyadic prime and digit counts of #164719 and #240852 for a fixed
modulus and a half-length digit condition. The sharper per-digit fraction for
primes at least five leaves exponential decay in the prescribed cutoff. -/

open Finset

namespace OMA.Erdos396DigitSieve

open Finset

theorem sameDigits {x y p : ℕ} (d : ℕ)
    (h : ∀ j < d, x / p^j % p = y / p^j % p) : x % p^d = y % p^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [pow_succ, Nat.mod_mul, Nat.mod_mul, ih (fun j hj => h j (by omega)), h d (by omega)]

theorem prime_count (k M T p d : ℕ) (hp : p.Prime) (hp2 : 5 ≤ p) (hM : 0 < M)
    (hcop : ¬ p ∣ M) (hT : p^(d+1) ≤ T) :
    ((((range T).filter fun t => (M*(t+1)-1) % p ≤ k ∧
        ∀ s < d+1, 2*((M*(t+1)-1)/p^s % p) < p).card : ℕ) : ℚ)
      ≤ 2*((k:ℚ)+1)*(T:ℚ)*(3/5:ℚ)^d/(p:ℚ) := by
  classical
  let Q := p^(d+1)
  let b := (p+1)/2
  let n := fun t : ℕ => M*(t+1)-1
  let S := (range T).filter fun t => (M*(t+1)-1) % p ≤ k ∧
        ∀ s < d+1, 2*((M*(t+1)-1)/p^s % p) < p
  change (S.card : ℚ) ≤ _
  have spec (t : S) := (Finset.mem_filter.mp t.property)
  have unit (t : S) : n t % p < k+1 := by
    have := (spec t).2.1
    change (M*(t.val+1)-1) % p < k+1
    omega
  let f (t : S) : Fin (T/Q+1) × Fin (k+1) × (Fin d → Fin b) :=
    (⟨t.val/Q, by
        have := Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp (spec t).1)) (c := Q)
        omega⟩,
     ⟨n t % p, unit t⟩,
     fun j => ⟨n t / p^(j.val+1) % p, by
        have := (spec t).2.2 (j.val+1) (by omega)
        dsimp [b]
        change 2*((M*(t.val+1)-1)/p^(j.val+1) % p) < p at this
        change (M*(t.val+1)-1)/p^(j.val+1) % p < (p+1)/2
        omega⟩)
  have inj : Function.Injective f := by
    intro x y he
    have hq := congrArg (fun z => z.1.val) he
    have hd := congrArg (fun z => z.2.1.val) he
    have h : n x ≡ n y [MOD Q] := by
      apply sameDigits
      intro j hj
      cases j with
      | zero => simpa [f] using hd
      | succ j => exact congrArg (fun z => (z.2.2 ⟨j, by omega⟩).val) he
    have hr (z : ℕ) : n z + 1 = M*(z+1) := by
      exact Nat.sub_add_cancel (Nat.mul_pos hM (by omega : 0 < z+1))
    have hm := h.add_right 1
    rw [hr, hr] at hm
    have cp : Q.Coprime M := (hp.coprime_iff_not_dvd.mpr hcop).pow_left _
    have ht := (Nat.ModEq.cancel_left_of_coprime cp hm).add_right_cancel' 1
    apply Subtype.ext
    change x.val % Q = y.val % Q at ht
    change x.val/Q = y.val/Q at hq
    have hx := Nat.mod_add_div x.val Q
    have hy := Nat.mod_add_div y.val Q
    rw [ht, hq] at hx
    omega
  have count := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun] at count
  have hblock : (T/Q+1)*Q ≤ 2*T := by
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self T Q
    change Q ≤ T at hT
    omega
  have small : 5*b ≤ 3*p := by dsimp [b]; omega
  have hs : (b:ℚ)^d ≤ ((3/5:ℚ)*p)^d := by
    apply pow_le_pow_left₀ (by positivity)
    have hh : 5*(b:ℚ) ≤ 3*p := by exact_mod_cast small
    linarith
  have hb : ((T/Q+1:ℕ):ℚ)*p^(d+1) ≤ 2*T := by exact_mod_cast hblock
  have pos : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hcn : (S.card:ℚ) ≤ ((T/Q+1:ℕ):ℚ)*((k:ℚ)+1)*(b:ℚ)^d := by
    push_cast
    exact_mod_cast (by simpa [mul_assoc] using count : S.card ≤ (T/Q+1)*(k+1)*b^d)
  have hlast := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((T/Q+1:ℕ):ℚ)*((k:ℚ)+1))
  rw [mul_pow] at hlast
  calc
    _ ≤ _ := hcn.trans hlast
    _ = (((T/Q+1:ℕ):ℚ)*p^(d+1))*(((k:ℚ)+1)*(3/5:ℚ)^d)/p := by
      field_simp; ring
    _ ≤ (2*(T:ℚ))*(((k:ℚ)+1)*(3/5:ℚ)^d)/p := by gcongr
    _ = _ := by ring

theorem block_count (a : ℕ) :
    a * ((range (2^(a+1))).filter (fun p => p.Prime ∧ 2^a ≤ p)).card ≤ 2^(a+2) := by
  set S := (range (2^(a+1))).filter (fun p => p.Prime ∧ 2^a ≤ p) with hS
  have h1 : (2^a)^S.card ≤ ∏ p ∈ S, p := by
    apply Finset.pow_card_le_prod
    intro p hp
    exact (Finset.mem_filter.mp hp).2.2
  have h2 : ∏ p ∈ S, p ≤ primorial (2^(a+1)) := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have := Finset.mem_range.mp hp'.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'.2.1⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  have h3 := primorial_le_four_pow (2^(a+1))
  have h4 : 2^(a*S.card) ≤ 2^(2^(a+2)) := by
    calc 2^(a*S.card) = (2^a)^S.card := by rw [pow_mul]
      _ ≤ 4^(2^(a+1)) := h1.trans (h2.trans h3)
      _ = 2^(2^(a+2)) := by
        rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
        congr 1
        ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h4

end OMA.Erdos396DigitSieve


private theorem decay (d : ℕ) : (9/10 : ℚ)^d * ((d:ℚ)+2)^2 ≤ 128 := by
  by_cases h : d < 17
  · interval_cases d <;> norm_num
  · have hd : 17 ≤ d := by omega
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d hd ih =>
      have hdq : (17:ℚ) ≤ d := by exact_mod_cast hd
      have hh : (9/10:ℚ)*((d:ℚ)+3)^2 ≤ ((d:ℚ)+2)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hdq) (show (0:ℚ) ≤ d by positivity)]
      push_cast
      rw [pow_succ]
      calc (9/10:ℚ)^d*(9/10)*((d:ℚ)+1+2)^2 = (9/10:ℚ)^d*((9/10)*((d:ℚ)+3)^2) := by ring
           _ ≤ (9/10:ℚ)^d*((d:ℚ)+2)^2 := mul_le_mul_of_nonneg_left hh (by positivity)
           _ ≤ 128 := ih (by omega)

private theorem weighted (P : Finset ℕ) (k T u X : ℕ) (hu : 8 ≤ u)
    (hp : ∀ p ∈ P, p.Prime ∧ 5 ≤ p ∧ p^u ≤ X)
    (bad : ℕ → Finset ℕ)
    (hbad : ∀ p ∈ P, ((bad p).card : ℚ) ≤
        2*((k:ℚ)+1)*T*(3/5:ℚ)^(Nat.log p X/2-1)/p) :
    ((P.biUnion bad).card : ℚ) ≤ 384*((k:ℚ)+1)*T*(2/3:ℚ)^(u/2) := by
  classical
  rcases P.eq_empty_or_nonempty with hP | ⟨p0,hp0⟩
  · simp only [hP, biUnion_empty, card_empty, Nat.cast_zero]
    positivity
  have hx : 0 < X := lt_of_lt_of_le (pow_pos (hp p0 hp0).1.pos u) (hp p0 hp0).2.2
  let L := Nat.log 2 X
  let A := L/u
  let W := 1536*((k:ℚ)+1)*T*(2/3:ℚ)^(u/2)
  let G := fun a : ℕ => W*((a:ℚ)+1)^2/((L:ℚ)^2*2^a)
  have lower (p : ℕ) (hpp : p ∈ P) : Nat.log 2 p * u ≤ L := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc 2^(Nat.log 2 p*u) = (2^(Nat.log 2 p))^u := by rw [pow_mul]
         _ ≤ p^u := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (hp p hpp).1.ne_zero) u
         _ ≤ X := (hp p hpp).2.2
  have hL : 0 < L := by
    have := lower _ hp0
    have ht := Nat.log_pos (by decide : 1 < 2) (hp p0 hp0).1.two_le
    nlinarith
  have hLq : (0:ℚ)<L := by exact_mod_cast hL
  have hper (p : ℕ) (hpp : p ∈ P) : ((bad p).card:ℚ) ≤ G (Nat.log 2 p) := by
    obtain ⟨pr,large,pu⟩ := hp p hpp
    let a := Nat.log 2 p
    let d := Nat.log p X/2-1
    have hul := Nat.le_log_of_pow_le pr.one_lt pu
    have he : u/2 ≤ d+1 := by dsimp [d]; omega
    have hE : (2/3:ℚ)^d ≤ (3/2)*(2/3:ℚ)^(u/2) := by
      have h' := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 2/3) (by norm_num : (2/3:ℚ) ≤ 1) he
      rw [pow_succ] at h'; linarith
    have bd' : L < (a+1)*(Nat.log p X+1) := by
      apply Nat.log_lt_of_lt_pow hx.ne'
      rw [pow_mul]
      exact (Nat.lt_pow_succ_log_self pr.one_lt X).trans_le
        (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le _)
    have bd : L ≤ 2*((a+1)*(d+2)) := by
      have hz : Nat.log p X+1 ≤ 2*(d+2) := by dsimp [d]; omega
      exact bd'.le.trans ((Nat.mul_le_mul_left (a+1) hz).trans_eq (by ring))
    have bdq : (L:ℚ) ≤ 2*(((a:ℚ)+1)*((d:ℚ)+2)) := by exact_mod_cast bd
    have bd2 := pow_le_pow_left₀ hLq.le bdq 2
    have b1 := mul_le_mul_of_nonneg_left bd2 (show 0 ≤ (3/5:ℚ)^d by positivity)
    have b2 := mul_le_mul_of_nonneg_left (decay d) (show 0 ≤ (2/3:ℚ)^d by positivity)
    have b3 : (3/5:ℚ)^d * ((d:ℚ)+2)^2 ≤ 192*(2/3:ℚ)^(u/2) := by
      rw [show (3/5:ℚ) = (2/3)*(9/10) by norm_num, mul_pow]
      linarith only [b2,hE,show (2/3:ℚ)^d*((9/10:ℚ)^d*((d:ℚ)+2)^2) = ((2/3:ℚ)^d*(9/10:ℚ)^d)*((d:ℚ)+2)^2 by ring]
    have b4 : (3/5:ℚ)^d*(L:ℚ)^2 ≤ 768*(2/3:ℚ)^(u/2)*((a:ℚ)+1)^2 := by
      calc _ ≤ (3/5:ℚ)^d*(2*(((a:ℚ)+1)*((d:ℚ)+2)))^2 := b1
           _ = (4*((a:ℚ)+1)^2)*((3/5:ℚ)^d*((d:ℚ)+2)^2) := by ring
           _ ≤ (4*((a:ℚ)+1)^2)*(192*(2/3:ℚ)^(u/2)) := by gcongr
           _ = _ := by ring
    have pa : (2:ℚ)^a ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 pr.ne_zero
    apply (hbad p hpp).trans
    dsimp only [G,W]
    change 2*((k:ℚ)+1)*T*(3/5:ℚ)^d/p ≤ 1536*((k:ℚ)+1)*T*(2/3:ℚ)^(u/2)*((a:ℚ)+1)^2/((L:ℚ)^2*2^a)
    rw [div_le_div_iff₀ (by exact_mod_cast pr.pos) (by positivity)]
    calc _ = (2*((k:ℚ)+1)*T)*((3/5:ℚ)^d*(L:ℚ)^2)*(2:ℚ)^a := by ring
         _ ≤ (2*((k:ℚ)+1)*T)*(768*(2/3:ℚ)^(u/2)*((a:ℚ)+1)^2)*(p:ℚ) := by gcongr
         _ = _ := by ring
  have hmaps (p : ℕ) (hpp : p ∈ P) : Nat.log 2 p ∈ Icc 1 A :=
    mem_Icc.mpr ⟨Nat.log_pos (by decide) (hp p hpp).1.two_le,
      (Nat.le_div_iff_mul_le (by omega : 0<u)).mpr (lower p hpp)⟩
  have hfib (a : ℕ) (ha : a ∈ Icc 1 A) :
      ∑ p ∈ P with Nat.log 2 p = a, G (Nat.log 2 p) ≤ 16*W*A/(L:ℚ)^2 := by
    obtain ⟨ha1,haA⟩ := mem_Icc.mp ha
    rw [sum_congr rfl (fun p hp' => show G (Nat.log 2 p) = G a by rw [(mem_filter.mp hp').2])]
    rw [sum_const,nsmul_eq_mul]
    let c := (P.filter (fun p => Nat.log 2 p = a)).card
    have hsub : P.filter (fun p => Nat.log 2 p = a) ⊆
        (range (2^(a+1))).filter (fun p => p.Prime ∧ 2^a ≤ p) := by
      intro p hx'
      obtain ⟨hmem,he⟩ := mem_filter.mp hx'
      obtain ⟨pr,_,_⟩ := hp p hmem
      rw [← he]
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_pow_succ_log_self (by decide) p),pr,Nat.pow_log_le_self _ pr.ne_zero⟩
    have hca := (Nat.mul_le_mul_left a (card_le_card hsub)).trans (OMA.Erdos396DigitSieve.block_count a)
    change a*c ≤ 2^(a+2) at hca
    have hc : c*(a+1)^2 ≤ 16*A*2^a := by
      rw [pow_add] at hca
      calc c*(a+1)^2 ≤ c*(4*a*a) := Nat.mul_le_mul_left _ (by nlinarith)
           _ = 4*a*(a*c) := by ring
           _ ≤ 4*a*(2^a*2^2) := Nat.mul_le_mul_left _ hca
           _ ≤ 16*A*2^a := by nlinarith [Nat.mul_le_mul_right (2^a) haA]
    have hcq : (c:ℚ)*((a:ℚ)+1)^2 ≤ 16*(A:ℚ)*2^a := by exact_mod_cast hc
    change (c:ℚ)*G a ≤ _
    have hw : (0:ℚ) ≤ W := by dsimp [W]; positivity
    calc (c:ℚ)*G a = W*((c:ℚ)*((a:ℚ)+1)^2)/((L:ℚ)^2*2^a) := by dsimp [G]; ring
         _ ≤ W*(16*(A:ℚ)*2^a)/((L:ℚ)^2*2^a) := by gcongr
         _ = _ := by field_simp
  have hsum : ((P.biUnion bad).card:ℚ) ≤ (A:ℚ)*(16*W*A/(L:ℚ)^2) := by
    calc ((P.biUnion bad).card:ℚ) ≤ ((∑ p ∈ P, (bad p).card : ℕ):ℚ) := by exact_mod_cast card_biUnion_le
         _ = ∑ p ∈ P, ((bad p).card:ℚ) := by push_cast; rfl
         _ ≤ ∑ p ∈ P, G (Nat.log 2 p) := sum_le_sum hper
         _ = ∑ a ∈ Icc 1 A, ∑ p ∈ P with Nat.log 2 p = a, G (Nat.log 2 p) := (sum_fiberwise_of_maps_to hmaps _).symm
         _ ≤ ∑ a ∈ Icc 1 A, 16*W*A/(L:ℚ)^2 := sum_le_sum hfib
         _ = _ := by rw [sum_const,Nat.card_Icc,nsmul_eq_mul]; push_cast; ring
  have hAL : A*8 ≤ L := (Nat.mul_le_mul_left A hu).trans (Nat.div_mul_le_self L u)
  have hALq : (A:ℚ)*8 ≤ L := by exact_mod_cast hAL
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (A:ℚ)*8) hALq 2
  apply hsum.trans
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0<(L:ℚ)^2)]
  dsimp only [W]
  have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 384*((k:ℚ)+1)*T*(2/3:ℚ)^(u/2) by positivity)
  linarith only [this]
private theorem lowOfNoCarry {p q r : ℕ}
    (h : ¬ p^(r+1) ≤ 2*(q % p^(r+1))) : 2*(q/p^r%p) < p := by
  rw [pow_succ, Nat.mod_mul] at h
  by_contra! hb
  have hmul := Nat.mul_le_mul_left (p^r) hb
  apply h
  calc p^r*p ≤ p^r*(2*(q/p^r%p)) := hmul
       _ = 2*(p^r*(q/p^r%p)) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R3.H3 := by
  classical
  intro k P u Q hP hu hQ hsupp δ hδ
  refine ⟨Q^2+1, ?_⟩
  intro X hX
  let T := (X+1)/Q
  let primes := (range (X+1)).filter fun p => p.Prime ∧ P<p ∧ p^u ≤ X
  let nval := fun t : ℕ => Q*(t+1)-1
  let spec := fun n : ℕ => Q ∣ n+1 ∧ ∃ p : ℕ, p.Prime ∧ P<p ∧ p^u ≤ X ∧
    ∃ i : ℕ, i≤k ∧ p∣n-i ∧ ∀ j : ℕ, 1≤j → p^(2*(j+1))≤X → ¬p^j≤2*(((n-i)/p)%p^j)
  let S := (Ioc k X).filter spec
  change (S.card : ℚ) ≤ _
  have ht (n : ℕ) (hn : n ∈ S) : (n+1)/Q-1 < T ∧ nval ((n+1)/Q-1) = n := by
    obtain ⟨hx,hd,_⟩ := mem_filter.mp hn
    have hm := Nat.mul_div_cancel' hd
    have hp : 1 ≤ (n+1)/Q := (Nat.le_div_iff_mul_le hQ).mpr
      (by simpa only [one_mul] using Nat.le_of_dvd (Nat.succ_pos n) hd)
    refine ⟨?_, ?_⟩
    · have := Nat.div_le_div_right (c:=Q) (Nat.add_le_add_right (mem_Ioc.mp hx).2 1)
      change (n+1)/Q-1 < (X+1)/Q
      omega
    · dsimp [nval]
      rw [Nat.sub_add_cancel hp,hm]
      omega
  have inj (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S)
      (he : (a+1)/Q-1 = (b+1)/Q-1) : a=b := by
    rw [← (ht a ha).2, ← (ht b hb).2, he]
  have hTq : (T:ℚ) ≤ 2*((X:ℚ)/Q) := by
    have hb : T*Q ≤ 2*X := (Nat.div_mul_le_self _ _).trans (by omega)
    have hq : (0:ℚ)<Q := by exact_mod_cast hQ
    rw [← mul_div_assoc,le_div_iff₀ hq]
    exact_mod_cast hb
  have hsX : Nat.sqrt X ≤ T := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    have hq : Q ≤ Nat.sqrt X := Nat.le_sqrt'.mpr (by omega)
    have hh := Nat.mul_le_mul_left (Nat.sqrt X) hq
    have sq : (Nat.sqrt X)^2 ≤ X := Nat.le_sqrt'.mp (Nat.le_refl _)
    nlinarith
  have smallCase : (S.card:ℚ) ≤ T := by
    have : S.card ≤ (range T).card := card_le_card_of_injOn
      (fun n => (n+1)/Q-1) (fun n hn => mem_range.mpr (ht n hn).1) inj
    exact_mod_cast (by simpa using this : S.card ≤ T)
  have hscale : (0:ℚ) ≤ (X:ℚ)/Q := by positivity
  by_cases hu8 : 8 ≤ u
  · let bad (p:ℕ) := (range T).filter fun t => nval t % p ≤ k ∧
        ∀ s < (Nat.log p X/2-1)+1, 2*(nval t / p^s % p) < p
    have hmem (p : ℕ) (hp : p ∈ primes) : p.Prime ∧ 5 ≤ p ∧ p^u ≤ X := by
      obtain ⟨_,pr,hpp,pu⟩ := mem_filter.mp hp
      exact ⟨pr,by omega,pu⟩
    have counts := weighted primes k T u X hu8 hmem bad (by
      intro p hp
      obtain ⟨_,pr,hpp,pu⟩ := mem_filter.mp hp
      have hul := Nat.le_log_of_pow_le pr.one_lt pu
      have hd : Nat.log p X/2-1+1 = Nat.log p X/2 := by omega
      apply OMA.Erdos396DigitSieve.prime_count k Q T p _ pr (by omega) hQ
        (fun hc => (Nat.not_le_of_gt hpp) (hsupp p pr hc))
      rw [hd]
      apply le_trans _ hsX
      apply Nat.le_sqrt'.mpr
      rw [← pow_mul]
      exact (Nat.pow_le_pow_right pr.pos (by omega : (Nat.log p X / 2)*2 ≤ Nat.log p X)).trans
        (Nat.pow_log_le_self _ (by omega)))
    have card' : S.card ≤ (primes.biUnion bad).card := by
      apply card_le_card_of_injOn (fun n => (n+1)/Q-1) _ inj
      intro n hn
      obtain ⟨inX,_,p,pr,hpp,pu,i,hi,hd,hnc⟩ := mem_filter.mp hn
      have pi : i<p := by omega
      have nle : i≤n := by have := (mem_Ioc.mp inX).1; omega
      have hmod := (Nat.modEq_iff_dvd' nle).mpr hd
      have hrem : n%p = i := by
        rw [← show i%p = n%p from hmod,Nat.mod_eq_of_lt pi]
      have hdiv : (n-i)/p = n/p := by
        have he := Nat.mod_add_div n p
        rw [hrem] at he
        rw [show n-i=p*(n/p) by omega,Nat.mul_div_cancel_left _ pr.pos]
      have hpX : p ≤ X := (Nat.le_self_pow (by omega : u ≠ 0) p).trans pu
      refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega),pr,hpp,pu⟩,
        mem_filter.mpr ⟨mem_range.mpr (ht n hn).1,?_⟩⟩
      rw [(ht n hn).2]
      refine ⟨hrem.le.trans hi, ?_⟩
      intro s hs
      cases s with
      | zero => simp only [pow_zero,Nat.div_one,hrem]; omega
      | succ r =>
        have hb : 2*((r+1)+1) ≤ Nat.log p X := by omega
        have hc := lowOfNoCarry (hnc (r+1) (by omega)
          ((Nat.pow_le_pow_right pr.pos hb).trans (Nat.pow_log_le_self _ (by omega))))
        rw [hdiv,Nat.div_div_eq_div_mul,←pow_succ'] at hc
        exact hc
    have hcard : (S.card:ℚ) ≤ (primes.biUnion bad).card := by exact_mod_cast card'
    apply (hcard.trans counts).trans
    calc 384*((k:ℚ)+1)*T*(2/3:ℚ)^(u/2) ≤ 384*((k:ℚ)+1)*(2*((X:ℚ)/Q))*(2/3:ℚ)^(u/2) := by gcongr
         _ = (768*((k:ℚ)+1)*(2/3:ℚ)^(u/2))*((X:ℚ)/Q) := by ring
         _ ≤ _ := by gcongr; nlinarith [show 0 ≤ ((k:ℚ)+1)*(2/3:ℚ)^(u/2) by positivity]
  · have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 2/3)
        (by norm_num : (2/3:ℚ) ≤ 1) (show u/2≤4 by omega)
    norm_num at hpow
    apply (smallCase.trans hTq).trans
    apply mul_le_mul_of_nonneg_right _ hscale
    nlinarith [mul_nonneg (show (0:ℚ)≤k by positivity) (show 0≤(2/3:ℚ)^(u/2) by positivity)]
