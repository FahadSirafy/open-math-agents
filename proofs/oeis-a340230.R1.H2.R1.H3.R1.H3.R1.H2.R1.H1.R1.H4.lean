import OMAReductions.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! The divisor-chain bounds and exact-enumeration soundness below are adapted from the merged sibling proof in https://github.com/lefttosolve2/open-math-agents/pull/199290. -/

section

namespace A340230

/-- The factorization tree indexed by its exact divisor count. Its prime factors increase. -/
inductive DivisorChain : ℕ → ℕ → ℕ → Prop
  | one (lo : ℕ) : DivisorChain lo 1 1
  | step {lo p e t u : ℕ} (prime : p.Prime) (lower : lo ≤ p) (positive : 0 < e)
      (tail : DivisorChain (p+1) t u) :
      DivisorChain lo ((e+1)*t) (p^e*u)

/-- Peeling the entire power of the least prime gives every integer an entry in the tree. -/
theorem divisorChain_of_pos (n lo : ℕ) (hn : n ≠ 0)
    (rough : ∀ p : ℕ, p.Prime → p ∣ n → lo ≤ p) : DivisorChain lo n.divisors.card n := by
  induction n using Nat.strong_induction_on generalizing lo with
  | h n ih =>
    by_cases h1 : n=1
    · subst n
      simpa using DivisorChain.one lo
    let p := n.minFac
    let e := n.factorization p
    let u := n / p^e
    have hp : p.Prime := Nat.minFac_prime h1
    have hpn : p ∣ n := Nat.minFac_dvd n
    have he : 0 < e := hp.factorization_pos_of_dvd hn hpn
    have hu : 0 < u := Nat.ordCompl_pos p hn
    have hnot : ¬p ∣ u := Nat.not_dvd_ordCompl hp hn
    have hm : p^e*u = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have ht : n.divisors.card = (e+1)*u.divisors.card := by
      conv_lhs => rw [←hm]
      rw [((Nat.coprime_ordCompl hp hn).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hp]
      simp [u,e]
    have hlt : u < n := by
      rw [←hm]
      have big : 1 < p^e := hp.one_lt.trans_le (Nat.le_self_pow he.ne' p)
      simpa using Nat.mul_lt_mul_of_pos_right big hu
    have htail (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : p+1 ≤ q := by
      have le : p ≤ q := Nat.minFac_le_of_dvd hq.two_le (hd.trans (Nat.ordCompl_dvd n p))
      have ne : q ≠ p := by rintro rfl; exact hnot hd
      omega
    have c := DivisorChain.step hp (rough p hp hpn) he (ih u hlt (p+1) hu.ne' htail)
    rwa [←ht,hm] at c

/-- A single bound serves arbitrary multiplicative partitions, including 3 times a power of 2. -/
theorem DivisorChain.exponent_bound {lo t n : ℕ} (c : DivisorChain lo t n) :
    ∃ s : ℕ, t ≤ 2^s ∧ lo^s ≤ n := by
  induction c with
  | one => exact ⟨0,by simp,by simp⟩
  | @step lo p e t u hp hlo he tail ih =>
    obtain ⟨s,hd,hs⟩ := ih
    refine ⟨e+s,?_,?_⟩
    · rw [pow_add]
      exact Nat.mul_le_mul Nat.lt_two_pow_self hd
    · rw [pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hlo _)
        ((Nat.pow_le_pow_left (by omega : lo ≤ p+1) _).trans hs)

/-- To demand h prime factors it suffices that h-1 factors could not supply t divisors. -/
theorem DivisorChain.rough_power {lo t n h : ℕ} (c : DivisorChain lo t n) (positive : 0 < lo)
    (needed : h = 0 ∨ 2^(h-1) < t) : lo^h ≤ n := by
  obtain ⟨s,ht,hn⟩ := c.exponent_bound
  have hle : h ≤ s := by
    rcases needed with h0 | hneed
    · omega
    · by_contra! hbad
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ h-1 by omega)
      omega
  exact (Nat.pow_le_pow_right positive hle).trans hn

/-- A prime divisor of the divisor count forces a prime power in the integer. -/
theorem DivisorChain.forced_power {ℓ lo t n : ℕ} (hℓ : ℓ.Prime) (chain : DivisorChain lo t n)
    (hd : ℓ ∣ t) : ∃ p, p.Prime ∧ p^(ℓ-1) ∣ n := by
  induction chain with
  | one => exact False.elim (hℓ.not_dvd_one hd)
  | @step lo p e t r hp hlo he tail ih =>
    rcases hℓ.dvd_mul.mp hd with h | h
    · have lb := Nat.le_of_dvd (by omega : 0 < e+1) h
      exact ⟨p, hp, dvd_mul_of_dvd_left (pow_dvd_pow p (by omega : ℓ-1 ≤ e)) r⟩
    · obtain ⟨p, hp, hw⟩ := ih h
      exact ⟨p, hp, dvd_mul_of_dvd_right hw _⟩

end A340230
end
section

namespace A340230.PrimePower

def scan (visit : ℕ → Bool) (cap exp step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, start =>
    if start^exp ≤ cap then visit start && scan visit cap exp step fuel (start+step) else true

theorem scan_mem (visit : ℕ → Bool) (cap exp step fuel start j : ℕ)
    (hh : scan visit cap exp step fuel start = true) (hj : j < fuel)
    (hu : (start+j*step)^exp ≤ cap) : visit (start+j*step) = true := by
  induction fuel generalizing start j with
  | zero => omega
  | succ fuel ih =>
    have hs : start^exp ≤ cap := (Nat.pow_le_pow_left (Nat.le_add_right _ _) _).trans hu
    simp only [scan, if_pos hs, Bool.and_eq_true] at hh
    cases j with
    | zero => simpa using hh.1
    | succ j =>
      have eq : start+(j+1)*step = (start+step)+j*step := by ring
      rw [eq] at hu ⊢
      exact ih _ j hh.2 (by omega) hu


end A340230.PrimePower
end
section

namespace A340230.ExactEnumeration

open PrimePower (scan scan_mem)

/-- Possible factors e+1 consumed from the divisor count when peeling p^e. -/
def divisorChoices (t : ℕ) : List ℕ :=
  (List.range (t+1)).filter fun d => decide (2 ≤ d) && t % d == 0

theorem mem_divisorChoices (d u : ℕ) (hd : 2 ≤ d) (hu : 0 < u) :
    d ∈ divisorChoices (d*u) := by
  apply List.mem_filter.mpr
  have h := Nat.mul_le_mul_left d hu
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  simp [hd]

/-- Number of prime factors forced by a divisor count t. -/
def needed (t : ℕ) : ℕ := if t ≤ 1 then 0 else (t-1).log2 + 1

theorem needed_bound (t : ℕ) : needed t=0 ∨ 2^(needed t-1)<t := by
  by_cases h : t ≤ 1
  · simp [needed,h]
  · right
    simp only [needed,if_neg h,Nat.add_sub_cancel]
    have := Nat.log2_self_le (show t-1 ≠ 0 by omega)
    omega

private theorem count_pos {lo t n : ℕ} (c : DivisorChain lo t n) : 0 < t := by
  induction c with
  | one => decide
  | step hp hlo he tail ih => exact Nat.mul_pos (by omega) ih

private theorem one_tail {lo t n : ℕ} (c : DivisorChain lo t n) (ht : t=1) : n=1 := by
  cases c with
  | one => rfl
  | @step lo p e t u hp hl he tail =>
    have h := Nat.mul_le_mul_left (e+1) (count_pos tail)
    have : e+1 ≤ (e+1)*t := by simpa using h
    omega

/-- The caller can supply an over-approximation of divisor choices and terminal
prime residue classes. Their completeness is a hypothesis of the soundness theorem. -/
def inspect (bound modulus : ℕ) (primes reject : ℕ → Bool)
    (residues : ℕ → ℕ → List ℕ) (recur : ℕ → ℕ → ℕ → Bool)
    (t lo base d : ℕ) : Bool :=
  let e := d-1
  let rest := t/d
  if rest=1 then
    (residues base e).all fun r =>
      scan (fun p => decide (p<lo) || !primes p || reject (base*p^e))
        (bound/base) e modulus (bound+1) (lo/modulus*modulus+r)
  else
    scan (fun p => !primes p || recur rest (p+1) (base*p^e))
      (bound/base) (e+needed rest) 1 (bound+1) lo

def verify (bound modulus : ℕ) (primes reject : ℕ → Bool) (choices : ℕ → List ℕ)
    (residues : ℕ → ℕ → List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, _, base => decide (t=1) && reject base
  | depth+1, t, lo, base =>
    if t=1 then reject base else (choices t).all fun d =>
      inspect bound modulus primes reject residues
        (verify bound modulus primes reject choices residues depth) t lo base d

theorem verify_sound (bound modulus minPrime : ℕ) (primes reject : ℕ → Bool)
    (choices : ℕ → List ℕ) (residues : ℕ → ℕ → List ℕ) (allowed : ℕ → Prop)
    (choice_ok : ∀ d u : ℕ, 2≤d → 0<u → d ∈ choices (d*u))
    (residue_ok : ∀ base p e : ℕ, minPrime≤p → p.Prime → 0<e →
      allowed (base*p^e) → p%modulus ∈ residues base e)
    (depth lo t n base : ℕ) (hb : 0<base) (hlo : minPrime≤lo)
    (prime_ok : ∀ p : ℕ, p.Prime → p ∣ n → primes p=true)
    (c : DivisorChain lo t n) (hbound : base*n≤bound) (hallow : allowed (base*n))
    (checked : verify bound modulus primes reject choices residues depth t lo base=true) :
    reject (base*n)=true := by
  induction depth generalizing lo t n base with
  | zero =>
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at checked
    simpa [one_tail c checked.1] using checked.2
  | succ depth ih =>
    cases c with
    | one => simpa [verify] using checked
    | @step lo p e t u hp hlp he tail =>
      have pd : p ∣ p^e*u := dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _
      have pok := prime_ok p hp pd
      have qok (q : ℕ) (hq : q.Prime) (hd : q ∣ u) : primes q=true :=
        prime_ok q hq (dvd_mul_of_dvd_right hd _)
      have hpos := count_pos tail
      have hne : (e+1)*t ≠ 1 := by
        have h := Nat.mul_le_mul_left (e+1) hpos
        simp only [Nat.mul_one] at h
        omega
      simp only [verify,if_neg hne,List.all_eq_true] at checked
      have choice := checked (e+1) (choice_ok (e+1) t (by omega) hpos)
      have rest : ((e+1)*t)/(e+1)=t := Nat.mul_div_cancel_left _ (by omega)
      have pover : p^(needed t) ≤ u := (Nat.pow_le_pow_left (by omega : p≤p+1) _).trans
        (tail.rough_power (by omega) (needed_bound t))
      have cap : p^(e+needed t) ≤ bound/base := by
        apply (Nat.le_div_iff_mul_le hb).mpr
        rw [pow_add,Nat.mul_comm _ base]
        exact (Nat.mul_le_mul_left base (Nat.mul_le_mul_left _ pover)).trans hbound
      have pb : p ≤ bound := (Nat.le_self_pow (by omega : e+needed t ≠ 0) p).trans
        (cap.trans (Nat.div_le_self _ _))
      by_cases ht : t=1
      · have hu := one_tail tail ht
        subst u
        simp only [Nat.mul_one] at hallow hbound ⊢
        simp only [inspect,rest,Nat.add_sub_cancel] at choice
        rw [if_pos ht, List.all_eq_true] at choice
        have hrow := choice (p%modulus) (residue_ok base p e (hlo.trans hlp) hp he hallow)
        let j := p/modulus-lo/modulus
        let s := lo/modulus*modulus+p%modulus
        have hd : lo/modulus ≤ p/modulus := Nat.div_le_div_right hlp
        have hsum : lo/modulus + j = p/modulus := by dsimp [j]; omega
        have idx : s+j*modulus=p := by
          calc
            _ = p%modulus+(lo/modulus+j)*modulus := by dsimp [s]; ring
            _ = p := by rw [hsum,Nat.mul_comm (p/modulus),Nat.mod_add_div]
        have jbound : j < bound+1 := Nat.lt_succ_of_le
          (((Nat.sub_le (p/modulus) (lo/modulus)).trans (Nat.div_le_self p modulus)).trans pb)
        have hpbound : p^e ≤ bound/base := (Nat.le_div_iff_mul_le hb).mpr (by simpa [Nat.mul_comm] using hbound)
        have hh := scan_mem _ _ _ _ _ s j hrow jbound (by rwa [idx])
        rw [idx] at hh
        simpa [not_lt.mpr hlp,pok] using hh
      · simp only [inspect,rest,if_neg ht,Nat.add_sub_cancel] at choice
        have idx : lo+(p-lo)*1=p := by omega
        have hh := scan_mem _ _ _ _ _ lo (p-lo) choice (by omega) (by rwa [idx])
        rw [idx] at hh
        simp only [pok,Bool.not_true,Bool.false_or] at hh
        have next := ih (p+1) t u (base*p^e) (Nat.mul_pos hb (pow_pos hp.pos _)) (by omega)
          qok tail (by simpa [Nat.mul_assoc] using hbound) (by simpa [Nat.mul_assoc] using hallow) hh
        simpa [Nat.mul_assoc] using next

end A340230.ExactEnumeration
end
section

namespace A340230.StripCounts

/-- Divide out a small prime one copy at a time. The fallback makes the
operation exact even on inputs larger than the finite certification range. -/
def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, n => p.maxPowDvdDiv n
  | k+1, n =>
    if n % p = 0 then
      let er := stripPow p k (n/p)
      (er.1+1, er.2)
    else (0,n)

theorem stripPow_eq (p k n : ℕ) (hp : 1 < p) (hn : n ≠ 0) :
    stripPow p k n = p.maxPowDvdDiv n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hd : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero hd
      have eq := Nat.mul_div_cancel' d
      have nz : n/p ≠ 0 := fun h => hn (by simpa [h] using eq.symm)
      rw [stripPow,if_pos hd,ih _ nz]
      exact (eq ▸ Nat.maxPowDvdDiv_base_mul hp nz).symm
    · rw [stripPow,if_neg hd,Nat.maxPowDvdDiv_of_not_dvd (fun dv => hd (Nat.mod_eq_zero_of_dvd dv))]

/-- At each prime, the divisor-count factor must divide the advertised count. -/
def stripList : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], n, t => some (n,t)
  | p::ps, n, t =>
    let er := stripPow p 48 n
    if t % (er.1+1) = 0 then stripList ps er.2 (t/(er.1+1)) else none

def strip (n t : ℕ) : Option (ℕ × ℕ) := stripList [2,3,5,7] n t

theorem stripList_sound (ps : List ℕ) (n t : ℕ)
    (primes : ∀ p ∈ ps, Nat.Prime p) (hn : n ≠ 0) (ht : n.divisors.card=t) :
    ∃ r t', stripList ps n t = some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      r∣n ∧ ∀ p∈ps, ¬p∣r := by
  induction ps generalizing n t with
  | nil => exact ⟨n,t,rfl,Nat.pos_of_ne_zero hn,ht,dvd_rfl,by simp⟩
  | cons p ps ih =>
    have hp := primes p (by simp)
    let e := padicValNat p n
    let u := n.divMaxPow p
    have hprod : p^e*u = n := Nat.pow_padicValNat_mul_divMaxPow p n
    have ud : u∣n := hprod ▸ dvd_mul_left u _
    have un : u ≠ 0 := fun h => hn (by simpa [h] using hprod.symm)
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn
    have hfactor : (e+1)*u.divisors.card=t := by
      rw [←ht,←hprod,((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]
      simp
    have hmod : t % (e+1) = 0 := Nat.mod_eq_zero_of_dvd ⟨_,hfactor.symm⟩
    have hcard : u.divisors.card=t/(e+1) := by
      rw [←hfactor,Nat.mul_div_cancel_left _ (by omega)]
    obtain ⟨r,t',ok,rpos,rt,ru,exclude⟩ := ih u (t/(e+1)) (fun q h => primes q (by simp [h])) un hcard
    refine ⟨r,t',?_,rpos,rt,ru.trans ud,?_⟩
    · simp only [stripList,stripPow_eq p 48 n hp.one_lt hn]
      change (if t%(e+1)=0 then stripList ps u (t/(e+1)) else none)=_
      rwa [if_pos hmod]
    · intro q hq hd
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact pu (hd.trans ru)
      · exact exclude q hmem hd

/-- An exact initial divisor count always survives peeling, and the remaining
integer has no prime divisor below eleven. -/
theorem strip_sound {n t : ℕ} (hn : n≠0) (ht : n.divisors.card=t) :
    ∃ r t', strip n t=some (r,t') ∧ 0<r ∧ r.divisors.card=t' ∧
      (∀ p : ℕ, p.Prime → p∣r → 11≤p) := by
  have primes : ∀ p∈([2,3,5,7] : List ℕ), Nat.Prime p := by decide
  obtain ⟨r,t',h,hr,hc,_,excluded⟩ := stripList_sound _ n t primes hn ht
  refine ⟨r,t',h,hr,hc,?_⟩
  intro p hp hd
  by_contra! small
  have cases : ∀ q : Fin 11, q.val.Prime → q.val ∈ ([2,3,5,7] : List ℕ) := by decide
  exact excluded p (cases ⟨p,small⟩ hp) hd

end A340230.StripCounts
end
namespace A340230.Band

open ExactEnumeration StripCounts

def gaps : List (ℕ × ℕ) := [(2,96),(1,192),(4,24),(3,48),(5,12)]
def ps37 : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
private theorem valid37 : ∀ p ∈ ps37, p.Prime := by decide +kernel
private theorem cover37 (p : ℕ) (hp : p.Prime) (h : p < 37) : p ∈ ps37 := (show ∀ n : Fin 37, n.val.Prime → n.val ∈ ps37 by decide +kernel) ⟨p,h⟩ hp

/-- Peel only primes that actually divide the cofactor. The gcd with the
    primorial locates one such prime, or certifies that the rest is rough. -/
def quick (modulus lo : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, n, t =>
    if t=1 then n != 1 else
    let g := n.gcd modulus
    if g=1 then decide (n < lo^needed t) else
    let er := stripPow g.minFac 40 n
    if t%(er.1+1) != 0 then true else quick modulus lo fuel er.2 (t/(er.1+1))

theorem quick_false {modulus lo : ℕ} (hl : 0<lo)
    (cover : ∀ p : ℕ, p.Prime → p<lo → p∣modulus)
    (fuel n t : ℕ) (hn : 0<n) (ht : n.divisors.card=t) : quick modulus lo fuel n t=false := by
  induction fuel generalizing n t with
  | zero => rfl
  | succ fuel ih =>
    by_cases ht1 : t=1
    · have one := (Nat.divisors_card_eq_one_iff n).mp (ht.trans ht1)
      simp [quick,ht1,one]
    · let g := n.gcd modulus
      by_cases hg : g=1
      · have c := divisorChain_of_pos n lo hn.ne' (by
          intro p hp hd
          by_contra! hs
          have hh := Nat.dvd_gcd hd (cover p hp hs)
          change p ∣ g at hh
          exact hp.not_dvd_one (hg ▸ hh))
        rw [ht] at c
        have width := c.rough_power hl (needed_bound t)
        have ng : n.gcd modulus=1 := hg
        simp [quick,ht1,ng,not_lt_of_ge width]
      · let p := g.minFac
        have hp : p.Prime := Nat.minFac_prime hg
        have hpd : p∣n := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
        let e := padicValNat p n
        let u := n.divMaxPow p
        have prod' : p^e*u=n := Nat.pow_padicValNat_mul_divMaxPow p n
        have hu : 0<u := by
          by_contra! h
          have hz : u=0 := by omega
          rw [hz,Nat.mul_zero] at prod'
          omega
        have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hn.ne'
        have tau : t=(e+1)*u.divisors.card := by
          rw [←ht,←prod',((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
            Nat.divisors_prime_pow hp]; simp
        have dm : t%(e+1)=0 := Nat.mod_eq_zero_of_dvd ⟨_,tau⟩
        have dt : t/(e+1)=u.divisors.card := by rw [tau,Nat.mul_div_cancel_left _ (by omega)]
        change (if t=1 then _ else if g=1 then _ else _) = false
        simp only [ht1,hg,if_false]
        rw [stripPow_eq p 40 n hp.one_lt hn.ne']
        change (if t%(e+1) != 0 then true else quick modulus lo fuel u (t/(e+1)))=false
        simpa [dm,dt] using ih u u.divisors.card hu rfl

def mod43 : ℕ := 304250263527210
private theorem all43 (p : ℕ) (hp : p.Prime) (h : p<43) : p∣mod43 :=
  (show ∀ z : Fin 43, z.val.Prime → z.val∣mod43 by decide +kernel) ⟨p,h⟩ hp
def mod257 : ℕ := 64266330917908644872330635228106713310880186591609208114244758680898150367880703152525200743234420230
private theorem all257 (p : ℕ) (hp : p.Prime) (h : p<257) : p∣mod257 :=
  (show ∀ z : Fin 257, z.val.Prime → z.val∣mod257 by decide +kernel) ⟨p,h⟩ hp
def reject (q : ℕ) : Bool :=
  quick mod43 43 7 (q-2) 96 || quick mod257 257 9 (q-2) 96 ||
  quick mod257 257 9 (q-1) 192 || quick mod257 257 9 (q-4) 24 ||
  quick mod257 257 9 (q-3) 48 || quick mod257 257 9 (q-5) 12

theorem reject_false {q : ℕ} (h : ∀ o∈gaps, 0 < q-o.1 ∧ (q-o.1).divisors.card=o.2) : reject q = false := by
  have h2 := h (2,96) (by decide)
  have h1 := h (1,192) (by decide)
  have h4 := h (4,24) (by decide)
  have h3 := h (3,48) (by decide)
  have h5 := h (5,12) (by decide)
  simp only [reject, quick_false (by decide : 0<43) all43 _ _ _ h2.1 h2.2,
    quick_false (by decide : 0<257) all257 _ _ _ h2.1 h2.2,
    quick_false (by decide : 0<257) all257 _ _ _ h1.1 h1.2,
    quick_false (by decide : 0<257) all257 _ _ _ h4.1 h4.2,
    quick_false (by decide : 0<257) all257 _ _ _ h3.1 h3.2,
    quick_false (by decide : 0<257) all257 _ _ _ h5.1 h5.2,
    Bool.or_self]

private def peel : List ℕ → ℕ → ℕ × ℕ
  | [], n => (n,1)
  | p::ps,n =>
    let er := stripPow p 32 n
    let tail := peel ps er.2
    (tail.1,(er.1+1)*tail.2)

private theorem peel_spec (ps : List ℕ) {x : ℕ} (hx : 0<x)
    (hps : ∀ p∈ps,p.Prime) (support : ∀ p,p.Prime → p∣x → p∈ps) :
    peel ps x = (1,x.divisors.card) := by
  induction ps generalizing x with
  | nil =>
    by_cases h1 : x=1
    · simp [peel,h1]
    · have p := Nat.minFac_prime h1
      exact False.elim (List.not_mem_nil (support _ p (Nat.minFac_dvd x)))
  | cons p ps ih =>
    have hp := hps p (by simp)
    let e := padicValNat p x
    let u := x.divMaxPow p
    have prod' : p^e*u=x := Nat.pow_padicValNat_mul_divMaxPow p x
    have hu : 0<u := by
      by_contra! h
      have hz : u=0 := by omega
      rw [hz, Nat.mul_zero] at prod'
      omega
    have pu : ¬p∣u := Nat.not_dvd_divMaxPow hp.one_lt hx.ne'
    have card : x.divisors.card=(e+1)*u.divisors.card := by
      rw [←prod',((hp.coprime_iff_not_dvd.mpr pu).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp]; simp
    have tail := ih hu (fun t ht => hps t (List.mem_cons_of_mem _ ht)) (by
      intro t ht htu
      have htx := support t ht (htu.trans (prod' ▸ dvd_mul_left u _))
      rcases List.mem_cons.mp htx with rfl | hmem
      · exact False.elim (pu htu)
      · exact hmem)
    simp only [peel, stripPow_eq p 32 x hp.one_lt hx.ne']
    change ((peel ps u).1,(e+1)*(peel ps u).2) = (1,x.divisors.card)
    rw [tail,card]

def wheel (p : ℕ) : Bool :=
  (p%2 != 0) && (p%3 != 0) && (p%5 != 0) && (p%7 != 0) && (p%11 != 0) && (p%13 != 0) && (p%17 != 0) && (p%19 != 0) && (p%23 != 0)

private theorem wheel_prime {p : ℕ} (hp : p.Prime) (hl : 29≤p) : wheel p=true := by
  have nd (z : ℕ) (hz : z.Prime) (h : z<p) : p%z≠0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq hz hp).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have z2 := nd 2 (by decide) (by omega)
  have one : p%2=1 := by omega
  simp [wheel, one, nd 3 (by decide) (by omega), nd 5 (by decide) (by omega), nd 7 (by decide) (by omega), nd 11 (by decide) (by omega),
    nd 13 (by decide) (by omega), nd 17 (by decide) (by omega),
    nd 19 (by decide) (by omega), nd 23 (by decide) (by omega)]

def classes : List ℕ := [1,7,11,13,17,19,23,29]
private theorem classes_prime {p : ℕ} (hp : p.Prime) (hl : 29≤p) : p%30∈classes := by
  have nd (z : ℕ) (hz : z.Prime) (h : z<p) : ¬ z∣p := by
    intro hh; have := (Nat.prime_dvd_prime_iff_eq hz hp).mp hh; omega
  have h2 := nd 2 (by decide) (by omega); have h3 := nd 3 (by decide) (by omega)
  have h5 := nd 5 (by decide) (by omega)
  have test : ∀ n : Fin 30, ¬2∣n.val → ¬3∣n.val → ¬5∣n.val → n.val∈classes := by decide
  apply test ⟨p%30,Nat.mod_lt _ (by decide)⟩
  · simpa [Nat.dvd_mod_iff (by decide : 2∣30)] using h2
  · simpa [Nat.dvd_mod_iff (by decide : 3∣30)] using h3
  · simpa [Nat.dvd_mod_iff (by decide : 5∣30)] using h5

def run (t x : ℕ) := verify 213536830506 30 wheel reject divisorChoices (fun _ _ => classes) 8 t 29 x
def row (x : ℕ) : Bool :=
  if x%2=0 ∨ x%3≠0 then true else
  let p := peel ps37 x
  let t := 384 / p.2
  if p.1 != 1 || 384%p.2 != 0 || decide (213536830506 < x*29^needed t) then true else run t x

theorem row_sound {x r : ℕ} (hx : 0<x) (hr : 0<r)
    (hb : x*r ≤ 213536830506) (ht : x.divisors.card*r.divisors.card=384)
    (hrough : ∀ p,p.Prime → p∣r → 29≤p) (hs : ∀ p,p.Prime → p∣x → p≤23)
    (odd : x%2=1) (hthree : 3∣x) (ok : row x=true) : reject (x*r)=true := by
  have hxp := peel_spec ps37 hx valid37 (by
    intro p hp hd
    exact cover37 p hp (lt_of_le_of_lt (hs p hp hd) (by decide)))
  have cardPos : 0 < x.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩
  have dv : x.divisors.card ∣ 384 := ⟨_,ht.symm⟩
  have div' : 384/x.divisors.card=r.divisors.card := by
    rw [←ht,Nat.mul_div_cancel_left _ cardPos]
  have c := divisorChain_of_pos r 29 hr.ne' hrough
  have powb := c.rough_power (by decide : 0<29) (needed_bound r.divisors.card)
  have width := (Nat.mul_le_mul_left x powb).trans hb
  have even : ¬x%2=0 := by omega
  have tr := Nat.mod_eq_zero_of_dvd hthree
  simp [row,even,tr,hxp,Nat.mod_eq_zero_of_dvd dv,div',not_lt_of_ge width] at ok
  exact verify_sound 213536830506 30 29 wheel reject divisorChoices (fun _ _ => classes)
    (fun _ => True) mem_divisorChoices (fun _ _ _ h hp _ _ => classes_prime hp h)
    8 29 _ r x hx (by decide) (fun p hp hd => wheel_prime hp (hrough p hp hd))
    c hb trivial ok

def rows (len start : ℕ) := ((List.range len).all (fun i => row (start+i)))

theorem rows_sound (len start : ℕ) (h : rows len start=true) (x : ℕ)
    (hlo : start≤x) (hhi : x<start+len) : row x=true := by
  have hh := List.all_eq_true.mp h (x-start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hlo] using hh

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk65835 : rows 96 65835=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk65931 : rows 96 65931=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66027 : rows 96 66027=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66123 : rows 96 66123=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66219 : rows 96 66219=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66315 : rows 96 66315=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66411 : rows 96 66411=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66507 : rows 96 66507=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66603 : rows 96 66603=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66699 : rows 96 66699=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66795 : rows 96 66795=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66891 : rows 96 66891=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk66987 : rows 96 66987=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67083 : rows 96 67083=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67179 : rows 96 67179=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67275 : rows 96 67275=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67371 : rows 96 67371=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67467 : rows 96 67467=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67563 : rows 96 67563=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67659 : rows 96 67659=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67755 : rows 96 67755=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67851 : rows 96 67851=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk67947 : rows 96 67947=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68043 : rows 96 68043=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68139 : rows 96 68139=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68235 : rows 96 68235=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68331 : rows 96 68331=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68427 : rows 96 68427=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68523 : rows 96 68523=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68619 : rows 96 68619=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68715 : rows 96 68715=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68811 : rows 96 68811=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk68907 : rows 96 68907=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69003 : rows 96 69003=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69099 : rows 96 69099=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69195 : rows 96 69195=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69291 : rows 96 69291=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69387 : rows 96 69387=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69483 : rows 96 69483=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69579 : rows 96 69579=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69675 : rows 96 69675=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69771 : rows 96 69771=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69867 : rows 96 69867=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk69963 : rows 96 69963=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70059 : rows 96 70059=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70155 : rows 96 70155=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70251 : rows 96 70251=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70347 : rows 96 70347=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70443 : rows 96 70443=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70539 : rows 96 70539=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70635 : rows 96 70635=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70731 : rows 96 70731=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70827 : rows 96 70827=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk70923 : rows 96 70923=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71019 : rows 96 71019=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71115 : rows 96 71115=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71211 : rows 96 71211=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71307 : rows 96 71307=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71403 : rows 96 71403=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71499 : rows 96 71499=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71595 : rows 96 71595=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71691 : rows 96 71691=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71787 : rows 96 71787=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71883 : rows 96 71883=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk71979 : rows 96 71979=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72075 : rows 96 72075=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72171 : rows 96 72171=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72267 : rows 96 72267=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72363 : rows 96 72363=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72459 : rows 96 72459=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72555 : rows 96 72555=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72651 : rows 96 72651=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72747 : rows 96 72747=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72843 : rows 96 72843=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk72939 : rows 96 72939=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73035 : rows 96 73035=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73131 : rows 96 73131=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73227 : rows 96 73227=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73323 : rows 96 73323=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73419 : rows 96 73419=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73515 : rows 96 73515=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73611 : rows 96 73611=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73707 : rows 96 73707=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73803 : rows 96 73803=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73899 : rows 96 73899=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk73995 : rows 96 73995=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74091 : rows 96 74091=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74187 : rows 96 74187=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74283 : rows 96 74283=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74379 : rows 96 74379=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74475 : rows 96 74475=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74571 : rows 96 74571=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74667 : rows 96 74667=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74763 : rows 96 74763=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74859 : rows 96 74859=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk74955 : rows 96 74955=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75051 : rows 96 75051=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75147 : rows 96 75147=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75243 : rows 96 75243=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75339 : rows 96 75339=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75435 : rows 96 75435=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75531 : rows 96 75531=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75627 : rows 96 75627=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75723 : rows 96 75723=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75819 : rows 96 75819=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk75915 : rows 96 75915=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76011 : rows 96 76011=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76107 : rows 96 76107=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76203 : rows 96 76203=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76299 : rows 96 76299=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76395 : rows 96 76395=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76491 : rows 96 76491=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76587 : rows 96 76587=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76683 : rows 96 76683=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76779 : rows 96 76779=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76875 : rows 96 76875=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk76971 : rows 96 76971=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77067 : rows 96 77067=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77163 : rows 96 77163=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77259 : rows 96 77259=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77355 : rows 96 77355=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77451 : rows 96 77451=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77547 : rows 96 77547=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77643 : rows 96 77643=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77739 : rows 96 77739=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77835 : rows 96 77835=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk77931 : rows 96 77931=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78027 : rows 96 78027=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78123 : rows 96 78123=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78219 : rows 96 78219=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78315 : rows 96 78315=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78411 : rows 96 78411=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78507 : rows 96 78507=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78603 : rows 96 78603=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78699 : rows 96 78699=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78795 : rows 96 78795=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78891 : rows 96 78891=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk78987 : rows 96 78987=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79083 : rows 96 79083=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79179 : rows 96 79179=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79275 : rows 96 79275=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79371 : rows 96 79371=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79467 : rows 96 79467=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79563 : rows 96 79563=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79659 : rows 96 79659=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79755 : rows 96 79755=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79851 : rows 96 79851=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk79947 : rows 96 79947=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk80043 : rows 96 80043=true := by decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem chunk80139 : rows 84 80139=true := by decide +kernel

private def Span (a b : ℕ) := ∀ x : ℕ, a≤x → x<b → row x=true
private theorem merge {a b c : ℕ} (l : Span a b) (r : Span b c) : Span a c := by
  intro x ha hc; by_cases h : x<b; exact l x ha h; exact r x (by omega) hc
theorem interval65835 : ∀ x : ℕ, 65835≤x → x<80223 → row x=true :=
  (merge (merge (merge (merge (merge (merge (merge (show Span 65835 65931 from rows_sound 96 65835 chunk65835) (show Span 65931 66027 from rows_sound 96 65931 chunk65931)) (merge (show Span 66027 66123 from rows_sound 96 66027 chunk66027) (show Span 66123 66219 from rows_sound 96 66123 chunk66123))) (merge (merge (show Span 66219 66315 from rows_sound 96 66219 chunk66219) (show Span 66315 66411 from rows_sound 96 66315 chunk66315)) (merge (show Span 66411 66507 from rows_sound 96 66411 chunk66411) (merge (show Span 66507 66603 from rows_sound 96 66507 chunk66507) (show Span 66603 66699 from rows_sound 96 66603 chunk66603))))) (merge (merge (merge (show Span 66699 66795 from rows_sound 96 66699 chunk66699) (show Span 66795 66891 from rows_sound 96 66795 chunk66795)) (merge (show Span 66891 66987 from rows_sound 96 66891 chunk66891) (show Span 66987 67083 from rows_sound 96 66987 chunk66987))) (merge (merge (show Span 67083 67179 from rows_sound 96 67083 chunk67083) (show Span 67179 67275 from rows_sound 96 67179 chunk67179)) (merge (show Span 67275 67371 from rows_sound 96 67275 chunk67275) (merge (show Span 67371 67467 from rows_sound 96 67371 chunk67371) (show Span 67467 67563 from rows_sound 96 67467 chunk67467)))))) (merge (merge (merge (merge (show Span 67563 67659 from rows_sound 96 67563 chunk67563) (show Span 67659 67755 from rows_sound 96 67659 chunk67659)) (merge (show Span 67755 67851 from rows_sound 96 67755 chunk67755) (show Span 67851 67947 from rows_sound 96 67851 chunk67851))) (merge (merge (show Span 67947 68043 from rows_sound 96 67947 chunk67947) (show Span 68043 68139 from rows_sound 96 68043 chunk68043)) (merge (show Span 68139 68235 from rows_sound 96 68139 chunk68139) (merge (show Span 68235 68331 from rows_sound 96 68235 chunk68235) (show Span 68331 68427 from rows_sound 96 68331 chunk68331))))) (merge (merge (merge (show Span 68427 68523 from rows_sound 96 68427 chunk68427) (show Span 68523 68619 from rows_sound 96 68523 chunk68523)) (merge (show Span 68619 68715 from rows_sound 96 68619 chunk68619) (merge (show Span 68715 68811 from rows_sound 96 68715 chunk68715) (show Span 68811 68907 from rows_sound 96 68811 chunk68811)))) (merge (merge (show Span 68907 69003 from rows_sound 96 68907 chunk68907) (show Span 69003 69099 from rows_sound 96 69003 chunk69003)) (merge (show Span 69099 69195 from rows_sound 96 69099 chunk69099) (merge (show Span 69195 69291 from rows_sound 96 69195 chunk69195) (show Span 69291 69387 from rows_sound 96 69291 chunk69291))))))) (merge (merge (merge (merge (merge (show Span 69387 69483 from rows_sound 96 69387 chunk69387) (show Span 69483 69579 from rows_sound 96 69483 chunk69483)) (merge (show Span 69579 69675 from rows_sound 96 69579 chunk69579) (show Span 69675 69771 from rows_sound 96 69675 chunk69675))) (merge (merge (show Span 69771 69867 from rows_sound 96 69771 chunk69771) (show Span 69867 69963 from rows_sound 96 69867 chunk69867)) (merge (show Span 69963 70059 from rows_sound 96 69963 chunk69963) (merge (show Span 70059 70155 from rows_sound 96 70059 chunk70059) (show Span 70155 70251 from rows_sound 96 70155 chunk70155))))) (merge (merge (merge (show Span 70251 70347 from rows_sound 96 70251 chunk70251) (show Span 70347 70443 from rows_sound 96 70347 chunk70347)) (merge (show Span 70443 70539 from rows_sound 96 70443 chunk70443) (merge (show Span 70539 70635 from rows_sound 96 70539 chunk70539) (show Span 70635 70731 from rows_sound 96 70635 chunk70635)))) (merge (merge (show Span 70731 70827 from rows_sound 96 70731 chunk70731) (show Span 70827 70923 from rows_sound 96 70827 chunk70827)) (merge (show Span 70923 71019 from rows_sound 96 70923 chunk70923) (merge (show Span 71019 71115 from rows_sound 96 71019 chunk71019) (show Span 71115 71211 from rows_sound 96 71115 chunk71115)))))) (merge (merge (merge (merge (show Span 71211 71307 from rows_sound 96 71211 chunk71211) (show Span 71307 71403 from rows_sound 96 71307 chunk71307)) (merge (show Span 71403 71499 from rows_sound 96 71403 chunk71403) (show Span 71499 71595 from rows_sound 96 71499 chunk71499))) (merge (merge (show Span 71595 71691 from rows_sound 96 71595 chunk71595) (show Span 71691 71787 from rows_sound 96 71691 chunk71691)) (merge (show Span 71787 71883 from rows_sound 96 71787 chunk71787) (merge (show Span 71883 71979 from rows_sound 96 71883 chunk71883) (show Span 71979 72075 from rows_sound 96 71979 chunk71979))))) (merge (merge (merge (show Span 72075 72171 from rows_sound 96 72075 chunk72075) (show Span 72171 72267 from rows_sound 96 72171 chunk72171)) (merge (show Span 72267 72363 from rows_sound 96 72267 chunk72267) (merge (show Span 72363 72459 from rows_sound 96 72363 chunk72363) (show Span 72459 72555 from rows_sound 96 72459 chunk72459)))) (merge (merge (show Span 72555 72651 from rows_sound 96 72555 chunk72555) (show Span 72651 72747 from rows_sound 96 72651 chunk72651)) (merge (show Span 72747 72843 from rows_sound 96 72747 chunk72747) (merge (show Span 72843 72939 from rows_sound 96 72843 chunk72843) (show Span 72939 73035 from rows_sound 96 72939 chunk72939)))))))) (merge (merge (merge (merge (merge (merge (show Span 73035 73131 from rows_sound 96 73035 chunk73035) (show Span 73131 73227 from rows_sound 96 73131 chunk73131)) (merge (show Span 73227 73323 from rows_sound 96 73227 chunk73227) (show Span 73323 73419 from rows_sound 96 73323 chunk73323))) (merge (merge (show Span 73419 73515 from rows_sound 96 73419 chunk73419) (show Span 73515 73611 from rows_sound 96 73515 chunk73515)) (merge (show Span 73611 73707 from rows_sound 96 73611 chunk73611) (merge (show Span 73707 73803 from rows_sound 96 73707 chunk73707) (show Span 73803 73899 from rows_sound 96 73803 chunk73803))))) (merge (merge (merge (show Span 73899 73995 from rows_sound 96 73899 chunk73899) (show Span 73995 74091 from rows_sound 96 73995 chunk73995)) (merge (show Span 74091 74187 from rows_sound 96 74091 chunk74091) (show Span 74187 74283 from rows_sound 96 74187 chunk74187))) (merge (merge (show Span 74283 74379 from rows_sound 96 74283 chunk74283) (show Span 74379 74475 from rows_sound 96 74379 chunk74379)) (merge (show Span 74475 74571 from rows_sound 96 74475 chunk74475) (merge (show Span 74571 74667 from rows_sound 96 74571 chunk74571) (show Span 74667 74763 from rows_sound 96 74667 chunk74667)))))) (merge (merge (merge (merge (show Span 74763 74859 from rows_sound 96 74763 chunk74763) (show Span 74859 74955 from rows_sound 96 74859 chunk74859)) (merge (show Span 74955 75051 from rows_sound 96 74955 chunk74955) (show Span 75051 75147 from rows_sound 96 75051 chunk75051))) (merge (merge (show Span 75147 75243 from rows_sound 96 75147 chunk75147) (show Span 75243 75339 from rows_sound 96 75243 chunk75243)) (merge (show Span 75339 75435 from rows_sound 96 75339 chunk75339) (merge (show Span 75435 75531 from rows_sound 96 75435 chunk75435) (show Span 75531 75627 from rows_sound 96 75531 chunk75531))))) (merge (merge (merge (show Span 75627 75723 from rows_sound 96 75627 chunk75627) (show Span 75723 75819 from rows_sound 96 75723 chunk75723)) (merge (show Span 75819 75915 from rows_sound 96 75819 chunk75819) (merge (show Span 75915 76011 from rows_sound 96 75915 chunk75915) (show Span 76011 76107 from rows_sound 96 76011 chunk76011)))) (merge (merge (show Span 76107 76203 from rows_sound 96 76107 chunk76107) (show Span 76203 76299 from rows_sound 96 76203 chunk76203)) (merge (show Span 76299 76395 from rows_sound 96 76299 chunk76299) (merge (show Span 76395 76491 from rows_sound 96 76395 chunk76395) (show Span 76491 76587 from rows_sound 96 76491 chunk76491))))))) (merge (merge (merge (merge (merge (show Span 76587 76683 from rows_sound 96 76587 chunk76587) (show Span 76683 76779 from rows_sound 96 76683 chunk76683)) (merge (show Span 76779 76875 from rows_sound 96 76779 chunk76779) (show Span 76875 76971 from rows_sound 96 76875 chunk76875))) (merge (merge (show Span 76971 77067 from rows_sound 96 76971 chunk76971) (show Span 77067 77163 from rows_sound 96 77067 chunk77067)) (merge (show Span 77163 77259 from rows_sound 96 77163 chunk77163) (merge (show Span 77259 77355 from rows_sound 96 77259 chunk77259) (show Span 77355 77451 from rows_sound 96 77355 chunk77355))))) (merge (merge (merge (show Span 77451 77547 from rows_sound 96 77451 chunk77451) (show Span 77547 77643 from rows_sound 96 77547 chunk77547)) (merge (show Span 77643 77739 from rows_sound 96 77643 chunk77643) (merge (show Span 77739 77835 from rows_sound 96 77739 chunk77739) (show Span 77835 77931 from rows_sound 96 77835 chunk77835)))) (merge (merge (show Span 77931 78027 from rows_sound 96 77931 chunk77931) (show Span 78027 78123 from rows_sound 96 78027 chunk78027)) (merge (show Span 78123 78219 from rows_sound 96 78123 chunk78123) (merge (show Span 78219 78315 from rows_sound 96 78219 chunk78219) (show Span 78315 78411 from rows_sound 96 78315 chunk78315)))))) (merge (merge (merge (merge (show Span 78411 78507 from rows_sound 96 78411 chunk78411) (show Span 78507 78603 from rows_sound 96 78507 chunk78507)) (merge (show Span 78603 78699 from rows_sound 96 78603 chunk78603) (show Span 78699 78795 from rows_sound 96 78699 chunk78699))) (merge (merge (show Span 78795 78891 from rows_sound 96 78795 chunk78795) (show Span 78891 78987 from rows_sound 96 78891 chunk78891)) (merge (show Span 78987 79083 from rows_sound 96 78987 chunk78987) (merge (show Span 79083 79179 from rows_sound 96 79083 chunk79083) (show Span 79179 79275 from rows_sound 96 79179 chunk79179))))) (merge (merge (merge (show Span 79275 79371 from rows_sound 96 79275 chunk79275) (show Span 79371 79467 from rows_sound 96 79371 chunk79371)) (merge (show Span 79467 79563 from rows_sound 96 79467 chunk79467) (merge (show Span 79563 79659 from rows_sound 96 79563 chunk79563) (show Span 79659 79755 from rows_sound 96 79659 chunk79659)))) (merge (merge (show Span 79755 79851 from rows_sound 96 79755 chunk79755) (show Span 79851 79947 from rows_sound 96 79851 chunk79851)) (merge (show Span 79947 80043 from rows_sound 96 79947 chunk79947) (merge (show Span 80043 80139 from rows_sound 96 80043 chunk80043) (show Span 80139 80223 from rows_sound 84 80139 chunk80139)))))))))

end A340230.Band


namespace A340230.Band

private def part (ps : List ℕ) (q : ℕ) : ℕ :=
  (ps.map fun p => p ^ q.factorization p).prod

private theorem split_part (ps : List ℕ) (distinct : ps.Nodup)
    (primes : ∀ p ∈ ps, Nat.Prime p) (q : ℕ) (hq : 0 < q) :
    ∃ r, 0 < r ∧ part ps q * r = q ∧
      (∀ p ∈ ps, ¬p ∣ r) ∧ (∀ p, Nat.Prime p → p ∣ part ps q → p ∈ ps) := by
  induction ps generalizing q with
  | nil => exact ⟨q, hq, by simp [part], by simp, by intro p hp hd; exact (hp.not_dvd_one (by simpa [part] using hd)).elim⟩
  | cons h t ih =>
    have hp := primes h (by simp)
    have hdis := List.nodup_cons.mp distinct
    let u := q / h ^ q.factorization h
    have hu : 0 < u := Nat.ordCompl_pos h hq.ne'
    obtain ⟨r, hr, he, hexc, hsup⟩ := ih hdis.2 (fun p hh => primes p (by simp [hh])) u hu
    have hparts : part t u = part t q := by
      unfold part
      congr 1
      apply List.map_congr_left
      intro x hx
      have hne : x ≠ h := fun eq => hdis.1 (eq ▸ hx)
      simp [u, Nat.factorization_ordCompl, Finsupp.erase_ne hne]
    have hcons : part (h::t) q = h ^ q.factorization h * part t u := by
      change h ^ q.factorization h * part t q = _
      rw [hparts]
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · rw [hcons, Nat.mul_assoc, he]
      exact Nat.ordProj_mul_ordCompl_eq_self q h
    · intro p hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro hd
        have hrdu : r ∣ u := he ▸ dvd_mul_left r _
        exact Nat.not_dvd_ordCompl hp hq.ne' (hd.trans hrdu)
      · exact hexc p hmem
    · intro p pp hd
      rw [hcons] at hd
      rcases pp.dvd_mul.mp hd with hit | hit
      · have hph := (Nat.prime_dvd_prime_iff_eq pp hp).mp (pp.dvd_of_dvd_pow hit)
        simp [hph]
      · exact List.mem_cons_of_mem _ (hsup p pp hit)

private def bases : List ℕ := [3,5,7,11,13,17,19,23]

theorem band_split (q : ℕ) (hq : 0 < q) (odd : q % 2 = 1) (h3 : 3 ∣ q)
    (hcount : q.divisors.card = 384) :
    let x := part bases q
    ∃ r, 0 < r ∧ x*r = q ∧ x.divisors.card*r.divisors.card=384 ∧
      (∀ p, p.Prime → p∣r → 29≤p) ∧
      (∀ p, p.Prime → p∣x → p≤23) ∧ x%2=1 ∧ 3∣x := by
  let x := part bases q
  obtain ⟨r, hr, he, hrem, hsup⟩ := split_part bases (by decide) (by decide) q hq
  change x*r=q at he
  have cop : x.Coprime r := Nat.coprime_of_dvd' fun p hp hx hd =>
    False.elim (hrem p (hsup p hp hx) hd)
  have no2 : ¬2 ∣ q := by omega
  have rd : r ∣ q := he ▸ dvd_mul_left r x
  have xd : x ∣ q := he ▸ dvd_mul_right x r
  refine ⟨r, hr, he, ?_, ?_, ?_, ?_, ?_⟩
  · rw [←cop.card_divisors_mul, he, hcount]
  · intro p hp hd
    by_contra! small
    have list : ∀ a : Fin 29, a.val.Prime → a.val = 2 ∨ a.val ∈ bases := by decide
    rcases list ⟨p,small⟩ hp with eq | incl
    · exact no2 (eq ▸ hd.trans rd)
    · exact hrem p incl hd
  · intro p hp hd
    exact (show ∀ j ∈ bases, j ≤ 23 by decide) p (hsup p hp hd)
  · have hn : ¬2 ∣ x := fun hd => no2 (hd.trans xd)
    omega
  · rw [←he] at h3
    exact (Nat.prime_three.dvd_mul.mp h3).resolve_right (hrem 3 (by decide))
end A340230.Band

namespace A340230.Band

open OMA.S_oeis_a340230

private theorem lower_of_band (L U : ℕ)
    (block : ∀ x r : ℕ, L ≤ x → x < U → 0 < r → x*r ≤ 213536830506 →
      x.divisors.card*r.divisors.card=384 →
      (∀ p, p.Prime → p∣r → 29≤p) → (∀ p, p.Prime → p∣x → p≤23) →
      x%2=1 → 3∣x → reject (x*r) = true)
    (q m : ℕ) (hm : 0 < m)
    (kind : (m%2=1 ∧ m.divisors.card=6 ∧ q=m+6) ∨
      (m%2=0 ∧ m.divisors.card=12 ∧ q=m+5))
    (h3 : 3 ∣ q) (hlo : L ≤ part bases q) (hhi : part bases q < U)
    (good : Good 7 m) : 213536830501 ≤ m := by
  by_contra! hmBound
  have qBound : q ≤ 213536830506 := by rcases kind with h | h <;> omega
  have qOdd : q%2=1 := by rcases kind with h | h <;> omega
  have qPos : 0<q := by rcases kind with h | h <;> omega
  have tau_and_gaps : q.divisors.card=384 ∧
      ∀ o ∈ gaps, 0 < q - o.1 ∧ (q - o.1).divisors.card = o.2 := by
    rcases kind with ⟨_,k,rfl⟩ | ⟨_,k,rfl⟩
    · have h : ∀ i<7, (m+i).divisors.card = 2^i*6 := by simpa only [Good,k] using good
      refine ⟨by simpa using h 6 (by decide), ?_⟩
      intro o ho
      simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> first | omega | simpa using h 4 (by decide) |
        simpa using h 5 (by decide) | simpa using h 2 (by decide) |
        simpa using h 3 (by decide) | simpa using h 1 (by decide)
    · have h : ∀ i<7, (m+i).divisors.card = 2^i*12 := by simpa only [Good,k] using good
      refine ⟨by simpa using h 5 (by decide), ?_⟩
      intro o ho
      simp only [gaps,List.mem_cons,List.not_mem_nil,or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;>
        constructor <;> first | omega | simpa using h 3 (by decide) |
        simpa using h 4 (by decide) | simpa using h 1 (by decide) |
        simpa using h 2 (by decide) | simpa using h 0 (by decide)
  obtain ⟨r, hr, he, ht, hrp, hxp, hxo, hx3⟩ := band_split q qPos qOdd h3 tau_and_gaps.1
  have h := block (part bases q) r hlo hhi hr (he.le.trans qBound) ht hrp hxp hxo hx3
  rw [he, reject_false tau_and_gaps.2] at h
  contradiction

end A340230.Band

open A340230.Band in
theorem OMA.solution : OMA.R_oeis_a340230_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  apply lower_of_band 65835 80223
  intro x r hx hx' hr hb ht hrough hs odd hthree
  exact row_sound (by omega) hr hb ht hrough hs odd hthree (interval65835 x hx hx')
