import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2

/-!
A no-carry condition in base p limits each higher digit to at most
(p+1)/2 choices. Group the indices into blocks of length p^(2r+1),
where the affine map is injective on residues. Summing the resulting
fiber bounds over the shifts and over dyadic ranges of bases gives H1.
-/

namespace SieveCount

open Finset

theorem noCarryResidueCount (p i d : ℕ) (hp : 0 < p) (E : Finset ℕ)
    (hE : E ⊆ Finset.range (p ^ (d + 1))) (hlow : ∀ x ∈ E, x % p = i)
    (hcarry : ∀ x ∈ E, ∀ j : ℕ, 1 ≤ j → j ≤ d + 1 → 2 * (x % p ^ j) < p ^ j) :
    E.card ≤ ((p + 1) / 2) ^ d := by
  induction d generalizing E with
  | zero =>
    have hsub : E ⊆ {i} := by
      intro x hx
      have hxp : x < p := by simpa using Finset.mem_range.mp (hE hx)
      simpa [Nat.mod_eq_of_lt hxp] using hlow x hx
    simpa using Finset.card_le_card hsub
  | succ d ih =>
    let B := p ^ (d + 1)
    have hB : 0 < B := pow_pos hp _
    let F := E.image (· % B)
    have hF : F.card ≤ ((p + 1) / 2) ^ d := by
      apply ih F
      · rintro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_range.mpr (Nat.mod_lt _ hB)
      · rintro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        simpa [Nat.mod_mod_of_dvd _ (show p ∣ B by exact dvd_pow_self _ (by omega))] using hlow x hx
      · rintro y hy j hj hjd
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hjd)]
        exact hcarry x hx j hj (by omega)
    have hdigit (x : ℕ) (hx : x ∈ E) : x / B < (p + 1) / 2 := by
      have hxsmall := Finset.mem_range.mp (hE hx)
      have ht := hcarry x hx (d + 1 + 1) (by omega) (by omega)
      rw [Nat.mod_eq_of_lt hxsmall, pow_succ] at ht
      have ha := Nat.div_mul_le_self x B
      have hh : (2 * (x / B)) * B < p * B := by
        calc
          _ = 2 * (x / B * B) := by ring
          _ ≤ 2 * x := Nat.mul_le_mul_left _ ha
          _ < p * B := by simpa [B, Nat.mul_comm] using ht
      have := Nat.lt_of_mul_lt_mul_right hh
      omega
    have hinj : E.card ≤ (F ×ˢ Finset.range ((p + 1) / 2)).card := by
      apply Finset.card_le_card_of_injOn (fun x => (x % B, x / B))
      · intro x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_range.mpr (hdigit x hx)⟩
      · intro x _ y _ he
        have h := congrArg Prod.fst he
        have k := congrArg Prod.snd he
        dsimp at h k
        exact (Nat.mod_add_div x B).symm.trans (by rw [h, k, Nat.mod_add_div])
    rw [Finset.card_product, Finset.card_range] at hinj
    exact hinj.trans (by simpa [pow_succ] using Nat.mul_le_mul_right ((p + 1) / 2) hF)

def noCarryClass (p i d : ℕ) : Finset ℕ :=
  (Finset.range (p ^ (d + 1))).filter (fun x =>
    x % p = i ∧ ∀ j : Fin (d + 1), 2 * (x % p ^ (j.val + 1)) < p ^ (j.val + 1))

theorem noCarryClass_card (p i d : ℕ) (hp : 0 < p) :
    (noCarryClass p i d).card ≤ ((p + 1) / 2) ^ d := by
  classical
  unfold noCarryClass
  refine noCarryResidueCount p i d hp _ (Finset.filter_subset _ _) ?_ ?_
  · intro x hx
    exact (Finset.mem_filter.mp hx).2.1
  · intro x hx j hj hjd
    have he : j - 1 + 1 = j := by omega
    simpa only [he] using (Finset.mem_filter.mp hx).2.2 (⟨j - 1, by omega⟩ : Fin (d + 1))

theorem noCarryClass_mem (p i d n : ℕ) (hi : i < p) (hin : i ≤ n) (hdvd : p ∣ n - i)
    (hcarry : ∀ j : ℕ, 1 ≤ j → 2 * (n % p ^ j) < p ^ j) :
    n % p ^ (d + 1) ∈ noCarryClass p i d := by
  classical
  unfold noCarryClass
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) _)), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega))]
    obtain ⟨a, ha⟩ := hdvd
    have hn : n = i + p * a := by omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · intro j
    have h2 : j.val + 1 ≤ d + 1 := by omega
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p h2)]
    exact hcarry (j.val + 1) (by omega)

end SieveCount

namespace SieveCount

/-- Counting by the quotient and the residue of an invertible affine map. -/
theorem affine_blocks (A T p r : ℕ) (E R : Finset ℕ)
    (hp : 3 ≤ p) (hA : 0 < A) (hc : A.Coprime p)
    (hT : p ^ (2 * r + 1) ≤ T) (hE : E ⊆ Finset.range T)
    (hR : R.card ≤ ((p + 1) / 2) ^ (2 * r))
    (hres : ∀ u ∈ E, (A * (u + 1) - 1) % p ^ (2 * r + 1) ∈ R) :
    2 ^ r * p * E.card ≤ 2 * T := by
  let M := p ^ (2 * r + 1)
  let C := (p + 1) / 2
  have hM : 0 < M := pow_pos (by omega) _
  have hcop : M.Coprime A := (hc.pow_right _).symm
  let code (u : ℕ) := (u / M, (A * (u + 1) - 1) % M)
  have hcount : E.card ≤ (Finset.range (T / M + 1) ×ˢ R).card := by
    apply Finset.card_le_card_of_injOn code
    · intro u hu
      apply Finset.mem_product.mpr
      refine ⟨Finset.mem_range.mpr ?_, hres u hu⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_range.mp (hE hu)).le)
    · intro x hx y hy hxy
      have hdiv : x / M = y / M := congrArg Prod.fst hxy
      have hmod : A * (x + 1) - 1 ≡ A * (y + 1) - 1 [MOD M] := congrArg Prod.snd hxy
      have hxpos : 0 < A * (x + 1) := by positivity
      have hypos : 0 < A * (y + 1) := by positivity
      have ha := hmod.add_right 1
      rw [Nat.sub_add_cancel hxpos, Nat.sub_add_cancel hypos] at ha
      have heq : x % M = y % M :=
        Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime hcop ha)
      have h1 := Nat.div_add_mod x M
      have h2 := Nat.div_add_mod y M
      rw [hdiv, heq] at h1
      omega
  simp only [Finset.card_product, Finset.card_range] at hcount
  have hhalf : 2 * C ^ 2 ≤ p ^ 2 := by
    have hdouble : 2 * C ≤ p + 1 := by dsimp [C]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
    have hsquare := Nat.pow_le_pow_left hdouble 2
    rw [hk] at hsquare ⊢
    nlinarith
  have hpow : 2 ^ r * C ^ (2 * r) ≤ p ^ (2 * r) := by
    simpa only [← pow_mul, mul_pow] using Nat.pow_le_pow_left hhalf r
  have hquot : (T / M + 1) * M ≤ 2 * T := by
    have hle := Nat.div_mul_le_self T M
    change M ≤ T at hT
    nlinarith
  calc
    2 ^ r * p * E.card ≤ 2 ^ r * p * ((T / M + 1) * R.card) :=
      Nat.mul_le_mul_left _ hcount
    _ ≤ 2 ^ r * p * ((T / M + 1) * C ^ (2 * r)) := by gcongr
    _ = (T / M + 1) * p * (2 ^ r * C ^ (2 * r)) := by ring
    _ ≤ (T / M + 1) * p * p ^ (2 * r) := Nat.mul_le_mul_left _ hpow
    _ = (T / M + 1) * M := by dsimp [M]; rw [pow_succ]; ring
    _ ≤ 2 * T := hquot

/-- Bound one fixed-prime, fixed-remainder fiber in the progression. -/
theorem prime_fiber (A T p i r : ℕ) (E : Finset ℕ)
    (hp : 3 ≤ p) (hA : 0 < A) (hc : A.Coprime p) (hiA : i < A) (hip : i < p)
    (hT : p ^ (2 * r + 1) ≤ T) (hE : E ⊆ Finset.range T)
    (hcond : ∀ u ∈ E, p ∣ A * (u + 1) - 1 - i ∧
      ∀ j : ℕ, 1 ≤ j → 2 * ((A * (u + 1) - 1) % p ^ j) < p ^ j) :
    2 ^ r * p * E.card ≤ 2 * T := by
  apply affine_blocks A T p r E (noCarryClass p i (2 * r)) hp hA hc hT hE
    (noCarryClass_card p i (2 * r) (by omega))
  intro u hu
  obtain ⟨hdvd, hcarry⟩ := hcond u hu
  have huA : A ≤ A * (u + 1) := Nat.le_mul_of_pos_right _ (by omega)
  exact noCarryClass_mem p i (2 * r) _ hip (by omega) hdvd hcarry

end SieveCount

open Finset

namespace CarryBound

theorem cover_dyadic (E : Finset ℕ) (F : ℕ → ℕ → Finset ℕ) (k L T m : ℕ)
    (hm : 0 < m) (hcover : ∀ u ∈ E, ∃ p i : ℕ, 0 < p ∧ p < 2^L ∧ i ≤ k ∧ u ∈ F p i)
    (hsize : ∀ p i, 0 < p → i ≤ k → m * p * (F p i).card ≤ 2*T) :
    m * E.card ≤ 2*(k+1)*L*T := by
  classical
  let I (d : ℕ) := (range (2^d)).product (range (k+1))
  let G (d : ℕ) := (I d).biUnion (fun x => F (2^d+x.1) x.2)
  have hsub : E ⊆ (range L).biUnion G := by
    intro u hu
    obtain ⟨p,i,hp,hpL,hi,h⟩ := hcover u hu
    let d := Nat.log 2 p
    have hlow : 2^d ≤ p := Nat.pow_log_le_self 2 hp.ne'
    have hhigh : p < 2^d*2 := by
      simpa only [pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    apply mem_biUnion.mpr
    refine ⟨d, mem_range.mpr (Nat.log_lt_of_lt_pow hp.ne' hpL), ?_⟩
    apply mem_biUnion.mpr
    refine ⟨(p-2^d,i), mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, ?_⟩
    simpa only [Nat.add_sub_of_le hlow] using h
  have hG (d : ℕ) : (G d).card ≤ (2*T*(k+1))/m := by
    set B := 2^d
    have hB : 0 < B := pow_pos (by decide) _
    let cap := (2*T)/(B*m)
    have hI : (G d).card ≤ B*(k+1)*cap := by
      have hb := card_biUnion_le_card_mul (I d) (fun x => F (B+x.1) x.2) cap (by
        intro x hx
        obtain ⟨_, hi⟩ := mem_product.mp hx
        have hb := hsize (B+x.1) x.2 (by omega) (by have := mem_range.mp hi; omega)
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos hB hm)).mpr
        calc
          _ = m * B * (F (B+x.1) x.2).card := by ac_rfl
          _ ≤ m * (B+x.1) * (F (B+x.1) x.2).card := by gcongr; omega
          _ ≤ _ := hb)
      calc
        _ ≤ (I d).card * cap := hb
        _ = B*(k+1)*cap := by simp [I, B, Finset.card_product]
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      _ ≤ B*(k+1)*cap*m := Nat.mul_le_mul_right _ hI
      _ = (cap * (B*m))*(k+1) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hAll := (card_le_card hsub).trans (card_biUnion_le_card_mul (range L) G _ (fun d _ => hG d))
  rw [card_range] at hAll
  calc
    _ ≤ m * (L * (2*T*(k+1)/m)) := Nat.mul_le_mul_left _ hAll
    _ = L * ((2*T*(k+1)/m)*m) := by ac_rfl
    _ ≤ L * (2*T*(k+1)) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ac_rfl

end CarryBound

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R2_H2_R1_H1_R2.H1 := by
  classical
  intro A k T r L hk hL E hE hw
  let good (p i u : ℕ) : Prop :=
    3 ≤ p ∧ k < p ∧ A.Coprime p ∧ p^(2*r+1) ≤ T ∧
    p ∣ A*(u+1)-1-i ∧ ∀ j : ℕ, 1 ≤ j → 2*((A*(u+1)-1) % p^j) < p^j
  let F (p i : ℕ) := E.filter (good p i)
  apply CarryBound.cover_dyadic E F k L T (2^r) (by positivity)
  · intro u hu
    obtain ⟨p,i,hi,hp,hkp,hc,hs,hdiv,hcarry⟩ := hw u hu
    have hsmall : p ≤ p ^ (2*r+1) := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ 2*r+1)
    exact ⟨p, i, by omega, by omega, hi,
      Finset.mem_filter.mpr ⟨hu, hp, hkp, hc, hs, hdiv, hcarry⟩⟩
  · intro p i _ hi
    by_cases he : (F p i).Nonempty
    · obtain ⟨u,hu⟩ := he
      obtain ⟨hp,hkp,hc,hs,_⟩ := (Finset.mem_filter.mp hu).2
      apply SieveCount.prime_fiber A T p i r (F p i) hp (by omega) hc (by omega) (by omega) hs
      · exact (Finset.filter_subset _ _).trans hE
      · intro v hv
        exact (Finset.mem_filter.mp hv).2.2.2.2.2
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
