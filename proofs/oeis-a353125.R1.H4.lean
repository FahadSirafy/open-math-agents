import OMAReductions.R_oeis_a353125_R1
import Mathlib

/- A353125. A recurrence for visits from the ternary Goldbach estimate.
-/

/-!
# Coverage and multiplicities in A353125

From the quantitative ternary prime estimate, we show that every integer
at least two except three is eventually visited. Counting first visits
then gives the prime partition lower bound with a criterion for strictness.
-/

open OMA.S_oeis_a353125
namespace MP
def f (n : ℕ) := n.primeFactorsList.sum
def cnt (n x : ℕ) := (terms n).count x
def seen (x : ℕ) := ∃ n : ℕ, 1 ≤ n ∧ a n = x
def hit (x k : ℕ) := ∃ n : ℕ, k ≤ cnt n x
def Full : Prop := ∀ x : ℕ, 2 ≤ x → x ≠ 3 → seen x
end MP

/-! ## Seq -/

namespace MP

theorem a_one : a 1 = 2 := rfl

theorem terms_succ (n : ℕ) : terms (n+1) = a (n+2) :: terms n := by
  change step (terms n) = (step (terms n)).headD 0 :: terms n
  cases terms n <;> rfl

theorem cnt_zero (x : ℕ) : cnt 0 x = if 2 = x then 1 else 0 := by
  change [2].count x = _
  simp [List.count_cons]

theorem cnt_succ (n x : ℕ) : cnt (n+1) x = cnt n x + if a (n+2) = x then 1 else 0 := by
  unfold cnt
  rw [terms_succ, List.count_cons]
  simp

theorem cnt_eq (n x : ℕ) :
    cnt n x = ((Finset.Icc 1 (n+1)).filter (fun i => a i = x)).card := by
  induction n with
  | zero =>
    rw [cnt_zero]
    rw [show 0 + 1 = 1 by rfl, Finset.Icc_self,
      show ({1} : Finset ℕ) = insert 1 ∅ by rfl, Finset.filter_insert, a_one]
    split <;> simp_all
  | succ n ih =>
    have he : Finset.Icc 1 (n+1+1) =
        insert (n+2) (Finset.Icc 1 (n+1)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [cnt_succ, ih, he, Finset.filter_insert]
    have hn : n+2 ∉ (Finset.Icc 1 (n+1)).filter (fun i => a i = x) := by simp
    split <;> simp_all

theorem hit_iff (x k : ℕ) : hit x k ↔ (k : ℕ∞) ≤ M x := by
  unfold M
  constructor
  · rintro ⟨n, hn⟩
    rw [cnt_eq] at hn
    have hc : (k : ℕ∞) ≤
        (((Finset.Icc 1 (n+1)).filter fun i => a i = x).card : ℕ∞) := by exact_mod_cast hn
    rw [← Set.encard_coe_eq_coe_finsetCard] at hc
    apply hc.trans (Set.encard_mono ?_)
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi
    exact ⟨hi.1.1, hi.2⟩
  · intro hk
    obtain ⟨S, hS, hc⟩ := Set.exists_subset_encard_eq hk
    obtain ⟨n, hn⟩ := (Set.finite_of_encard_le_coe hc.le).bddAbove
    refine ⟨n, ?_⟩
    rw [cnt_eq]
    have hl : S ⊆ ↑((Finset.Icc 1 (n+1)).filter fun i => a i = x) := by
      intro i hi
      have hh := hS hi
      have hle : i ≤ n := hn hi
      change 1 ≤ i ∧ a i = x at hh
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hh.1, by omega⟩, hh.2⟩
    have hh := Set.encard_mono hl
    rw [hc, Set.encard_coe_eq_coe_finsetCard] at hh
    exact_mod_cast hh

theorem a_succ (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = if cnt (n-1) (a n) = 1 then f (a n) else cnt (n-1) (a n) * a n := by
  match n with
  | 0 => omega
  | 1 => rfl
  | n+2 =>
    change (step (terms (n+1))).headD 0 =
      if cnt (n+1) (a (n+2)) = 1 then f (a (n+2))
      else cnt (n+1) (a (n+2)) * a (n+2)
    unfold cnt
    rw [terms_succ]
    by_cases h : a (n+2) ∈ terms n
    · have hp := List.count_pos_iff.mpr h
      simp [step, h, List.count_cons_self, Nat.ne_of_gt hp]
    · simp [step, f, h, List.count_cons_self, List.count_eq_zero.mpr h]

theorem cnt_pos (n : ℕ) (hn : 1 ≤ n) : 0 < cnt (n-1) (a n) := by
  match n with
  | 0 => omega
  | 1 => decide
  | n+2 =>
    change 0 < cnt (n+1) (a (n+2))
    rw [cnt_succ, if_pos rfl]
    omega

theorem f_valid (x : ℕ) (hx : 2 ≤ x) (hx3 : x ≠ 3) :
    2 ≤ f x ∧ f x ≠ 3 := by
  have hp := Nat.prod_primeFactorsList (n := x) (by omega)
  unfold f
  cases he : x.primeFactorsList with
  | nil =>
    rw [he, List.prod_nil] at hp
    omega
  | cons p ps =>
    have hprime : 2 ≤ p := (Nat.prime_of_mem_primeFactorsList
      (n := x) (p := p) (by rw [he]; simp)).two_le
    cases ps with
    | nil =>
      rw [he, List.prod_cons, List.prod_nil, mul_one] at hp
      simpa [hp] using And.intro hx hx3
    | cons q qs =>
      have hq : 2 ≤ q := (Nat.prime_of_mem_primeFactorsList
        (n := x) (p := q) (by rw [he]; simp)).two_le
      simp only [List.sum_cons]
      omega

private theorem a_valid (n : ℕ) : 2 ≤ a n ∧ a n ≠ 3 := by
  induction n with
  | zero => exact ⟨le_rfl, by decide⟩
  | succ n ih =>
    by_cases hn : 1 ≤ n
    · rw [a_succ n hn]
      split
      · exact f_valid _ ih.1 ih.2
      · have hc := cnt_pos n hn
        have hm := Nat.mul_le_mul (show 2 ≤ cnt (n-1) (a n) by omega) ih.1
        omega
    · have : n = 0 := by omega
      subst n
      rw [a_one]
      omega

theorem two_le (n : ℕ) : 2 ≤ a n := (a_valid n).1

theorem ne_three (n : ℕ) : a n ≠ 3 := (a_valid n).2

theorem at_hit (x k : ℕ) (hx : hit x k) (hk : 1 ≤ k) :
    ∃ i : ℕ, 1 ≤ i ∧ a i = x ∧ cnt (i-1) x = k := by
  unfold hit at hx
  have hs := Nat.find_spec hx
  cases he : Nat.find hx with
  | zero =>
    rw [he, cnt_zero] at hs
    refine ⟨1, le_rfl, ?_, ?_⟩
    · rw [a_one]
      split at hs <;> omega
    · rw [show 1-1 = 0 by decide, cnt_zero]
      split at hs <;> split <;> omega
  | succ n =>
    have hp := Nat.find_min hx (m := n) (by omega)
    rw [he, cnt_succ] at hs
    refine ⟨n+2, by omega, ?_, ?_⟩
    · split at hs <;> omega
    · change cnt (n+1) x = k
      rw [cnt_succ]
      split at hs <;> split <;> omega

theorem seen_mul (x k : ℕ) (hx : hit x k) (hk : 2 ≤ k) : seen (k*x) := by
  obtain ⟨i, hi, hx', hc⟩ := at_hit x k hx (by omega)
  refine ⟨i+1, by omega, ?_⟩
  rw [a_succ i hi, hx', hc, if_neg (by omega : k ≠ 1)]

theorem seen_f (x : ℕ) (hx : seen x) : seen (f x) := by
  obtain ⟨n, hn, he⟩ := hx
  have hh : hit x 1 := by
    refine ⟨n-1, ?_⟩
    subst x
    exact cnt_pos n hn
  obtain ⟨i, hi, hx', hc⟩ := at_hit x 1 hh le_rfl
  refine ⟨i+1, by omega, ?_⟩
  rw [a_succ i hi, hx', hc, if_pos rfl]

end MP

/-! ## Strict -/

namespace MP

theorem count_strict (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (he : a i = a j) :
    cnt (i-1) (a i) < cnt (j-1) (a j) := by
  rw [he, cnt_eq, cnt_eq]
  apply Finset.card_lt_card
  constructor
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
  · intro h
    have h' := @h j (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_Icc] at h'
    omega

private theorem f_of_two (x : ℕ) (hx : 2 ≤ x) (h : f x = 2) : x = 2 := by
  have hp := Nat.prod_primeFactorsList (n := x) (by omega)
  unfold f at h
  cases he : x.primeFactorsList with
  | nil =>
    rw [he, List.prod_nil] at hp
    omega
  | cons p ps =>
    have hprime : 2 ≤ p := (Nat.prime_of_mem_primeFactorsList
      (n := x) (p := p) (by rw [he]; simp)).two_le
    rw [he, List.sum_cons] at h
    cases ps with
    | nil =>
      rw [he, List.prod_cons, List.prod_nil, mul_one] at hp
      rw [List.sum_nil] at h
      omega
    | cons q qs =>
      have hq : 2 ≤ q := (Nat.prime_of_mem_primeFactorsList
        (n := x) (p := q) (by rw [he]; simp)).two_le
      rw [List.sum_cons] at h
      omega

private theorem cnt_two_lt : ¬ hit 2 3 := by
  intro hx
  obtain ⟨i, hi, ha, hc⟩ := at_hit 2 3 hx (by decide)
  match i with
  | 0 => omega
  | 1 => revert hc; decide
  | i+2 =>
    change cnt (i+1) 2 = 3 at hc
    rw [cnt_succ, if_pos ha] at hc
    rw [a_succ (i+1) (by omega)] at ha
    rw [Nat.add_sub_cancel] at ha
    split at ha
    next hh =>
      have h := f_of_two _ (two_le _) ha
      rw [h] at hh
      omega
    next hh =>
      have hp := cnt_pos (i+1) (by omega)
      rw [Nat.add_sub_cancel] at hp
      have hm := Nat.mul_le_mul (show 2 ≤ cnt i (a (i+1)) by omega) (two_le (i+1))
      omega

theorem M_two : M 2 = 2 := by
  have hf : f 2 = 2 := by simp [f, Nat.primeFactorsList_prime Nat.prime_two]
  have ha : a (1+1) = 2 := by
    rw [a_succ 1 le_rfl, a_one, Nat.sub_self, cnt_zero, if_pos rfl, if_pos rfl, hf]
  have hc : 2 ≤ cnt (0+1) 2 := by
    rw [cnt_succ, cnt_zero, if_pos rfl]
    rw [if_pos (show a (0+2) = 2 from ha)]
  have hl : (2 : ℕ∞) ≤ M 2 := (hit_iff 2 2).mp ⟨1, hc⟩
  have hh : M 2 < 2 + 1 := by
    exact lt_of_not_ge (mt (hit_iff 2 3).mpr cnt_two_lt)
  exact le_antisymm ((ENat.lt_add_one_iff (by simp)).mp hh) hl

theorem M_three : M 3 = 0 := by
  have he : {n : ℕ | 1 ≤ n ∧ a n = 3} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n h => ne_three n h.2
  rw [M, he, Set.encard_empty]

end MP

/-! ## Bij -/

namespace MP

theorem f_mul (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : f (x*y) = f x + f y := by
  unfold f
  exact (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').sum_eq.trans List.sum_append

theorem f_prime {p : ℕ} (hp : p.Prime) : f p = p := by
  simp [f, Nat.primeFactorsList_prime hp]

private theorem split_composite (n : ℕ) (hn : 2 ≤ n) (hc : ¬n.Prime) :
    ∃ u v : ℕ, 2 ≤ u ∧ 2 ≤ v ∧ u < n ∧ v < n ∧ n = u*v := by
  obtain ⟨u,v,hu,hv,e⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  have h1 : 2 ≤ u := by
    by_contra! h
    rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> simp at e <;> omega
  have h2 : 2 ≤ v := by
    by_contra! h
    rcases (show v = 0 ∨ v = 1 by omega) with rfl|rfl <;> simp at e <;> omega
  exact ⟨u,v,h1,h2,hu,hv,e.symm⟩

private theorem f_bound (n : ℕ) (hn : 2 ≤ n) : 2 ≤ f n ∧ f n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · rw [f_prime hp]
      exact ⟨hn,le_rfl⟩
    obtain ⟨u,v,h1,h2,hu,hv,e⟩ := split_composite n hn hp
    obtain ⟨a,b⟩ := ih u hu h1
    obtain ⟨c,d⟩ := ih v hv h2
    have h : u + v ≤ u*v := by nlinarith
    rw [e,f_mul u v (by omega) (by omega)]
    omega

theorem f_le (n : ℕ) : f n ≤ n := by
  by_cases hn : 2 ≤ n
  · exact (f_bound n hn).2
  rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> simp [f]

theorem f_comp (n : ℕ) (hn : 2 ≤ n) (hc : ¬ n.Prime) : 2 * f n ≤ n + 4 := by
  obtain ⟨u,v,h1,h2,_,_,e⟩ := split_composite n hn hc
  rw [e,f_mul u v (by omega) (by omega)]
  nlinarith [f_le u, f_le v]

theorem f_lower (n : ℕ) (hn : 2 ≤ n) : 2 ≤ f n := (f_bound n hn).1

private theorem prime_product (s : Multiset ℕ) (hs : ∀ i ∈ s, Nat.Prime i) :
    (s.prod.primeFactorsList : Multiset ℕ) = s := by
  have h := Nat.primeFactorsList_unique (Multiset.prod_toList s)
    (fun p hp => hs p (Multiset.mem_toList.mp hp))
  exact (Multiset.coe_eq_coe.mpr h.symm).trans s.coe_toList

/-- A prime partition yields its product. Factorization recovers the partition
as a multiset, so no ordering or choice of representatives is counted. -/
theorem partsCard (m : ℕ) (hm : 2 ≤ m) :
    {x : ℕ | f x = m}.encard = (A000607 m : ℕ∞) := by
  let S := ((Finset.univ : Finset (Nat.Partition m)).filter (fun p => ∀ i ∈ p.parts, i.Prime))
  have hs (p : ↥(↑S : Set (Nat.Partition m))) : ∀ i ∈ p.val.parts, Nat.Prime i :=
    (Finset.mem_filter.mp p.property).2
  let toPart (x : ↥{x : ℕ | f x = m}) : ↥(↑S : Set (Nat.Partition m)) :=
    ⟨⟨x.val.primeFactorsList,fun hi => Nat.pos_of_mem_primeFactorsList (Multiset.mem_coe.mp hi),
       (Multiset.sum_coe _).trans x.property⟩,
     Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ hi =>
       Nat.prime_of_mem_primeFactorsList (Multiset.mem_coe.mp hi)⟩⟩
  let toNat (p : ↥(↑S : Set (Nat.Partition m))) : ↥{x : ℕ | f x = m} :=
    ⟨p.val.parts.prod,by
      change f p.val.parts.prod = m
      unfold f
      rw [← Multiset.sum_coe,prime_product p.val.parts (hs p),p.val.parts_sum]⟩
  change _ = (S.card : ℕ∞)
  rw [← Set.encard_coe_eq_coe_finsetCard]
  apply Set.encard_congr
  refine ⟨toPart,toNat,?_,?_⟩
  · intro x
    apply Subtype.ext
    have hx : f x.val = m := x.property
    have h0 : x.val ≠ 0 := by have := f_le x.val; omega
    exact (Multiset.prod_coe _).trans (Nat.prod_primeFactorsList h0)
  · intro p
    apply Subtype.ext
    exact Nat.Partition.ext (prime_product p.val.parts (hs p))

end MP

/-! ## Finite -/

namespace MP

theorem f_finite (m : ℕ) : {x : ℕ | f x = m}.Finite := by
  by_cases hm : 2 ≤ m
  · exact Set.finite_of_encard_le_coe (partsCard m hm).le
  apply (Set.finite_Iio 2).subset
  intro x hx
  change f x = m at hx
  change x < 2
  by_contra! h
  have := f_lower x h
  omega

/-- Every position after the first is determined by the preceding value
and its occurrence number. For a fixed successor, these pairs range over
a finite set. -/
theorem M_finite (m : ℕ) : {n : ℕ | 1 ≤ n ∧ a n = m}.Finite := by
  let S := {i : ℕ | 1 ≤ i ∧ a (i+1) = m}
  let g (i : ℕ) := (a i,cnt (i-1) (a i))
  have hmap : Set.MapsTo g S (({x : ℕ | f x = m} ∪ Set.Iic m) ×ˢ Set.Iic (m+1)) := by
    intro i hi
    obtain ⟨hi,he⟩ := hi
    rw [a_succ i hi] at he
    change (f (a i) = m ∨ a i ≤ m) ∧ cnt (i-1) (a i) ≤ m+1
    split at he
    · exact ⟨Or.inl he,by omega⟩
    · have hu := Nat.le_mul_of_pos_left (a i) (cnt_pos i hi)
      have hv := Nat.le_mul_of_pos_right (cnt (i-1) (a i)) (show 0 < a i by have := two_le i; omega)
      exact ⟨Or.inr (hu.trans_eq he),by omega⟩
  have hinj : Set.InjOn g S := by
    intro i hi j hj he
    obtain ⟨e1,e2⟩ := Prod.mk.inj he
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim ((count_strict i j hi.1 h e1).ne e2)
    · exact h
    · exact False.elim ((count_strict j i hj.1 h e1.symm).ne e2.symm)
  have hS : S.Finite := Set.Finite.of_injOn hmap hinj
    (((f_finite m).union (Set.finite_Iic m)).prod (Set.finite_Iic (m+1)))
  apply ((Set.finite_singleton 1).union (hS.image (fun i : ℕ => i+1))).subset
  rintro n ⟨hn,he⟩
  by_cases h : n = 1
  · exact Or.inl h
  · exact Or.inr ⟨n-1,⟨by omega, by rwa [Nat.sub_add_cancel hn]⟩,Nat.sub_add_cancel hn⟩

/-- Heights eventually exceed any prescribed bound. -/
theorem eventual_height (T : ℕ) : ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n → T ≤ f (a n) := by
  let S := ⋃ m ∈ Set.Iio T, {x : ℕ | f x = m}
  have hS : S.Finite := (Set.finite_Iio T).biUnion (fun m _ => f_finite m)
  have hU : (⋃ x ∈ S, {n : ℕ | 1 ≤ n ∧ a n = x}).Finite :=
    hS.biUnion (fun x _ => M_finite x)
  obtain ⟨N,hN⟩ := hU.bddAbove
  refine ⟨N+1,by omega,?_⟩
  intro n hn
  by_contra! h
  have hs : a n ∈ S := Set.mem_biUnion h rfl
  have hu : n ≤ N := hN (Set.mem_biUnion hs ⟨by omega,rfl⟩)
  omega

theorem unbounded_height (T : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ T ≤ f (a n) := by
  obtain ⟨n,hn,h⟩ := eventual_height T
  exact ⟨n,hn,h n le_rfl⟩

end MP

/-! ## Part -/

namespace MP

/-- Partitions with all parts prime and at least r. -/
def ppFin (n r : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun p => ∀ i ∈ p.parts, i.Prime ∧ r ≤ i

theorem ppMem {n r : ℕ} {p : Nat.Partition n} :
    p ∈ ppFin n r ↔ ∀ i ∈ p.parts, i.Prime ∧ r ≤ i := by
  simp only [ppFin, Finset.mem_filter, Finset.mem_univ, true_and]

theorem ppAll (n : ℕ) : A000607 n = (ppFin n 2).card := by
  unfold A000607
  apply congrArg Finset.card
  ext p
  rw [ppMem, Finset.mem_filter]
  exact ⟨fun h i hi => ⟨h.2 i hi, (h.2 i hi).two_le⟩,
    fun h => ⟨Finset.mem_univ _, fun i hi => (h i hi).1⟩⟩

theorem ppZero (r : ℕ) : (ppFin 0 r).card = 1 := by
  have h : ppFin 0 r = Finset.univ := by
    ext p
    simp only [ppMem, Finset.mem_univ, iff_true]
    simp
  rw [h, Finset.card_univ, Fintype.card_unique]

theorem ppNone {n r : ℕ} (hn : 0 < n) (hr : n < r) : (ppFin n r).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  have hem : p.parts = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro i hi
    exact (Nat.not_le.mpr hr) ((ppMem.mp hp i hi).2.trans (Nat.Partition.le_of_mem_parts hi))
  have hs := p.parts_sum
  rw [hem, Multiset.sum_zero] at hs
  omega

/-- Add one specified part to a partition. -/
def ppInsert {n r : ℕ} (hr : 0 < r) (h : r ≤ n) (p : Nat.Partition (n - r)) :
    Nat.Partition n where
  parts := r ::ₘ p.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact hr
    · exact p.parts_pos hi
  parts_sum := by rw [Multiset.sum_cons, p.parts_sum, Nat.add_sub_of_le h]

/-- A partition using r is obtained uniquely by inserting a single r. -/
theorem ppHit {n r : ℕ} (hr : r.Prime) (h : r ≤ n) :
    ((ppFin n r).filter fun p => r ∈ p.parts).card = (ppFin (n - r) r).card := by
  symm
  refine Finset.card_bij (fun p _ => ppInsert hr.pos h p) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, ppMem]
    refine ⟨?_, Multiset.mem_cons_self _ _⟩
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact ⟨hr, le_rfl⟩
    · exact ppMem.mp hp i hi
  · intro p _ q _ hpq
    have h' := congrArg (fun b : Nat.Partition n => b.parts.erase r) hpq
    apply Nat.Partition.ext
    simpa only [ppInsert, Multiset.erase_cons_head] using h'
  · intro p hp
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
    let q : Nat.Partition (n - r) :=
      { parts := p.parts.erase r
        parts_pos := fun hi => p.parts_pos (Multiset.mem_of_mem_erase hi)
        parts_sum := by
          have hs := congrArg Multiset.sum (Multiset.cons_erase hm)
          rw [Multiset.sum_cons, p.parts_sum] at hs
          omega }
    refine ⟨q, ppMem.mpr (fun i hi => ppMem.mp hp i (Multiset.mem_of_mem_erase hi)), ?_⟩
    exact Nat.Partition.ext (Multiset.cons_erase hm)

theorem ppStep {n r : ℕ} (h : r ≤ n) : (ppFin n r).card =
    (if r.Prime then (ppFin (n - r) r).card else 0) + (ppFin n (r + 1)).card := by
  have hskip : ((ppFin n r).filter fun p => r ∉ p.parts) = ppFin n (r + 1) := by
    ext p
    rw [Finset.mem_filter, ppMem, ppMem]
    constructor
    · rintro ⟨hp, hn⟩ i hi
      obtain ⟨hpr, hle⟩ := hp i hi
      have hne : i ≠ r := by rintro rfl; exact hn hi
      exact ⟨hpr, by omega⟩
    · intro hp
      refine ⟨fun i hi => ⟨(hp i hi).1, (Nat.le_succ r).trans (hp i hi).2⟩, ?_⟩
      intro hi
      exact (Nat.not_succ_le_self r) (hp r hi).2
  rw [← Finset.card_filter_add_card_filter_not (s := ppFin n r) (fun p => r ∈ p.parts), hskip]
  by_cases hr : r.Prime
  · rw [if_pos hr, ppHit hr h]
  · rw [if_neg hr]
    have hf : ((ppFin n r).filter fun p => r ∈ p.parts) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
      exact hr (ppMem.mp hp r hm).1
    rw [hf, Finset.card_empty]

/-- Compute prime-partition counts by separating partitions that contain the
current candidate part from those that omit it. -/
def ppEval : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, n, r =>
    if n = 0 then 1 else if r ≤ n then
      (if r.Prime then ppEval f (n - r) r else 0) + ppEval f n (r + 1)
    else 0

theorem ppEval_correct (f n r : ℕ) (hr : 2 ≤ r) (hf : n + 1 + (n + 1 - r) ≤ f) :
    (ppFin n r).card = ppEval f n r := by
  induction f generalizing n r with
  | zero => omega
  | succ f ih =>
    rw [ppEval]
    by_cases hn : n = 0
    · rw [if_pos hn, hn, ppZero]
    rw [if_neg hn]
    by_cases h : r ≤ n
    · rw [if_pos h, ppStep h, ih (n - r) r hr (by omega), ih n (r + 1) (by omega) (by omega)]
    · rw [if_neg h, ppNone (by omega) (by omega)]

theorem ppSmallEval (m : ℕ) : A000607 m = ppEval (2*m+2) m 2 := by
  rw [ppAll]
  exact ppEval_correct _ _ _ (by omega) (by omega)

/-- Removing a part 3 injects the partitions of m-3 with minimum part at
least 3 into the corresponding partitions of m. Three residue classes
provide the initial lower bounds. -/
theorem ppAtLeastTwo (m : ℕ) (hm : 17 ≤ m) : 2 ≤ (ppFin m 3).card := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m ≤ 19
    · rw [ppEval_correct (2*m+2) m 3 (by omega) (by omega)]
      interval_cases m <;> decide +kernel
    rw [ppStep (show 3 ≤ m by omega), if_pos Nat.prime_three]
    exact (ih (m - 3) (by omega) (by omega)).trans (Nat.le_add_right _ _)

/-- Two additional partitions have no part 2, beyond those obtained
by appending a part 2 to a partition of m-2. -/
theorem partBound (m : ℕ) (hm : 17 ≤ m) : m ≤ A000607 m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m ≤ 18
    · rw [ppSmallEval]
      interval_cases m <;> decide +kernel
    rw [ppAll, ppStep (show 2 ≤ m by omega), if_pos Nat.prime_two, ← ppAll]
    have h₁ := ih (m - 2) (by omega) (by omega)
    have h₂ := ppAtLeastTwo m hm
    change m ≤ A000607 (m - 2) + (ppFin m 3).card
    omega

theorem part2 : A000607 2 = 1 := by
  rw [ppSmallEval]
  decide +kernel

theorem part3 : A000607 3 = 1 := by
  rw [ppSmallEval]
  decide +kernel

theorem part4 : A000607 4 = 1 := by
  rw [ppSmallEval]
  decide +kernel

theorem part5 : A000607 5 = 2 := by
  rw [ppSmallEval]
  decide +kernel

theorem part6 : A000607 6 = 2 := by
  rw [ppSmallEval]
  decide +kernel

theorem part7 : A000607 7 = 3 := by
  rw [ppSmallEval]
  decide +kernel

theorem part8 : A000607 8 = 3 := by
  rw [ppSmallEval]
  decide +kernel

theorem part9 : A000607 9 = 4 := by
  rw [ppSmallEval]
  decide +kernel

theorem part10 : A000607 10 = 5 := by
  rw [ppSmallEval]
  decide +kernel

theorem part11 : A000607 11 = 6 := by
  rw [ppSmallEval]
  decide +kernel

theorem part12 : A000607 12 = 7 := by
  rw [ppSmallEval]
  decide +kernel

theorem part13 : A000607 13 = 9 := by
  rw [ppSmallEval]
  decide +kernel

theorem part14 : A000607 14 = 10 := by
  rw [ppSmallEval]
  decide +kernel

theorem part15 : A000607 15 = 12 := by
  rw [ppSmallEval]
  decide +kernel

theorem part16 : A000607 16 = 14 := by
  rw [ppSmallEval]
  decide +kernel

theorem partSmall :
    A000607 2 = 1 ∧
    A000607 3 = 1 ∧
    A000607 4 = 1 ∧
    A000607 5 = 2 ∧
    A000607 6 = 2 ∧
    A000607 7 = 3 ∧
    A000607 8 = 3 ∧
    A000607 9 = 4 ∧
    A000607 10 = 5 ∧
    A000607 11 = 6 ∧
    A000607 12 = 7 ∧
    A000607 13 = 9 ∧
    A000607 14 = 10 ∧
    A000607 15 = 12 ∧
    A000607 16 = 14 :=
  ⟨part2, part3, part4, part5, part6, part7, part8, part9,
    part10, part11, part12, part13, part14, part15, part16⟩

end MP

/-! ## Count -/

namespace MP

/-- The times at which a first occurrence produces m. -/
def first (m : ℕ) : Set ℕ :=
  {i | 1 ≤ i ∧ a (i+1) = m ∧ cnt (i-1) (a i) = 1}

theorem first_image (m : ℕ) :
    a '' first m = {x : ℕ | seen x ∧ f x = m} := by
  ext x
  constructor
  · rintro ⟨i, ⟨hi, ha, hc⟩, rfl⟩
    rw [a_succ i hi, if_pos hc] at ha
    exact ⟨⟨i, hi, rfl⟩, ha⟩
  · rintro ⟨⟨n, hn, he⟩, hf⟩
    have h1 : hit x 1 := ⟨n-1, he ▸ cnt_pos n hn⟩
    obtain ⟨i, hi, hai, hc⟩ := at_hit x 1 h1 le_rfl
    refine ⟨i, ⟨hi, ?_, by rwa [hai]⟩, hai⟩
    rw [a_succ i hi, hai, if_pos hc, hf]

theorem first_inj (m : ℕ) : Set.InjOn a (first m) := by
  rintro i ⟨hi, _, hci⟩ j ⟨hj, _, hcj⟩ he
  rcases lt_trichotomy i j with h|h|h
  · have := count_strict i j hi h he
    omega
  · exact h
  · have := count_strict j i hj h he.symm
    omega

theorem first_card (m : ℕ) :
    (first m).encard = {x : ℕ | seen x ∧ f x = m}.encard := by
  rw [← (first_inj m).encard_image, first_image]

def outs (m : ℕ) : Set ℕ := {i | 1 ≤ i ∧ a (i+1) = m}

theorem outs_card (m : ℕ) (hm : 4 ≤ m) : (outs m).encard = M m := by
  have he : (fun i : ℕ => i+1) '' outs m = {i : ℕ | 1 ≤ i ∧ a i = m} := by
    ext i
    constructor
    · rintro ⟨j, ⟨hj, ha⟩, rfl⟩
      exact ⟨by dsimp; omega, ha⟩
    · rintro ⟨hi, hai⟩
      have hne : i ≠ 1 := by
        rintro rfl
        rw [a_one] at hai
        omega
      refine ⟨i-1, ⟨by omega, ?_⟩, by dsimp; omega⟩
      rwa [Nat.sub_add_cancel hi]
  unfold M
  rw [← he, Nat.succ_injective.encard_image]

theorem first_sub (m : ℕ) : first m ⊆ outs m :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem extra (m : ℕ) : first m ⊂ outs m ↔
    ∃ x k : ℕ, 2 ≤ x ∧ 2 ≤ k ∧ k*x=m ∧ hit x k := by
  rw [Set.ssubset_iff_of_subset (first_sub m)]
  constructor
  · rintro ⟨i, ⟨hi, ha⟩, hnot⟩
    have hne : cnt (i-1) (a i) ≠ 1 := fun hc => hnot ⟨hi, ha, hc⟩
    have hp := cnt_pos i hi
    rw [a_succ i hi, if_neg hne] at ha
    exact ⟨a i, _, two_le i, by omega, ha, i-1, le_rfl⟩
  · rintro ⟨x, k, _, hk, he, hh⟩
    obtain ⟨i, hi, hai, hc⟩ := at_hit x k hh (by omega)
    refine ⟨i, ⟨hi, ?_⟩, ?_⟩
    · rw [a_succ i hi, hai, hc, if_neg (by omega : k ≠ 1), he]
    · rintro ⟨_, _, h⟩
      rw [hai, hc] at h
      omega

theorem counted (h : Full) (m : ℕ) (hm : 4 ≤ m) :
    (A000607 m : ℕ∞) ≤ M m ∧
    ((A000607 m : ℕ∞) < M m ↔ ∃ x k : ℕ, 2 ≤ x ∧ 2 ≤ k ∧ k*x=m ∧ hit x k) := by
  have hp : (first m).encard = (A000607 m : ℕ∞) := by
    have he : {x : ℕ | seen x ∧ f x = m} = {x : ℕ | f x = m} := by
      ext x
      change seen x ∧ f x = m ↔ f x = m
      exact and_iff_right_of_imp fun hx => by
        have := f_le x
        exact h x (by omega) (by omega)
    rw [first_card, he, partsCard m (by omega)]
  have hf : (first m).Finite := Set.encard_ne_top_iff.mp (by simp [hp])
  rw [← hp, ← outs_card m hm, ← extra]
  refine ⟨Set.encard_le_encard (first_sub m), ?_, hf.encard_lt_encard⟩
  exact fun hlt => ⟨first_sub m, fun hs => (not_le_of_gt hlt) (Set.encard_le_encard hs)⟩

end MP

/-! ## Miss -/

namespace MP

/-- Every sufficiently large integer has a strictly larger preimage under the
sum of prime factors, with an explicit cubic size bound. -/
def Cubic : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∃ k : ℕ, m < k ∧ k ≤ 3*m^3 ∧ f k = m

/-- The orbit attains arbitrarily large heights with at least the tenth
power of that height in visits to the same value. -/
def Rich : Prop :=
  ∀ N : ℕ, ∃ x : ℕ, N ≤ f x ∧ hit x ((f x)^10)

/-- The elementary lift below the threshold. Each increase by two in the
target sum can be achieved by adding a single factor of two. -/
private theorem small_lift (m : ℕ) (hm : 5 ≤ m) :
    ∃ k : ℕ, m < k ∧ k ≤ 2^m ∧ f k = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases (show m = 5 ∨ m = 6 ∨ 7 ≤ m by omega) with rfl | rfl | h
    · refine ⟨6, by decide, by decide, ?_⟩
      rw [show 6=2*3 by decide, f_mul 2 3 (by decide) (by decide),
        f_prime Nat.prime_two, f_prime Nat.prime_three]
    · refine ⟨8, by decide, by decide, ?_⟩
      rw [show 8=2*(2*2) by decide, f_mul 2 (2*2) (by decide) (by decide),
        f_mul 2 2 (by decide) (by decide), f_prime Nat.prime_two]
    obtain ⟨k, hk, hb, hf⟩ := ih (m-2) (by omega) (by omega)
    refine ⟨2*k, by omega, ?_, ?_⟩
    · calc
        2*k ≤ 4*2^(m-2) := by omega
        _ = 2^m := by
          rw [show (4 : ℕ) = 2^2 by decide, ← pow_add]
          congr 1
          omega
    · rw [f_mul 2 k (by omega) (by omega), f_prime Nat.prime_two, hf]
      omega

/-- A sufficiently often visited value of height h covers the entire
interval from 2h through 24h³. -/
private theorem seen_band {N x : ℕ}
    (hc : ∀ m : ℕ, N ≤ m → ∃ k : ℕ, m < k ∧ k ≤ 3*m^3 ∧ f k = m)
    (hx : hit x ((f x)^10)) (hN : N ≤ f x) (hbig : 41472 ≤ f x)
    (m : ℕ) (hm : 2*f x ≤ m) (hm' : m ≤ 24*(f x)^3) : seen m := by
  obtain ⟨k, hk, hb, he⟩ := hc (m-f x) (by omega)
  have hbound : k ≤ (f x)^10 := by
    calc
      k ≤ 3*(m-f x)^3 := hb
      _ ≤ 3*(24*(f x)^3)^3 := by gcongr; omega
      _ = 41472*(f x)^9 := by ring
      _ ≤ (f x)*(f x)^9 := Nat.mul_le_mul_right _ hbig
      _ = (f x)^10 := by ring
  have hhit : hit x k := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, hbound.trans hi⟩
  have hy := seen_f (k*x) (seen_mul x k hhit (by omega))
  have hx0 : 0 < x := by have := f_le x; omega
  rwa [f_mul k x (by omega) hx0, he, Nat.sub_add_cancel (by omega : f x ≤ m)] at hy

theorem full_of_rich (hc : Cubic) (hr : Rich) : Full := by
  obtain ⟨N, hc⟩ := hc
  intro m hm hm3
  by_cases hsmall : m < 5
  · rcases (show m = 2 ∨ m = 4 by omega) with rfl|rfl
    · exact ⟨1, le_rfl, a_one⟩
    · have h2 : a 2 = 2 := by
        rw [show 2 = 1 + 1 by decide, a_succ 1 le_rfl, a_one]
        norm_num [cnt_zero, f_prime Nat.prime_two]
      have hh : hit 2 2 := by
        refine ⟨1, ?_⟩
        rw [cnt_succ 0]
        norm_num [cnt_zero, h2]
      exact seen_mul 2 2 hh le_rfl
  obtain ⟨x, hlarge, hx⟩ := hr (41472 + N + 2^N + m)
  have hpN : 0 ≤ (2:ℕ)^N := Nat.zero_le _
  have hbig : 41472 ≤ f x := by omega
  have hcube : f x ≤ (f x)^3 := Nat.le_self_pow (by decide) (f x)
  suffices aux : ∀ d n : ℕ, 5 ≤ n → n ≤ 24*(f x)^3 →
      2*f x - n ≤ d → seen n by
    exact aux (2*f x - m) m (by omega) (by omega) le_rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro n hn hn' hd
    by_cases hband : 2*f x ≤ n
    · exact seen_band hc hx (by omega) hbig n hband hn'
    have hlift : ∃ k : ℕ, n < k ∧ k ≤ 24*(f x)^3 ∧ f k = n := by
      by_cases h : N ≤ n
      · obtain ⟨k, hk, hb, hf⟩ := hc n h
        refine ⟨k, hk, hb.trans ?_, hf⟩
        calc
          3*n^3 ≤ 3*(2*f x)^3 := by gcongr; omega
          _ = 24*(f x)^3 := by ring
      · obtain ⟨k, hk, hb, hf⟩ := small_lift n hn
        have hp : 2^n ≤ (2:ℕ)^N := by gcongr <;> omega
        exact ⟨k, hk, by omega, hf⟩
    obtain ⟨k, hk, hb, hf⟩ := hlift
    have hseen := ih (2*f x-k) (by omega) k (by omega) hb le_rfl
    exact hf ▸ seen_f k hseen

end MP

/-! ## Cubes -/

namespace MP

/-- A product of three primes exceeds their sum while staying below the cube of the sum. -/
private theorem cubic_of_sum (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    p+q+r < p*q*r ∧ p*q*r ≤ (p+q+r)^3 ∧ f (p*q*r) = p+q+r := by
  have h1 := hp.two_le
  have h2 := hq.two_le
  have h3 := hr.two_le
  have h4 : p+q ≤ p*q := by nlinarith
  have h5 : 4 ≤ p*q := by omega
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [Nat.mul_le_mul h5 h3]
  · rw [pow_succ, sq]
    gcongr <;> omega
  · rw [f_mul (p*q) r (by omega) hr.pos, f_mul p q hp.pos hq.pos, f_prime hp,
      f_prime hq, f_prime hr]

/-- The existence part of the three-primes theorem gives the preimage bound. -/
theorem cubic_of_three_primes
    (h : ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Odd m →
      ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r = m) : Cubic := by
  obtain ⟨N, h⟩ := h
  refine ⟨N+3, ?_⟩
  intro m hm
  by_cases hodd : Odd m
  · obtain ⟨p,q,r,hp,hq,hr,he⟩ := h m (by omega) hodd
    obtain ⟨hl,hu,hf⟩ := cubic_of_sum p q r hp hq hr
    rw [he] at hl hu hf
    exact ⟨p*q*r, hl, by omega, hf⟩
  · have ho : Odd (m-3) := by
      rw [Nat.odd_iff] at hodd ⊢
      omega
    obtain ⟨p,q,r,hp,hq,hr,he⟩ := h (m-3) (by omega) ho
    obtain ⟨hl,hu,hf⟩ := cubic_of_sum p q r hp hq hr
    have hp2 := hp.two_le
    rw [he] at hl hu hf
    refine ⟨3*(p*q*r), by omega, Nat.mul_le_mul_left _ ?_, ?_⟩
    · exact hu.trans (Nat.pow_le_pow_left (by omega) _)
    · rw [f_mul 3 _ (by omega) (by omega), f_prime Nat.prime_three, hf]
      omega

end MP

/-! ## HDefs -/

namespace MP
def c (n x : ℕ) : ℕ := cnt (n-1) x
structure Cap (n H A : ℕ) : Prop where
  pos : 1 ≤ n
  hpos : 2 ≤ H
  apos : 1 ≤ A
  height : ∀ i : ℕ, 1 ≤ i → i ≤ n → f (a i) ≤ H
  bound : ∀ x : ℕ, c n x ≤ A

def wt (p : ℕ) : ℕ := if p % 3 = 2 then 20 else 19
def bigPrimes (t H : ℕ) := (Finset.Ioc t H).filter Nat.Prime
def mass (n H t : ℕ) : ℕ := ∑ p ∈ bigPrimes t H, wt p * (c n p - 1)
def thresh (H A B : ℕ) := H/2 + 2 + A + B^2 * A

def StructureAt (n H _A T : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n → T < f (a i) →
    (a i).Prime ∨ ∃ q k : ℕ, q.Prime ∧ H < 2*q ∧ q ≤ H ∧
      2 ≤ k ∧ k ≤ c n q ∧ a i = k*q
end MP

/-! ## HBasic -/

namespace MP
theorem c_eq (n x : ℕ) (hn : 1 ≤ n) :
    c n x = ((Finset.Icc 1 n).filter (fun i => a i = x)).card := by
  rw [c, cnt_eq, Nat.sub_add_cancel hn]

theorem c_le {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : c i (a i) ≤ c n (a i) := by
  rw [c_eq _ _ hi, c_eq _ _ (hi.trans hin)]
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
  exact ⟨⟨hj.1.1,hj.1.2.trans hin⟩,hj.2⟩

theorem c_pos {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) : 1 ≤ c n (a i) :=
  (cnt_pos i hi).trans_le (c_le hi hin)

theorem c_occ {n x : ℕ} (hn : 1 ≤ n) (hx : 1 ≤ c n x) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  rw [c_eq _ _ hn] at hx
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hx
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact ⟨i,(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,he⟩
end MP

/-! ## Above -/

namespace MP

/-- The occurrence number used to enter position i by a multiplication. -/
private def incoming (i : ℕ) := c (i-1) (a (i-1))

private theorem above_step {n H A z i : ℕ} (hc : Cap n H A) (hz : H < z)
    (hi : 1 ≤ i) (hin : i ≤ n) (he : a i = z) :
    1 ≤ i-1 ∧ 2 ≤ incoming i ∧ incoming i ≤ c n (a (i-1)) ∧
      incoming i * a (i-1) = z := by
  have hip : 1 ≤ i-1 := by
    have hpos := hc.hpos
    by_contra! h
    rw [show i = 1 by omega, a_one] at he
    omega
  have hstep := a_succ (i-1) hip
  rw [Nat.sub_add_cancel hi, he] at hstep
  have hp := cnt_pos (i-1) hip
  split at hstep
  · have := hc.height (i-1) hip (by omega)
    omega
  · rename_i hne
    exact ⟨hip, by unfold incoming c; omega, c_le hip (by omega), hstep.symm⟩

/-- Distinct occurrences of a fixed value above H have distinct incoming
multipliers. Cancelling the multiplier identifies the predecessor, whose
visit number then identifies the position. -/
private theorem above_count {n H A z : ℕ} (hc : Cap n H A) (hz : H < z)
    (S : Finset ℕ)
    (hS : ∀ i : ℕ, 1 ≤ i → i ≤ n → a i = z → incoming i ∈ S) :
    c n z ≤ S.card := by
  rw [c_eq n z hc.pos]
  refine Finset.card_le_card_of_injOn incoming ?_ ?_
  · intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
    exact hS i hil hiu he
  · intro i hi j hj hij
    obtain ⟨hi, hei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj, hej⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hj
    obtain ⟨hip, hki, _, hmi⟩ := above_step hc hz hil hiu hei
    obtain ⟨hjp, _, _, hmj⟩ := above_step hc hz hjl hju hej
    rw [← hij] at hmj
    have he := Nat.eq_of_mul_eq_mul_left (show 0 < incoming i by omega) (hmi.trans hmj.symm)
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim ((count_strict _ _ hip (by omega : i-1 < j-1) he).ne hij)
    · exact h
    · exact False.elim ((count_strict _ _ hjp (by omega : j-1 < i-1) he.symm).ne hij.symm)

/-- Each additional factor A in the cutoff removes at least one possible
incoming multiplier. -/
private theorem above_decay {n H A B : ℕ} (hc : Cap n H A)
    (hb : ∀ z : ℕ, H < z → c n z ≤ B) (j : ℕ) :
    ∀ z : ℕ, A^j * H < z → c n z ≤ B-j := by
  induction j with
  | zero => simpa using hb
  | succ j ih =>
    intro z hz
    have ha := hc.apos
    have hhi : H < z := lt_of_le_of_lt
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos (show 0 < A by omega))) hz
    have heq : B-(j+1) = (Finset.Ioc 1 (B-j)).card := by rw [Nat.card_Ioc]; omega
    rw [heq]
    apply above_count hc hhi
    intro i hi hin he
    obtain ⟨_, hki, hkn, hmul⟩ := above_step hc hhi hi hin he
    have hp : A^j * H < a (i-1) := by
      by_contra! h
      have hh := Nat.mul_le_mul (hkn.trans (hc.bound _)) h
      rw [hmul, ← mul_assoc, ← pow_succ'] at hh
      omega
    exact Finset.mem_Ioc.mpr ⟨hki,hkn.trans (ih _ hp)⟩

theorem above {n H A : ℕ} (hc : Cap n H A) :
    ∃ B : ℕ, (∀ z : ℕ, H < z → c n z ≤ B) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≤ A^B * H) ∧
      (∃ z : ℕ, 1 ≤ z ∧ z ≤ A*H ∧ B ≤ z.divisors.card) := by
  classical
  let S := (Finset.range (A+1)).filter (fun b => ∃ z : ℕ, H < z ∧ c n z = b)
  have hmem (z : ℕ) (hz : H < z) : c n z ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hc.bound z)), z, hz, rfl⟩
  have hs : S.Nonempty := ⟨_, hmem (H+1) (by omega)⟩
  let B := S.max' hs
  have hb (z : ℕ) (hz : H < z) : c n z ≤ B := S.le_max' _ (hmem z hz)
  refine ⟨B, hb, ?_, ?_⟩
  · intro i hi hin
    by_contra! h
    have hzero := above_decay hc hb B (a i) h
    have hpos : 0 < c n (a i) := lt_of_lt_of_le (cnt_pos i hi) (c_le hi hin)
    omega
  · have ha := hc.apos
    have hh := hc.hpos
    by_cases hzero : B = 0
    · exact ⟨1, le_rfl, Nat.mul_pos (by omega) (by omega), by omega⟩
    obtain ⟨z, hz, he⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2
    change c n z = B at he
    have hsmall : z ≤ A * H := by
      by_contra! h
      have hlt := above_decay hc hb 1 z (by simpa using h)
      omega
    refine ⟨z, by omega, hsmall, ?_⟩
    rw [← he]
    apply above_count hc hz
    intro i hi hin hei
    obtain ⟨_, _, _, hmul⟩ := above_step hc hz hi hin hei
    exact Nat.mem_divisors.mpr ⟨⟨a (i-1),hmul.symm⟩, by omega⟩

end MP

/-! ## Structure -/

namespace MP

private theorem cnt_prefix_le {i j x : ℕ} (hi : i ≤ j) : cnt i x ≤ cnt j x := by
  rw [cnt_eq, cnt_eq]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right
    (Nat.add_le_add_right hi 1)))

/-- In a prefix with maximum height H and maximum multiplicity below q,
each proper multiple of a prime q greater than H/2 can only have come
directly from q. -/
theorem large_prime_direct {n H q : ℕ}
    (hH : ∀ i : ℕ, 1 ≤ i → i ≤ n → f (a i) ≤ H)
    (hA : ∀ i : ℕ, 1 ≤ i → i ≤ n → cnt (n-1) (a i) < q)
    (hq : q.Prime) (hql : H < 2*q)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hd : q ∣ a i) (hg : q < a i) :
    2 ≤ i ∧ a (i-1) = q ∧ a i = cnt (i-2) q * q := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hqt := hq.two_le
    have hl : 2 ≤ i := by
      by_contra! hh
      rw [show i = 1 by omega,a_one] at hg
      omega
    have ha : H < a i := by
      obtain ⟨k,hk⟩ := hd
      have h2 : 2 ≤ k := by
        by_contra! hn
        rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp_all
      have hle := Nat.mul_le_mul_right q h2
      rw [mul_comm k q] at hle
      omega
    have hrel := a_succ (i-1) (by omega)
    rw [Nat.sub_add_cancel hi, show i-1-1 = i-2 by omega] at hrel
    have ht := hH (i-1) (by omega) (by omega)
    have hc : cnt (i-2) (a (i-1)) ≠ 1 := by
      intro hh
      rw [if_pos hh] at hrel
      omega
    rw [if_neg hc] at hrel
    have hd' : q ∣ a (i-1) := by
      rw [hrel] at hd
      rcases hq.dvd_mul.mp hd with hv|hv
      · have hpos := cnt_pos (i-1) (by omega)
        rw [show i-1-1 = i-2 by omega] at hpos
        have hsmall : cnt (i-2) (a (i-1)) < q :=
          lt_of_le_of_lt (cnt_prefix_le (by omega)) (hA (i-1) (by omega) (by omega))
        exact (not_le.mpr hsmall (Nat.le_of_dvd hpos hv)).elim
      · exact hv
    have hprec : a (i-1) = q := by
      by_contra hne
      have hgt := Nat.le_of_dvd (show 0 < a (i-1) by have := two_le (i-1); omega) hd'
      have hr := ih (i-1) (by omega) (by omega) (by omega) hd' (by omega)
      have hpos := cnt_pos (i-1) (by omega)
      rw [show i-1-1 = i-2 by omega] at hpos
      have hh : hit (a (i-1)) 1 := ⟨i-2, hpos⟩
      obtain ⟨j,hj,he,hcnt⟩ := at_hit _ _ hh le_rfl
      have hjl : j < i-1 := by
        by_contra! hh'
        have hb : cnt (i-2) (a (i-1)) ≤ cnt (j-1) (a (i-1)) :=
          cnt_prefix_le (by omega)
        omega
      have hs := ih j (by omega) hj (by omega) (he ▸ hd') (by omega)
      have hem : a (j-1) = a (i-1-1) := hs.2.1.trans hr.2.1.symm
      have hh' := count_strict (j-1) (i-1-1) (by omega) (by omega) hem
      rw [hr.2.1,hs.2.1,show j-1-1=j-2 by omega, show i-1-1-1=i-1-2 by omega] at hh'
      rw [hs.2.2,hr.2.2] at he
      exact (not_le.mpr hh' (Nat.eq_of_mul_eq_mul_right hq.pos he).ge)
    rw [hprec] at hrel
    exact ⟨hl, hprec, hrel⟩

/-- At a proper multiple of a prime above both A and H/2, the index
is determined uniquely by the value throughout the prefix. -/
theorem large_prime_unique {n H A q : ℕ} (hc : Cap n H A)
    (hq : q.Prime) (hqA : A < q) (hql : H < 2*q)
    (i j : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hd : q ∣ a i) (hg : q < a i) (he : a i = a j) : i = j := by
  have hdirect := large_prime_direct hc.height
    (fun l _ _ => lt_of_le_of_lt (hc.bound (a l)) hqA) hq hql
  obtain ⟨hi2,hi1,hei⟩ := hdirect i hi hin hd hg
  obtain ⟨hj2,hj1,hej⟩ := hdirect j hj hjn (he ▸ hd) (he ▸ hg)
  rw [hei,hej] at he
  have hcnt := Nat.eq_of_mul_eq_mul_right hq.pos he
  rcases lt_trichotomy i j with h|h|h
  · have := count_strict (i-1) (j-1) (by omega) (by omega) (hi1.trans hj1.symm)
    rw [hi1,hj1,show i-1-1=i-2 by omega, show j-1-1=j-2 by omega] at this
    omega
  · exact h
  · have := count_strict (j-1) (i-1) (by omega) (by omega) (hj1.trans hi1.symm)
    rw [hi1,hj1,show i-1-1=i-2 by omega, show j-1-1=j-2 by omega] at this
    omega

/-- A term above the value threshold H is obtained from a last value w at
most H. After the first jump, d more multiplications at least double the
value at each step while adding at most B to the height. -/
private theorem above_chain {n H A B : ℕ} (hc : Cap n H A)
    (hb : ∀ z : ℕ, H < z → c n z ≤ B)
    (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) (ht : H < a i) :
    ∃ w d : ℕ, 2 ≤ w ∧ w ≤ H ∧ w ∣ a i ∧
      2^d * H ≤ a i ∧ f (a i) ≤ f w + A + d*B := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hH := hc.hpos
    have hi2 : 2 ≤ i := by
      by_contra! h
      rw [show i = 1 by omega, a_one] at ht
      omega
    let k := c (i-1) (a (i-1))
    have hrel := a_succ (i-1) (by omega)
    rw [Nat.sub_add_cancel hi] at hrel
    change a i = if k = 1 then f (a (i-1)) else k * a (i-1) at hrel
    have he := hc.height (i-1) (by omega) (by omega)
    have hk0 : 0 < k := cnt_pos (i-1) (by omega)
    have hk1 : k ≠ 1 := by
      intro h
      rw [if_pos h] at hrel
      omega
    rw [if_neg hk1] at hrel
    have hk2 : 2 ≤ k := by omega
    have hk : k ≤ c n (a (i-1)) := c_le (by omega) (by omega)
    have hap := two_le (i-1)
    have hf : f (a i) = f k + f (a (i-1)) := by
      rw [hrel, f_mul k _ hk0 (by omega)]
    have hkf := f_le k
    by_cases hu : a (i-1) ≤ H
    · have hka := hc.bound (a (i-1))
      refine ⟨a (i-1),0,hap,hu,?_,by simpa using ht.le,by simpa using
        (show f (a i) ≤ f (a (i-1)) + A by omega)⟩
      rw [hrel]
      exact dvd_mul_left _ _
    · obtain ⟨w,d,hw,hw',hd,hle,hff⟩ :=
        ih (i-1) (by omega) (by omega) (by omega) (by omega)
      have hkb := hb _ (not_le.mp hu)
      refine ⟨w,d+1,hw,hw',?_,?_,?_⟩
      · rw [hrel]
        exact dvd_mul_of_dvd_right hd _
      · rw [pow_succ', mul_assoc, hrel]
        exact Nat.mul_le_mul hk2 hle
      · rw [Nat.succ_mul]
        omega

theorem structureAt {n H A B : ℕ} (hc : Cap n H A) (hA : 2*A < H) (h6 : 6 < H)
    (hb : ∀ z : ℕ, H < z → c n z ≤ B)
    (hm : ∀ i : ℕ, 1 ≤ i → i ≤ n → a i ≤ A^B * H) :
    StructureAt n H A (thresh H A B) := by
  intro i hi hin ht
  unfold thresh at ht
  have hp (w : ℕ) (hw : 2 ≤ w) (hf : H/2 + 2 < f w) : w.Prime ∨ H < w := by
    by_cases h : w.Prime
    · exact Or.inl h
    · have hcp := f_comp w hw h
      exact Or.inr (by omega)
  by_cases hlow : a i ≤ H
  · exact Or.inl ((hp _ (two_le i) (by omega)).resolve_right (not_lt.mpr hlow))
  obtain ⟨q,d,hq2,hqH,hd,hsize,hf⟩ := above_chain hc hb i hi hin (not_le.mp hlow)
  have hpow : 2^d ≤ A^B :=
    Nat.le_of_mul_le_mul_right (hsize.trans (hm i hi hin)) (by omega)
  have hd' : d ≤ A*B := by
    apply (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
    rw [pow_mul]
    exact hpow.trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := A)).le B)
  have hdb : d*B ≤ B^2*A := by
    calc
      d*B ≤ (A*B)*B := Nat.mul_le_mul_right _ hd'
      _ = _ := by ring
  have hfh : H/2 + 2 < f q := by omega
  have hq := (hp q hq2 hfh).resolve_right (not_lt.mpr hqH)
  have hql : H < 2*q := by have := f_le q; omega
  obtain ⟨hi2,hprec,heq⟩ := large_prime_direct hc.height
    (fun l _ _ => lt_of_le_of_lt (hc.bound (a l)) (show A < q by omega))
    hq hql i hi hin hd (by omega)
  have hcnt := c_le (i := i-1) (n := n) (by omega) (by omega)
  rw [hprec, c, show i-1-1=i-2 by omega] at hcnt
  have hk : 2 ≤ cnt (i-2) q := by
    by_contra! h
    have := Nat.mul_le_mul_right q (show cnt (i-2) q ≤ 1 by omega)
    rw [one_mul] at this
    omega
  exact Or.inr ⟨q, cnt (i-2) q, hq, hql, hqH, hk, hcnt, heq⟩

end MP

/-! ## Weight -/

namespace MP

/-- For every j from 1 to r/3, either j or 3j contributes a composite.
The image under division by 3 has at most as many elements as its source. -/
private theorem weight_bad_card (q r : ℕ) (hq : q.Prime) (h3 : 3 < q) :
    r / 3 ≤ 2 * ((Finset.Icc 2 r).filter (fun k => ¬ Nat.Prime (q + f k))).card := by
  let B := (Finset.Icc 2 r).filter (fun k => ¬ Nat.Prime (q + f k))
  have hsub : Finset.Icc 1 (r/3) ⊆ B ∪ B.image (fun b => b / 3) := by
    intro j hj
    obtain ⟨hj, hu⟩ := Finset.mem_Icc.mp hj
    by_cases hb : j ∈ B
    · exact Finset.mem_union.mpr (Or.inl hb)
    have hp : Nat.Prime (q + f j) := by
      by_cases h : j = 1
      · subst j
        simpa [f] using hq
      by_contra hn
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩)
    have hn : ¬ Nat.Prime (q + f (3*j)) := by
      rw [f_mul 3 j (by decide) hj, f_prime Nat.prime_three]
      intro h
      have h₁ := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
      have h₂ := Nat.odd_iff.mp (h.odd_of_ne_two (by omega))
      omega
    have hm : 3*j ∈ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hn⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨3*j, hm, by omega⟩))
  calc
    r / 3 = (Finset.Icc 1 (r/3)).card := by rw [Nat.card_Icc]; omega
    _ ≤ (B ∪ B.image (fun b => b / 3)).card := Finset.card_le_card hsub
    _ ≤ B.card + (B.image (fun b => b / 3)).card := Finset.card_union_le _ _
    _ ≤ B.card + B.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * B.card := (two_mul _).symm

/-- The prime shift q + 2, if prime, goes from weight 20 to weight 19. -/
private theorem weight_two (q : ℕ) (hq : q.Prime) (h3 : 3 < q)
    (hp : Nat.Prime (q + 2)) : wt q = 20 ∧ wt (q + 2) = 19 := by
  have h₁ : q % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h₂ : (q+2) % 3 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  exact ⟨if_pos (show q % 3 = 2 by omega), if_neg (show (q+2) % 3 ≠ 2 by omega)⟩

theorem weight_bound (q r : ℕ) (hq : q.Prime) (h3 : 3 < q) :
    20 * (∑ k ∈ (Finset.Icc 2 r).filter (fun k => Nat.Prime (q + f k)), wt (q + f k)) ≤
      19 * (wt q * (r-1)) := by
  by_cases hr : r < 2
  · simp [Finset.Icc_eq_empty_of_lt hr]
  by_cases hr' : r = 2
  · subst r
    rw [show Finset.Icc 2 2 = ({2} : Finset ℕ) by decide, Finset.filter_singleton,
      f_prime Nat.prime_two]
    split
    · next hp =>
        obtain ⟨ht, hu⟩ := weight_two q hq h3 hp
        rw [Finset.sum_singleton, f_prime Nat.prime_two, ht, hu]
    · simp
  have hbad := weight_bad_card q r hq h3
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 2 r)
    (fun k => Nat.Prime (q + f k))
  rw [Nat.card_Icc] at hsum
  have hs := Finset.sum_le_card_nsmul
    ((Finset.Icc 2 r).filter (fun k => Nat.Prime (q + f k)))
    (fun k => wt (q + f k)) 20 (fun k _ => by unfold wt; split <;> omega)
  rw [smul_eq_mul] at hs
  have hq' : 19 * (r-1) ≤ wt q * (r-1) :=
    Nat.mul_le_mul_right _ (by unfold wt; split <;> omega)
  have hdiv : r - 1 ≤ 4 * (r / 3) := by
    by_cases h : r < 6
    · interval_cases r <;> omega
    omega
  omega

end MP

/-! ## Contract -/

namespace MP

private def routes (n H t : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (bigPrimes t H).sigma fun q =>
    (Finset.Icc 2 (c n q)).filter fun k => Nat.Prime (q + f k)

private def targetP (s : Σ _ : ℕ, ℕ) := s.1 + f s.2

/-- Every arrival at a prime greater than three has a first-visit predecessor. -/
private theorem prime_pre {i p : ℕ} (hi : 1 ≤ i) (hp : p.Prime) (hp3 : 3 < p)
    (he : a i = p) :
    1 ≤ i-1 ∧ cnt (i-1-1) (a (i-1)) = 1 ∧ f (a (i-1)) = p := by
  have hi' : 1 ≤ i-1 := by
    by_contra! h
    have : i = 1 := by omega
    rw [this,a_one] at he
    omega
  have h : a (i-1+1) = p := by rwa [Nat.sub_add_cancel hi]
  rw [a_succ (i-1) hi'] at h
  split at h
  next hcnt => exact ⟨hi',hcnt,h⟩
  next hcnt =>
    rw [← h] at hp
    exact (Nat.not_prime_mul hcnt (by have := two_le (i-1); omega) hp).elim

/-- Subtract the one possible self-transition. Each remaining visit comes
from a product described by the structure statement, and distinct visits
have different predecessors. -/
private theorem contract_count {n H A T : ℕ} (hc : Cap n H A) (hs : StructureAt n H A T)
    (t : ℕ) (ht : T ≤ t) (ht3 : 3 ≤ t) (p : ℕ) (hp : p ∈ bigPrimes (t+A) H) :
    c n p - 1 ≤ ((routes n H t).filter fun s => targetP s = p).card := by
  obtain ⟨hb,hp⟩ := Finset.mem_filter.mp hp
  have htp := (Finset.mem_Ioc.mp hb).1
  have hp3 : 3 < p := by omega
  let S := (Finset.Icc 1 n).filter (fun i => a i = p)
  let R := (routes n H t).filter fun s => targetP s = p
  let g : (Σ _ : ℕ, ℕ) → ℕ := fun s => s.2 * s.1
  let u (i : ℕ) := a (i-1)
  have hmap : Set.MapsTo u S (insert p (R.image g) : Finset ℕ) := by
    intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi,hin⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hi',_,hf⟩ := prime_pre hi hp hp3 he
    apply Finset.mem_insert.mpr
    rcases hs (i-1) hi' (by omega) (by omega) with hpi|⟨q,k,hq,_,hqH,hk,hk',hei⟩
    · rw [f_prime hpi] at hf
      exact Or.inl hf
    · rw [hei, f_mul k q (by omega) hq.pos, f_prime hq, add_comm] at hf
      have hqt : t < q := by
        have := f_le k
        have := hc.bound q
        omega
      right
      refine Finset.mem_image.mpr ⟨⟨q,k⟩, Finset.mem_filter.mpr ⟨?_,hf⟩,hei.symm⟩
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqt,hqH⟩,hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hk'⟩, hf.symm ▸ hp⟩⟩
  have hinj : Set.InjOn u S := by
    intro i hi j hj he
    obtain ⟨hi,hei⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hej⟩ := Finset.mem_filter.mp hj
    obtain ⟨hi',hci,_⟩ := prime_pre (Finset.mem_Icc.mp hi).1 hp hp3 hei
    obtain ⟨hj',hcj,_⟩ := prime_pre (Finset.mem_Icc.mp hj).1 hp hp3 hej
    rcases lt_trichotomy (i-1) (j-1) with h|h|h
    · have := count_strict _ _ hi' h he
      omega
    · omega
    · have := count_strict _ _ hj' h he.symm
      omega
  have hcard : S.card ≤ R.card + 1 :=
    (Finset.card_le_card_of_injOn u hmap hinj).trans
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1))
  rw [c_eq _ _ hc.pos]
  change S.card - 1 ≤ R.card
  omega

theorem contract {n H A T : ℕ} (hc : Cap n H A)
    (hs : StructureAt n H A T) (t : ℕ) (ht : T ≤ t) (ht3 : 3 ≤ t) :
    20 * mass n H (t+A) ≤ 19 * mass n H t := by
  have hmass : mass n H (t+A) ≤ ∑ s ∈ routes n H t, wt (targetP s) := by
    calc
      _ ≤ ∑ p ∈ bigPrimes (t+A) H, ∑ s ∈ routes n H t,
            if targetP s = p then wt p else 0 := by
        unfold mass
        refine Finset.sum_le_sum fun p hp => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_right _ (contract_count hc hs t ht ht3 p hp)
      _ ≤ _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [Finset.sum_ite_eq]
        split <;> simp
  refine (Nat.mul_le_mul_left 20 hmass).trans ?_
  rw [routes, Finset.sum_sigma, mass, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨hb,hq⟩ := Finset.mem_filter.mp hq
  exact weight_bound q (c n q) hq (ht3.trans_lt (Finset.mem_Ioc.mp hb).1)

end MP

/-! ## Endpoint -/

namespace MP

/-- There are at most H primes in the sum and each has at most A visits. -/
theorem mass_top {n H A t : ℕ} (hc : Cap n H A) : mass n H t ≤ 20*A*H := by
  have hcard : (bigPrimes t H).card ≤ H := by
    unfold bigPrimes
    exact (Finset.card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  unfold mass
  calc
    _ ≤ (bigPrimes t H).card • (20*A) := by
      apply Finset.sum_le_card_nsmul
      intro p _
      exact Nat.mul_le_mul (by unfold wt; split <;> decide)
        ((Nat.sub_le _ _).trans (hc.bound p))
    _ = 20*A*(bigPrimes t H).card := by rw [smul_eq_mul, mul_comm]
    _ ≤ 20*A*H := Nat.mul_le_mul_left _ hcard

/-- A first occurrence of height H cannot be the prime H. A first-visit
transition would come from height H, and a multiplication reaching a prime
would have to come from the same prime. -/
private theorem first_height_composite {n H : ℕ} (h6 : 6 < H)
    (hmax : ∃ i, 1 ≤ i ∧ i ≤ n ∧ f (a i) = H) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ f (a i) = H ∧ ¬ (a i).Prime := by
  let i := Nat.find hmax
  obtain ⟨hi,hin,he⟩ := (show 1 ≤ i ∧ i ≤ n ∧ f (a i) = H from Nat.find_spec hmax)
  refine ⟨i,hi,hin,he,?_⟩
  intro hprime
  have heq : a i = H := (f_prime hprime).symm.trans he
  have hip : 1 ≤ i-1 := by
    by_contra! h
    rw [show i=1 by omega, a_one] at heq
    omega
  have hstep := a_succ (i-1) hip
  rw [Nat.sub_add_cancel hi] at hstep
  apply Nat.find_min hmax (show i-1 < i by omega)
  refine ⟨hip,by omega,?_⟩
  split at hstep
  · exact hstep.symm.trans heq
  · have hd : a (i-1) ∣ a i := by rw [hstep]; exact dvd_mul_left _ _
    rcases (Nat.dvd_prime hprime).mp hd with hone | hsame
    · have := two_le (i-1)
      omega
    · exact (congrArg f hsame).trans he

/-- At the top of the orbit some large prime has emitted a multiplication. -/
theorem mass_pos {n H A T t : ℕ} (hc : Cap n H A) (hs : StructureAt n H A T)
    (h6 : 6 < H) (hmax : ∃ i, 1 ≤ i ∧ i ≤ n ∧ f (a i) = H)
    (ht : T ≤ t) (ht' : t + A < H) : 1 ≤ mass n H t := by
  obtain ⟨i,hi,hin,he,hnp⟩ := first_height_composite h6 hmax
  obtain ⟨q,k,hq,_,hqH,hk,hkc,heq⟩ := (hs i hi hin (by omega)).resolve_left hnp
  rw [heq, f_mul _ _ (by omega) hq.pos, f_prime hq] at he
  have hfa := (f_le k).trans (hkc.trans (hc.bound q))
  have hmem : q ∈ bigPrimes t H :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hqH⟩,hq⟩
  unfold mass
  calc
    1 ≤ wt q * (c n q - 1) := by
      have hw : 1 ≤ wt q := by unfold wt; split <;> decide
      simpa using Nat.mul_le_mul hw (show 1 ≤ c n q - 1 by omega)
    _ ≤ _ := Finset.single_le_sum (f := fun p => wt p * (c n p - 1))
      (fun _ _ => Nat.zero_le _) hmem

end MP

/-! ## Iterate -/

namespace MP

theorem iterate_mass {n H A T C : ℕ} (hc : Cap n H A) (hs : StructureAt n H A T)
    (h6 : 6 < H) (hT : 3 ≤ T) (hmax : ∃ i, 1 ≤ i ∧ i ≤ n ∧ f (a i) = H)
    (hg : ∀ j : ℕ, j^16 * 19^j ≤ C * 20^j)
    :
    ∃ j : ℕ, j^16 ≤ C*20*A*H ∧ H ≤ T + (j+2)*A := by
  by_cases hsmall : H ≤ T + A
  · exact ⟨0, by simp, by rw [zero_add, two_mul]; omega⟩
  have hdecay (j : ℕ) :
      20^j * mass n H (T+j*A) ≤ 19^j * mass n H T := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hs' := contract hc hs (T+j*A) (by omega) (by omega)
      rw [Nat.succ_mul, ← add_assoc, pow_succ, pow_succ']
      calc
        _ = 20^j * (20 * mass n H (T+j*A+A)) := mul_assoc _ _ _
        _ ≤ 20^j * (19 * mass n H (T+j*A)) := Nat.mul_le_mul_left _ hs'
        _ = 19 * (20^j * mass n H (T+j*A)) := by ac_rfl
        _ ≤ 19 * (19^j * mass n H T) := Nat.mul_le_mul_left _ ih
        _ = _ := (mul_assoc _ _ _).symm
  let j := (H - (T+A+1)) / A
  have ha : 0 < A := hc.apos
  have hj : j*A ≤ H - (T+A+1) := Nat.div_mul_le_self _ _
  have hj' : H - (T+A+1) < j*A + A := Nat.lt_div_mul_add ha
  have hpos : 1 ≤ mass n H (T+j*A) := mass_pos hc hs h6 hmax (by omega) (by omega)
  have hu : mass n H T ≤ 20*A*H := mass_top hc
  refine ⟨j, ?_, by rw [add_mul, two_mul]; omega⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0 < 20) j)
  calc
    j^16 * 20^j ≤ j^16 * (20^j * mass n H (T+j*A)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hpos)
    _ ≤ j^16 * (19^j * mass n H T) := Nat.mul_le_mul_left _ (hdecay j)
    _ = (j^16 * 19^j) * mass n H T := (mul_assoc _ _ _).symm
    _ ≤ (C * 20^j) * (20*A*H) := Nat.mul_le_mul (hg j) hu
    _ = _ := by ac_rfl

end MP

/-! ## HeightCalc -/

namespace MP

/-- Absorb the fixed factor by raising to the eighth power. -/
private theorem height_absorb (H A D : ℕ) (hH : 0 < H) (hd : D^8 ≤ H)
    (h : H^16 ≤ D*A^17*H) : H^7 ≤ A^8 := by
  have h' : H^15 ≤ D*A^17 := by
    apply le_of_mul_le_mul_right _ hH
    rw [← pow_succ]
    exact h
  have h'' : H^120 ≤ H*A^136 := calc
    H^120 = (H^15)^8 := (pow_mul H 15 8)
    _ ≤ (D*A^17)^8 := Nat.pow_le_pow_left h' _
    _ = D^8*A^136 := by rw [mul_pow,← pow_mul]
    _ ≤ H*A^136 := Nat.mul_le_mul_right _ hd
  apply (Nat.pow_le_pow_iff_left (by decide : 17 ≠ 0)).mp
  apply le_of_mul_le_mul_left _ hH
  rw [← pow_mul,← pow_mul,← pow_succ']
  exact h''

theorem height_calc (C : ℕ) (hC : 1 ≤ C) :
    ∃ T : ℕ, ∀ H A B j : ℕ, T ≤ H → 1 ≤ A → B^32 ≤ C*A*H →
      j^16 ≤ C*20*A*H → H ≤ thresh H A B + (j+2)*A → H^7 ≤ A^8 := by
  let D := 14^16*C*20
  refine ⟨D^8+1,?_⟩
  intro H A B j ht ha hb hj h
  have hH : 0 < H := by omega
  let W := max (max 1 (B^2)) j
  have hw : W^16 ≤ C*20*A*H := by
    unfold W
    rcases le_total (max 1 (B^2)) j with hf | hf
    · rwa [max_eq_right hf]
    rw [max_eq_left hf]
    rcases le_total 1 (B^2) with hg | hg
    · rw [max_eq_right hg,← pow_mul]
      exact hb.trans (Nat.mul_le_mul_right H (Nat.mul_le_mul_right A
        (Nat.le_mul_of_pos_right _ (by decide : 0 < 20))))
    rw [max_eq_left hg,one_pow]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hC (by decide)) ha) hH
  have hw₁ : 1 ≤ W := le_trans (le_max_left _ _) (le_max_left _ _)
  have hw₂ : B^2 ≤ W := le_trans (le_max_right _ _) (le_max_left _ _)
  have hw₃ : j ≤ W := le_max_right _ _
  have bound : H ≤ 14*W*A := by
    have h1 := Nat.le_mul_of_pos_left A hw₁
    have h2 := Nat.mul_le_mul_right A hw₂
    have h3 := Nat.mul_le_mul_right A hw₃
    unfold thresh at h
    rw [add_mul] at h
    rw [mul_assoc]
    omega
  apply height_absorb H A D hH (by omega)
  calc
    H^16 ≤ (14*W*A)^16 := Nat.pow_le_pow_left bound _
    _ = 14^16*W^16*A^16 := by rw [mul_pow,mul_pow]
    _ ≤ 14^16*(C*20*A*H)*A^16 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
    _ = D*A^17*H := by unfold D; ring

end MP

/-! ## Div -/

namespace MP

/-- A rational comparison of consecutive terms makes the geometric factor
dominate the power after a fixed point. -/
private theorem poly_geo (k a b c : ℕ) (hc : 0 < c) (hab : a ≤ b)
    (hr : (c+1)^k*a ≤ c^k*b) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (n+1)^k * a^n ≤ C * b^n := by
  refine ⟨(c+1)^k, show 1 ≤ (c+1)^k from pow_pos (Nat.succ_pos c) k, ?_⟩
  intro n
  induction n with
  | zero => simpa using (show 1 ≤ (c+1)^k from pow_pos (Nat.succ_pos c) k)
  | succ n ih =>
    by_cases h : n+1 ≤ c
    · exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hab _)
    have he : c*(n+1+1) ≤ (c+1)*(n+1) := by
      rw [mul_add c (n+1), add_mul c 1, mul_one, one_mul]
      omega
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hc k)
    calc
      c^k * ((n+1+1)^k * a^(n+1)) = ((c*(n+1+1))^k*a)*a^n := by
        rw [pow_succ a, mul_pow]; ac_rfl
      _ ≤ (((c+1)*(n+1))^k*a)*a^n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _))
      _ = ((c+1)^k*a)*((n+1)^k*a^n) := by rw [mul_pow]; ac_rfl
      _ ≤ (c^k*b)*((c+1)^k*b^n) := Nat.mul_le_mul hr ih
      _ = c^k*((c+1)^k*b^(n+1)) := by rw [pow_succ b]; ac_rfl

/-- Uniform control on the number of steps surviving a 19/20 contraction. -/
theorem geo_power : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, n^16 * 19^n ≤ C * 20^n := by
  obtain ⟨C,hC,h⟩ := poly_geo 16 19 20 512 (by decide) (by decide) (by decide +kernel)
  exact ⟨C,hC,fun n =>
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ n) 16)) (h n)⟩

/-- One constant suffices for small prime factors. For large prime factors
the local inequality already holds with constant one. -/
theorem divisor_power : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → n.divisors.card ^ 32 ≤ C*n := by
  obtain ⟨C,hC,h⟩ := poly_geo 32 1 2 64 (by decide) (by decide) (by decide +kernel)
  have localBound (p i : ℕ) (hp : p.Prime) :
      (i+1)^32 ≤ (if p < 2^32 then C else 1) * p^i := by
    split_ifs with hs
    · have ht := h i
      rw [one_pow, mul_one] at ht
      exact ht.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le i))
    · rw [one_mul]
      calc
        _ ≤ (2^i)^32 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := i)) _
        _ = (2^32)^i := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p^i := Nat.pow_le_pow_left (le_of_not_gt hs) _
  have hC0 : 0 < C := hC
  refine ⟨C^(2^32), show 1 ≤ C^(2^32) from pow_pos hC0 _, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hsize : (n.primeFactors.filter (fun p => p < 2^32)).card ≤ 2^32 := by
    have hsub : n.primeFactors.filter (fun p => p < 2^32) ⊆ Finset.range (2^32) :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    Nat.prod_factorization_pow_eq_self hn0
  rw [Nat.card_divisors hn0, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < 2^32 then C else 1) * p^n.factorization p) :=
        Finset.prod_le_prod' fun p hp => localBound p _ (Nat.prime_of_mem_primeFactors hp)
    _ = C^(n.primeFactors.filter (fun p => p < 2^32)).card * n := by
        rw [Finset.prod_mul_distrib, hprod,
          ← Finset.prod_filter (fun p => p < 2^32) (fun _ => C), Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hC0 hsize)

end MP

/-! ## Seed -/

namespace MP

/-- The exponent d/8 is attained at arbitrarily large heights. -/
def Attained (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ x k : ℕ, N ≤ f x ∧ (f x)^d ≤ k^8 ∧ hit x k

/-- At large heights a prefix already contains a frequently visited value. -/
def Height : Prop :=
  ∃ T : ℕ, ∀ n : ℕ, T ≤ f (a n) →
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ (f (a n))^7 ≤ cnt (n-1) (a i)^8

/-- The first prefix reaching a chosen threshold is a height record. Its
frequent value occurs late enough that its own height is already large. -/
theorem seed (h : Height) : Attained 7 := by
  obtain ⟨T, hT⟩ := h
  intro N
  obtain ⟨C, hC, hlate⟩ := eventual_height N
  let B := T + C^8
  have hrec := unbounded_height B
  let n := Nat.find hrec
  have hn : 1 ≤ n ∧ B ≤ f (a n) := Nat.find_spec hrec
  obtain ⟨i, hi, hin, hh⟩ := hT n (by dsimp only [B] at hn; omega)
  have hheight : f (a i) ≤ f (a n) := by
    rcases lt_or_eq_of_le hin with hlt | rfl
    · have hlo : f (a i) < B := by
        exact lt_of_not_ge (fun hge => Nat.find_min hrec hlt ⟨hi,hge⟩)
      exact hlo.le.trans hn.2
    · exact le_rfl
  let k := cnt (n-1) (a i)
  have hk : C ≤ k := by
    apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).mp
    calc
      C^8 ≤ B := Nat.le_add_left _ _
      _ ≤ f (a n) := hn.2
      _ ≤ f (a n)^7 := Nat.le_self_pow (by decide) _
      _ ≤ k^8 := hh
  have hhits : hit (a i) k := ⟨n-1, le_rfl⟩
  refine ⟨a i, k, ?_, (Nat.pow_le_pow_left hheight _).trans hh, hhits⟩
  obtain ⟨j, hj, he, hc⟩ := at_hit (a i) k hhits (hC.trans hk)
  have hkj : k ≤ j := by
    rw [← hc, cnt_eq, Nat.sub_add_cancel hj]
    refine (Finset.card_filter_le _ _).trans ?_
    simp
  rw [← he]
  exact hlate j (hk.trans hkj)

end MP

/-! ## Height -/

namespace MP

private theorem choose_cap (n : ℕ) (hn : 1 ≤ n) :
    ∃ H A : ℕ, Cap n H A ∧ (∃ i, 1 ≤ i ∧ i ≤ n ∧ f (a i) = H) ∧
      ∃ j, 1 ≤ j ∧ j ≤ n ∧ c n (a j) = A := by
  let S := Finset.Icc 1 n
  have he : S.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,hn⟩⟩
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S (fun l => f (a l)) he
  obtain ⟨j,hj,hk⟩ := Finset.exists_max_image S (fun l => c n (a l)) he
  obtain ⟨hi,hin⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hjn⟩ := Finset.mem_Icc.mp hj
  refine ⟨f (a i), c n (a j), ?_, ⟨i, hi, hin, rfl⟩, j, hj, hjn, rfl⟩
  refine ⟨hn,f_lower _ (two_le i),c_pos hj hjn,?_,?_⟩
  · exact fun l h₁ h₂ => hm l (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)
  · intro x
    by_cases h : 1 ≤ c n x
    · obtain ⟨l,h₁,h₂,rfl⟩ := c_occ hn h
      exact hk l (Finset.mem_Icc.mpr ⟨h₁,h₂⟩)
    · omega

/-- Once a prefix reaches height H, some value has already occurred
at least H^(7/8) times, for all sufficiently large H. -/
theorem height : Height := by
  obtain ⟨C₁,h₁,hd⟩ := divisor_power
  obtain ⟨C₂,_,hg⟩ := geo_power
  let C := max C₁ C₂
  have hC₁ : C₁ ≤ C := le_max_left _ _
  have hC₂ : C₂ ≤ C := le_max_right _ _
  obtain ⟨T,ht⟩ := height_calc C (h₁.trans hC₁)
  refine ⟨T+7,?_⟩
  intro n hx
  have hn : 1 ≤ n := by
    by_contra! hh
    rw [show n=0 by omega,show a 0 = 2 by rfl,f_prime Nat.prime_two] at hx
    omega
  obtain ⟨H,A,hcap,hmax,i,hi,hin,he⟩ := choose_cap n hn
  have hA := hcap.apos
  have hH := hcap.height n hn le_rfl
  have h6 : 6 < H := by omega
  refine ⟨i,hi,hin,?_⟩
  change (f (a n))^7 ≤ c n (a i)^8
  rw [he]
  apply (Nat.pow_le_pow_left hH 7).trans
  by_cases h : 2*A < H
  · obtain ⟨B,hb,hm,z,hz,hz',hB⟩ := above hcap
    have hb' : B^32 ≤ C*A*H := calc
      B^32 ≤ z.divisors.card^32 := Nat.pow_le_pow_left hB _
      _ ≤ C₁*z := hd z hz
      _ ≤ C*(A*H) := Nat.mul_le_mul hC₁ hz'
      _ = C*A*H := (mul_assoc _ _ _).symm
    have hs := structureAt hcap h h6 hb hm
    have hlo : 3 ≤ thresh H A B := by unfold thresh; omega
    obtain ⟨j,hj,hj'⟩ := iterate_mass hcap hs h6 hlo hmax hg
    have hj'' : j^16 ≤ C*20*A*H := hj.trans (Nat.mul_le_mul_right H
      (Nat.mul_le_mul_right A (Nat.mul_le_mul_right 20 hC₂)))
    exact ht H A B j (by omega) hA hb' hj'' hj'
  · apply ht H A 0 0 (by omega) hA (by simp) (by simp)
    simp only [thresh,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,add_zero,zero_add]
    omega

end MP

/-! ## FillDefs -/

namespace MP
def products (z m j : ℕ) := (Finset.Icc 2 m).filter (fun k => f k = z ∧ k.primeFactorsList.length ≤ j)
def primesTo (b : ℕ) := (Finset.range (b+1)).filter Nat.Prime
def TopUp : Prop := ∃ N : ℕ, ∀ r z : ℕ, N ≤ r → r ≤ 2*z → z ≤ r →
    r^63 ≤ (products z (3*r^3) 4).card ^ 32
def PrimeGrowth : Prop := ∃ N : ℕ, ∀ b : ℕ, N ≤ b → b^16383 ≤ (primesTo b).card ^ 16384
def Fill : Prop := ∃ N : ℕ, ∀ r m : ℕ, N ≤ r → r^17 ≤ m^5 → m ≤ r^68 →
    m^8 ≤ r^9 * (products r m 132).card^8
def triples (n : ℕ) := ((primesTo n) ×ˢ (primesTo n)).filter (fun pq =>
    pq.1 + pq.2 ≤ n ∧ (n - (pq.1 + pq.2)).Prime)
def Vinogradov : Prop := ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    n^(2*K-1) ≤ (triples n).card ^ K
end MP

/-! ## PrimeGrowth -/

namespace MP

private theorem triple_bound {n b : ℕ} (h : n ≤ b) :
    (triples n).card ≤ (primesTo b).card ^ 2 := by
  have hh : primesTo n ⊆ primesTo b := by
    intro p hp
    obtain ⟨hp,hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.range_mono (by omega : n+1 ≤ b+1) hp,hr⟩
  have hs : triples n ⊆ (primesTo b) ×ˢ (primesTo b) := by
    intro p hp
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact Finset.mem_product.mpr ⟨hh hp₁,hh hp₂⟩
  simpa only [Finset.card_product,pow_two] using Finset.card_le_card hs

private theorem growth_half {b n P d : ℕ} (hb : b ≤ 2*n) (hn : 2^(d*2) ≤ n)
    (h : n^(d*2+1) ≤ (P^2)^(d+1)) : b^d ≤ P^(d+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (b^d)^2 = b^(d*2) := by rw [pow_mul]
    _ ≤ (2*n)^(d*2) := Nat.pow_le_pow_left hb _
    _ = 2^(d*2)*n^(d*2) := by rw [mul_pow]
    _ ≤ n*n^(d*2) := Nat.mul_le_mul_right _ hn
    _ = n^(d*2+1) := by rw [pow_succ']
    _ ≤ (P^2)^(d+1) := h
    _ = (P^(d+1))^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2]

private theorem primeGrowth_at (hv : Vinogradov) (d e : ℕ) (he : e=d+1) :
    ∃ N : ℕ, ∀ b : ℕ, N ≤ b → b^d ≤ (primesTo b).card ^ e := by
  subst e
  obtain ⟨N,hN⟩ := hv (d+1) (by omega)
  let L := max N (2^(d*2))
  refine ⟨L+1,?_⟩
  intro b hb
  have hL : N ≤ L := le_max_left _ _
  have hP : 2^(d*2) ≤ L := le_max_right _ _
  obtain ⟨n,hn,hn',hl,ho⟩ : ∃ n : ℕ, L ≤ n ∧ n ≤ b ∧ b ≤ 2*n ∧ Odd n := by
    by_cases e : Odd b
    · exact ⟨b,by omega,le_rfl,by omega,e⟩
    rw [Nat.odd_iff] at e
    have hp : 0 < L := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^(d*2)) hP
    exact ⟨b-1,by omega,by omega,by omega,by rw [Nat.odd_iff]; omega⟩
  have hc := hN n (hL.trans hn) ho
  rw [show 2*(d+1)-1 = d*2+1 by omega] at hc
  exact growth_half (d:=d) hl (hP.trans hn)
    (hc.trans (Nat.pow_le_pow_left (triple_bound hn') _))

theorem primeGrowth_of_vin (hv : Vinogradov) : PrimeGrowth := by
  exact primeGrowth_at hv 16383 16384 rfl

end MP

/-! ## Top -/

namespace MP

private theorem top_unpair {n p q : ℕ} (h : (p,q) ∈ triples n) :
    p.Prime ∧ q.Prime ∧ (n - (p+q)).Prime ∧ p+q+(n-(p+q)) = n := by
  simp only [triples, primesTo, Finset.mem_filter, Finset.mem_product] at h
  exact ⟨h.1.1.2, h.1.2.2, h.2.2, Nat.add_sub_of_le h.2.1⟩

theorem cubic_of_vin (hv : Vinogradov) : Cubic := by
  obtain ⟨N,hN⟩ := hv 1 le_rfl
  apply cubic_of_three_primes
  refine ⟨N+1, ?_⟩
  intro n hn hodd
  have h := hN n (by omega) hodd
  norm_num at h
  obtain ⟨⟨p,q⟩,hpq⟩ := Finset.card_pos.mp (show 0 < (triples n).card by omega)
  exact ⟨p,q,n-(p+q),top_unpair hpq⟩

private theorem top_len {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (u*v).primeFactorsList.length = u.primeFactorsList.length + v.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul hu.ne' hv.ne').length_eq, List.length_append]

/-- Each ordered pair in a triple can be recovered as an ordered pair
of prime factors of the product, including when two of them coincide. -/
private theorem top_card (n b z r : ℕ) (hb : b = 1 ∨ b = 3)
    (he : f b + n = z) (hr : z ≤ r) :
    (triples n).card ≤ 16 * (products z (3*r^3) 4).card := by
  let S := products z (3*r^3) 4
  let pairs (k : ℕ) := k.primeFactorsList.toFinset ×ˢ k.primeFactorsList.toFinset
  have hsub : triples n ⊆ S.biUnion pairs := by
    rintro ⟨p,q⟩ hpq
    let t := n-(p+q)
    obtain ⟨hp,hq,ht,hs⟩ := top_unpair hpq
    change t.Prime at ht
    change p+q+t = n at hs
    have h1 := hp.two_le
    have h2 := hq.two_le
    have h3 := ht.two_le
    have hb0 : 0 < b := by omega
    let k := b*(p*q*t)
    have hk : 2 ≤ k := by
      calc
        2 = 1*(2*1*1) := by decide
        _ ≤ b*(p*q*t) := Nat.mul_le_mul hb0 (Nat.mul_le_mul (Nat.mul_le_mul h1 hq.pos) ht.pos)
    refine Finset.mem_biUnion.mpr ⟨k, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, ?_⟩, ?_, ?_⟩
      · dsimp [k]
        rw [pow_succ, sq]
        gcongr <;> omega
      · dsimp [k]
        rw [f_mul b _ hb0 (by positivity), f_mul _ t (by positivity) ht.pos,
          f_mul p q hp.pos hq.pos, f_prime hp, f_prime hq, f_prime ht, hs, he]
      · have hbl : b.primeFactorsList.length ≤ 1 := by
          rcases hb with rfl|rfl
          · simp
          · simp [Nat.primeFactorsList_prime Nat.prime_three]
        dsimp [k]
        rw [top_len hb0 (show 0 < p*q*t by positivity), top_len (show 0 < p*q by positivity)
          ht.pos, top_len hp.pos hq.pos, Nat.primeFactorsList_prime hp,
          Nat.primeFactorsList_prime hq, Nat.primeFactorsList_prime ht]
        simp only [List.length_cons, List.length_nil]
        omega
    · have hk0 : k ≠ 0 := by omega
      simp only [pairs, Finset.mem_product, List.mem_toFinset, Nat.mem_primeFactorsList hk0]
      exact ⟨⟨hp, dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right p q) t) b⟩,
        ⟨hq, dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left q p) t) b⟩⟩
  have h16 (k : ℕ) (hk : k ∈ S) : (pairs k).card ≤ 16 := by
    have hl : k.primeFactorsList.length ≤ 4 := (Finset.mem_filter.mp hk).2.2
    have h := k.primeFactorsList.toFinset_card_le.trans hl
    unfold pairs
    rw [Finset.card_product]
    exact Nat.mul_le_mul h h
  calc
    (triples n).card ≤ (S.biUnion pairs).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ S, (pairs k).card := Finset.card_biUnion_le
    _ ≤ S.card • (16:ℕ) := Finset.sum_le_card_nsmul S _ _ h16
    _ = 16 * S.card := by rw [smul_eq_mul, mul_comm]

private theorem top_absorb (r n t v : ℕ)
    (hr : 4^127*16^64 ≤ r) (hn : r ≤ 4*n)
    (hvin : n^127 ≤ t^64) (hcard : t ≤ 16*v) : r^63 ≤ v^32 := by
  have hpos : 0 < r := lt_of_lt_of_le (by positivity) hr
  apply (Nat.pow_le_pow_iff_left (show (2:ℕ) ≠ 0 by decide)).mp
  apply Nat.le_of_mul_le_mul_left _ hpos
  calc
    r*(r^63)^2 = r^127 := by ring
    _ ≤ (4*n)^127 := Nat.pow_le_pow_left hn _
    _ = 4^127*n^127 := mul_pow _ _ _
    _ ≤ 4^127*(16*v)^64 :=
      Nat.mul_le_mul_left _ (hvin.trans (Nat.pow_le_pow_left hcard _))
    _ = (4^127*16^64)*(v^32)^2 := by ring
    _ ≤ r*(v^32)^2 := Nat.mul_le_mul_right _ hr

theorem topUp_of_vin (hv : Vinogradov) : TopUp := by
  obtain ⟨N,hN⟩ := hv 64 (by decide)
  refine ⟨4^127*16^64 + 2*N + 12, ?_⟩
  intro r z hr hz hz'
  have hsplit : ∃ n b : ℕ, N ≤ n ∧ Odd n ∧ r ≤ 4*n ∧ (b=1 ∨ b=3) ∧ f b + n = z := by
    by_cases hodd : Odd z
    · have h1 : f 1 = 0 := by simp [f]
      exact ⟨z,1,by omega,hodd,by omega,Or.inl rfl,by omega⟩
    · have ho : Odd (z-3) := by
        rw [Nat.odd_iff] at hodd ⊢
        omega
      have h3 := f_prime Nat.prime_three
      exact ⟨z-3,3,by omega,ho,by omega,Or.inr rfl,by omega⟩
  obtain ⟨n,b,hn,hodd,h4,hb,he⟩ := hsplit
  exact top_absorb r n (triples n).card _ (by omega) h4 (hN n hn hodd)
    (top_card n b z r hb he hz')

end MP

/-! ## Pad -/

namespace MP

/-- The largest admissible prime cutoff fits the length and product constraints.
The factor in the final bound pays for rounding that cutoff down. -/
theorem pad (N : ℕ) : ∃ R : ℕ, ∀ r m : ℕ, R ≤ r → r^17 ≤ m^5 → m ≤ r^68 →
    ∃ b : ℕ, N ≤ b ∧ 256*b ≤ r ∧ 3*r^3*b^128 ≤ m ∧
      m ≤ (3*2^128)*r^3*b^128 := by
  let n := max N 1
  refine ⟨max (256^128) ((3*n^128)^5), ?_⟩
  intro r m hr hlow hhigh
  obtain ⟨hbig, hn⟩ := max_le_iff.mp hr
  have hr0 : 0 < r := lt_of_lt_of_le (by decide +kernel : (0:ℕ) < 256^128) hbig
  let P (i : ℕ) := 3*r^3*i^128 ≤ m
  have hp : P n := by
    apply (Nat.pow_le_pow_iff_left (n := 5) (by decide)).mp
    calc
      (3*r^3*n^128)^5 = (3*n^128)^5 * r^15 := by
        rw [mul_right_comm, mul_pow, ← pow_mul]
      _ ≤ r * r^15 := Nat.mul_le_mul_right _ hn
      _ = r^16 := (pow_succ' r 15).symm
      _ ≤ r^17 := Nat.pow_le_pow_right hr0 (by decide)
      _ ≤ m^5 := hlow
  have bound (i : ℕ) (hi : P i) : i^128 ≤ m :=
    le_trans (Nat.le_mul_of_pos_left _ (show 0 < 3*r^3 by positivity)) hi
  have small (i : ℕ) (hi : P i) : i ≤ m := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · exact Nat.zero_le _
    · exact le_trans (by simpa only [pow_one] using
        (Nat.pow_le_pow_right h (by decide : 1 ≤ 128))) (bound i hi)
  let b := Nat.findGreatest P m
  have hb : n ≤ b := Nat.le_findGreatest (small n hp) hp
  have hb1 : 1 ≤ b := (le_max_right N 1).trans hb
  have hbP : P b := Nat.findGreatest_spec (small n hp) hp
  refine ⟨b, (le_max_left N 1).trans hb, ?_, hbP, ?_⟩
  · apply (Nat.pow_le_pow_iff_left (n := 128) (by decide)).mp
    calc
      (256*b)^128 = 256^128*b^128 := mul_pow _ _ _
      _ ≤ r*r^68 := Nat.mul_le_mul hbig ((bound b hbP).trans hhigh)
      _ = r^69 := (pow_succ' r 68).symm
      _ ≤ r^128 := Nat.pow_le_pow_right hr0 (by decide)
  · have hnext : ¬P (b+1) := by
      intro h
      exact (Nat.not_succ_le_self b) (Nat.le_findGreatest (small _ h) h)
    calc
      m ≤ 3*r^3*(b+1)^128 := (lt_of_not_ge hnext).le
      _ ≤ 3*r^3*(2*b)^128 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (3*2^128)*r^3*b^128 := by rw [mul_pow]; ac_rfl

end MP

/-! ## Expand -/

namespace MP

/-- A pair consisting of a prime and a previous product is determined by
its new product and one of the latter's distinct prime factors. -/
theorem expand_step (m z b j : ℕ) (hb : b ≤ z) :
    (∑ p ∈ primesTo b, (products (z-p) m j).card) ≤
      (products z (m*b) (j+1)).card * (j+1) := by
  let S := (primesTo b).sigma (fun p => products (z-p) m j)
  let T := (products z (m*b) (j+1)).sigma (fun n => n.primeFactorsList.toFinset)
  let g : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun x => ⟨x.1 * x.2, x.1⟩
  have hmap : Set.MapsTo g S T := by
    rintro ⟨p,k⟩ hx
    obtain ⟨hp,hk⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hbp,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hbk,hf,hl⟩ := Finset.mem_filter.mp hk
    have hp' : p.Prime := hp
    have hpb : p ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hbp)
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hbk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hbk).2
    have hkn : 0 < k := by omega
    have hperm := Nat.perm_primeFactorsList_mul hp'.ne_zero hkn.ne'
    apply Finset.mem_sigma.mpr
    constructor
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩,?_,?_⟩
      · exact hk2.trans (Nat.le_mul_of_pos_left k hp'.pos)
      · exact (Nat.mul_le_mul hpb hkm).trans_eq (mul_comm b m)
      · change f (p*k) = z
        change f k = z - p at hf
        rw [f_mul p k hp'.pos hkn, f_prime hp', hf, Nat.add_sub_of_le (hpb.trans hb)]
      · change (p*k).primeFactorsList.length ≤ j + 1
        rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp',
          List.length_singleton, add_comm]
        exact Nat.add_le_add_right hl 1
    · exact List.mem_toFinset.mpr ((Nat.mem_primeFactorsList
        (Nat.mul_pos hp'.pos hkn).ne').mpr ⟨hp', dvd_mul_right _ _⟩)
  have hinj : Set.InjOn g S := by
    rintro ⟨p,k⟩ hx ⟨q,l⟩ _ he
    have hp : p.Prime := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
    have he1 : p*k = q*l := congrArg Sigma.fst he
    have he2 : p = q := congrArg (fun x : (Σ _ : ℕ, ℕ) => x.2) he
    subst q
    rw [Nat.mul_left_cancel hp.pos he1]
  have hcard : S.card ≤ T.card := Finset.card_le_card_of_injOn g hmap hinj
  dsimp only [S,T] at hcard
  rw [Finset.card_sigma, Finset.card_sigma] at hcard
  refine hcard.trans ?_
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul (products z (m*b) (j+1))
    (fun n => n.primeFactorsList.toFinset.card) (j+1)
    (fun n hn => (List.toFinset_card_le _).trans (Finset.mem_filter.mp hn).2.2)

theorem expand_products (r b j z : ℕ)
    (ht : ∀ t : ℕ, r ≤ 2*t → t ≤ r → r^63 ≤ (products t (3*r^3) 4).card ^ 32)
    (hj : j ≤ 128) (hz : r + 2*j*b ≤ 2*z) (hz' : z ≤ r) (hr : 1 ≤ r) :
    r^63 * (primesTo b).card ^ (32*j) ≤
      ((products z (3*r^3*b^j) (j+4)).card * 132^j)^32 := by
  induction j generalizing z with
  | zero =>
    simpa using ht z (by simpa using hz) hz'
  | succ j ih =>
    rw [show 2*(j+1)*b = 2*j*b + 2*b by ring] at hz
    let t (p : ℕ) := products (z-p) (3*r^3*b^j) (j+4)
    by_cases h : (primesTo b).Nonempty
    · obtain ⟨p,hp,hm⟩ := Finset.exists_min_image (primesTo b) (fun p => (t p).card) h
      have hpb : p ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
      have hprev := ih (z-p) (by omega) (by omega) (by omega)
      have hstep := expand_step (3*r^3*b^j) z b (j+4) (by omega)
      have hlow : (primesTo b).card * (t p).card ≤ ∑ q ∈ primesTo b, (t q).card :=
        Finset.card_nsmul_le_sum (primesTo b) (fun q => (t q).card) _ hm
      have hcard : (primesTo b).card * (t p).card ≤
          (products z (3*r^3*b^(j+1)) (j+1+4)).card * 132 := by
        rw [pow_succ b, ← mul_assoc, show j+1+4 = j+4+1 by omega]
        exact (hlow.trans hstep).trans (Nat.mul_le_mul_left _ (by omega))
      rw [Nat.mul_succ, pow_add, ← mul_assoc]
      refine (Nat.mul_le_mul_right _ hprev).trans ?_
      rw [← mul_pow]
      apply Nat.pow_le_pow_left
      change (t p).card * 132^j * (primesTo b).card ≤ _
      rw [mul_comm _ (primesTo b).card, ← mul_assoc, pow_succ' 132, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hcard
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty, zero_pow (by omega)]
      simp
end MP

/-! ## Fill -/

namespace MP

private theorem combine_scale (r m b p q c d : ℕ) (hp : b^16383 ≤ p^16384)
    (he : r^63 * p^4096 ≤ (q*d)^32) (hm : m ≤ c*r^3*b^128)
    (hr : 1 ≤ r) (hb : b ≤ r) (hc : c^128 * d^128 ≤ r) :
    m^8 ≤ r^9 * q^8 := by
  have h1 : r^252 * p^16384 ≤ q^128 * d^128 := by
    have h := Nat.pow_le_pow_left he 4
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_pow] at h
    exact h
  apply (Nat.pow_le_pow_iff_left (n := 16) (by decide)).mp
  calc
    (m^8)^16 = m^128 := by rw [← pow_mul]
    _ ≤ (c*r^3*b^128)^128 := Nat.pow_le_pow_left hm _
    _ = c^128 * r^384 * (b * b^16383) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_succ']
    _ ≤ c^128 * r^384 * (r * p^16384) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hp)
    _ = (c^128 * r^133) * (r^252 * p^16384) := by
      rw [← mul_assoc, mul_assoc (c^128) (r^384) r, ← pow_succ, show 384+1 = 133+252 by decide, pow_add]
      ac_rfl
    _ ≤ (c^128 * r^133) * (q^128 * d^128) := Nat.mul_le_mul_left _ h1
    _ = (c^128 * d^128) * r^133 * q^128 := by ac_rfl
    _ ≤ r * r^133 * q^128 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ ≤ (r^9 * q^8)^16 := by
      rw [← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hr (by decide))

theorem fill_of_bounds (ht : TopUp) (hp : PrimeGrowth) : Fill := by
  obtain ⟨N,ht⟩ := ht
  obtain ⟨P,hp⟩ := hp
  obtain ⟨R,hR⟩ := pad P
  let c := 3 * 2^128
  let d := 132^128
  refine ⟨max (max N R) (max 1 (c^128 * d^128)), ?_⟩
  intro r m h hlow hhigh
  obtain ⟨⟨hn,hr⟩,ho,hc⟩ := (show (N ≤ r ∧ R ≤ r) ∧ 1 ≤ r ∧ c^128 * d^128 ≤ r by
    simpa only [max_le_iff] using h)
  obtain ⟨b,hb,hb',hm,hm'⟩ := hR r m hr hlow hhigh
  apply combine_scale r m b (primesTo b).card _ c d (hp b hb) _ hm' ho (by omega) hc
  have he := expand_products r b 128 r (fun t => ht r t hn) le_rfl (by omega) le_rfl ho
  have hs : products r (3*r^3*b^128) 132 ⊆ products r m 132 := by
    intro k hk
    obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp hk
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans hm⟩,hk'⟩
  exact he.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right d (Finset.card_le_card hs)) _)

theorem fill_of_vin (hv : Vinogradov) : Fill :=
  fill_of_bounds (topUp_of_vin hv) (primeGrowth_of_vin hv)
end MP

/-! ## Power -/

namespace MP

/-- The height and offset estimates gain enough to cover the ninth power
loss in the counting bound. Raising to the fourth power keeps all exponents
integral. -/
theorem power_step (a h r z : ℕ) (ha : 7 ≤ a) (ha' : a ≤ 80) (hh : 10^1000 ≤ h)
    (hr : r^4 ≤ 10000*h) (hz : z^2 ≤ 16*h) : r^9 * z^(2*a-5) ≤ h^a := by
  have hc : 10000^9 * 16^(4*a-10) ≤ h := by
    calc
      _ ≤ 10000^9 * 16^310 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ 10^1000 := by decide +kernel
      _ ≤ h := hh
  apply (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp
  calc
    (r^9 * z^(2*a-5))^4 = (r^4)^9 * (z^2)^(4*a-10) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [show (2*a-5)*4 = 2*(4*a-10) by omega]
    _ ≤ (10000*h)^9 * (16*h)^(4*a-10) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (Nat.pow_le_pow_left hz _)
    _ = (10000^9 * 16^(4*a-10)) * (h^9 * h^(4*a-10)) := by
      rw [mul_pow, mul_pow, mul_mul_mul_comm]
    _ ≤ h * (h^9 * h^(4*a-10)) := Nat.mul_le_mul_right _ hc
    _ = (h^a)^4 := by
      rw [← pow_add, ← pow_mul, ← pow_succ', show 9+(4*a-10)+1 = a*4 by omega]

/-- Transfer the initial multiplicity bound to the offset scale. -/
theorem scale_lower (h r M : ℕ) (hh : 10^1000 ≤ h) (hr : r^4 ≤ 10000*h)
    (hm : h^7 ≤ M^8) : r^17 ≤ M^5 := by
  have hc : 10000^34 ≤ h := le_trans (by decide +kernel : 10000^34 ≤ (10:ℕ)^1000) hh
  apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).mp
  calc
    (r^17)^8 = (r^4)^34 := by rw [← pow_mul, ← pow_mul]
    _ ≤ (10000*h)^34 := Nat.pow_le_pow_left hr 34
    _ = 10000^34 * h^34 := mul_pow _ _ _
    _ ≤ h * h^34 := Nat.mul_le_mul_right _ hc
    _ = (h^7)^5 := by rw [← pow_succ', ← pow_mul]
    _ ≤ (M^8)^5 := Nat.pow_le_pow_left hm 5
    _ = (M^5)^8 := by rw [← pow_mul, ← pow_mul]

end MP

/-! ## Square -/

namespace MP

/-- A nearby integer with small sum of prime factors. Choose a square just
above h and subtract the largest square that keeps us at least R above h.
The resulting difference of two squares has two factors with sum 2u. -/
theorem square_step (h : ℕ) (hh : 10000 ≤ h) :
    ∃ y r : ℕ, y = h + r ∧ h ≤ r^4 ∧ r^4 ≤ 10000*h ∧ (f y)^2 ≤ 16*h := by
  let a := Nat.sqrt h
  let b := Nat.sqrt a
  let R := b + 1
  let u := a + 2
  have ha : 2 ≤ a := Nat.le_sqrt.mpr (by omega)
  have hb : 1 ≤ b := Nat.le_sqrt.mpr (by omega)
  have ha1 : a^2 ≤ h := Nat.sqrt_le' h
  have ha2 : h < (a+1)^2 := Nat.lt_succ_sqrt' h
  have hb1 : b^2 ≤ a := Nat.sqrt_le' a
  have hb2 : a < R^2 := Nat.lt_succ_sqrt' a
  have hba : b ≤ a := by nlinarith only [hb1, hb]
  have hgap : h + R ≤ u^2 := by
    dsimp only [R, u]
    nlinarith only [ha2, hba]
  let d := u^2 - (h + R)
  let v := Nat.sqrt d
  have hd : d + (h + R) = u^2 := Nat.sub_add_cancel hgap
  have hv1 : v^2 ≤ d := Nat.sqrt_le' d
  have hv2 : d < (v+1)^2 := Nat.lt_succ_sqrt' d
  have hvu : v < u := by
    apply Nat.sqrt_lt.mpr
    rw [← sq]
    omega
  have hvR : v ≤ 2 * R := by
    apply Nat.lt_succ_iff.mp
    apply Nat.sqrt_lt.mpr
    dsimp only [u] at hd
    nlinarith only [ha1, hd, hb2]
  let y := u^2 - v^2
  let r := y - h
  have hy : y + v^2 = u^2 := Nat.sub_add_cancel (by omega)
  have hr : y = h + r := by dsimp only [r]; omega
  have hr1 : R ≤ r := by omega
  have hr2 : r ≤ 5 * R := by nlinarith only [hd, hv2, hy, hr, hvR]
  refine ⟨y, r, hr, ?_, ?_, ?_⟩
  · calc
      h ≤ (a + 1)^2 := ha2.le
      _ ≤ (R^2)^2 := Nat.pow_le_pow_left hb2 2
      _ = R^4 := by ring
      _ ≤ r^4 := Nat.pow_le_pow_left hr1 4
  · have hsmall : r ≤ 10 * b := by dsimp only [R] at hr2; omega
    calc
      r^4 ≤ (10 * b)^4 := Nat.pow_le_pow_left hsmall 4
      _ = 10000 * (b^2)^2 := by ring
      _ ≤ 10000 * a^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb1 2)
      _ ≤ 10000 * h := Nat.mul_le_mul_left _ ha1
  · have hmul : y = (u + v) * (u - v) := Nat.sq_sub_sq u v
    have hfy : f y ≤ 4 * a := by
      rw [hmul, f_mul _ _ (by omega) (by omega)]
      have := f_le (u + v)
      have := f_le (u - v)
      dsimp only [u] at *
      omega
    calc
      (f y)^2 ≤ (4*a)^2 := Nat.pow_le_pow_left hfy 2
      _ = 16 * a^2 := by ring
      _ ≤ 16*h := Nat.mul_le_mul_left _ ha1

end MP

/-! ## Step -/

namespace MP

/-- Distinct multipliers give distinct sources for first-visit transitions. -/
theorem amplify (x m r j : ℕ) (hx : 2 ≤ x) (hx' : 4 ≤ f x) (hm : hit x m) :
    hit (f x + r) (products r m j).card := by
  let S := products r m j
  have he : (fun k => k*x) '' (S : Set ℕ) ⊆ {u : ℕ | seen u ∧ f u = f x + r} := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hk', hf, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hk'
    have ht : hit x k := by
      obtain ⟨n,hn⟩ := hm
      exact ⟨n,hk2.trans hn⟩
    refine ⟨seen_mul _ _ ht hk1, ?_⟩
    rw [f_mul k x (by omega) (by omega), hf, add_comm]
  have hi : Function.Injective (fun k : ℕ => k*x) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_right (by omega : 0 < x) he
  rw [hit_iff, ← outs_card _ (by omega)]
  have h := Set.encard_le_encard he
  rw [hi.encard_image, Set.encard_coe_eq_coe_finsetCard, ← first_card] at h
  exact h.trans (Set.encard_le_encard (first_sub _))

theorem height_cut (N : ℕ) :
    ∃ T : ℕ, ∀ y : ℕ, T ≤ y → N ≤ f y := by
  let S := ⋃ u ∈ Set.Iio N, {x : ℕ | f x = u}
  have hS : S.Finite := (Set.finite_Iio N).biUnion (fun u _ => f_finite u)
  obtain ⟨b,hb⟩ := hS.bddAbove
  refine ⟨b+1,fun y hy => ?_⟩
  by_contra! he
  have : y ≤ b := hb (Set.mem_biUnion he rfl)
  omega

end MP

/-! ## Descent -/

namespace MP

/-- Amplification at an arbitrarily large height improves an exponent d/8
to (2d - 5)/8. All the comparisons are in natural numbers. -/
theorem descend (hf : Fill) (d : ℕ) (hd : 7 ≤ d) (hd' : d ≤ 80) (ha : Attained d) :
    Attained (2*d-5) := by
  obtain ⟨R,hR⟩ := hf
  intro N
  obtain ⟨T,hT⟩ := height_cut N
  obtain ⟨x,k,hx,hk,hh⟩ := ha (max (max T (R^4)) (10^1000))
  obtain ⟨⟨ht,hr⟩,hlarge⟩ := (show (T ≤ f x ∧ R^4 ≤ f x) ∧ 10^1000 ≤ f x by
    simpa only [max_le_iff] using hx)
  have hbig : 10000 ≤ f x := le_trans (by decide +kernel : 10000 ≤ 10^1000) hlarge
  obtain ⟨y,r,he,hr1,hr2,hy⟩ := square_step _ hbig
  have hrr := (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp (hr.trans hr1)
  have hrp : 0 < r := by
    by_contra! h
    rw [show r = 0 by omega] at hr1
    simp at hr1
    omega
  let m := min k ((f x)^17)
  have hmd : (f x)^d ≤ m^8 := by
    unfold m
    rcases le_total k ((f x)^17) with h|h
    · rw [min_eq_left h]
      exact hk
    · rw [min_eq_right h, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : hit x m := by
    obtain ⟨i,hi⟩ := hh
    exact ⟨i,le_trans (min_le_left _ _) hi⟩
  have hm1 := scale_lower _ _ _ hlarge hr2
    (le_trans (Nat.pow_le_pow_right (by omega : 0 < f x) hd) hmd)
  have hm2 : m ≤ r^68 := by
    have h := Nat.pow_le_pow_left hr1 17
    rw [← pow_mul] at h
    exact le_trans (min_le_right _ _) h
  have hb := hR r m hrr hm1 hm2
  have hp := power_step d _ _ _ hd hd' hlarge hr2 hy
  refine ⟨y,(products r m 132).card,hT y (by omega), ?_, ?_⟩
  · exact Nat.le_of_mul_le_mul_left (hp.trans (hmd.trans hb)) (pow_pos hrp _)
  · rw [he]
    have := f_le x
    exact amplify x m r 132 (by omega) (by omega) hm

theorem rich_of_fill (hf : Fill) (hh : Height) : Rich := by
  have h7 := seed hh
  have h9 : Attained 9 := descend hf 7 le_rfl (by decide) h7
  have h13 : Attained 13 := descend hf 9 (by decide) (by decide) h9
  have h21 : Attained 21 := descend hf 13 (by decide) (by decide) h13
  have h37 : Attained 37 := descend hf 21 (by decide) (by decide) h21
  have h69 : Attained 69 := descend hf 37 (by decide) (by decide) h37
  have h133 : Attained 133 := descend hf 69 (by decide) (by decide) h69
  intro N
  obtain ⟨x,k,hx,hk,i,hi⟩ := h133 (N+1)
  refine ⟨x, by omega, i, le_trans ?_ hi⟩
  apply (Nat.pow_le_pow_iff_left (n := 8) (by decide)).mp
  rw [← pow_mul]
  exact le_trans (Nat.pow_le_pow_right (by omega) (by decide)) hk

end MP

/-! ## LogTransfer -/

namespace MP

/-- The classical quantitative lower bound for ordered ternary prime
representations, with the logarithms cleared. -/
def ClassicalBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
    c * (n : ℝ)^2 ≤ ((triples n).card : ℝ) * (Real.log (n : ℝ))^3

open Filter in
private theorem log_absorb {c : ℝ} (hc : 0 < c) (K : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ((Real.log (n : ℝ))^3)^K ≤ c^K * n := by
  have h := (isLittleO_log_rpow_rpow_atTop (↑(3*K) : ℝ) (show (0:ℝ) < 1 by norm_num)).bound
    (pow_pos hc K)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N, fun n hn => ?_⟩
  have hh := hN n hn
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    Nat.abs_cast] at hh
  rw [← pow_mul]
  exact (le_abs_self _).trans hh

/-- Raising the classical bound to the K-th power loses at most one
power of n for sufficiently large n. -/
theorem vin_of_classical (h : ClassicalBound) : Vinogradov := by
  obtain ⟨c,hc,N,hN⟩ := h
  intro K hK
  obtain ⟨L,hL⟩ := log_absorb hc K
  refine ⟨N+L+1, ?_⟩
  intro n hn ho
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlo := hN n (by omega) ho
  have hhi := hL n (by omega)
  have hreal : (n : ℝ)^(2*K-1) ≤ ((triples n).card : ℝ)^K := by
    apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hc K) hn0)
    calc
      c^K * (n:ℝ) * (n:ℝ)^(2*K-1) = (c * (n:ℝ)^2)^K := by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (show 1 ≤ 2*K by omega),
          mul_pow c, pow_mul]
      _ ≤ (((triples n).card : ℝ) * (Real.log (n:ℝ))^3)^K :=
        pow_le_pow_left₀ (by positivity) hlo K
      _ = ((Real.log (n : ℝ))^3)^K * ((triples n).card : ℝ)^K := by
        rw [mul_pow, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hhi (by positivity)
  exact_mod_cast hreal

end MP


theorem OMA.solution : OMA.R_oeis_a353125_R1.H4 := by
  intro h
  have hv := MP.vin_of_classical h
  have hFull := MP.full_of_rich (MP.cubic_of_vin hv) (MP.rich_of_fill (MP.fill_of_vin hv) MP.height)
  refine ⟨⟨MP.M_two, MP.M_three⟩, ?_, MP.partBound, MP.partSmall⟩
  intro m hm
  have hc := MP.counted hFull m hm
  simp_rw [MP.hit_iff] at hc
  exact hc
