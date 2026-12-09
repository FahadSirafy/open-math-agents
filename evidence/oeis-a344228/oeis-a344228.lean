import OMAStatements.S_oeis_a344228
namespace A344228

namespace Polygon
def Alternates (a b c d : ℕ) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (a < d ∧ d < b ∧ b < c) ∨
  (b < c ∧ c < a ∧ a < d) ∨ (b < d ∧ d < a ∧ a < c) ∨
  (c < a ∧ a < d ∧ d < b) ∨ (c < b ∧ b < d ∧ d < a) ∨
  (d < a ∧ a < c ∧ c < b) ∨ (d < b ∧ b < c ∧ c < a)
def position (M : ℕ) (upper : ℕ → Bool) (x : ℕ) : ℕ :=
  if upper x then 2 * M + 1 - x else x
abbrev Chord := ℕ × ℕ
def Crosses (M : ℕ) (upper : ℕ → Bool) (e f : Chord) : Prop :=
  Alternates (position M upper e.1) (position M upper e.2)
    (position M upper f.1) (position M upper f.2)
structure Quad (M : ℕ) where
  a : ℕ
  i : ℕ
  j : ℕ
  c : ℕ
  ai : a < i
  ij : i < j
  jc : j < c
  bound : c ≤ M
set_option maxHeartbeats 4000000 in
theorem quadrilateral_crossings {M : ℕ} (u : ℕ → Bool) (q : Quad M) :
    ¬ Crosses M u (q.a,q.i) (q.j,q.c) ∧
    (Crosses M u (q.a,q.j) (q.i,q.c) ↔ u q.i = u q.j) ∧
    (Crosses M u (q.a,q.c) (q.i,q.j) ↔ u q.i ≠ u q.j) := by
  obtain ⟨a,i,j,c,hai,hij,hjc,hc⟩ := q
  dsimp
  cases ha : u a <;> cases hi : u i <;> cases hj : u j <;> cases hd : u c <;>
    simp [Crosses, position, Alternates, ha, hi, hj, hd] <;> omega
set_option maxHeartbeats 8000000 in
theorem crosses_side {a b c d x y : ℕ} (hd : Alternates a c b d)
    (hs : Alternates a b x y) : Alternates a c x y ∨ Alternates b d x y := by
  unfold Alternates at *
  rcases hd with h|h|h|h|h|h|h|h <;> rcases hs with s|s|s|s|s|s|s|s <;> omega
def Valid (M : ℕ) (e : Chord) : Prop := e.1 < e.2 ∧ e.2 ≤ M
structure Triangulation (M : ℕ) (u : ℕ → Bool) where
  edges : Set Chord
  valid : ∀ e ∈ edges, Valid M e
  compatible : ∀ e ∈ edges, ∀ f ∈ edges, ¬ Crosses M u e f
  maximal : ∀ e, Valid M e → (∀ f ∈ edges, ¬ Crosses M u e f) → e ∈ edges
def Boundary (M : ℕ) (u : ℕ → Bool) (e : Chord) : Prop :=
  Valid M e ∧ ∀ f, Valid M f → ¬ Crosses M u e f
def Quad.r {M} (q : Quad M) (u : ℕ → Bool) := if u q.i = u q.j then q.j else q.c
def Quad.s {M} (q : Quad M) (u : ℕ → Bool) := if u q.i = u q.j then q.c else q.j
theorem Quad.cross {M} (q : Quad M) (u : ℕ → Bool) :
    Crosses M u (q.a, q.r u) (q.i, q.s u) := by
  obtain ⟨_,h,k⟩ := quadrilateral_crossings u q
  by_cases eq : u q.i = u q.j <;> simp [r, s, eq, h, k]
theorem Quad.bounds {M} (q : Quad M) (u : ℕ → Bool) :
    q.a < q.i ∧ q.i < q.r u ∧ q.i < q.s u ∧ q.r u ≤ M ∧ q.s u ≤ M := by
  obtain ⟨a,i,j,c,hai,hij,hjc,hc⟩ := q
  simp only [r, s]
  split <;> omega
structure Flip {M u} (q : Quad M) (T U : Triangulation M u) : Prop where
  exchange :
    (((q.a, q.r u) ∈ T.edges ∧ (q.i, q.s u) ∈ U.edges) ∨
     ((q.i, q.s u) ∈ T.edges ∧ (q.a, q.r u) ∈ U.edges))
  outside : ∀ e, e ≠ (q.a, q.r u) → e ≠ (q.i, q.s u) → (e ∈ T.edges ↔ e ∈ U.edges)
theorem Flip.symm {M u} {q : Quad M} {T U : Triangulation M u} (f : Flip q T U) :
    Flip q U T where
  exchange := by rcases f.exchange with ⟨h,k⟩|⟨h,k⟩; exact Or.inr ⟨k,h⟩; exact Or.inl ⟨k,h⟩
  outside e h k := (f.outside e h k).symm
theorem alternates_swap₁ {a b c d} : Alternates a b c d → Alternates b a c d := by
  simp only [Alternates, or_left_comm, or_comm, imp_self]
theorem alternates_swap₂ {a b c d} : Alternates a b c d → Alternates a b d c := by
  simp only [Alternates, or_left_comm, or_comm, imp_self]
theorem alternates_comm {a b c d} : Alternates a b c d → Alternates c d a b := by
  simp only [Alternates, or_assoc, or_left_comm, or_comm, imp_self]
theorem Flip.commonSide {M u} {q : Quad M} {T U : Triangulation M u} (f : Flip q T U)
    {e : Chord} {x y : ℕ} (hv : Valid M e) (hx : x = q.a ∨ x = q.r u)
    (hy : y = q.i ∨ y = q.s u)
    (endpoints : e = (x,y) ∨ e = (y,x)) : e ∈ T.edges ∧ e ∈ U.edges := by
  suffices one : ∀ {V W : Triangulation M u}, Flip q V W → e ∈ V.edges from
    ⟨one f, one f.symm⟩
  intro V W flip
  apply V.maximal _ hv
  intro g hg hcross
  have hxy : Crosses M u (x,y) g := by
    rcases endpoints with rfl|rfl
    · exact hcross
    · exact alternates_swap₁ hcross
  clear hcross
  have hd := q.cross u
  have crossOne : Crosses M u (q.a,q.r u) g ∨ Crosses M u (q.i,q.s u) g := by
    unfold Crosses at *
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact crosses_side hd hxy
    · rcases crosses_side (alternates_swap₂ hd) hxy with h|h
      exact Or.inl h
      exact Or.inr (alternates_swap₁ h)
    · rcases crosses_side (alternates_swap₁ hd) hxy with h|h
      exact Or.inl (alternates_swap₁ h)
      exact Or.inr h
    · rcases crosses_side (alternates_swap₂ (alternates_swap₁ hd)) hxy with h|h
      exact Or.inl (alternates_swap₁ h)
      exact Or.inr (alternates_swap₁ h)
  have neL : g ≠ (q.a,q.r u) := by
    rintro rfl
    unfold Crosses Alternates at hxy
    rcases hx with rfl|rfl <;> simp at hxy <;> omega
  have neR : g ≠ (q.i,q.s u) := by
    grind [Crosses, Alternates]
  have hw := (flip.outside g neL neR).mp hg
  rcases flip.exchange with ⟨hl,hr⟩|⟨hr,hl⟩
  · exact crossOne.elim (V.compatible _ hl _ hg) (W.compatible _ hr _ hw)
  · exact crossOne.elim (W.compatible _ hl _ hw) (V.compatible _ hr _ hg)
def Quad.opposite {M} (q : Quad M) : Quad M where
  a := M-q.c
  i := M-q.j
  j := M-q.i
  c := M-q.a
  ai := by have := q.bound; have := q.jc; omega
  ij := by have := q.bound; have := q.jc; have := q.ij; omega
  jc := by have := q.bound; have := q.jc; have := q.ij; have := q.ai; omega
  bound := Nat.sub_le ..
inductive OrbitFlip {M u} (q : Quad M) (T U : Triangulation M u) : Prop
  | single (f : Flip q T U)
  | paired {W : Triangulation M u} (f : Flip q T W) (g : Flip q.opposite W U)
def Anchored {M u} (p : ℕ) (T U : Triangulation M u) : Prop :=
  ∃ q : Quad M, q.i = p ∧ OrbitFlip q T U
theorem OrbitFlip.preserve {M u} {q : Quad M} {T U : Triangulation M u}
    (f : OrbitFlip q T U) (hp : q.i < M - q.i) {e : Chord} (he : e.2 ≤ q.i) :
    e ∈ T.edges ↔ e ∈ U.edges := by
  have h := q.bounds u
  have left := fun {V W : Triangulation M u} (s : Flip q V W) =>
    s.outside e (by rintro rfl; dsimp at he; omega) (by rintro rfl; dsimp at he; omega)
  cases f with
  | single s => exact left s
  | paired s t =>
    apply (left s).trans
    apply t.outside
    all_goals
      rintro rfl
      simp only [Quad.r, Quad.s, Quad.opposite] at he
      by_cases hbank : u (M-q.j) = u (M-q.i) <;> simp [hbank] at he <;> (have := q.ai; omega)
theorem path_preserve {M u p} {T U : Triangulation M u} (hp : p < M-p)
    (h : Relation.ReflTransGen (Anchored p) T U) {e : Chord} (he : e.2 ≤ p) :
    e ∈ T.edges ↔ e ∈ U.edges := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨q,rfl,f⟩ := h
    exact ih.trans (f.preserve hp he)
def Spanning {M u} (T U : Triangulation M u) : Prop :=
  ∀ e ∈ T.edges, e ∈ U.edges → Boundary M u e
theorem OrbitFlip.smallSide {M u} {q : Quad M} {T U : Triangulation M u}
    (f : OrbitFlip q T U) : (q.a,q.i) ∈ T.edges := by
  have v : Valid M (q.a,q.i) :=
    ⟨q.ai, le_trans (Nat.le_of_lt (lt_trans q.ij q.jc)) q.bound⟩
  cases f with
  | single s => exact (s.commonSide v (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1
  | paired s _ => exact (s.commonSide v (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)).1
theorem boundary_at_step {M u p} {S T U V : Triangulation M u} {q : Quad M}
    (hp : p < M-p) (hS : Relation.ReflTransGen (Anchored p) S T)
    (hU : OrbitFlip q T U) (hi : q.i = p)
    (hV : Relation.ReflTransGen (Anchored p) U V) (sp : Spanning S V) :
    Boundary M u (q.a,p) := by
  subst p
  have ed := hU.smallSide
  exact sp _ ((path_preserve hp hS (by exact le_rfl : (q.a,q.i).2 ≤ q.i)).mpr ed)
    ((path_preserve hp hV (by exact le_rfl : (q.a,q.i).2 ≤ q.i)).mp
      ((hU.preserve hp (by exact le_rfl : (q.a,q.i).2 ≤ q.i)).mp ed))
theorem boundary_lower_unique {M p a b : ℕ} {u : ℕ → Bool} (hp : p < M)
    (ha : Boundary M u (a,p)) (hb : Boundary M u (b,p)) : a = b := by
  have impossible : ∀ {l k : ℕ}, l < k → Boundary M u (l,p) → Boundary M u (k,p) → False := by
    intro l k hlk left right
    have hkp := right.1.1
    change k < p at hkp
    let q₀ : Quad M := ⟨0,k,p,M,by omega,hkp,hp,le_rfl⟩
    have arcs : u k = u p := by
      by_contra hne
      have hx := (quadrilateral_crossings u q₀).2.2.mpr hne
      exact right.2 (0,M) ⟨by omega, le_rfl⟩ (alternates_comm hx)
    let q : Quad M := ⟨l,k,p,M,hlk,hkp,hp,le_rfl⟩
    exact left.2 (k,M) ⟨by omega,le_rfl⟩ ((quadrilateral_crossings u q).2.1.mpr arcs)
  rcases lt_trichotomy a b with l |e| r
  · exact False.elim (impossible l ha hb)
  · exact e
  · exact False.elim (impossible r hb ha)
def imageChord (φ : ℕ → ℕ) (e : Chord) : Chord :=
  (min (φ e.1) (φ e.2), max (φ e.1) (φ e.2))
theorem Flip.contract {M u} {q : Quad M} {T U : Triangulation M u}
    (f : Flip q T U) (φ : ℕ → ℕ) (hφ : φ q.a = φ q.i ∨ φ q.j = φ q.c) :
    imageChord φ '' T.edges = imageChord φ '' U.edges := by
  have b := q.bounds u
  have rs : φ q.a = φ q.i ∨ φ (q.r u) = φ (q.s u) := by
    rcases hφ with h|h
    · exact Or.inl h
    · right
      unfold Quad.r Quad.s
      split <;> simp_all
  suffices one : ∀ {V W : Triangulation M u}, Flip q V W →
      imageChord φ '' V.edges ⊆ imageChord φ '' W.edges from
    Set.Subset.antisymm (one f) (one f.symm)
  intro V W move z hz
  obtain ⟨e,he,rfl⟩ := hz
  have ir : (q.i,q.r u) ∈ W.edges :=
    (move.commonSide (e := (q.i,q.r u)) ⟨b.2.1,b.2.2.2.1⟩
      (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)).2
  have as_ : (q.a,q.s u) ∈ W.edges :=
    (move.commonSide (e := (q.a,q.s u)) ⟨lt_trans b.1 b.2.2.1,b.2.2.2.2⟩
      (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)).2
  by_cases h₁ : e = (q.a,q.r u)
  · subst e
    rcases rs with lo|hi
    · exact ⟨_,ir,by simp [imageChord,lo]⟩
    · exact ⟨_,as_,by simp [imageChord,hi]⟩
  by_cases h₂ : e = (q.i,q.s u)
  · subst e
    rcases rs with lo|hi
    · exact ⟨_,as_,by simp [imageChord,lo]⟩
    · exact ⟨_,ir,by simp [imageChord,hi]⟩
  exact ⟨_,(move.outside e h₁ h₂).mp he,rfl⟩
theorem OrbitFlip.contract {M u} {q : Quad M} {T U : Triangulation M u}
    (f : OrbitFlip q T U) (φ : ℕ → ℕ) (low : φ q.a = φ q.i)
    (high : φ (M-q.i) = φ (M-q.a)) :
    imageChord φ '' T.edges = imageChord φ '' U.edges := by
  cases f with
  | single one => exact one.contract φ (Or.inl low)
  | paired one two => exact (one.contract φ (Or.inl low)).trans (two.contract φ (Or.inr high))
theorem spanning_path_contract {M u p a} {S V : Triangulation M u}
    (hp : p < M-p) (b : Boundary M u (a,p)) (sp : Spanning S V)
    (φ : ℕ → ℕ) (low : φ a = φ p) (high : φ (M-p) = φ (M-a))
    {T : Triangulation M u} (hst : Relation.ReflTransGen (Anchored p) S T)
    (htv : Relation.ReflTransGen (Anchored p) T V) :
    imageChord φ '' S.edges = imageChord φ '' T.edges := by
  induction hst with
  | refl => rfl
  | tail hst last ih =>
    obtain ⟨q,hi,flip⟩ := last
    have edge := boundary_at_step hp hst flip hi htv sp
    have ha := boundary_lower_unique (by omega : p < M) edge b
    have prev := ih ((Relation.ReflTransGen.single ⟨q,hi,flip⟩).trans htv)
    exact prev.trans (flip.contract φ (by simpa [ha,hi] using low) (by simpa [ha,hi] using high))
def collapse (M a p x : ℕ) : ℕ :=
  if x = a then p else if x = M-a then M-p else x
def Away (M a p x : ℕ) : Prop := x ≠ a ∧ x ≠ p ∧ x ≠ M-a ∧ x ≠ M-p
theorem collapse_fiber {M a p x t : ℕ} (h : Away M a p x) :
    collapse M a p t = x ↔ t = x := by
  obtain ⟨ha,hp,hA,hP⟩ := h
  unfold collapse
  by_cases ht : t = a
  · simp [ht,Ne.symm hp,Ne.symm ha]
  by_cases hT : t = M-a
  · rw [if_neg ht,if_pos hT,hT]
    exact iff_of_false (Ne.symm hP) (Ne.symm hA)
  simp [ht,hT]
theorem unique_lift {M a p : ℕ} {e g : Chord} (ve : Valid M e) (vg : Valid M g)
    (hl : Away M a p e.1) (hr : Away M a p e.2)
    (h : imageChord (collapse M a p) g = imageChord (collapse M a p) e) : g = e := by
  let φ := collapse M a p
  have el : φ e.1 = e.1 := (collapse_fiber hl).2 rfl
  have er : φ e.2 = e.2 := (collapse_fiber hr).2 rfl
  have lee := ve.1.le
  change (min (φ g.1) (φ g.2), max (φ g.1) (φ g.2)) =
    (min (φ e.1) (φ e.2), max (φ e.1) (φ e.2)) at h
  rw [el,er,min_eq_left lee,max_eq_right lee] at h
  by_cases hle : φ g.1 ≤ φ g.2
  · rw [min_eq_left hle, max_eq_right hle] at h
    exact Prod.ext ((collapse_fiber hl).1 (congrArg Prod.fst h))
      ((collapse_fiber hr).1 (congrArg Prod.snd h))
  · have hge := le_of_lt (lt_of_not_ge hle)
    rw [min_eq_right hge, max_eq_left hge] at h
    have h₁ := (collapse_fiber hl).1 (congrArg Prod.fst h)
    have h₂ := (collapse_fiber hr).1 (congrArg Prod.snd h)
    have hg := vg.1
    omega
theorem mem_of_same_contraction {M a p u} {T U : Triangulation M u} {e : Chord}
    (eq : imageChord (collapse M a p) '' T.edges = imageChord (collapse M a p) '' U.edges)
    (he : e ∈ T.edges) (hl : Away M a p e.1) (hr : Away M a p e.2) : e ∈ U.edges := by
  obtain ⟨g,hg,hge⟩ := eq ▸ (Set.mem_image_of_mem (imageChord (collapse M a p)) he)
  exact unique_lift (T.valid e he) (U.valid g hg) hl hr hge ▸ hg
theorem diameter_internal {M x} {u : ℕ → Bool} (hm : 3 ≤ M) (hx : x < M-x)
    (anti : ∀ t, 0 < t → t < M-t → u t ≠ u (M-t)) :
    ¬ Boundary M u (x,M-x) := by
  intro hb
  by_cases xzero : x = 0
  · subst x
    let q : Quad M := ⟨0,1,M-1,M,by omega,by omega,by omega,le_rfl⟩
    have hx := (quadrilateral_crossings u q).2.2.mpr (anti 1 (by omega) (by omega))
    exact hb.2 (1,M-1) ⟨by omega,Nat.sub_le ..⟩ (by simpa [q] using hx)
  · let q : Quad M := ⟨0,x,M-x,M,by omega,hx,by omega,le_rfl⟩
    have h := (quadrilateral_crossings u q).2.2.mpr (anti x (by omega) hx)
    exact hb.2 (0,M) ⟨by omega,le_rfl⟩ (alternates_comm h)
theorem spanning_fixed_pivot {M u p} {S V : Triangulation M u} (hp : p < M-p)
    (path : Relation.TransGen (Anchored p) S V) (sp : Spanning S V) :
    ∃ a, a < p ∧ Boundary M u (a,p) ∧
      ∀ {T : Triangulation M u}, Relation.ReflTransGen (Anchored p) S T →
        Relation.ReflTransGen (Anchored p) T V →
        imageChord (collapse M a p) '' S.edges = imageChord (collapse M a p) '' T.edges ∧
        (∀ e ∈ T.edges, Away M a p e.1 → Away M a p e.2 → Boundary M u e) := by
  obtain ⟨W,⟨q,hiq,f⟩,rest⟩ := Relation.TransGen.head'_iff.mp path
  have b := boundary_at_step hp .refl f hiq rest sp
  have ap : q.a < p := hiq ▸ q.ai
  let φ := collapse M q.a p
  have low : φ q.a = φ p := by simp [φ,collapse,show p ≠ q.a by omega,show p ≠ M-q.a by omega]
  have high : φ (M-p) = φ (M-q.a) := by
    simp [φ,collapse,show M-p ≠ q.a by omega,show M-p ≠ M-q.a by omega,show M-q.a ≠ q.a by omega]
  have full := spanning_path_contract hp b sp φ low high path.to_reflTransGen .refl
  refine ⟨q.a,ap,b,?_⟩
  intro T hst htv
  have part := spanning_path_contract hp b sp φ low high hst htv
  refine ⟨part,?_⟩
  intro e he hl hr
  exact sp e (mem_of_same_contraction part.symm he hl hr)
    (mem_of_same_contraction (part.symm.trans full) he hl hr)
end Polygon

namespace Polygon
abbrev Half (M : ℕ) := Triangulation M (fun _ => false)
private theorem cross_iff {M a b x y : ℕ} (ab : a < b) (xy : x < y) :
    Crosses M (fun _ => false) (a,b) (x,y) ↔
      a < x ∧ x < b ∧ b < y ∨ x < a ∧ a < y ∧ y < b := by
  simp only [Crosses, position, Bool.false_eq_true, if_false, Alternates]
  omega
def fanEdges (M j : ℕ) : Set Chord := {e | Valid M e ∧
    (e.2 = e.1 + 1 ∨ e = (0,M) ∨ (e.1 = 0 ∧ e.2 ≤ j) ∨ (e.2 = M ∧ j ≤ e.1))}
private theorem fan_spec {M j a b : ℕ} : (a,b) ∈ fanEdges M j ↔
    a < b ∧ b ≤ M ∧ (b = a+1 ∨ (a = 0 ∧ b = M) ∨ (a = 0 ∧ b ≤ j) ∨ (b = M ∧ j ≤ a)) := by
  simp [fanEdges, Valid, and_assoc]
private theorem fan_compatible {M j : ℕ} {e f : Chord} (he : e ∈ fanEdges M j)
    (hf : f ∈ fanEdges M j) : ¬ Crosses M (fun _ => false) e f := by
  grind [fan_spec, cross_iff]
def doubleFan {M : ℕ} (j : ℕ) (lo : 1 ≤ j) (hi : j < M) : Half M where
  edges := fanEdges M j
  valid _ h := h.1
  compatible _ he _ hf := fan_compatible he hf
  maximal := by
    rintro ⟨a,b⟩ ⟨hab,hb⟩ comp
    change a < b at hab
    change b ≤ M at hb
    by_contra absent
    rw [fan_spec] at absent
    by_cases az : a = 0
    · subst a
      have fj : (j,M) ∈ fanEdges M j := fan_spec.mpr (by omega)
      exact comp _ fj ((cross_iff hab hi).mpr (by omega))
    by_cases bm : b = M
    · subst b
      have fj : (0,j) ∈ fanEdges M j := fan_spec.mpr (by omega)
      exact comp _ fj ((cross_iff hab (by omega : 0 < j)).mpr (by omega))
    by_cases cut : a+1 ≤ j
    · have f : (0,a+1) ∈ fanEdges M j := fan_spec.mpr (by omega)
      exact comp _ f ((cross_iff hab (by omega : 0 < a+1)).mpr (by omega))
    · have f : (a+1,M) ∈ fanEdges M j := fan_spec.mpr (by omega)
      exact comp _ f ((cross_iff hab (by omega : a+1 < M)).mpr (by omega))
def polesOnly {M : ℕ} (T : Half M) : Prop :=
  ∀ a b, (a,b) ∈ T.edges → b = a+1 ∨ a = 0 ∨ b = M
theorem fan_unique_index {M j k : ℕ} (hj : 1 ≤ j ∧ j < M) (hk : 1 ≤ k ∧ k < M)
    (eq : fanEdges M j = fanEdges M k) : j = k := by
  have le : ∀ p q, 1 ≤ p → p < M → 1 ≤ q → fanEdges M p = fanEdges M q → p ≤ q := by
    intro p q lp hp lq he
    have fp : (0,p) ∈ fanEdges M p := fan_spec.mpr (by omega)
    rw [he, fan_spec] at fp
    omega
  exact Nat.le_antisymm (le j k hj.1 hj.2 hk.1 eq) (le k j hk.1 hk.2 hj.1 eq.symm)
theorem polesOnly_iff {M : ℕ} (hM : 2 ≤ M) (T : Half M) :
    polesOnly T ↔ ∃! j, (1 ≤ j ∧ j < M) ∧ T.edges = fanEdges M j := by
  classical
  constructor
  · intro poles
    let L := (Finset.range M).filter (fun k => (0,k) ∈ T.edges)
    have h1 : (0,1) ∈ T.edges := by
      apply T.maximal _ ⟨by decide, by change 1 ≤ M; omega⟩
      rintro ⟨a,b⟩ he
      obtain ⟨hab,_⟩ := T.valid _ he
      rw [cross_iff (by decide : 0 < 1) hab]
      omega
    have mem : ∀ k, k ∈ L ↔ k < M ∧ (0,k) ∈ T.edges := by simp [L]
    have one : 1 ∈ L := (mem 1).mpr ⟨by omega, h1⟩
    let j := L.max' ⟨1,one⟩
    have jmem := (mem j).mp (L.max'_mem ⟨1,one⟩)
    have hj : 1 ≤ j := L.le_max' 1 one
    have eq : T.edges = fanEdges M j := by
      have incl : T.edges ⊆ fanEdges M j := by
        rintro ⟨a,b⟩ e
        obtain ⟨hab,hb⟩ := T.valid _ e
        change a < b at hab
        change b ≤ M at hb
        apply fan_spec.mpr
        refine ⟨hab,hb,?_⟩
        rcases poles a b e with edge | rfl | rfl
        · exact Or.inl edge
        · by_cases top : b = M
          · exact Or.inr (Or.inl ⟨rfl,top⟩)
          · have upper := L.le_max' b ((mem b).mpr ⟨by omega,e⟩)
            exact Or.inr (Or.inr (Or.inl ⟨rfl,upper⟩))
        · by_cases bot : a = 0
          · exact Or.inr (Or.inl ⟨bot,rfl⟩)
          · have no := T.compatible _ jmem.2 _ e
            rw [cross_iff (by omega : 0 < j) hab] at no
            exact Or.inr (Or.inr (Or.inr ⟨rfl,by have := jmem.1; omega⟩))
      exact Set.Subset.antisymm incl (fun e he => T.maximal _ he.1 (fun f hf => fan_compatible he (incl hf)))
    refine ⟨j, ⟨⟨hj,jmem.1⟩,eq⟩, ?_⟩
    intro k hk
    exact fan_unique_index hk.1 ⟨hj,jmem.1⟩ (hk.2.symm.trans eq)
  · rintro ⟨j, ⟨_,eq⟩,_⟩ a b he
    rw [eq, fan_spec] at he
    omega
end Polygon

namespace Polygon
theorem sorted_cross {M a b c d : ℕ} (ab : a < b) (cd : c < d) :
    Crosses M (fun _ => false) (a,b) (c,d) ↔
      a < c ∧ c < b ∧ b < d ∨ c < a ∧ a < d ∧ d < b := by
  simp only [Crosses, position, Bool.false_eq_true, if_false, Alternates]
  omega
theorem dissection_ext {M : ℕ} {S T : Half M} (h : S.edges = T.edges) : S = T := by
  cases S; cases T; cases h; rfl
theorem outerEdge {M : ℕ} (pos : 0 < M) (T : Half M) : (0,M) ∈ T.edges := by
  apply T.maximal _ ⟨pos,le_rfl⟩
  rintro ⟨x,y⟩ he
  obtain ⟨lt,hi⟩ := T.valid _ he
  change y ≤ M at hi
  rw [sorted_cross pos lt]
  omega
theorem root_triangle {M : ℕ} (hM : 2 ≤ M) (T : Half M) :
    ∃! j, 0 < j ∧ j < M ∧ (0,j) ∈ T.edges ∧ (j,M) ∈ T.edges := by
  classical
  let S := (Finset.range M).filter (fun k => (0,k) ∈ T.edges)
  have mem : ∀ k, k ∈ S ↔ k < M ∧ (0,k) ∈ T.edges := by simp [S]
  have one : 1 ∈ S := by
    apply (mem 1).mpr
    refine ⟨by omega,T.maximal _ ⟨by decide,by change 1 ≤ M; omega⟩ ?_⟩
    rintro ⟨x,y⟩ he
    rw [sorted_cross (by decide : 0 < 1) (T.valid _ he).1]
    omega
  let j := S.max' ⟨1,one⟩
  obtain ⟨hjm,left⟩ := (mem j).mp (S.max'_mem ⟨1,one⟩)
  have pos : 0 < j := S.le_max' 1 one
  have right : (j,M) ∈ T.edges := by
    apply T.maximal _ ⟨hjm,le_rfl⟩
    rintro ⟨a,b⟩ e
    have lt := (T.valid _ e).1
    have le := (T.valid _ e).2
    change b ≤ M at le
    rw [sorted_cross hjm lt]
    by_cases bot : a = 0
    · subst a
      by_cases top : b < M
      · have := S.le_max' b ((mem b).mpr ⟨top,e⟩)
        change b ≤ j at this
        omega
      · omega
    · have no := T.compatible _ left _ e
      rw [sorted_cross pos lt] at no
      omega
  refine ⟨j,⟨pos,hjm,left,right⟩,?_⟩
  rintro k ⟨hk,hm,l,r⟩
  have hi : k ≤ j := S.le_max' k ((mem k).mpr ⟨hm,l⟩)
  have no := T.compatible _ left _ r
  rw [sorted_cross pos hm] at no
  omega
def cutAlong {M : ℕ} (T : Half M) (s len : ℕ) (side : (s,s+len) ∈ T.edges) : Half len where
  edges := {e | Valid len e ∧ (s+e.1,s+e.2) ∈ T.edges}
  valid _ h := h.1
  compatible := by
    rintro ⟨a,b⟩ ⟨⟨ab,bl⟩,ed⟩ ⟨c,d⟩ ⟨⟨cd,dl⟩,ef⟩
    change a < b at ab
    change c < d at cd
    have no := T.compatible _ ed _ ef
    change ¬Crosses M _ (s+a,s+b) (s+c,s+d) at no
    rw [sorted_cross (by omega) (by omega)] at no
    rw [sorted_cross ab cd]
    omega
  maximal := by
    rintro ⟨a,b⟩ hv comp
    obtain ⟨ab,bl⟩ := hv
    change a < b at ab
    change b ≤ len at bl
    have sm := (T.valid _ side).2
    have sp := (T.valid _ side).1
    change s+len ≤ M at sm
    change s < s+len at sp
    refine ⟨⟨ab,bl⟩,T.maximal _ ⟨by change s+a < s+b; omega,by change s+b ≤ M; omega⟩ ?_⟩
    rintro ⟨x,y⟩ e
    have xy := (T.valid _ e).1
    change x < y at xy
    change ¬Crosses M _ (s+a,s+b) (x,y)
    rw [sorted_cross (by omega) xy]
    have no := T.compatible _ side _ e
    rw [sorted_cross sp xy] at no
    by_cases bounds : s ≤ x ∧ y ≤ s+len
    · have eq : (s+(x-s),s+(y-s)) = (x,y) := by congr 1 <;> omega
      have hv : Valid len (x-s,y-s) := ⟨by change x-s < y-s; omega,by change y-s ≤ len; omega⟩
      have block := comp (x-s,y-s) ⟨hv,eq ▸ e⟩
      rw [sorted_cross ab hv.1] at block
      omega
    · omega
def joinHalf {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (L : Half j) (R : Half k) : Half (j+k) where
  edges := {e | e = (0,j+k) ∨ e ∈ L.edges ∨
    (j ≤ e.1 ∧ (e.1-j,e.2-j) ∈ R.edges ∧ e.1 < e.2 ∧ e.2 ≤ j+k)}
  valid := by
    rintro ⟨a,b⟩ (h|h|h)
    · cases h
      exact ⟨by change 0 < j+k; omega,le_rfl⟩
    · obtain ⟨ab,bj⟩ := L.valid _ h
      exact ⟨ab,bj.trans (Nat.le_add_right _ _)⟩
    · exact ⟨h.2.2.1,h.2.2.2⟩
  compatible := by
    rintro ⟨a,b⟩ he ⟨x,y⟩ hf
    have kind (p q : ℕ) (h : (p,q) = (0,j+k) ∨ (p,q) ∈ L.edges ∨
        (j ≤ p ∧ (p-j,q-j) ∈ R.edges ∧ p < q ∧ q ≤ j+k)) :
        (p = 0 ∧ q = j+k) ∨ (p < q ∧ q ≤ j ∧ (p,q) ∈ L.edges) ∨
        (j ≤ p ∧ (p-j,q-j) ∈ R.edges ∧ p < q ∧ q ≤ j+k) := by
      rcases h with h|h|h
      · exact Or.inl (Prod.mk.inj h)
      · exact Or.inr (Or.inl ⟨(L.valid _ h).1,(L.valid _ h).2,h⟩)
      · exact Or.inr (Or.inr h)
    have lcomp (h : (a,b) ∈ L.edges) (f : (x,y) ∈ L.edges) :=
      (sorted_cross (L.valid _ h).1 (L.valid _ f).1).not.mp (L.compatible _ h _ f)
    have rcomp (h : (a-j,b-j) ∈ R.edges) (f : (x-j,y-j) ∈ R.edges) :=
      (sorted_cross (R.valid _ h).1 (R.valid _ f).1).not.mp (R.compatible _ h _ f)
    rcases kind a b he with h|h|h <;> rcases kind x y hf with f|f|f
    all_goals rw [sorted_cross (by omega) (by omega)]
    all_goals first | omega | exact lcomp h.2.2 f.2.2 | have := rcomp h.2.1 f.2.1; omega
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bl⟩ comp
    change a < b at ab
    change b ≤ j+k at bl
    have no (x y) (xy : x < y) (h : (x,y) = (0,j+k) ∨ (x,y) ∈ L.edges ∨
        (j ≤ x ∧ (x-j,y-j) ∈ R.edges ∧ x < y ∧ y ≤ j+k)) :=
      (sorted_cross ab xy).not.mp (comp (x,y) h)
    by_cases bj : b ≤ j
    · apply Or.inr; apply Or.inl
      apply L.maximal _ ⟨ab,bj⟩
      rintro ⟨x,y⟩ h
      rw [sorted_cross ab (L.valid _ h).1]
      exact no _ _ (L.valid _ h).1 (Or.inr (Or.inl h))
    by_cases ja : j ≤ a
    · apply Or.inr; apply Or.inr
      refine ⟨ja,R.maximal _ ⟨by change a-j < b-j; omega,by change b-j ≤ k; omega⟩ ?_,ab,bl⟩
      rintro ⟨x,y⟩ h
      obtain ⟨xy,yk⟩ := R.valid _ h
      change x < y at xy
      change y ≤ k at yk
      have cmp := no (j+x) (j+y) (by omega) (Or.inr (Or.inr ⟨by omega,
        by simpa using h,by omega,by omega⟩))
      rw [sorted_cross (by omega) xy]
      omega
    · have left := no 0 j hj (Or.inr (Or.inl (outerEdge hj L)))
      have right := no j (j+k) (by omega) (Or.inr (Or.inr ⟨le_rfl,by simpa using outerEdge hk R,by omega,le_rfl⟩))
      apply Or.inl
      congr 1 <;> omega
def resize {m n : ℕ} (e : m=n) (T : Half m) : Half n := e ▸ T
@[simp] theorem resize_edges {m n : ℕ} (h : m=n) (T : Half m) :
    (resize h T).edges = T.edges := by cases h; rfl
abbrev RootParts (n : ℕ) := (i : Fin (n+1)) × (Half (i.val+1) × Half (n-i.val+1))
def assemble {n : ℕ} (p : RootParts n) : Half (n+2) :=
  resize (by have := p.1.isLt; omega) (joinHalf (by omega : 0 < p.1.val+1)
    (by omega : 0 < n-p.1.val+1) p.2.1 p.2.2)
theorem assemble_spec {n : ℕ} (p : RootParts n) (a b : ℕ) :
    (a,b) ∈ (assemble p).edges ↔
      (a=0 ∧ b=n+2) ∨ (a,b) ∈ p.2.1.edges ∨
      (p.1.val+1 ≤ a ∧ (a-(p.1.val+1),b-(p.1.val+1)) ∈ p.2.2.edges ∧ a < b ∧ b ≤ n+2) := by
  simp only [assemble,resize_edges]
  change ((a,b) = (0,_) ∨ _ ∨ _) ↔ _
  have eq : p.1.val+1+(n-p.1.val+1) = n+2 := by have := p.1.isLt; omega
  rw [eq,Prod.mk.injEq]
theorem left_assemble {n : ℕ} (p : RootParts n) (a b : ℕ) :
    (a,b) ∈ p.2.1.edges ↔ b ≤ p.1.val+1 ∧ (a,b) ∈ (assemble p).edges := by
  rw [assemble_spec]
  constructor
  · exact fun h => ⟨(p.2.1.valid _ h).2,Or.inr (Or.inl h)⟩
  · rintro ⟨hb,h|h|h⟩
    · have := p.1.isLt; omega
    · exact h
    · omega
theorem right_assemble {n : ℕ} (p : RootParts n) (a b : ℕ) :
    (a,b) ∈ p.2.2.edges ↔ (p.1.val+1+a,p.1.val+1+b) ∈ (assemble p).edges := by
  rw [assemble_spec]
  have hi := p.1.isLt
  constructor
  · intro e
    obtain ⟨h,k⟩ := p.2.2.valid _ e
    change a < b at h
    change b ≤ n-p.1.val+1 at k
    exact Or.inr (Or.inr ⟨by omega,by simpa using e,by omega,by omega⟩)
  · rintro (h|h|h)
    · omega
    · obtain ⟨lt,le⟩ := p.2.1.valid _ h
      change p.1.val+1+a < p.1.val+1+b at lt
      change p.1.val+1+b ≤ p.1.val+1 at le
      omega
    · simpa using h.2.1
theorem assemble_root {n : ℕ} (p : RootParts n) :
    0 < p.1.val+1 ∧ p.1.val+1 < n+2 ∧
    (0,p.1.val+1) ∈ (assemble p).edges ∧ (p.1.val+1,n+2) ∈ (assemble p).edges := by
  have hi := p.1.isLt
  refine ⟨by omega,by omega,((left_assemble p 0 _).mp (outerEdge (by omega) p.2.1)).2,?_⟩
  have h := (right_assemble p 0 _).mp (outerEdge (by omega) p.2.2)
  simpa [show p.1.val+1+(n-p.1.val+1) = n+2 by omega] using h
theorem assemble_injective (n : ℕ) : Function.Injective (assemble (n:=n)) := by
  rintro ⟨i,L,R⟩ ⟨i',L',R'⟩ eq
  let p : RootParts n := ⟨i,L,R⟩
  let q : RootParts n := ⟨i',L',R'⟩
  change assemble p = assemble q at eq
  have hr := assemble_root p
  rw [eq] at hr
  have hq := assemble_root q
  obtain ⟨k,_,uniq⟩ := root_triangle (by omega : 2 ≤ n+2) (assemble q)
  have ij := (uniq _ hr).trans (uniq _ hq).symm
  change i.val+1 = i'.val+1 at ij
  obtain rfl : i=i' := Fin.ext (by omega)
  have hl : L = L' := by
    apply dissection_ext; ext ⟨a,b⟩
    exact (left_assemble p a b).trans (eq ▸ (left_assemble q a b).symm)
  have hr' : R = R' := by
    apply dissection_ext; ext ⟨a,b⟩
    exact (right_assemble p a b).trans (eq ▸ (right_assemble q a b).symm)
  cases hl; cases hr'; rfl
theorem assemble_surjective (n : ℕ) : Function.Surjective (assemble (n:=n)) := by
  intro T
  obtain ⟨j,⟨hj,hm,left,right⟩,_⟩ := root_triangle (by omega : 2 ≤ n+2) T
  let i : Fin (n+1) := ⟨j-1,by omega⟩
  have ieq : i.val+1=j := by dsimp [i]; omega
  have meq : j+(n-i.val+1) = n+2 := by omega
  let L := cutAlong T 0 (i.val+1) (by simpa [ieq] using left)
  let R := cutAlong T (i.val+1) (n-i.val+1) (by simpa [ieq,meq] using right)
  let p : RootParts n := ⟨i,L,R⟩
  refine ⟨p,dissection_ext ?_⟩
  ext ⟨a,b⟩
  rw [assemble_spec]
  change ((a=0 ∧ b=n+2) ∨ (Valid (i.val+1) (a,b) ∧ (0+a,0+b) ∈ T.edges) ∨
      (i.val+1 ≤ a ∧ (Valid (n-i.val+1) (a-(i.val+1),b-(i.val+1)) ∧
        (i.val+1+(a-(i.val+1)),i.val+1+(b-(i.val+1))) ∈ T.edges) ∧ a<b ∧ b≤n+2)) ↔ _
  rw [ieq]
  simp only [Nat.zero_add]
  constructor
  · rintro (⟨rfl,rfl⟩|⟨_,e⟩|⟨ja,⟨_,e⟩,ab,_⟩)
    · exact outerEdge (by omega) T
    · exact e
    · simpa [show j+(a-j)=a by omega,show j+(b-j)=b by omega] using e
  · intro e
    obtain ⟨ab,bl⟩ := T.valid _ e
    change a<b at ab
    change b≤n+2 at bl
    by_cases bj : b ≤ j
    · exact Or.inr (Or.inl ⟨⟨ab,bj⟩,e⟩)
    by_cases ja : j ≤ a
    · refine Or.inr (Or.inr ⟨ja,⟨⟨by change a-j < b-j; omega,by change b-j ≤ n-i.val+1; omega⟩,?_⟩,ab,bl⟩)
      simpa [show j+(a-j)=a by omega,show j+(b-j)=b by omega] using e
    · have h₁ := T.compatible _ left _ e
      have h₂ := T.compatible _ right _ e
      rw [sorted_cross hj ab] at h₁
      rw [sorted_cross hm ab] at h₂
      exact Or.inl ⟨by omega,by omega⟩
noncomputable def rootPartsEquiv (n : ℕ) : RootParts n ≃ Half (n+2) :=
  Equiv.ofBijective assemble ⟨assemble_injective n,assemble_surjective n⟩
private def segment : Half 1 where
  edges := {e | Valid 1 e}
  valid _ h := h
  compatible := by
    rintro ⟨a,b⟩ ⟨hab,hb⟩ ⟨c,d⟩ ⟨hcd,hd⟩
    change a<b at hab
    change b≤1 at hb
    change c<d at hcd
    change d≤1 at hd
    rw [sorted_cross hab hcd]
    omega
  maximal := fun _ h _ => h
private theorem segment_eq (T : Half 1) : T = segment := by
  apply dissection_ext; ext ⟨a,b⟩
  constructor
  · exact T.valid _
  · rintro ⟨ab,bh⟩
    change a<b at ab
    change b≤1 at bh
    obtain rfl : a=0 := by omega
    obtain rfl : b=1 := by omega
    exact outerEdge (by decide) T
theorem half_count (n : ℕ) : Finite (Half (n+1)) ∧ Nat.card (Half (n+1)) = catalan n := by
  classical
  induction n using Nat.caseStrongRecOn with
  | zero =>
    let _ : Subsingleton (Half 1) := ⟨fun x y => (segment_eq x).trans (segment_eq y).symm⟩
    let _ : Nonempty (Half 1) := ⟨segment⟩
    exact ⟨inferInstance,by rw [catalan_zero]; exact Nat.card_unique⟩
  | ind n ih =>
    have _ : ∀ i : Fin (n+1), Finite (Half (i.val+1) × Half (n-i.val+1)) :=
      fun i => by let _ := (ih i.val (by have := i.isLt; omega)).1
                  let _ := (ih (n-i.val) (Nat.sub_le _ _)).1
                  infer_instance
    exact ⟨Finite.of_equiv _ (rootPartsEquiv n),by
      rw [← Nat.card_congr (rootPartsEquiv n),Nat.card_sigma,catalan_succ]
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.card_prod,(ih i.val (by have := i.isLt; omega)).2,
        (ih (n-i.val) (Nat.sub_le _ _)).2]⟩
end Polygon

namespace Polygon
open PowerSeries
def Gaps : ℕ → ℕ → Type
  | 0, m => PLift (m=0)
  | p+1, m => (i : Fin (m+1)) × (Half (i.val+1) × Gaps p (m-i.val))
noncomputable def forestCoeff (p m : ℕ) := PowerSeries.coeff m (catalanSeries ^ p)
theorem gaps_count (p m : ℕ) : Finite (Gaps p m) ∧ Nat.card (Gaps p m) = forestCoeff p m := by
  classical
  induction p generalizing m with
  | zero =>
    cases m with
    | zero =>
      change Finite (PLift (0=0)) ∧ Nat.card (PLift (0=0)) = _
      let _ : Nonempty (PLift (0=0)) := ⟨⟨rfl⟩⟩
      exact ⟨inferInstance,by rw [Nat.card_unique]; simp [forestCoeff]⟩
    | succ m =>
      change Finite (PLift (m+1=0)) ∧ Nat.card (PLift (m+1=0)) = _
      let _ : IsEmpty (PLift (m+1=0)) := ⟨fun h => Nat.succ_ne_zero _ h.down⟩
      exact ⟨inferInstance,by simp [forestCoeff]⟩
  | succ p ih =>
    have _ : ∀ i : Fin (m+1), Finite (Half (i.val+1) × Gaps p (m-i.val)) := fun i => by
      let _ := (half_count i.val).1
      let _ := (ih (m-i.val)).1
      infer_instance
    change Finite ((i : Fin (m+1)) × _) ∧ Nat.card ((i : Fin (m+1)) × _) = _
    refine ⟨inferInstance,?_⟩
    rw [Nat.card_sigma]
    simp_rw [Nat.card_prod, (half_count _).2, (ih _).2]
    unfold forestCoeff
    rw [pow_succ',PowerSeries.coeff_mul]
    simp only [catalanSeries_coeff]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f := fun a b => catalan a * coeff b (catalanSeries ^ p)),Finset.sum_range]
private theorem forest_zero (p : ℕ) : forestCoeff p 0 = 1 := by
  simp [forestCoeff,PowerSeries.coeff_zero_eq_constantCoeff_apply]
private theorem forest_rec (p m : ℕ) :
    forestCoeff (p+1) (m+1) = forestCoeff p (m+1) + forestCoeff (p+2) m := by
  have h : catalanSeries ^ (p+1) = catalanSeries ^ p + catalanSeries ^ (p+2) * X := by
    calc
      _ = catalanSeries ^ p * (catalanSeries ^ 2 * X + 1) := by
        rw [catalanSeries_sq_mul_X_add_one,pow_succ]
      _ = _ := by ring
  simp [forestCoeff,h,PowerSeries.coeff_succ_mul_X]
theorem forest_ballot (p m : ℕ) : forestCoeff p (m+1) + (2*m+p+1).choose m =
    (2*m+p+1).choose (m+1) := by
  induction m generalizing p with
  | zero =>
    induction p with
    | zero => simp [forestCoeff]
    | succ p ih =>
      rw [forest_rec,forest_zero]
      simp at ih ⊢
      omega
  | succ m ih =>
    induction p with
    | zero =>
      simp only [forestCoeff,pow_zero,coeff_one,if_neg (Nat.succ_ne_zero _),zero_add,Nat.add_zero]
      exact (Nat.choose_symm_half _).symm
    | succ p ip =>
      rw [forest_rec]
      have prev := ih (p+2)
      let t := 2*(m+1)+p+1
      have e : 2*m+(p+2)+1=t := by dsimp [t]; omega
      rw [e] at prev
      change forestCoeff p (m+1+1) + t.choose (m+1) = t.choose (m+1+1) at ip
      change forestCoeff p (m+1+1) + forestCoeff (p+2) (m+1) +
          (t+1).choose (m+1) = (t+1).choose (m+1+1)
      rw [Nat.choose_succ_succ t m,Nat.choose_succ_succ t (m+1)]
      simp only [Nat.succ_eq_add_one] at *
      omega
theorem marked_gap_count (p m : ℕ) (hp : 0<p) :
    Nat.card (Gaps p m) * (m+p) = p * (2*m+p-1).choose m := by
  rw [(gaps_count _ _).2]
  cases m with
  | zero => simp [forest_zero]
  | succ m =>
    let t := 2*m+p+1
    have h := forest_ballot p m
    change forestCoeff p (m+1) + t.choose m = t.choose (m+1) at h
    have mul := Nat.choose_succ_right_eq t m
    rw [show t-m=m+p+1 by dsimp [t]; omega] at mul
    rw [show 2*(m+1)+p-1=t by dsimp [t]; omega]
    nlinarith only [mul,congrArg (fun a : ℕ => a*(m+p+1)) h]
end Polygon

namespace Polygon
open PowerSeries
def CyclicGaps (p m : ℕ) :=
  (i : Fin (m+1)) × (Fin (i.val+1) × Half (i.val+1) × Gaps p (m-i.val))
private noncomputable def originSeries := catalanSeries + derivative ℕ catalanSeries * X
private theorem weighted_coeff (S : ℕ⟦X⟧) (m : ℕ) :
    coeff m (derivative ℕ S * X)=coeff m S * m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_succ_mul_X,coeff_derivative]; simp
private theorem origin_coeff (m : ℕ) : coeff m originSeries=(m+1)*catalan m := by
  rw [originSeries,map_add,weighted_coeff,catalanSeries_coeff]
  ring
theorem cyclic_gaps_series (p m : ℕ) :
    Finite (CyclicGaps p m) ∧ Nat.card (CyclicGaps p m) = coeff m (originSeries*catalanSeries^p) := by
  classical
  have _ : ∀ i : Fin (m+1), Finite (Fin (i.val+1) × Half (i.val+1) × Gaps p (m-i.val)) := fun i => by
    let _ := (half_count i.val).1
    let _ := (gaps_count p (m-i.val)).1
    infer_instance
  change Finite ((i : Fin (m+1)) × _) ∧ Nat.card ((i : Fin (m+1)) × _) = _
  refine ⟨inferInstance,?_⟩
  rw [Nat.card_sigma,coeff_mul]
  simp_rw [Nat.card_prod,Nat.card_fin,(half_count _).2,(gaps_count _ _).2]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f:=fun i j => coeff i originSeries * coeff j (catalanSeries^p)),
    Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [origin_coeff]
  unfold forestCoeff
  ring
theorem unmarked_gap_count (p m : ℕ) : Nat.card (CyclicGaps p m)=(2*m+p).choose m := by
  have algebra :
      PowerSeries.C (p+1 : ℕ)*(originSeries*catalanSeries^p) =
        PowerSeries.C (p+1 : ℕ)*catalanSeries^(p+1) + derivative ℕ (catalanSeries^(p+1))*X := by
    rw [derivative_pow, Nat.add_sub_cancel, pow_succ]
    have cast : PowerSeries.C (p+1 : ℕ) = ((p+1 : ℕ) : ℕ⟦X⟧) := map_natCast _ _
    rw [cast,originSeries]
    push_cast
    ring
  have coeffs := congrArg (coeff (R:=ℕ) m) algebra
  rw [coeff_C_mul,map_add,coeff_C_mul,weighted_coeff,←(cyclic_gaps_series p m).2] at coeffs
  have id := marked_gap_count (p+1) m (by omega)
  rw [(gaps_count _ _).2,forestCoeff] at id
  rw [show 2*m+(p+1)-1=2*m+p by omega] at id
  apply Nat.eq_of_mul_eq_mul_left (show 0<p+1 by omega)
  calc
    _ = (coeff m (catalanSeries^(p+1))) * (m+(p+1)) := by rw [coeffs]; ring
    _ = _ := id
theorem central_gap_faces {n k : ℕ} (hk : k≤n) :
    Nat.card (CyclicGaps k (n-k))=(2*n-k).choose n := by
  rw [unmarked_gap_count,show 2*(n-k)+k=2*n-k by omega]
  exact Nat.choose_symm_of_eq_add (by omega)
theorem ordinary_gap_faces {n k : ℕ} (hk : k<n) :
    Nat.card (Fin (n+1) × CyclicGaps (k+2) (n-k-1))=(n+1)*(2*n-k).choose (n+1) := by
  rw [Nat.card_prod,Nat.card_fin,unmarked_gap_count,show 2*(n-k-1)+(k+2)=2*n-k by omega,
    Nat.choose_symm_of_eq_add (show 2*n-k=(n-k-1)+(n+1) by omega)]
end Polygon

section
namespace Polygon
structure GapPath (p m : ℕ) where
  vertex : ℕ→ℕ
  first : vertex 0=0
  last : ∀ j, p≤j → vertex j=p+m
  inc : ∀ j, j<p → vertex j<vertex (j+1)
  filling : ℕ→Set Chord
  triangulated : ∀ j, j<p → ∃ T : Half (vertex (j+1)-vertex j), T.edges=filling j
  unused : ∀ j, p≤j → filling j=∅
namespace GapPath
theorem ext {p m} {A B : GapPath p m} (pos : A.vertex=B.vertex) (gap : A.filling=B.filling) : A=B := by
  cases A; cases B; congr
theorem spread {p m} (A : GapPath p m) {i j : ℕ} (ij : i≤j) (jp : j≤p) :
    A.vertex i+(j-i)≤A.vertex j := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih => have := A.inc j (by omega); have := ih (by omega); omega
theorem vertex_mono {p m} (A : GapPath p m) {i j : ℕ} (ij : i≤j) : A.vertex i≤A.vertex j := by
  by_cases jp : j≤p
  · have := A.spread ij jp; omega
  · rw [A.last j (by omega)]
    by_cases ip : i≤p
    · have hp := A.spread ip le_rfl
      rw [A.last p le_rfl] at hp
      omega
    · rw [A.last i (by omega)]
private def empty : GapPath 0 0 where
  vertex _ := 0
  first := rfl
  last _ _ := rfl
  inc _ h := (by omega : False).elim
  filling _ := ∅
  triangulated _ h := (by omega : False).elim
  unused _ _ := rfl
def cons {p m : ℕ} (i : Fin (m+1)) (T : Half (i.val+1)) (R : GapPath p (m-i.val)) : GapPath (p+1) m where
  vertex := fun | 0 => 0 | j+1 => i.val+1+R.vertex j
  first := rfl
  last j hj := by cases j with
    | zero => omega
    | succ j => dsimp; rw [R.last j (by omega)]; have := i.isLt; omega
  inc j hj := by cases j with
    | zero => dsimp; omega
    | succ j => dsimp; have := R.inc j (by omega); omega
  filling := fun | 0 => T.edges | j+1 => R.filling j
  triangulated j hj := by cases j with
    | zero =>
      change ∃ K : Half (i.val+1+R.vertex 0-0), K.edges=T.edges
      exact ⟨resize (by rw [R.first]; omega) T,resize_edges _ T⟩
    | succ j =>
      dsimp only
      obtain ⟨F,eq⟩ := R.triangulated j (by omega)
      exact ⟨resize (by omega) F,by simpa only [resize_edges] using eq⟩
  unused j hj := by cases j with
    | zero => omega
    | succ j => exact R.unused _ (by omega)
theorem cons_inj {p m : ℕ} {a b : (i : Fin (m+1)) × (Half (i.val+1) × GapPath p (m-i.val))}
    (same : cons a.1 a.2.1 a.2.2=cons b.1 b.2.1 b.2.2) : a=b := by
  obtain ⟨i,T,R⟩ := a; obtain ⟨k,U,S⟩ := b
  have first := congrArg (fun Z => Z.vertex 1) same
  change i.val+1+R.vertex 0=k.val+1+S.vertex 0 at first
  rw [R.first,S.first] at first
  obtain rfl : i=k := Fin.ext (by omega)
  have base : T=U  := dissection_ext (congrArg (fun Z => Z.filling 0) same)
  have rest : R=S := by
    apply GapPath.ext <;> funext j
    · exact Nat.add_left_cancel (congrArg (fun Z => Z.vertex (j+1)) same)
    · exact congrArg (fun Z => Z.filling (j+1)) same
  subst U; subst S; rfl
theorem exists_cons {p m : ℕ} (A : GapPath (p+1) m) :
    ∃ (i : Fin (m+1)) (T : Half (i.val+1)) (R : GapPath p (m-i.val)), cons i T R=A := by
  have pos := A.inc 0 (by omega)
  rw [A.first] at pos
  change 0 < A.vertex 1 at pos
  have bound := A.spread (i:=1) (j:=p+1) (by omega) le_rfl
  rw [A.last _ le_rfl] at bound
  let i : Fin (m+1) := ⟨A.vertex 1-1,by omega⟩
  have width : i.val+1=A.vertex 1 := by change A.vertex 1-1+1=A.vertex 1; omega
  obtain ⟨F,f⟩ := A.triangulated 0 (by omega)
  let T := resize (show A.vertex 1-A.vertex 0=i.val+1 by rw [A.first,width]; omega) F
  have low (j : ℕ) : A.vertex 1≤A.vertex (j+1) := A.vertex_mono (by omega)
  let R : GapPath p (m-i.val) := {
    vertex := fun j => A.vertex (j+1)-A.vertex 1
    first := Nat.sub_self _
    last := fun j hj => by rw [A.last (j+1) (by omega)]; dsimp [i]; omega
    inc := fun j hj => by have := A.inc (j+1) (by omega); have := low j; omega
    filling := fun j => A.filling (j+1)
    triangulated := fun j hj => by
      obtain ⟨Q,mq⟩ := A.triangulated (j+1) (by omega)
      have := low j; have := low (j+1)
      exact ⟨resize (by omega) Q,by simpa only [resize_edges] using mq⟩
    unused := fun j hj => A.unused (j+1) (by omega) }
  refine ⟨i,T,R,?_⟩
  apply GapPath.ext <;> funext j <;> cases j with
  | zero => first | exact A.first.symm | exact (resize_edges _ F).trans f
  | succ j => first | rfl | change i.val+1+(A.vertex (j+1)-A.vertex 1)=A.vertex (j+1); have := low j; omega
noncomputable def equiv : (p m : ℕ) → Gaps p m ≃ GapPath p m
  | 0,m => by
    cases m with
    | zero =>
      exact ⟨fun _ => empty,fun _ => ⟨rfl⟩,fun _ => rfl,fun X => by
        apply GapPath.ext <;> funext j
        · exact (X.last j (Nat.zero_le _)).symm
        · exact (X.unused j (Nat.zero_le _)).symm⟩
    | succ m =>
      exact ⟨fun a => (by have := a.down; omega : False).elim,fun A => ⟨by have := A.first; have := A.last 0 le_rfl; omega⟩,
        fun a => (by have := a.down; omega : False).elim,fun A => (by have := A.first; have := A.last 0 le_rfl; omega : False).elim⟩
  | p+1,m => by
    let E := Equiv.sigmaCongrRight (fun i : Fin (m+1) => Equiv.prodCongr (Equiv.refl (Half (i.val+1))) (equiv p (m-i.val)))
    apply E.trans
    exact Equiv.ofBijective (fun a => cons a.1 a.2.1 a.2.2)
      ⟨fun _ _ eq => cons_inj eq,fun A => by obtain ⟨i,T,R,eq⟩ := exists_cons A; exact ⟨⟨i,T,R⟩,eq⟩⟩
end GapPath
end Polygon
end

namespace Polygon
def halfTurn (h v : ℕ) := if v < h then v+h else v-h
def orderedChord (x y : ℕ) : Chord := (min x y,max x y)
def shortLength (h : ℕ) (e : Chord) := min (e.2-e.1) (2*h-(e.2-e.1))
def arcStart (h : ℕ) (e : Chord) := if e.2-e.1 ≤ h then e.1 else e.2
private def Noncross (a b x y : ℕ) :=
  y ≤ a ∨ b ≤ x ∨ (a ≤ x ∧ y ≤ b) ∨ (x ≤ a ∧ b ≤ y)
private theorem avoid_ranges {a b x y : ℕ} (_ab : a<b) (_xy : x<y)
    (avoid : ¬Alternates a b x y) : Noncross a b x y := by
  unfold Alternates at avoid
  unfold Noncross
  omega
private theorem cross_ranges {a b x y : ℕ} (xy : x<y) (cross : Alternates a b x y) :
    (a < x ∧ x < b ∧ b < y) ∨ (b < x ∧ x < a ∧ a < y) ∨
    (x < a ∧ a < y ∧ y < b) ∨ (x < b ∧ b < y ∧ y < a) := by
  unfold Alternates at cross
  rcases cross with z|z|z|z|z|z|z|z <;> omega
set_option maxHeartbeats 8000000 in
theorem diameter_obstruction {h a b x y : ℕ} (ab : a < b) (xy : x < y)
    (bh : b < 2*h) (yh : y < 2*h) (_nd : b-a ≠ h)
    (blocks : Alternates (arcStart h (a,b)) (halfTurn h (arcStart h (a,b))) x y)
    (noc : ¬ Alternates a b x y)
    (nom : ¬ Alternates a b (halfTurn h x) (halfTurn h y)) :
    shortLength h (a,b) < shortLength h (x,y) := by
  have ordinary := avoid_ranges ab xy noc
  have block := cross_ranges xy blocks
  clear noc blocks
  have distinct : halfTurn h x ≠ halfTurn h y := by
    unfold halfTurn
    split <;> split <;> omega
  have refl : Noncross a b (min (halfTurn h x) (halfTurn h y)) (max (halfTurn h x) (halfTurn h y)) := by
    rcases lt_or_gt_of_ne distinct with l|g
    · rw [min_eq_left l.le,max_eq_right l.le]
      exact avoid_ranges ab l nom
    · rw [min_eq_right g.le,max_eq_left g.le]
      exact avoid_ranges ab g (fun z => nom (alternates_swap₂ z))
  clear nom distinct
  unfold Noncross at ordinary refl
  dsimp [arcStart] at block
  dsimp [shortLength]
  by_cases e : b-a ≤ h <;> simp only [e,ite_true,ite_false] at block
  all_goals
    unfold halfTurn at block refl
    split at block <;> split at refl <;> try split at refl
    all_goals
      rcases block with z|z|z|z <;> omega
def HalfTurnInvariant {h : ℕ} (T : Triangulation (2*h-1) (fun _ => false)) : Prop :=
  ∀ e ∈ T.edges, orderedChord (halfTurn h e.1) (halfTurn h e.2) ∈ T.edges
theorem longest_edge {h : ℕ} (hh : 0 < h) (T : Triangulation (2*h-1) (fun _ => false)) :
    ∃ e ∈ T.edges, ∀ g ∈ T.edges, shortLength h g ≤ shortLength h e := by
  classical
  let occurs (n : ℕ) := ∃ g ∈ T.edges, shortLength h g = n
  have upper (e : Chord) : shortLength h e ≤ h := by unfold shortLength; omega
  have initial : (0,1) ∈ T.edges := by
    apply T.maximal _ ⟨by decide,by omega⟩
    intro g _ hx
    change Alternates 0 1 g.1 g.2 at hx
    unfold Alternates at hx
    omega
  have hit : occurs (shortLength h (0,1)) := ⟨_,initial,rfl⟩
  obtain ⟨e,he,hl⟩ := Nat.findGreatest_spec (P := occurs) (upper (0,1)) hit
  refine ⟨e,he,?_⟩
  intro g hg
  rw [hl]
  exact Nat.le_findGreatest (P := occurs) (upper g) ⟨g,hg,rfl⟩
theorem diameter_data {h x : ℕ} (hh : 0 < h) (hx : x < 2*h) :
    let d := orderedChord x (halfTurn h x)
    d.1 < h ∧ d.2 = d.1+h ∧ Valid (2*h-1) d := by
  dsimp [Valid,orderedChord,halfTurn]
  split <;> omega
theorem unique_diameter {h : ℕ} (hh : 0 < h) (T : Triangulation (2*h-1) (fun _ => false))
    (hs : HalfTurnInvariant T) : ∃! x, x < h ∧ (x,x+h) ∈ T.edges := by
  obtain ⟨⟨a,b⟩,he,maximal⟩ := longest_edge hh T
  obtain ⟨ab,bound⟩ := T.valid _ he
  change a < b at ab
  change b ≤ 2*h-1 at bound
  have bh : b < 2*h := by omega
  suffices ex : ∃ x, x < h ∧ (x,x+h) ∈ T.edges by
    obtain ⟨x,hx,hxe⟩ := ex
    refine ⟨x,⟨hx,hxe⟩,?_⟩
    rintro y ⟨hy,hye⟩
    by_contra ne
    apply T.compatible _ hxe _ hye
    change Alternates x (x+h) y (y+h)
    unfold Alternates
    omega
  by_cases straight : b-a = h
  · refine ⟨a,by omega,?_⟩
    simpa only [show a+h = b by omega] using he
  let t := arcStart h (a,b)
  let d := orderedChord t (halfTurn h t)
  have ht : t < 2*h := by dsimp [t,arcStart]; split <;> omega
  obtain ⟨hd,hdlen,valid⟩ := diameter_data hh ht
  have inside : d ∈ T.edges := by
    apply T.maximal _ valid
    intro g hg crosses
    obtain ⟨xy,yh⟩ := T.valid _ hg
    have blocks : Alternates t (halfTurn h t) g.1 g.2 := by
      change Alternates (min t (halfTurn h t)) (max t (halfTurn h t)) g.1 g.2 at crosses
      by_cases le : t ≤ halfTurn h t
      · simpa only [min_eq_left le,max_eq_right le] using crosses
      · have ge := le_of_lt (lt_of_not_ge le)
        rw [min_eq_right ge,max_eq_left ge] at crosses
        exact alternates_swap₁ crosses
    have noncross : ¬ Alternates a b g.1 g.2 := T.compatible _ he _ hg
    have noncrossOpp : ¬ Alternates a b (halfTurn h g.1) (halfTurn h g.2) := by
      intro cross
      apply T.compatible _ he _ (hs _ hg)
      change Alternates a b (min (halfTurn h g.1) (halfTurn h g.2))
        (max (halfTurn h g.1) (halfTurn h g.2))
      by_cases le : halfTurn h g.1 ≤ halfTurn h g.2
      · simpa [min_eq_left le,max_eq_right le] using cross
      · have ge := le_of_lt (lt_of_not_ge le)
        simpa [min_eq_right ge,max_eq_left ge] using alternates_swap₂ cross
    have longer := diameter_obstruction ab xy bh (by omega) straight blocks noncross noncrossOpp
    exact (Nat.not_lt_of_ge (maximal g hg)) longer
  refine ⟨d.1,hd,?_⟩
  change d.2 = d.1+h at hdlen
  rw [←hdlen]
  exact inside
end Polygon

namespace Polygon
theorem cyclic_cross {M a b x y : ℕ} (ab : a < b) (xy : x < y) :
    Crosses M (fun _ => false) (a,b) (x,y) ↔
      a < x ∧ x < b ∧ b < y ∨ x < a ∧ a < y ∧ y < b := by
  change Alternates a b x y ↔ _
  unfold Alternates
  omega
theorem half_ext {M} {S T : Half M} (h : S.edges = T.edges) : S = T := by
  cases S; cases T; cases h; rfl
theorem outer_edge {h : ℕ} (hh : 0 < h) (T : Half h) : (0,h) ∈ T.edges := by
  apply T.maximal _ ⟨hh,le_rfl⟩
  rintro ⟨a,b⟩ he
  obtain ⟨ab,bh⟩ := T.valid _ he
  change b ≤ h at bh
  rw [cyclic_cross hh ab]
  omega
def oppHalf (h : ℕ) (e : Chord) : Chord :=
  if e.2 = h then (0,h+e.1) else (h+e.1,h+e.2)
theorem oppHalf_valid {h a b : ℕ} (ab : a<b) (bh : b≤h) :
    Valid (2*h-1) (oppHalf h (a,b)) := by
  dsimp [Valid,oppHalf]
  split <;> dsimp <;> omega
theorem oppHalf_cross {h a b x y : ℕ} (ab : a<b) (bh : b≤h)
    (xy : x<y) (yh : y≤h) :
    Crosses (2*h-1) (fun _ => false) (oppHalf h (a,b)) (oppHalf h (x,y)) ↔
    Crosses h (fun _ => false) (a,b) (x,y) := by
  rw [cyclic_cross ab xy]
  dsimp [oppHalf]
  split <;> split <;> rw [cyclic_cross (by omega) (by omega)] <;> omega
theorem cross_halves {h a b x y : ℕ} (ab : a<b) (bh : b≤h) (xy : x<y) (yh : y≤h) :
    ¬Crosses (2*h-1) (fun _ => false) (a,b) (oppHalf h (x,y)) := by
  dsimp [oppHalf]
  split <;> rw [cyclic_cross ab (by omega)] <;> omega
theorem oppHalf_turn {h a b : ℕ} (ab : a<b) (bh : b≤h) :
    orderedChord (halfTurn h a) (halfTurn h b) = oppHalf h (a,b) := by
  dsimp [orderedChord,halfTurn,oppHalf]
  split_ifs <;> ext <;> dsimp <;> omega
theorem oppHalf_twice {h a b : ℕ} (ab : a<b) (bh : b≤h) :
    orderedChord (halfTurn h (oppHalf h (a,b)).1) (halfTurn h (oppHalf h (a,b)).2) = (a,b) := by
  dsimp [orderedChord,halfTurn,oppHalf]
  split_ifs <;> ext <;> dsimp <;> omega
theorem inside_halves {h a b : ℕ} (hh : 0<h) (ab : a<b) (bh : b<2*h)
    (hc : ¬Crosses (2*h-1) (fun _ => false) (a,b) (0,h)) :
    b ≤ h ∨ ∃ x y, x<y ∧ y≤h ∧ oppHalf h (x,y) = (a,b) := by
  rw [cyclic_cross ab hh] at hc
  by_cases bsmall : b≤h
  · exact Or.inl bsmall
  right
  by_cases zero : a=0
  · exact ⟨b-h,h,by omega,le_rfl,by simp [oppHalf,zero]; omega⟩
  · exact ⟨a-h,b-h,by omega,by omega,by simp [oppHalf, show b-h≠h by omega]; omega⟩
def glueHalf {h : ℕ} (hh : 0<h) (T : Half h) : Half (2*h-1) where
  edges := T.edges ∪ oppHalf h '' T.edges
  valid := by
    rintro ⟨a,b⟩ (he|⟨⟨x,y⟩,hf,he⟩)
    · obtain ⟨ab,bh⟩ := T.valid _ he
      change b≤h at bh
      exact ⟨ab,by change b≤2*h-1; omega⟩
    · rw [←he]
      exact oppHalf_valid (T.valid _ hf).1 (T.valid _ hf).2
  compatible := by
    rintro e (he|⟨⟨a,b⟩,he,rfl⟩) f (hf|⟨⟨x,y⟩,hf,rfl⟩)
    · exact T.compatible _ he _ hf
    · exact cross_halves (T.valid _ he).1 (T.valid _ he).2 (T.valid _ hf).1 (T.valid _ hf).2
    · exact fun bad => cross_halves (T.valid _ hf).1 (T.valid _ hf).2
        (T.valid _ he).1 (T.valid _ he).2 (alternates_comm bad)
    · exact (oppHalf_cross (T.valid _ he).1 (T.valid _ he).2
        (T.valid _ hf).1 (T.valid _ hf).2).not.mpr (T.compatible _ he _ hf)
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bh⟩ ok
    change b ≤ 2*h-1 at bh
    have outer := ok _ (Or.inl (outer_edge hh T))
    rcases inside_halves hh ab (by omega) outer with half|⟨x,y,xy,yh,eq⟩
    · exact Or.inl (T.maximal _ ⟨ab,half⟩ (fun f hf => ok _ (Or.inl hf)))
    · refine Or.inr ⟨(x,y),T.maximal _ ⟨xy,yh⟩ ?_,eq⟩
      rintro ⟨s,t⟩ he cross
      apply ok _ (Or.inr ⟨_,he,rfl⟩)
      rw [←eq]
      exact (oppHalf_cross xy yh (T.valid _ he).1 (T.valid _ he).2).mpr cross
theorem glue_symmetric {h} (hh : 0<h) (T : Half h) : HalfTurnInvariant (glueHalf hh T) := by
  rintro ⟨a,b⟩ (he|⟨⟨x,y⟩,hf,eq⟩)
  · exact Or.inr ⟨_,he,(oppHalf_turn (T.valid _ he).1 (T.valid _ he).2).symm⟩
  · have := oppHalf_twice (T.valid _ hf).1 (T.valid _ hf).2
    rw [eq] at this
    rw [this]
    exact Or.inl hf
theorem mem_glue_lower {h a b : ℕ} (hh : 0<h) (T : Half h) (bh : b≤h) :
    (a,b) ∈ (glueHalf hh T).edges ↔ (a,b) ∈ T.edges := by
  constructor
  · rintro (h|⟨⟨x,y⟩,he,eq⟩)
    · exact h
    have xy := (T.valid _ he).1
    change x<y at xy
    have yh := (T.valid _ he).2
    change y≤h at yh
    dsimp [oppHalf] at eq
    split at eq <;> simp only [Prod.mk.injEq] at eq
    · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=h := by omega
      exact outer_edge hh T
    · omega
  · exact Or.inl
def cutHalf {h} (hh : 0<h) (U : Half (2*h-1)) (d : (0,h) ∈ U.edges) : Half h where
  edges := {e | e∈U.edges ∧ e.2≤h}
  valid _ he := ⟨(U.valid _ he.1).1,he.2⟩
  compatible _ he _ hf := U.compatible _ he.1 _ hf.1
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bh⟩ ok
    change b≤h at bh
    refine ⟨U.maximal _ ⟨ab,by change b≤2*h-1; omega⟩ ?_,bh⟩
    rintro ⟨x,y⟩ hf
    have xy := (U.valid _ hf).1
    have yh := (U.valid _ hf).2
    change y≤2*h-1 at yh
    rcases inside_halves hh xy (by omega) (U.compatible _ hf _ d) with low|⟨s,t,st,th,eq⟩
    · exact ok _ ⟨hf,low⟩
    · rw [←eq]
      exact cross_halves ab bh st th
theorem glue_cut {h} (hh : 0<h) (U : Half (2*h-1)) (d : (0,h) ∈ U.edges)
    (hs : HalfTurnInvariant U) : glueHalf hh (cutHalf hh U d) = U := by
  apply half_ext
  ext ⟨a,b⟩
  constructor
  · rintro (he|⟨⟨x,y⟩,he,eq⟩)
    · exact he.1
    · have v := (cutHalf hh U d).valid _ he
      have z := hs _ he.1
      rwa [oppHalf_turn v.1 v.2,eq] at z
  · intro he
    obtain ⟨ab,bh⟩ := U.valid _ he
    change b≤2*h-1 at bh
    rcases inside_halves hh ab (by omega) (U.compatible _ he _ d) with low|⟨x,y,xy,yh,eq⟩
    · exact Or.inl ⟨he,low⟩
    · have z := hs _ he
      have flip := oppHalf_twice xy yh
      rw [eq] at flip
      rw [flip] at z
      exact Or.inr ⟨(x,y),⟨z,yh⟩,eq⟩
end Polygon

namespace Polygon.Cyclic
def shift (N s x : ℕ) := if x+s < N then x+s else x+s-N
private theorem bound {N s x : ℕ} (hs : s ≤ N) (hx : x < N) : shift N s x < N := by
  unfold shift
  split <;> omega
private theorem unshift {N s x : ℕ} (hs : s ≤ N) (hx : x < N) :
    shift N (N-s) (shift N s x) = x := by unfold shift; split_ifs <;> omega
def chordMap (f : ℕ → ℕ) (e : Chord) := orderedChord (f e.1) (f e.2)
theorem chordMap_order (f : ℕ → ℕ) (x y : ℕ) :
    chordMap f (orderedChord x y) = orderedChord (f x) (f y) := by
  grind [chordMap, orderedChord]
private theorem rotValid {N s a b : ℕ} (hs : s ≤ N) (ab : a<b) (bn : b<N) :
    Valid (N-1) (chordMap (shift N s) (a,b)) := by
  have ha := bound hs (ab.trans bn)
  have hb := bound hs bn
  have ne : shift N s a ≠ shift N s b := by
    intro e
    have v := congrArg (shift N (N-s)) e
    rw [unshift hs (ab.trans bn),unshift hs bn] at v
    omega
  simp only [Valid,chordMap,orderedChord]
  omega
private theorem ordered_cross {M a b c d : ℕ} :
    Crosses M (fun _ => false) (orderedChord a b) (orderedChord c d) ↔ Alternates a b c d := by
  change Alternates (min a b) (max a b) (min c d) (max c d) ↔ _
  rcases le_total a b with h|h <;> rcases le_total c d with f|f <;>
    simp only [min_eq_left h,max_eq_right h,min_eq_right h,max_eq_left h,
      min_eq_left f,max_eq_right f,min_eq_right f,max_eq_left f] <;>
    first | exact ⟨alternates_swap₁,alternates_swap₁⟩ |
      exact ⟨alternates_swap₂,alternates_swap₂⟩ |
      exact ⟨fun h => alternates_swap₁ (alternates_swap₂ h),fun h => alternates_swap₂ (alternates_swap₁ h)⟩
private def around (a b c : ℕ) := a<b ∧ b<c ∨ b<c ∧ c<a ∨ c<a ∧ a<b
private theorem around_shift {N s a b c : ℕ} (_hs : s ≤ N) (ha : a<N) (hb : b<N) (hc : c<N) :
    around (shift N s a) (shift N s b) (shift N s c) ↔ around a b c := by
  dsimp [shift]; split_ifs <;> unfold around <;> omega
private theorem alternates_around (a b c d : ℕ) :
    Alternates a b c d ↔ (around a c b ∧ around b d a ∨ around a d b ∧ around b c a) := by
  unfold Alternates around
  omega
theorem rot_cross {N s a b c d : ℕ} (hs : s ≤ N) (ha : a<N) (hb : b<N) (hc : c<N) (hd : d<N) :
    Crosses (N-1) (fun _ => false) (chordMap (shift N s) (a,b)) (chordMap (shift N s) (c,d)) ↔
    Crosses (N-1) (fun _ => false) (a,b) (c,d) := by
  change Crosses _ _ (orderedChord _ _) (orderedChord _ _) ↔ Alternates a b c d
  rw [ordered_cross,alternates_around,alternates_around,around_shift hs ha hc hb,
    around_shift hs hb hd ha,around_shift hs ha hd hb,around_shift hs hb hc ha]
private theorem chord_back {N s a b : ℕ} (hs : s ≤ N) (ab : a<b) (bn : b<N) :
    chordMap (shift N (N-s)) (chordMap (shift N s) (a,b)) = (a,b) := by
  grind [chordMap, orderedChord, chordMap_order, unshift, ab.le]
theorem rotateChord_back {N s a b : ℕ} (hs : s ≤ N) (ab : a<b) (bn : b<N) :
    chordMap (shift N s) (chordMap (shift N (N-s)) (a,b)) = (a,b) := by
  simpa [show N-(N-s)=s by omega] using chord_back (s:=N-s) (by omega) ab bn
def rotate {N : ℕ} (n : 0<N) (s : ℕ) (hs : s ≤ N) (T : Half (N-1)) : Half (N-1) where
  edges := chordMap (shift N s) '' T.edges
  valid := by
    rintro _ ⟨⟨a,b⟩,he,rfl⟩
    obtain ⟨ab,bn⟩ := T.valid _ he
    change b ≤ N-1 at bn
    exact rotValid hs ab (by omega)
  compatible := by
    rintro _ ⟨⟨a,b⟩,he,rfl⟩ _ ⟨⟨c,d⟩,hf,rfl⟩
    obtain ⟨ab,bn⟩ := T.valid _ he
    obtain ⟨cd,dn⟩ := T.valid _ hf
    change a<b at ab
    change b≤N-1 at bn
    change c<d at cd
    change d≤N-1 at dn
    exact (rot_cross hs (by omega) (by omega) (by omega) (by omega)).not.mpr (T.compatible _ he _ hf)
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bn⟩ safe
    change a<b at ab
    change b≤N-1 at bn
    let e := chordMap (shift N (N-s)) (a,b)
    have back : chordMap (shift N s) e = (a,b) := rotateChord_back hs ab (by omega)
    have ve : Valid (N-1) e := rotValid (by omega) ab (by omega)
    refine ⟨e,T.maximal _ ve ?_,back⟩
    rintro ⟨x,y⟩ hf crossed
    obtain ⟨xy,yn⟩ := T.valid _ hf
    change x<y at xy
    change y≤N-1 at yn
    have e₁ := ve.1
    have e₂ := ve.2
    have rot := (rot_cross hs (a:=e.1) (b:=e.2) (c:=x) (d:=y) (by omega) (by omega) (by omega) (by omega)).mpr crossed
    rw [show (e.1,e.2)=e from rfl,back] at rot
    exact safe _ ⟨(x,y),hf,rfl⟩ rot
theorem inverse {N s : ℕ} (hn : 0<N) (hs : s ≤ N) (T : Half (N-1)) :
    rotate hn (N-s) (by omega) (rotate hn s hs T) = T := by
  apply dissection_ext
  ext ⟨a,b⟩
  constructor
  · rintro ⟨_,⟨⟨x,y⟩,he,rfl⟩,h⟩
    obtain ⟨xy,yn⟩ := T.valid _ he
    change y≤N-1 at yn
    rw [chord_back hs xy (by omega)] at h
    exact h ▸ he
  · intro he
    obtain ⟨ab,bn⟩ := T.valid _ he
    change b≤N-1 at bn
    exact ⟨_,⟨(a,b),he,rfl⟩,chord_back hs ab (by omega)⟩
private theorem commute {h s x : ℕ} (hs : s ≤ 2*h) (hx : x<2*h) :
    halfTurn h (shift (2*h) s x) = shift (2*h) s (halfTurn h x) := by
  unfold halfTurn shift
  split_ifs <;> omega
theorem rotate_symmetric {h s : ℕ} (hh : 0<h) (hs : s ≤ 2*h) (T : Half (2*h-1))
    (sym : HalfTurnInvariant T) : HalfTurnInvariant (rotate (by omega : 0<2*h) s hs T) := by
  rintro _ ⟨⟨a,b⟩,e,rfl⟩
  obtain ⟨ab,bn⟩ := T.valid _ e
  change a<b at ab
  change b≤2*h-1 at bn
  refine ⟨_,sym _ e,?_⟩
  change chordMap _ (orderedChord _ _) = chordMap (halfTurn h) (orderedChord _ _)
  rw [chordMap_order,chordMap_order,commute hs (by omega : a<2*h),commute hs (by omega : b<2*h)]
abbrev CentrallySymmetric (h : ℕ) := {T : Half (2*h-1) // HalfTurnInvariant T}
def build {h : ℕ} (hh : 0<h) (pair : Fin h × Half h) : CentrallySymmetric h :=
  ⟨rotate (by omega : 0<2*h) pair.1 (by have := pair.1.isLt; omega) (glueHalf hh pair.2),
    rotate_symmetric hh _ _ (glue_symmetric hh _)⟩
private theorem built_diameter {h : ℕ} (hh : 0<h) (p : Fin h × Half h) :
    (p.1.val,p.1.val+h) ∈ (build hh p).val.edges := by
  refine ⟨(0,h),Or.inl (outerEdge hh p.2),?_⟩
  have lo := p.1.isLt
  simp [chordMap,orderedChord,shift,show p.1.val<2*h by omega,show p.1.val+h<2*h by omega,
    Nat.add_comm h p.1.val]
theorem build_injective {h : ℕ} (hh : 0<h) : Function.Injective (build hh) := by
  rintro ⟨i,L⟩ ⟨j,R⟩ eq
  obtain ⟨x,_,only⟩ := unique_diameter hh (build hh (j,R)).val (build hh (j,R)).property
  have li := built_diameter hh (i,L)
  rw [eq] at li
  have ne := (only _ ⟨i.isLt,li⟩).trans (only _ ⟨j.isLt,built_diameter hh (j,R)⟩).symm
  obtain rfl : i=j := Fin.ext ne
  have g := congrArg (fun x : CentrallySymmetric h =>
    rotate (by omega : 0<2*h) (2*h-i.val) (by omega) x.val) eq
  simp only [build] at g
  rw [inverse,inverse] at g
  congr 1
  apply dissection_ext
  ext ⟨a,b⟩
  by_cases bound : b ≤ h
  · rw [←mem_glue_lower hh L bound,g,mem_glue_lower hh R bound]
  · exact ⟨fun e => False.elim (bound (L.valid _ e).2),fun e => False.elim (bound (R.valid _ e).2)⟩
theorem build_surjective {h : ℕ} (hh : 0<h) : Function.Surjective (build hh) := by
  rintro ⟨T,sym⟩
  obtain ⟨i,⟨ih,di⟩,_⟩ := unique_diameter hh T sym
  let S := rotate (by omega : 0<2*h) (2*h-i) (by omega) T
  have sS : HalfTurnInvariant S := rotate_symmetric hh _ _ sym
  have d : (0,h) ∈ S.edges := by
    refine ⟨(i,i+h),di,?_⟩
    simp [chordMap,shift,orderedChord,show ¬i+(2*h-i)<2*h by omega,
      show ¬(i+h)+(2*h-i)<2*h by omega,show i+(2*h-i)-2*h=0 by omega,
      show i+h+(2*h-i)-2*h=h by omega]
  refine ⟨(⟨i,ih⟩,cutHalf hh S d),Subtype.ext ?_⟩
  change rotate (by omega : 0<2*h) i (by omega) (glueHalf hh (cutHalf hh S d)) = T
  rw [glue_cut hh S d sS]
  have g := inverse (by omega : 0<2*h) (by omega : 2*h-i ≤ 2*h) T
  simpa [S,show 2*h-(2*h-i)=i by omega] using g
theorem central_count (n : ℕ) : Nat.card (CentrallySymmetric (n+1)) = (2*n).choose n := by
  let f := Equiv.ofBijective (build (by omega : 0<n+1)) ⟨build_injective _,build_surjective _⟩
  rw [←Nat.card_congr f,Nat.card_prod,Nat.card_fin,(half_count n).2,catalan_eq_centralBinom_div,
    Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)]
  rfl
end Polygon.Cyclic

section
namespace Polygon
structure BoundaryHull (p m : ℕ) where
  vertex : ℕ→ℕ
  last : ∀ j, p≤j → vertex j=vertex p
  inc : ∀ j, j<p → vertex j<vertex (j+1)
  bound : vertex p<p+m+1
namespace BoundaryHull
theorem ext {p m} {A B : BoundaryHull p m} (h : A.vertex=B.vertex) : A=B := by
  cases A; cases B; congr
theorem spread {p m} (A : BoundaryHull p m) {i j : ℕ} (ij : i≤j) (jp : j≤p) :
    A.vertex i+(j-i)≤A.vertex j := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih => have := A.inc j (by omega); have := ih (by omega); omega
theorem lower {p m} (A : BoundaryHull p m) (j : ℕ) : A.vertex 0≤A.vertex j := by
  by_cases jp : j≤p
  · have := A.spread (Nat.zero_le j) jp; omega
  · rw [A.last j (by omega)]; have := A.spread (Nat.zero_le p) le_rfl; omega
theorem upper {p m} (A : BoundaryHull p m) (j : ℕ) : A.vertex j≤A.vertex p := by
  by_cases jp : j≤p
  · have := A.spread jp le_rfl; omega
  · rw [A.last j (by omega)]
def width {p m} (A : BoundaryHull p m) (j : ℕ) :=
  if j<p then A.vertex (j+1)-A.vertex j else p+m+1+A.vertex 0-A.vertex p
end BoundaryHull
structure CyclicExterior (p m : ℕ) extends BoundaryHull p m where
  filling : ℕ→Set Chord
  triangulated : ∀ j, j≤p → ∃ T : Half (toBoundaryHull.width j), T.edges=filling j
  unused : ∀ j, p<j → filling j=∅
namespace CyclicExterior
theorem ext {p m} {A B : CyclicExterior p m} (v : A.vertex=B.vertex) (e : A.filling=B.filling) : A=B := by
  cases A; cases B
  simp only [mk.injEq]
  exact ⟨BoundaryHull.ext v,e⟩
noncomputable def gapTriangle {p m} (A : CyclicExterior p m) {j : ℕ} (hj : j≤p) :
    Half (A.toBoundaryHull.width j) := (A.triangulated j hj).choose
@[simp] theorem gap_edges {p m} (A : CyclicExterior p m) {j : ℕ} (hj : j≤p) :
    (A.gapTriangle hj).edges=A.filling j := (A.triangulated j hj).choose_spec
private def place {p m} (i : Fin (m+1)) (off : Fin (i.val+1)) (T : Half (i.val+1))
    (R : GapPath p (m-i.val)) : CyclicExterior p m where
  vertex j := off.val+R.vertex j
  last j hj := by rw [R.last j hj,R.last p le_rfl]
  inc j hj := Nat.add_lt_add_left (R.inc j hj) _
  bound := by rw [R.last p le_rfl]; have := i.isLt; have := off.isLt; omega
  filling j := if j<p then R.filling j else if j=p then T.edges else ∅
  triangulated j hj := by
    dsimp only [BoundaryHull.width]
    by_cases jp : j<p
    · simp only [if_pos jp]
      obtain ⟨F,hF⟩ := R.triangulated j jp
      exact ⟨resize (by rw [if_pos jp]; omega) F,by simpa only [resize_edges] using hF⟩
    · have eq : j=p := by omega
      subst j
      simp only [lt_irrefl,if_false,if_true]
      have := R.last p le_rfl
      have := R.first
      have := i.isLt
      exact ⟨resize (by rw [if_neg (by omega : ¬p<p)]; omega) T,resize_edges _ T⟩
  unused j hj := by simp [show ¬j<p by omega,show j≠p by omega]
private theorem place_inj {p m} {a b : (i : Fin (m+1)) × (Fin (i.val+1) × Half (i.val+1) × GapPath p (m-i.val))}
    (same : place a.1 a.2.1 a.2.2.1 a.2.2.2=place b.1 b.2.1 b.2.2.1 b.2.2.2) : a=b := by
  obtain ⟨i,off,T,R⟩ := a; obtain ⟨k,zero,U,S⟩ := b
  have h₀ := congrArg (fun Z => Z.vertex 0) same
  change off.val+R.vertex 0=zero.val+S.vertex 0 at h₀
  rw [R.first,S.first] at h₀
  have h₁ := congrArg (fun Z => Z.vertex p) same
  change off.val+R.vertex p=zero.val+S.vertex p at h₁
  rw [R.last p le_rfl,S.last p le_rfl] at h₁
  have := i.isLt; have := k.isLt
  obtain rfl : i=k := Fin.ext (by omega)
  obtain rfl : off=zero := Fin.ext (by omega)
  have base : T=U := dissection_ext (by
    have eq := congrArg (fun Z => Z.filling p) same
    simpa only [place,lt_irrefl,if_false,if_true] using eq)
  have rest : R=S := by
    apply GapPath.ext <;> funext j
    · exact Nat.add_left_cancel (congrArg (fun Z => Z.vertex j) same)
    · by_cases jp : j<p
      · simpa only [place,if_pos jp] using congrArg (fun Z => Z.filling j) same
      · rw [R.unused _ (by omega),S.unused _ (by omega)]
  subst U; subst S; rfl
private theorem exists_place {p m} (A : CyclicExterior p m) :
    ∃ (i : Fin (m+1)) (off : Fin (i.val+1)) (T : Half (i.val+1))
      (R : GapPath p (m-i.val)), place i off T R=A := by
  have bound := A.bound
  have span := A.toBoundaryHull.spread (Nat.zero_le p) le_rfl
  let i : Fin (m+1) := ⟨p+m+A.vertex 0-A.vertex p,by omega⟩
  let off : Fin (i.val+1) := ⟨A.vertex 0,by dsimp [i]; omega⟩
  have width : A.toBoundaryHull.width p=i.val+1 := by
    simp only [BoundaryHull.width,lt_irrefl,if_false]; dsimp [i]; omega
  let T := resize width (A.gapTriangle (j:=p) le_rfl)
  let R : GapPath p (m-i.val) := {
    vertex j := A.vertex j-A.vertex 0
    first := Nat.sub_self _
    last := fun j hj => by rw [A.last j hj]; dsimp [i]; omega
    inc := fun j hj => by have := A.inc j hj; have := A.toBoundaryHull.lower j; omega
    filling j := if j<p then A.filling j else ∅
    triangulated := fun j hj => by
      let t := A.gapTriangle hj.le
      have w : A.toBoundaryHull.width j=(A.vertex (j+1)-A.vertex 0)-(A.vertex j-A.vertex 0) := by
        rw [BoundaryHull.width,if_pos hj]; have := A.toBoundaryHull.lower j; have := A.toBoundaryHull.lower (j+1); omega
      exact ⟨resize w t,by simp only [t,resize_edges,gap_edges,if_pos hj]⟩
    unused := fun j hj => if_neg (by omega) }
  refine ⟨i,off,T,R,?_⟩
  apply CyclicExterior.ext <;> funext j
  · change A.vertex 0+(A.vertex j-A.vertex 0)=A.vertex j
    have := A.toBoundaryHull.lower j; omega
  · change (if j<p then if j<p then A.filling j else ∅ else if j=p then T.edges else ∅) = _
    rcases lt_trichotomy j p with jp|rfl|pj
    · simp [jp]
    · simp [T]
    · simp [show ¬j<p by omega,show j≠p by omega,A.unused _ pj]
noncomputable def equiv (p m : ℕ) : CyclicGaps p m ≃ CyclicExterior p m := by
  let E := Equiv.sigmaCongrRight (fun i : Fin (m+1) =>
    Equiv.prodCongr (Equiv.refl (Fin (i.val+1))) (Equiv.prodCongr (Equiv.refl (Half (i.val+1))) (GapPath.equiv p (m-i.val))))
  apply E.trans
  exact Equiv.ofBijective _ ⟨fun _ _ => place_inj,fun A => by
    obtain ⟨i,z,T,R,eq⟩ := exists_place A; exact ⟨⟨i,z,T,R⟩,eq⟩⟩
theorem count (p m : ℕ) : Nat.card (CyclicExterior p m)=(2*m+p).choose m :=
  (Nat.card_congr (equiv p m).symm).trans (unmarked_gap_count p m)
end CyclicExterior
end Polygon
end

namespace TypeB
abbrev Letter (n : ℕ) := {p : ℕ × Bool // p.1 < n}
def step (n i : ℕ) (p : ℕ × Bool) : ℕ × Bool :=
  if i + 1 < n then
    if p.1 = i then (i + 1, p.2) else if p.1 = i + 1 then (i, p.2) else p
  else if p.1 = i then (i, !p.2) else p
private theorem step_bounded {n i : ℕ} (hi : i < n) {p : ℕ × Bool} (hp : p.1 < n) :
    (step n i p).1 < n := by
  unfold step
  split_ifs <;> simp_all
private theorem step_involutive (n i : ℕ) (p : ℕ × Bool) :
    step n i (step n i p) = p := by
  rcases p with ⟨k, b⟩
  by_cases hi : i + 1 < n <;> by_cases hk : k = i <;> by_cases hk' : k = i + 1 <;>
    simp (disch := omega) [step, *]
def generator {n : ℕ} (i : Fin n) : Equiv.Perm (Letter n) where
  toFun p := ⟨step n i p.val, step_bounded i.isLt p.property⟩
  invFun p := ⟨step n i p.val, step_bounded i.isLt p.property⟩
  left_inv p := Subtype.ext (step_involutive n i p.val)
  right_inv p := Subtype.ext (step_involutive n i p.val)
@[simp] theorem generator_val {n : ℕ} (i : Fin n) (x : Letter n) :
    (generator i x).val = step n i x.val := rfl
@[simp] theorem generator_inv {n : ℕ} (i : Fin n) : (generator i)⁻¹ = generator i := rfl
private theorem step_up {n i k : ℕ} {b : Bool} (hi : i + 1 < n) (h : k = i) :
    step n i (k, b) = (i + 1, b) := by simp [step, hi, h]
private theorem step_down {n i k : ℕ} {b : Bool} (hi : i + 1 < n) (h : k = i + 1) :
    step n i (k, b) = (i, b) := by simp [step, hi, h]
private theorem step_fix {n i k : ℕ} {b : Bool} (h : k ≠ i) (h' : k ≠ i + 1) :
    step n i (k, b) = (k, b) := by simp [step, h, h']
private theorem representationStepFlip {n i k : ℕ} {b : Bool} (hi : ¬ i + 1 < n) (h : k = i) :
    step n i (k, b) = (i, !b) := by simp [step, hi, h]
private theorem two_relation {n : ℕ} {i j : Fin n} (h : i.val + 1 < j.val) :
    (generator i * generator j) ^ 2 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (step n j (step n i (step n j (k, b)))) = (k, b)
  have hi := i.isLt
  have hj := j.isLt
  by_cases hlast : j.val + 1 < n <;>
    by_cases hk₁ : k = i.val <;> by_cases hk₂ : k = i.val + 1 <;>
    by_cases hk₃ : k = j.val <;> by_cases hk₄ : k = j.val + 1 <;>
    first | omega | (simp (disch := omega) only
      [step_up, step_down, step_fix, representationStepFlip, Bool.not_not] <;> congr 1 <;> omega)
private theorem three_relation {n : ℕ} {i j : Fin n}
    (hadj : i.val + 1 = j.val) (hj : j.val + 1 < n) :
    (generator i * generator j) ^ 3 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (step n j (step n i (step n j (step n i (step n j (k, b)))))) = (k, b)
  by_cases hk₁ : k = i.val <;> by_cases hk₂ : k = j.val <;> by_cases hk₃ : k = j.val + 1 <;>
    first | omega | (simp (disch := omega) only
      [step_up, step_down, step_fix] <;> congr 1 <;> omega)
private theorem four_relation {n : ℕ} {i j : Fin n}
    (hadj : i.val + 1 = j.val) (hj : j.val + 1 = n) :
    (generator i * generator j) ^ 4 = 1 := by
  apply Equiv.ext
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (step n j (step n i (step n j (step n i (step n j
    (step n i (step n j (k, b)))))))) = (k, b)
  by_cases hk₁ : k = i.val <;> by_cases hk₂ : k = j.val <;>
    first | omega | (simp (disch := omega) only
      [step_up, step_down, step_fix, representationStepFlip, Bool.not_not] <;> congr 1 <;> omega)
private theorem rel_of_lt {n : ℕ} {i j : Fin n} (h : i < j) :
    (generator i * generator j) ^ ((CoxeterMatrix.B n) i j) = 1 := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := h
  change (_ * _) ^ (if i = j then 1 else if
    (i.val = n - 1 ∧ j.val = n - 2 ∨ j.val = n - 1 ∧ i.val = n - 2) then 4
    else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2) = 1
  rw [if_neg h.ne]
  split_ifs with hex hneigh
  · exact four_relation (by omega) (by omega)
  · exact three_relation (by omega) (by omega)
  · exact two_relation (by omega)
theorem generator_relations (n : ℕ) : (CoxeterMatrix.B n).IsLiftable (@generator n) := by
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · exact rel_of_lt h
  · subst j
    rw [(CoxeterMatrix.B n).diagonal, pow_one]
    exact inv_mul_cancel (generator i)
  · rw [(CoxeterMatrix.B n).symmetric]
    have hrev := congrArg Inv.inv (rel_of_lt h)
    simpa only [← inv_pow, mul_inv_rev, generator_inv, inv_one] using hrev
noncomputable def representation (n : ℕ) : (CoxeterMatrix.B n).Group →* Equiv.Perm (Letter n) :=
  (CoxeterMatrix.B n).toCoxeterSystem.lift ⟨generator, generator_relations n⟩
@[simp] theorem representation_simple {n : ℕ} (i : Fin n) :
    representation n ((CoxeterMatrix.B n).toCoxeterSystem.simple i) = generator i :=
  (CoxeterMatrix.B n).toCoxeterSystem.lift_apply_simple _ i
def opposite {n : ℕ} (p : Letter n) : Letter n := ⟨(p.val.1, !p.val.2), p.property⟩
def signedPermutations (n : ℕ) : Subgroup (Equiv.Perm (Letter n)) where
  carrier := {p | ∀ x, p (opposite x) = opposite (p x)}
  one_mem' _ := rfl
  mul_mem' {p q} hp hq x := by
    change p (q (opposite x)) = opposite (p (q x))
    rw [hq, hp]
  inv_mem' {p} hp x := by
    apply p.injective
    rw [hp (p⁻¹ x)]
    simp
private theorem generator_signed {n : ℕ} (i : Fin n) : generator i ∈ signedPermutations n := by
  rintro ⟨⟨k, b⟩, hk⟩
  apply Subtype.ext
  change step n i (k, !b) = ((step n i (k, b)).1, !(step n i (k, b)).2)
  by_cases hi : i.val + 1 < n <;> by_cases h : k = i.val <;> by_cases h' : k = i.val + 1 <;>
    simp [step, *]
theorem representation_signed {n : ℕ} (w : (CoxeterMatrix.B n).Group) :
    representation n w ∈ signedPermutations n := by
  apply (CoxeterMatrix.B n).toCoxeterSystem.simple_induction w
  · intro i
    rw [representation_simple]
    exact generator_signed i
  · simp
  · intro x y hx hy
    rw [map_mul]
    exact (signedPermutations n).mul_mem hx hy
noncomputable def signedRepresentation (n : ℕ) :
    (CoxeterMatrix.B n).Group →* signedPermutations n :=
  (representation n).codRestrict _ representation_signed
@[simp] theorem signedRepresentation_simple {n : ℕ} (i : Fin n) :
    (signedRepresentation n ((CoxeterMatrix.B n).toCoxeterSystem.simple i)).val =
      generator i := representation_simple i
private def letter {n : ℕ} (i : Fin n) (b : Bool) : Letter n := ⟨(i.val, b), i.isLt⟩
private def FixesBelow {n : ℕ} (p : Equiv.Perm (Letter n)) (i : ℕ) : Prop :=
  ∀ x, x.val.1 < i → p x = x
private theorem fixesOne (n i : ℕ) : FixesBelow (1 : Equiv.Perm (Letter n)) i :=
  fun _ _ => rfl
private theorem fixesMul {n i : ℕ} {p q : Equiv.Perm (Letter n)}
    (hp : FixesBelow p i) (hq : FixesBelow q i) : FixesBelow (p * q) i := by
  intro x hx
  rw [Equiv.Perm.mul_apply, hq _ hx, hp _ hx]
private theorem fixesInv {n i : ℕ} {p : Equiv.Perm (Letter n)} (hp : FixesBelow p i) :
    FixesBelow p⁻¹ i := by
  intro x hx
  apply p.injective
  simp [hp _ hx]
private theorem fixesGen {n a : ℕ} {i : Fin n} (h : a ≤ i.val) : FixesBelow (generator i) a := by
  rintro ⟨⟨k,b⟩, hk⟩ ha
  change k < a at ha
  apply Subtype.ext
  change step n i (k,b) = (k,b)
  have h₁ : k ≠ i.val := by omega
  have h₂ : k ≠ i.val + 1 := by omega
  simp [step, h₁, h₂]
private theorem gen_up {n : ℕ} {i j : Fin n} (h : i.val + 1 = j.val) (b : Bool) :
    generator i (letter i b) = letter j b := by
  apply Subtype.ext
  change step n i (i.val, b) = (j.val, b)
  simp [step, h]
private theorem gen_flip {n : ℕ} {i : Fin n} (h : i.val + 1 = n) (b : Bool) :
    generator i (letter i b) = letter i (!b) := by
  apply Subtype.ext
  change step n i (i.val, b) = (i.val, !b)
  simp [step, h]
private theorem walk {n : ℕ} (i j : Fin n) (hij : i ≤ j) :
    ∃ w : (CoxeterMatrix.B n).Group, (∀ b, representation n w (letter i b) = letter j b) ∧
      FixesBelow (representation n w) i.val := by
  by_cases heq : i = j
  · subst j
    exact ⟨1, by simp, by simpa using fixesOne n i.val⟩
  · have h : i.val < j.val := (show i < j from lt_of_le_of_ne hij heq)
    let k : Fin n := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hk : k.val + 1 = j.val := by dsimp [k]; omega
    have hik : i.val ≤ k.val := by omega
    obtain ⟨w, hmove, hfix⟩ := walk i k hik
    refine ⟨(CoxeterMatrix.B n).toCoxeterSystem.simple k * w, ?_, ?_⟩
    · intro b
      rw [map_mul, Equiv.Perm.mul_apply, hmove, representation_simple, gen_up hk]
    · rw [map_mul, representation_simple]
      exact fixesMul (fixesGen hik) hfix
termination_by j.val
decreasing_by omega
private theorem flipAt {n : ℕ} (i : Fin n) :
    ∃ w : (CoxeterMatrix.B n).Group, (∀ b, representation n w (letter i b) = letter i (!b)) ∧
      FixesBelow (representation n w) i.val := by
  let z : Fin n := ⟨n-1, by have := i.isLt; omega⟩
  have hi : i.val ≤ z.val := by dsimp [z]; have := i.isLt; omega
  have hz : z.val + 1 = n := by dsimp [z]; have := i.isLt; omega
  obtain ⟨w, hmove, hfix⟩ := walk i z hi
  refine ⟨w⁻¹ * (CoxeterMatrix.B n).toCoxeterSystem.simple z * w, ?_, ?_⟩
  · intro b
    simp only [map_mul, map_inv, representation_simple, Equiv.Perm.mul_apply, hmove, gen_flip hz]
    rw [← hmove (!b)]
    simp
  · simp only [map_mul, map_inv, representation_simple]
    exact fixesMul (fixesMul (fixesInv hfix) (fixesGen hi)) hfix
private theorem transport {n : ℕ} (i j : Fin n) (h : i ≤ j) (s : Bool) :
    ∃ w : (CoxeterMatrix.B n).Group,
      representation n w (letter i false) = letter j s ∧
      FixesBelow (representation n w) i.val := by
  obtain ⟨w, hw, hfix⟩ := walk i j h
  cases s with
  | false => exact ⟨w, hw false, hfix⟩
  | true =>
    obtain ⟨v, hv, hfix'⟩ := flipAt i
    refine ⟨w * v, ?_, ?_⟩
    · rw [map_mul, Equiv.Perm.mul_apply, hv, hw]
      rfl
    · rw [map_mul]
      exact fixesMul hfix hfix'
private theorem factor {n : ℕ} (a : ℕ) (p : signedPermutations n)
    (hfix : FixesBelow p.val a) : ∃ w, representation n w = p.val := by
  by_cases ha : a < n
  · let i : Fin n := ⟨a, ha⟩
    let x := p.val (letter i false)
    let j : Fin n := ⟨x.val.1, x.property⟩
    have hij : i ≤ j := by
      by_contra! h
      have hx : p.val x = x := hfix x (show j.val < i.val from h)
      have he : x = letter i false := p.val.injective hx
      have : j.val = i.val := congrArg (fun y : Letter n => y.val.1) he
      exact (ne_of_lt (show j.val < i.val from h)) this
    obtain ⟨w, hw, hlow⟩ := transport i j hij x.val.2
    have hmove : representation n w (letter i false) = p.val (letter i false) := hw
    let q : signedPermutations n := (signedRepresentation n w)⁻¹ * p
    have qpos : q.val (letter i false) = letter i false := by
      change (representation n w)⁻¹ (p.val (letter i false)) = letter i false
      rw [← hmove]
      simp
    have qneg : q.val (letter i true) = letter i true := by
      calc
        _ = opposite (q.val (letter i false)) := q.property (letter i false)
        _ = _ := by rw [qpos]; rfl
    have hq : FixesBelow q.val (a + 1) := by
      intro y hy
      by_cases hlo : y.val.1 < a
      · change (representation n w)⁻¹ (p.val y) = y
        rw [hfix y hlo, fixesInv hlow y hlo]
      · obtain ⟨⟨k, b⟩, hk⟩ := y
        change k < a + 1 at hy
        change ¬ k < a at hlo
        have he : k = a := by omega
        subst k
        cases b
        · exact qpos
        · exact qneg
    obtain ⟨v,hv⟩ := factor (a+1) q hq
    refine ⟨w*v, ?_⟩
    rw [map_mul, hv]
    change representation n w * ((representation n w)⁻¹ * p.val) = p.val
    simp
  · refine ⟨1, ?_⟩
    rw [map_one]
    apply Equiv.ext
    intro y
    exact (hfix y (by have := y.property; omega)).symm
termination_by n - a
decreasing_by omega
theorem signedRepresentation_surjective (n : ℕ) :
    Function.Surjective (signedRepresentation n) := by
  intro p
  obtain ⟨w,hw⟩ := factor 0 p (fun y h => by omega)
  exact ⟨w, Subtype.ext hw⟩
def indexGen (n i : ℕ) : (CoxeterMatrix.B n).Group :=
  if h : i < n then (CoxeterMatrix.B n).toCoxeterSystem.simple ⟨i,h⟩ else 1
inductive Built (n a : ℕ) : (CoxeterMatrix.B n).Group → Prop
  | one : Built n a 1
  | cons (i : ℕ) (hlo : a ≤ i) (hi : i < n) {w} (hw : Built n a w) :
      Built n a (indexGen n i * w)
theorem built_fixes {n a : ℕ} {w} (hw : Built n a w) (x : Letter n)
    (hx : x.val.1 < a) : representation n w x = x := by
  induction hw with
  | one => simp
  | cons i hlo hi h ih =>
    rw [map_mul, Equiv.Perm.mul_apply, ih, indexGen, dif_pos hi, representation_simple]
    apply Subtype.ext
    obtain ⟨⟨k,b⟩, hk⟩ := x
    change k < a at hx
    change step n i (k,b) = (k,b)
    have hki : k ≠ i := by omega
    have hkip : k ≠ i+1 := by omega
    simp [step,hki,hkip]
theorem Built.mul {n a : ℕ} {x y : (CoxeterMatrix.B n).Group}
    (hx : Built n a x) (hy : Built n a y) : Built n a (x*y) := by
  induction hx with
  | one => simpa only [one_mul] using hy
  | cons i lo hi h ih => simpa only [mul_assoc] using Built.cons i lo hi ih
theorem built_zero (n : ℕ) (w : (CoxeterMatrix.B n).Group) : Built n 0 w := by
  apply (CoxeterMatrix.B n).toCoxeterSystem.simple_induction_left w Built.one
  intro v i hv
  simpa only [indexGen, dif_pos i.isLt] using Built.cons i.val (Nat.zero_le _) i.isLt hv
theorem built_top {n : ℕ} {w} (hw : Built n n w) : w = 1 := by
  cases hw with
  | one => rfl
  | cons i lo hi h => omega
theorem faithful_of_coset_reduction
    (reduce : ∀ {n a : ℕ}, a < n → ∀ {w}, Built n a w →
      representation n w = 1 → Built n (a+1) w) (n : ℕ) :
    Function.Injective (representation n) := by
  apply (injective_iff_map_eq_one _).2
  intro w hw
  have hlevel (a : ℕ) (ha : a ≤ n) : Built n a w := by
    induction a with
    | zero => exact built_zero n w
    | succ a ih => exact reduce (by omega) (ih (by omega)) hw
  exact built_top (hlevel n le_rfl)
noncomputable def signedEquivOfCosetReduction
    (reduce : ∀ {n a : ℕ}, a < n → ∀ {w}, Built n a w →
      representation n w = 1 → Built n (a+1) w) (n : ℕ) :
    (CoxeterMatrix.B n).Group ≃* signedPermutations n :=
  MulEquiv.ofBijective (signedRepresentation n)
    ⟨fun _ _ h => faithful_of_coset_reduction reduce n (congrArg Subtype.val h),
      signedRepresentation_surjective n⟩
def path (n a : ℕ) : ℕ → (CoxeterMatrix.B n).Group
  | 0 => 1
  | k+1 => if a ≤ k then indexGen n k * path n a k else 1
def endFlip (n a : ℕ) : (CoxeterMatrix.B n).Group :=
  (path n a (n-1))⁻¹ * indexGen n (n-1) * path n a (n-1)
def representative (n a k : ℕ) (b : Bool) : (CoxeterMatrix.B n).Group :=
  path n a k * (if b then endFlip n a else 1)
private def point {n i : ℕ} (hi : i < n) (b : Bool) : Letter n := ⟨(i,b),hi⟩
@[simp] theorem path_self (n a : ℕ) : path n a a = 1 := by
  cases a <;> simp [path]
private theorem path_point {n a k : ℕ} (ha : a < n) (hak : a ≤ k) (hk : k < n) (b : Bool) :
    representation n (path n a k) (point ha b) = point hk b := by
  induction k with
  | zero =>
    have he : a = 0 := by omega
    subst a
    simp
  | succ k ih =>
    by_cases he : a = k+1
    · subst a
      simp
    have hak' : a ≤ k := by omega
    have hk' : k < n := by omega
    rw [path, if_pos hak', map_mul, Equiv.Perm.mul_apply, ih hak' hk',
      indexGen, dif_pos hk', representation_simple]
    apply Subtype.ext
    change step n k (k,b) = (k+1,b)
    simp [step,hk]
private theorem endFlip_point {n a : ℕ} (ha : a < n) (b : Bool) :
    representation n (endFlip n a) (point ha b) = point ha (!b) := by
  have hl : n-1 < n := by omega
  have hal : a ≤ n-1 := by omega
  have final : representation n (indexGen n (n-1)) (point hl b) = point hl (!b) := by
    rw [indexGen, dif_pos hl, representation_simple]
    apply Subtype.ext
    change step n (n-1) (n-1,b) = (n-1,!b)
    simp (disch := omega) [step]
  simp only [endFlip, map_mul, map_inv, Equiv.Perm.mul_apply, path_point ha hal hl b, final]
  rw [← path_point ha hal hl (!b)]
  simp
private theorem representative_point {n a k : ℕ} (ha : a < n) (hak : a ≤ k) (hk : k < n)
    (b : Bool) : representation n (representative n a k b) (point ha false) = point hk b := by
  cases b with
  | false => simpa [representative] using path_point ha hak hk false
  | true =>
    simp only [representative, if_true, map_mul, Equiv.Perm.mul_apply, endFlip_point]
    exact path_point ha hak hk true
theorem coset_reduce_of_decomposition
    (decomposes : ∀ {n a : ℕ}, a < n → ∀ {w}, Built n a w →
      ∃ k b y, a ≤ k ∧ k < n ∧ Built n (a+1) y ∧ w = representative n a k b * y)
    {n a : ℕ} (ha : a < n) {w} (hw : Built n a w) (himage : representation n w = 1) :
    Built n (a+1) w := by
  obtain ⟨k,b,y,hak,hk,hy,hw'⟩ := decomposes ha hw
  have hyfix := built_fixes hy (point ha false) (show a < a+1 by omega)
  have he : point hk b = point ha false := calc
    _ = representation n (representative n a k b) (point ha false) :=
      (representative_point ha hak hk b).symm
    _ = representation n w (point ha false) := by rw [hw',map_mul,Equiv.Perm.mul_apply,hyfix]
    _ = _ := by rw [himage]; rfl
  have hpair : (k,b) = (a,false) := congrArg Subtype.val he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
  have heq : w = y := by simpa [representative] using hw'
  exact heq ▸ hy
private theorem selfGen (n i : ℕ) : (indexGen n (i)) * (indexGen n (i)) = 1 := by
  unfold indexGen
  split
  · exact (CoxeterMatrix.B n).toCoxeterSystem.simple_mul_simple_self _
  · simp
private theorem matrix_entry {n i j : ℕ} (hij : i < j) (hj : j < n) :
    (CoxeterMatrix.B n) ⟨i, by omega⟩ ⟨j,hj⟩ =
    (if i+1 = j then if j+1 = n then 4 else 3 else 2) := by
  change (if (⟨i, by omega⟩ : Fin n) = ⟨j,hj⟩ then 1 else if
    (i = n - 1 ∧ j = n - 2 ∨ j = n - 1 ∧ i = n - 2) then 4
    else if j + 1 = i ∨ i + 1 = j then 3 else 2) = _
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨j,hj⟩ := by intro e; have h : i = j := congrArg Fin.val e; omega
  rw [if_neg hne]
  split_ifs <;> omega
private theorem braidTwo {n i j : ℕ} (hgap : i+1 < j) (hj : j<n) :
    (indexGen n (i)) * (indexGen n (j)) = (indexGen n (j)) * (indexGen n (i)) := by
  have hi : i < n := by omega
  let u : Fin n := ⟨i,hi⟩
  let v : Fin n := ⟨j,hj⟩
  have hM : (CoxeterMatrix.B n) u v = 2 := by
    rw [matrix_entry (by omega)]
    rw [if_neg (by omega)]
  have h := (CoxeterMatrix.B n).toCoxeterSystem.wordProd_braidWord_eq u v
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.B n).symmetric v u, hM] at h
  simpa [indexGen, hi,hj,u,v,CoxeterSystem.alternatingWord,CoxeterSystem.wordProd] using h
private theorem braidThree {n i : ℕ} (h : i+2<n) :
    (indexGen n (i)) * (indexGen n (i+1)) * (indexGen n (i)) = (indexGen n (i+1)) * (indexGen n (i)) * (indexGen n (i+1)) := by
  have hi : i < n := by omega
  have hj : i+1 < n := by omega
  let u : Fin n := ⟨i,hi⟩
  let v : Fin n := ⟨i+1,hj⟩
  have hM : (CoxeterMatrix.B n) u v = 3 := by
    rw [matrix_entry (by omega)]
    simp [show i+1+1 ≠ n by omega]
  have hb := (CoxeterMatrix.B n).toCoxeterSystem.wordProd_braidWord_eq u v
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.B n).symmetric v u, hM] at hb
  simpa [indexGen, hi,hj,u,v,CoxeterSystem.alternatingWord,CoxeterSystem.wordProd,mul_assoc] using hb.symm
private theorem braidFour {n i : ℕ} (h : i+2=n) :
    (indexGen n (i)) * (indexGen n (i+1)) * (indexGen n (i)) * (indexGen n (i+1)) = (indexGen n (i+1)) * (indexGen n (i)) * (indexGen n (i+1)) * (indexGen n (i)) := by
  have hi : i < n := by omega
  have hj : i+1 < n := by omega
  let u : Fin n := ⟨i,hi⟩
  let v : Fin n := ⟨i+1,hj⟩
  have hM : (CoxeterMatrix.B n) u v = 4 := by
    rw [matrix_entry (by omega)]
    simp [show i+1+1 = n by omega]
  have hb := (CoxeterMatrix.B n).toCoxeterSystem.wordProd_braidWord_eq u v
  rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, (CoxeterMatrix.B n).symmetric v u, hM] at hb
  simpa [indexGen, hi,hj,u,v,CoxeterSystem.alternatingWord,CoxeterSystem.wordProd,mul_assoc] using hb
private theorem path_low {n a k : ℕ} (hk : k ≤ a) : path n a k = 1 := by
  cases k with
  | zero => rfl
  | succ k => simp [path, show ¬ a ≤ k by omega]
private theorem path_succ {n a k : ℕ} (hk : a ≤ k) :
    path n a (k+1) = (indexGen n (k)) * path n a k := by simp [path,hk]
private theorem pathCommute {n a i : ℕ} (k : ℕ) (h : k < i) (hi : i<n) :
    (indexGen n (i)) * path n a k = path n a k * (indexGen n (i)) := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    by_cases ha : a ≤ k
    · rw [path_succ ha, ← mul_assoc, ← braidTwo h hi, mul_assoc, ih (by omega), ← mul_assoc]
    · rw [path_low (by omega : k+1 ≤ a), mul_one, one_mul]
private theorem pathSlide {n a i : ℕ} (k : ℕ) (hlo : a ≤ i) (hgap : i+1 < k) (hk : k<n) :
    (indexGen n (i)) * path n a k = path n a k * (indexGen n (i+1)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hadj : k = i+1
    · subst k
      rw [path_succ (by omega : a ≤ i+1), path_succ hlo]
      calc
        _ = ((indexGen n (i)) * (indexGen n (i+1)) * (indexGen n (i))) * path n a i := by simp [mul_assoc]
        _ = _ := by rw [braidThree hk]; simp only [mul_assoc, pathCommute i (by omega : i < i+1) (by omega : i+1<n)]
    · rw [path_succ (by omega : a ≤ k), ← mul_assoc, braidTwo (by omega : i+1 < k) (by omega : k<n),
        mul_assoc, ih (by omega) (by omega), ← mul_assoc]
private theorem invGen (n i : ℕ) : (indexGen n (i))⁻¹ = (indexGen n (i)) :=
  (eq_inv_of_mul_eq_one_right (selfGen n i)).symm
private theorem flipSelf (n a : ℕ) : endFlip n a * endFlip n a = 1 := by
  unfold endFlip
  calc
    _ = (path n a (n-1))⁻¹ * ((indexGen n (n-1)) * (indexGen n (n-1))) * path n a (n-1) := by group
    _ = 1 := by rw [selfGen]; simp
private theorem commute_conjugate {G : Type*} [Group G] {P g t u : G}
    (hm : u * P = P * g) (hc : u * t = t * u) :
    g * (P⁻¹ * t * P) = (P⁻¹ * t * P) * g := by
  apply mul_left_cancel (a := P)
  calc
    _ = (P*g) * P⁻¹ * t * P := by group
    _ = (u*t)*P := by rw [← hm]; group
    _ = t*(P*g) := by rw [hc, ← hm]; group
    _ = _ := by group
private theorem flipCommute {n a i : ℕ} (ha : a < i) (hi : i < n) :
    (indexGen n (i)) * endFlip n a = endFlip n a * (indexGen n (i)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  by_cases htop : j+2 = n
  · have hz : n-1 = j+1 := by omega
    have hs : endFlip n a = (path n a j)⁻¹ * ((indexGen n (j)) * (indexGen n (j+1)) * (indexGen n (j))) * path n a j := by
      simp only [endFlip, hz, path_succ (by omega : a ≤ j), mul_inv_rev, invGen, mul_assoc]
    rw [hs]
    apply commute_conjugate (u := (indexGen n (j+1))) (pathCommute j (by omega) hi)
    simpa only [mul_assoc] using (braidFour htop).symm
  · apply commute_conjugate (u := (indexGen n (j)))
    · exact pathSlide (n-1) (by omega) (by omega) (by omega)
    · exact braidTwo (by omega) (by omega)
private theorem repSlide {n a k i j : ℕ} (b : Bool) (haj : a < j) (hj : j < n)
    (h : (indexGen n (i)) * path n a k = path n a k * (indexGen n (j))) :
    (indexGen n (i)) * representative n a k b = representative n a k b * (indexGen n (j)) := by
  cases b with
  | false => simpa [representative] using h
  | true =>
    simp only [representative, if_true, ← mul_assoc, h]
    rw [mul_assoc, flipCommute haj hj, ← mul_assoc]
private theorem repNext {n a k : ℕ} (b : Bool) (hak : a ≤ k) :
    (indexGen n (k)) * representative n a k b = representative n a (k+1) b := by
  simp only [representative, path_succ hak, mul_assoc]
private theorem repPrev {n a k : ℕ} (b : Bool) (hak : a ≤ k) :
    (indexGen n (k)) * representative n a (k+1) b = representative n a k b := by
  rw [← repNext b hak, ← mul_assoc, selfGen, one_mul]
private theorem repEnd (n a : ℕ) (b : Bool) :
    (indexGen n (n-1)) * representative n a (n-1) b = representative n a (n-1) (!b) := by
  have hc : (indexGen n (n-1)) * path n a (n-1) = path n a (n-1) * endFlip n a := by
    unfold endFlip
    group
  cases b with
  | false => simpa [representative] using hc
  | true =>
    change (indexGen n (n-1)) * (path n a (n-1) * endFlip n a) = path n a (n-1) * 1
    rw [← mul_assoc, hc, mul_assoc, flipSelf]
theorem coset_decompose {n a : ℕ} (ha : a < n) {w} (hw : Built n a w) :
    ∃ k b y, a ≤ k ∧ k < n ∧ Built n (a+1) y ∧ w = representative n a k b * y := by
  induction hw with
  | one => exact ⟨a, false, 1, le_rfl, ha, Built.one, by simp [representative]⟩
  | cons i hlo hi h ih =>
    obtain ⟨k,b,y,hak,hk,hy,rfl⟩ := ih
    rw [← mul_assoc]
    by_cases hlow : i+1 < k
    · refine ⟨k,b,(indexGen n (i+1)) * y,hak,hk,Built.cons _ (by omega) (by omega) hy, ?_⟩
      rw [repSlide b (by omega : a < i+1) (by omega) (pathSlide k hlo hlow hk), mul_assoc]
    by_cases hprev : i+1 = k
    · subst k
      exact ⟨i,b,y,hlo,hi,hy,by rw [repPrev b hlo]⟩
    by_cases heq : i=k
    · subst k
      by_cases hlast : i=n-1
      · subst i
        exact ⟨n-1,!b,y,hlo,hi,hy,by rw [repEnd]⟩
      · exact ⟨i+1,b,y,by omega,by omega,hy,by rw [repNext b hlo]⟩
    · refine ⟨k,b,(indexGen n (i)) * y,hak,hk,Built.cons _ (by omega) hi hy, ?_⟩
      rw [repSlide b (by omega : a < i) hi (pathCommute k (by omega) hi), mul_assoc]
noncomputable def coxeterSignedEquiv (n : ℕ) : (CoxeterMatrix.B n).Group ≃* signedPermutations n :=
  signedEquivOfCosetReduction (coset_reduce_of_decomposition @coset_decompose) n
@[simp] theorem coxeterSignedEquiv_apply {n : ℕ} (w : (CoxeterMatrix.B n).Group) :
    coxeterSignedEquiv n w = signedRepresentation n w := rfl
@[simp] theorem coxeterSignedEquiv_simple {n : ℕ} (i : Fin n) :
    (coxeterSignedEquiv n ((CoxeterMatrix.B n).toCoxeterSystem.simple i)).val =
      generator i := signedRepresentation_simple i
end TypeB

namespace Reading
open Polygon
def active (M : ℕ) (u : ℕ → Bool) (time : ℕ → ℕ) (t x : ℕ) : Prop :=
  x = 0 ∨ x = M ∨ (u x = true ↔ time x ≤ t)
def pathEdge (P : ℕ → Prop) (a b : ℕ) : Prop :=
  P a ∧ P b ∧ ∀ x, a < x → x < b → ¬ P x
def sweepEdges (M : ℕ) (u : ℕ → Bool) (time : ℕ → ℕ) : Set Chord :=
  {e | Valid M e ∧ ∃ t, pathEdge (active M u time t) e.1 e.2}
private theorem change_of_enter {M t s k} {u : ℕ → Bool} {v : ℕ → ℕ}
    (h₁ : ¬active M u v t k) (h₂ : active M u v s k) :
    (u k = true ∧ t < s) ∨ (u k = false ∧ s < t) := by
  unfold active at *
  cases e : u k <;> simp [e] at * <;> omega
private theorem sweep_compatible_ordered {M a b c d : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (he : (a,b) ∈ sweepEdges M u v) (hf : (c,d) ∈ sweepEdges M u v) (h : a ≤ c) :
    ¬Crosses M u (a,b) (c,d) := by
  obtain ⟨⟨hab,hb⟩,t,ha₁,hb₁,em⟩ := he
  obtain ⟨⟨hcd,hd⟩,s,hc₂,hd₂,fm⟩ := hf
  change a < b at hab
  change c < d at hcd
  change b ≤ M at hb
  change d ≤ M at hd
  rcases eq_or_lt_of_le h with rfl | hac
  · simp [Crosses, Alternates]; omega
  rcases lt_trichotomy b c with hbc|rfl|hcb
  · exact (quadrilateral_crossings u ⟨a,b,c,d,hab,hbc,hcd,hd⟩).1
  · simp [Crosses, Alternates]; omega
  rcases lt_trichotomy b d with hbd|rfl|hdb
  · intro cross
    have hsgn := (quadrilateral_crossings u ⟨a,c,b,d,hac,hcb,hbd,hd⟩).2.1.mp cross
    have hC := change_of_enter (em c hac hcb) hc₂
    have hB := change_of_enter (fm b hcb hbd) hb₁
    change u c = u b at hsgn
    grind
  · simp [Crosses, Alternates]; omega
  · intro cross
    have hsgn := (quadrilateral_crossings u ⟨a,c,d,b,hac,hcd,hdb,hb⟩).2.2.mp cross
    have hC := change_of_enter (em c hac (by omega)) hc₂
    have hD := change_of_enter (em d (by omega) hdb) hd₂
    change u c ≠ u d at hsgn
    grind
theorem sweep_compatible {M : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (e : Chord) (he : e ∈ sweepEdges M u v) (f : Chord) (hf : f ∈ sweepEdges M u v) :
    ¬Crosses M u e f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  rcases le_total a c with h|h
  · exact sweep_compatible_ordered he hf h
  · exact fun hc => sweep_compatible_ordered hf he h (alternates_comm hc)
private def side (u : ℕ → Bool) (a b k : ℕ) : Bool :=
  if k < a then !(u a) else if b < k then !(u b) else u k
set_option maxHeartbeats 4000000 in
private theorem crosses_iff_side {M a b c d : ℕ} (u : ℕ → Bool)
    (hab : a < b) (hcd : c < d) (hb : b ≤ M) (hd : d ≤ M)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    Crosses M u (a,b) (c,d) ↔ side u a b c ≠ side u a b d := by
  unfold side
  split_ifs <;> first | omega | skip
  all_goals
    cases ua : u a <;> cases ub : u b <;> cases uc : u c <;> cases ud : u d <;>
      simp (disch := omega) [Crosses, position, Alternates, *] <;> omega
private def eligible (P : ℕ → Prop) (M a b x : ℕ) :=
  P x ∧ x ≤ M ∧ x ≠ a ∧ x ≠ b ∧ (x < a → ¬P a) ∧ (b < x → ¬P b)
private theorem between_eligible {P M a b x y z} (hx : eligible P M a b x)
    (hy : eligible P M a b y) (hz : P z) (h₁ : x < z) (h₂ : z < y) :
    eligible P M a b z := by
  unfold eligible at *
  grind
private theorem side_constant {M a b : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hab : a < b) (hb : b ≤ M) (t : ℕ)
    (hc : ∀ f ∈ sweepEdges M u v, ¬Crosses M u (a,b) f)
    (x y : ℕ) (hx : eligible (active M u v t) M a b x)
    (hy : eligible (active M u v t) M a b y) (hxy : x ≤ y) :
    side u a b x = side u a b y := by
  rcases eq_or_lt_of_le hxy with rfl|hxy
  · rfl
  by_cases hm : ∃ z, x < z ∧ z < y ∧ active M u v t z
  · obtain ⟨z,hxz,hzy,hz⟩ := hm
    have hze := between_eligible hx hy hz hxz hzy
    exact (side_constant hab hb t hc x z hx hze hxz.le).trans
      (side_constant hab hb t hc z y hze hy hzy.le)
  · have hmem : (x,y) ∈ sweepEdges M u v :=
      ⟨⟨hxy,hy.2.1⟩,t,hx.1,hy.1,fun z hz hz' h => hm ⟨z,hz,hz',h⟩⟩
    exact not_ne_iff.mp fun h => hc _ hmem
      ((crosses_iff_side u hab hxy hb hy.2.1 hx.2.2.1 hx.2.2.2.1 hy.2.2.1 hy.2.2.2.1).mpr h)
termination_by y - x
decreasing_by all_goals omega
def starts (M : ℕ) (u : ℕ → Bool) (a b k : ℕ) :=
  ((k = a ∨ k = b) ∧ 0 < k ∧ k < M ∧ u k = true) ∨ (a < k ∧ k < b ∧ u k = false)
def stops (M : ℕ) (u : ℕ → Bool) (a b k : ℕ) :=
  ((k = a ∨ k = b) ∧ 0 < k ∧ k < M ∧ u k = false) ∨ (a < k ∧ k < b ∧ u k = true)
private theorem witness {M a b t k : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hab : a < b) (hb : b ≤ M) (s : Bool)
    (hk : ((k = a ∨ k = b) ∧ 0 < k ∧ k < M ∧ u k = !s ∧ ¬ active M u v t k) ∨
      (a < k ∧ k < b ∧ u k = s ∧ active M u v t k)) :
    ∃ x, eligible (active M u v t) M a b x ∧ side u a b x = s := by
  rcases hk with ⟨rfl|rfl,h₀,hM,hu,hn⟩|⟨hl,hr,hu,hy⟩
  · refine ⟨0,⟨Or.inl rfl,by omega,by omega,by omega,fun _ => hn,by omega⟩,?_⟩
    simp [side,h₀,hu]
  · refine ⟨M,⟨Or.inr (Or.inl rfl),le_rfl,by omega,by omega,by omega,fun _ => hn⟩,?_⟩
    simp [side,hM,show ¬M < a by omega,hu]
  · exact ⟨k,⟨hy,by omega,by omega,by omega,by omega,by omega⟩,
      by simp [side,show ¬k < a by omega,show ¬b < k by omega,hu]⟩
private theorem starts_before_stops {M a b p q : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hab : a < b) (hb : b ≤ M)
    (hinj : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (hc : ∀ f ∈ sweepEdges M u v, ¬Crosses M u (a,b) f)
    (hp : starts M u a b p) (hq : stops M u a b q) : v p < v q := by
  have hp' : 0 < p ∧ p < M := by unfold starts at hp; grind
  have hq' : 0 < q ∧ q < M := by unfold stops at hq; grind
  have hne : v p ≠ v q := by
    intro e
    have ep := hinj p q hp'.1 hp'.2 hq'.1 hq'.2 e
    unfold starts stops at *
    grind
  by_contra! h
  obtain ⟨x,hx,hsx⟩ := witness (v := v) (t := v q) (k := p) hab hb false (by
    rcases hp with ⟨h,h₀,hM,hu⟩|⟨hl,hr,hu⟩
    · exact Or.inl ⟨h,h₀,hM,hu,by simp [active, hu]; omega⟩
    · exact Or.inr ⟨hl,hr,hu,Or.inr (Or.inr (by simp [hu]; omega))⟩)
  obtain ⟨y,hy,hsy⟩ := witness (v := v) (t := v q) (k := q) hab hb true (by
    rcases hq with ⟨h,h₀,hM,hu⟩|⟨hl,hr,hu⟩
    · exact Or.inl ⟨h,h₀,hM,hu,by simp [active, hu]; omega⟩
    · exact Or.inr ⟨hl,hr,hu,Or.inr (Or.inr (by simp [hu]))⟩)
  have he : side u a b x = side u a b y := (le_total x y).elim
    (side_constant hab hb _ hc x y hx hy) (fun hh => (side_constant hab hb _ hc y x hy hx hh).symm)
  simp_all
private theorem edge_of_precedence {M a b : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hpos : ∀ k, 0 < k → k < M → 0 < v k)
    (hab : a < b) (hb : b ≤ M)
    (hpre : ∀ p q, starts M u a b p → stops M u a b q → v p < v q) :
    (a,b) ∈ sweepEdges M u v := by
  classical
  let F := (Finset.range (M+1)).filter (starts M u a b)
  let t := F.sup v
  have hstart {k} (hk : starts M u a b k) : v k ≤ t := by
    apply Finset.le_sup (f := v)
    have hk' : k < M := by unfold starts at hk; grind
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hk⟩
  have hstop {k} (hk : stops M u a b k) : t < v k := by
    have hbound : 0 < k ∧ k < M := by unfold stops at hk; grind
    apply (Finset.sup_lt_iff (hpos _ hbound.1 hbound.2)).mpr
    intro p hp
    exact hpre p k (Finset.mem_filter.mp hp).2 hk
  have ends (k : ℕ) (hk : k = a ∨ k = b) : active M u v t k := by
    by_cases k₀ : k = 0
    · exact Or.inl k₀
    by_cases kM : k = M
    · exact Or.inr (Or.inl kM)
    have h₀ : 0 < k := by omega
    have hM : k < M := by rcases hk with rfl|rfl <;> omega
    apply Or.inr ∘ Or.inr
    cases hu : u k
    · simp [hstop (Or.inl ⟨hk,h₀,hM,hu⟩)]
    · simp [hstart (Or.inl ⟨hk,h₀,hM,hu⟩)]
  refine ⟨⟨hab,hb⟩,t,ends a (Or.inl rfl),ends b (Or.inr rfl),?_⟩
  intro k hl hr
  have h₀ : k ≠ 0 := by omega
  have hM : k ≠ M := by omega
  cases hu : u k
  · simp [active,hu,h₀,hM,hstart (Or.inr ⟨hl,hr,hu⟩)]
  · simp [active,hu,h₀,hM,hstop (Or.inr ⟨hl,hr,hu⟩)]
theorem sweep_maximal {M : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hpos : ∀ k, 0 < k → k < M → 0 < v k)
    (hinj : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (e : Chord) (he : Valid M e) (hc : ∀ f ∈ sweepEdges M u v, ¬Crosses M u e f) :
    e ∈ sweepEdges M u v :=
  edge_of_precedence hpos he.1 he.2 (fun _ _ => starts_before_stops he.1 he.2 hinj hc)
theorem sweepEdges_iff_precedence {M a b : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hpos : ∀ k, 0 < k → k < M → 0 < v k)
    (hinj : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (hab : a < b) (hb : b ≤ M) :
    (a,b) ∈ sweepEdges M u v ↔ ∀ p q, starts M u a b p → stops M u a b q → v p < v q :=
  ⟨fun h _ _ => starts_before_stops hab hb hinj (sweep_compatible _ h),
    edge_of_precedence hpos hab hb⟩
def sweepTriangulation {M : ℕ} (u : ℕ → Bool) (v : ℕ → ℕ)
    (hp : ∀ k, 0 < k → k < M → 0 < v k)
    (hi : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j) :
    Triangulation M u where
  edges := sweepEdges M u v
  valid _ he := he.1
  compatible := sweep_compatible
  maximal := sweep_maximal hp hi
private theorem tri_eq_of_subset {M : ℕ} {u : ℕ → Bool} {T U : Triangulation M u}
    (h : T.edges ⊆ U.edges) : T = U := by
  have hr : U.edges ⊆ T.edges := by
    intro e he
    exact T.maximal e (U.valid e he) (fun f hf => U.compatible e he f (h hf))
  cases T
  cases U
  congr 1
  exact Set.Subset.antisymm h hr
theorem sweep_fiber {M : ℕ} {u : ℕ → Bool} {v : ℕ → ℕ}
    (hp : ∀ k, 0 < k → k < M → 0 < v k)
    (hi : ∀ i j, 0 < i → i < M → 0 < j → j < M → v i = v j → i = j)
    (T : Triangulation M u) :
    T = sweepTriangulation u v hp hi ↔ ∀ e ∈ T.edges, ∀ p q,
      starts M u e.1 e.2 p → stops M u e.1 e.2 q → v p < v q := by
  constructor
  · rintro rfl e he
    exact (sweepEdges_iff_precedence hp hi he.1.1 he.1.2).mp he
  · intro h
    apply tri_eq_of_subset
    intro e he
    exact (sweepEdges_iff_precedence hp hi (T.valid e he).1 (T.valid e he).2).mpr (h e he)
end Reading

namespace Reading
open Polygon TypeB
def letterRank {n : ℕ} (x : Letter n) : ℕ :=
  if x.val.2 then x.val.1+1 else 2*n-x.val.1
theorem letterRank_bounds {n : ℕ} (x : Letter n) :
    0 < letterRank x ∧ letterRank x < 2*n+1 := by
  unfold letterRank
  have h := x.property
  split <;> omega
private theorem opposite_rank {n : ℕ} (x : Letter n) :
    letterRank (opposite x) = 2*n+1 - letterRank x := by
  grind [letterRank, opposite]
def rankLetter {n : ℕ} (k : ℕ) (hk₀ : 0 < k) (hk : k < 2*n+1) : Letter n :=
  if h : k ≤ n then ⟨(k-1,true), by dsimp; omega⟩
  else ⟨(2*n-k,false),by dsimp; omega⟩
@[simp] theorem rank_letterRank {n : ℕ} (k : ℕ) (h₀ : 0 < k) (h : k < 2*n+1) :
    letterRank (rankLetter k h₀ h) = k := by
  unfold rankLetter
  split <;> simp [letterRank] <;> omega
@[simp] theorem letterRank_inverse {n : ℕ} (x : Letter n) :
    rankLetter (letterRank x) (letterRank_bounds x).1 (letterRank_bounds x).2 = x := by
  grind [Subtype.ext, letterRank, rankLetter]
private theorem rank_inj {n : ℕ} : Function.Injective (@letterRank n) := by
  intro x y h
  rw [← letterRank_inverse x, ← letterRank_inverse y]
  congr 1
def sweepTime {n : ℕ} (p : signedPermutations n) (k : ℕ) : ℕ :=
  if h : 0 < k ∧ k < 2*n+1 then letterRank (p.val.symm (rankLetter k h.1 h.2)) else 0
theorem sweepTime_bounds {n : ℕ} (p : signedPermutations n) (k : ℕ)
    (hl : 0 < k) (hh : k < 2*n+1) : 0 < sweepTime p k ∧ sweepTime p k < 2*n+1 := by
  rw [sweepTime,dif_pos ⟨hl,hh⟩]
  exact letterRank_bounds _
theorem sweepTime_inj {n : ℕ} (p : signedPermutations n) {i j : ℕ}
    (hi : 0 < i ∧ i < 2*n+1) (hj : 0 < j ∧ j < 2*n+1)
    (h : sweepTime p i = sweepTime p j) : i = j := by
  simp only [sweepTime, dif_pos hi, dif_pos hj] at h
  simpa only [rank_letterRank] using congrArg letterRank (p.val.symm.injective (rank_inj h))
theorem sweepTime_opposite {n : ℕ} (p : signedPermutations n) {i : ℕ}
    (hi : 0 < i ∧ i < 2*n+1) : sweepTime p (2*n+1-i) = 2*n+1-sweepTime p i := by
  have hj : 0 < 2*n+1-i ∧ 2*n+1-i < 2*n+1 := by omega
  have he : rankLetter (2*n+1-i) hj.1 hj.2 = opposite (rankLetter i hi.1 hi.2) := by
    apply rank_inj
    rw [rank_letterRank, opposite_rank, rank_letterRank]
  have hcomm := (p⁻¹ : signedPermutations n).property (rankLetter i hi.1 hi.2)
  simp only [sweepTime, dif_pos hi, dif_pos hj, he]
  change letterRank (((p⁻¹ : signedPermutations n).val) (opposite _)) = _
  rw [hcomm,opposite_rank]; rfl
def negUpper {n : ℕ} (ω : List (Fin n)) (k : ℕ) : Bool :=
  decide (1 < k ∧ (ω.map Fin.val).idxOf (k-1) < (ω.map Fin.val).idxOf (k-2))
def upper {n : ℕ} (ω : List (Fin n)) (k : ℕ) : Bool :=
  if k = 0 ∨ 2*n+1 ≤ k then false
  else if k ≤ n then negUpper ω k else !(negUpper ω (2*n+1-k))
theorem upper_opposite {n : ℕ} (ω : List (Fin n)) {i : ℕ}
    (hi : 0 < i ∧ i < 2*n+1) : upper ω (2*n+1-i) = !(upper ω i) := by
  grind [upper]
def eta {n : ℕ} (ω : List (Fin n)) (p : signedPermutations n) : Triangulation (2*n+1) (upper ω) :=
  sweepTriangulation (upper ω) (sweepTime p)
    (fun k h₁ h₂ => (sweepTime_bounds p k h₁ h₂).1)
    (fun _ _ h₁ h₂ h₃ h₄ => sweepTime_inj p ⟨h₁,h₂⟩ ⟨h₃,h₄⟩)
@[simp] theorem sweepTime_at_letter {n : ℕ} (p : signedPermutations n) (x : Letter n) :
    sweepTime p (letterRank x) = letterRank (p.val.symm x) := by
  rw [sweepTime,dif_pos (letterRank_bounds x),letterRank_inverse]
theorem eta_fiber {n : ℕ} (ω : List (Fin n)) (p : signedPermutations n)
    (T : Triangulation (2*n+1) (upper ω)) :
    T = eta ω p ↔ ∀ e ∈ T.edges, ∀ i j, starts (2*n+1) (upper ω) e.1 e.2 i →
      stops (2*n+1) (upper ω) e.1 e.2 j → sweepTime p i < sweepTime p j :=
  sweep_fiber (fun k h₁ h₂ => (sweepTime_bounds p k h₁ h₂).1)
    (fun _ _ h₁ h₂ h₃ h₄ => sweepTime_inj p ⟨h₁,h₂⟩ ⟨h₃,h₄⟩) T
private theorem active_opposite {n : ℕ} (ω : List (Fin n)) (p : signedPermutations n)
    (t k : ℕ) (hk : k ≤ 2*n+1) :
    active (2*n+1) (upper ω) (sweepTime p) t k ↔
      active (2*n+1) (upper ω) (sweepTime p) (2*n-t) (2*n+1-k) := by
  rcases Nat.eq_zero_or_pos k with rfl|h₀
  · simp [active]
  rcases eq_or_lt_of_le hk with rfl|hh
  · simp [active]
  have hj : 0 < 2*n+1-k ∧ 2*n+1-k < 2*n+1 := by omega
  have htime := sweepTime_bounds p k h₀ hh
  simp only [active,sweepTime_opposite p ⟨h₀,hh⟩,upper_opposite ω ⟨h₀,hh⟩]
  cases upper ω k <;> simp <;> omega
theorem eta_centrally_symmetric {n : ℕ} (ω : List (Fin n)) (p : signedPermutations n)
    {a b : ℕ} (he : (a,b) ∈ (eta ω p).edges) :
    (2*n+1-b, 2*n+1-a) ∈ (eta ω p).edges := by
  obtain ⟨⟨hab,hb⟩,t,hA,hB,hm⟩ := he
  change a < b at hab
  change b ≤ 2*n+1 at hb
  refine ⟨⟨by dsimp; omega,by dsimp; omega⟩,2*n-t,
    (active_opposite ω p t b hb).mp hB,(active_opposite ω p t a (by omega)).mp hA,?_⟩
  intro k hl hr hx
  have hkl : a < 2*n+1-k := by omega
  have hkr : 2*n+1-k < b := by omega
  apply hm (2*n+1-k) hkl hkr
  apply (active_opposite ω p t (2*n+1-k) (by omega)).mpr
  rwa [show 2*n+1-(2*n+1-k)=k by omega]
end Reading

namespace Reading
open Polygon TypeB
def Avoids (M : ℕ) (u : ℕ → Bool) (v : ℕ → ℕ) : Prop :=
  ∀ a k b, 0 < a → a < k → k < b → b < M → v b < v a →
    (u k = true → v b < v k) ∧ (u k = false → v k < v a)
private theorem bracket {M a b : ℕ} (P : ℕ → Prop) (h₀ : P 0) (hM : P M)
    (hb : b ≤ M) :
    ∃ l r, l ≤ a ∧ b ≤ r ∧ r ≤ M ∧ P l ∧ P r ∧
      (∀ x, l < x → x ≤ a → ¬P x) ∧ (∀ x, b ≤ x → x < r → ¬P x) := by
  classical
  let L := (Finset.range (a+1)).filter P
  let R := (Finset.Icc b M).filter P
  have hl : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h₀⟩⟩
  have hr : R.Nonempty := ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb,le_rfl⟩,hM⟩⟩
  have h₁ := Finset.mem_filter.mp (L.max'_mem hl)
  have h₂ := Finset.mem_filter.mp (R.min'_mem hr)
  refine ⟨L.max' hl,R.min' hr,Nat.le_of_lt_succ (Finset.mem_range.mp h₁.1),
    (Finset.mem_Icc.mp h₂.1).1,(Finset.mem_Icc.mp h₂.1).2,h₁.2,h₂.2,?_,?_⟩
  · intro x hx ha hp
    exact Nat.not_le_of_gt hx (Finset.le_max' L x
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩))
  · intro x hx hr' hp
    exact Nat.not_le_of_gt hr' (Finset.min'_le R x
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx,by have := (Finset.mem_Icc.mp h₂.1).2; omega⟩,hp⟩))
theorem avoiding_forces {M : ℕ} {u : ℕ → Bool} {v w : ℕ → ℕ}
    (av : Avoids M u v)
    (hw : ∀ e ∈ sweepEdges M u v, ∀ p q, starts M u e.1 e.2 p → stops M u e.1 e.2 q → w p < w q)
    (a b : ℕ) (h₀ : 0 < a) (hab : a < b) (hb : b < M) (hinv : v b < v a) :
    w b < w a := by
  by_cases between : ∃ k, a < k ∧ k < b ∧ v b < v k ∧ v k < v a
  · obtain ⟨k,ha,hb',h₁,h₂⟩ := between
    exact (avoiding_forces av hw k b (by omega) hb' hb h₁).trans
      (avoiding_forces av hw a k h₀ ha (by omega) h₂)
  let P := active M u v (v b)
  obtain ⟨l,r,hl,hr,hrM,hPl,hPr,hlFree,hrFree⟩ :=
    bracket (a := a) (b := b) P (Or.inl rfl) (Or.inr (Or.inl rfl)) hb.le
  have free : ∀ x, a < x → x < b → ¬ P x := by
    intro x hax hxb hP
    have h := av a x b h₀ hax hxb hb hinv
    change active M u v (v b) x at hP
    rcases hP with rfl|rfl|hP
    · omega
    · omega
    cases hu : u x with
    | true => exact (Nat.not_le_of_gt (h.1 hu)) (hP.mp hu)
    | false =>
      have : v b < v x := by simp [hu] at hP; omega
      exact between ⟨x,hax,hxb,this,h.2 hu⟩
  have hedge : (l,r) ∈ sweepEdges M u v := by
    refine ⟨⟨by dsimp; omega,hrM⟩,v b,hPl,hPr,?_⟩
    intro x hlx hxr
    rcases le_or_gt x a with hx|hx
    · exact hlFree x hlx hx
    rcases le_or_gt b x with hx'|hx'
    · exact hrFree x hx' hxr
    · exact free x hx hx'
  apply hw (l,r) hedge b a
  · cases hu : u b with
    | false =>
      have hPb : ¬ P b := by simp [P,active,hu]; omega
      have hbr : b < r := lt_of_le_of_ne hr (fun h => hPb (h.symm ▸ hPr))
      exact Or.inr ⟨by dsimp; omega,hbr,hu⟩
    | true =>
      have hPb : P b := Or.inr (Or.inr (by simp [hu]))
      have hbr : b = r := by by_contra h; exact hrFree b le_rfl (by omega) hPb
      exact Or.inl ⟨Or.inr hbr,by omega,hb,hu⟩
  · cases hu : u a with
    | false =>
      have hPa : P a := Or.inr (Or.inr (by simp [hu,hinv]))
      have hal : a = l := by by_contra h; exact hlFree a (by omega) le_rfl hPa
      exact Or.inl ⟨Or.inl hal,h₀,by omega,hu⟩
    | true =>
      have hPa : ¬ P a := by simp [P,active,hu]; omega
      have hla : l < a := lt_of_le_of_ne hl (fun h => hPa (h ▸ hPl))
      exact Or.inr ⟨hla,by dsimp; omega,hu⟩
termination_by b-a
decreasing_by all_goals omega
end Reading

namespace Reading
open Polygon
def belowCut (u : ℕ → Bool) (e : Chord) (k : ℕ) : Bool :=
  if k ≤ e.1 then u e.1 else if e.2 ≤ k then u e.2 else !(u k)
theorem cut_starts {M : ℕ} {u : ℕ → Bool} {a b k : ℕ} (hab : a < b)
    (h : starts M u a b k) : belowCut u (a,b) k = true := by
  unfold belowCut
  rcases h with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩ <;> dsimp only <;> split_ifs <;> grind
theorem cut_stops {M : ℕ} {u : ℕ → Bool} {a b k : ℕ} (hab : a < b)
    (h : stops M u a b k) : belowCut u (a,b) k = false := by
  unfold belowCut
  rcases h with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩ <;> dsimp only <;> split_ifs <;> grind
set_option maxHeartbeats 8000000 in
theorem cut_mono {M a b l r p q : ℕ} {u : ℕ → Bool}
    (hab : a < b) (hb : b ≤ M) (hlr : l < r) (hr : r ≤ M)
    (hcomp : ¬ Crosses M u (a,b) (l,r))
    (hp : starts M u a b p) (hq : stops M u a b q)
    (h : belowCut u (l,r) p = false) : belowCut u (l,r) q = false := by
  by_contra! hh
  unfold belowCut at h hh
  simp only [Bool.not_eq_false] at hh
  simp only [Crosses, position, Alternates] at hcomp
  rcases hp with ⟨rfl|rfl,h₀,hM,hu₁⟩|⟨hl,hr',hu₁⟩ <;>
    rcases hq with ⟨rfl|rfl,h₁,hN,hu₂⟩|⟨hl',hr'',hu₂⟩ <;>
    split_ifs at h hh <;> simp_all only [Bool.not_false,
      Bool.not_true, Bool.false_eq_true, Bool.true_eq_false] <;>
    grind (splits := 16)
def Needs {M u} (T : Triangulation M u) (p q : ℕ) : Prop :=
  ∃ e ∈ T.edges, starts M u e.1 e.2 p ∧ stops M u e.1 e.2 q
def Forced {M u} (T : Triangulation M u) : ℕ → ℕ → Prop := Relation.TransGen (Needs T)
private def afterCuts {M u} (T : Triangulation M u) (k : ℕ) : Set Chord :=
  {e | e ∈ T.edges ∧ belowCut u e k = false}
private theorem needs_increases {M u} {T : Triangulation M u} {p q : ℕ} (h : Needs T p q) :
    afterCuts T p ⊂ afterCuts T q := by
  obtain ⟨⟨a,b⟩,he,hp,hq⟩ := h
  have hevalid := T.valid _ he
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · rintro ⟨l,r⟩ ⟨hf,hcut⟩
    have hfvalid := T.valid _ hf
    exact ⟨hf, cut_mono hevalid.1 hevalid.2 hfvalid.1 hfvalid.2 (T.compatible _ he _ hf) hp hq hcut⟩
  · intro heq
    have hm : (a,b) ∈ afterCuts T q := ⟨he,cut_stops hevalid.1 hq⟩
    rw [← heq] at hm
    have hn := hm.2
    rw [cut_starts hevalid.1 hp] at hn
    contradiction
theorem forced_irrefl {M u} (T : Triangulation M u) : ∀ x, ¬ Forced T x x := by
  have all {x y} (h : Forced T x y) : afterCuts T x ⊂ afterCuts T y := by
    induction h with
    | single e => exact needs_increases e
    | tail _ e ih => exact lt_trans ih (needs_increases e)
  exact fun x h => (lt_irrefl (afterCuts T x)) (all h)
theorem needs_split {M u} {T : Triangulation M u} {x y k : ℕ} (h : Needs T x y)
    (h₁ : y < k) (h₂ : k < x) :
    (u k = true → Needs T x k) ∧ (u k = false → Needs T k y) := by
  obtain ⟨⟨a,b⟩,he,hp,hq⟩ := h
  have hab : a < b := (T.valid _ he).1
  have ha : a < k := by unfold stops at hq; dsimp at hq; grind
  have hb : k < b := by unfold starts at hp; dsimp at hp; grind
  exact ⟨fun hk => ⟨_,he,hp,Or.inr ⟨ha,hb,hk⟩⟩,fun hk => ⟨_,he,Or.inr ⟨ha,hb,hk⟩,hq⟩⟩
theorem forced_split {M u} {T : Triangulation M u} {x y k : ℕ} (h : Forced T x y)
    (h₁ : y < k) (h₂ : k < x) :
    (u k = true → Forced T x k) ∧ (u k = false → Forced T k y) := by
  induction h with
  | single e =>
    exact ⟨fun h => .single ((needs_split e h₁ h₂).1 h),fun h => .single ((needs_split e h₁ h₂).2 h)⟩
  | @tail m y hprev e ih =>
    rcases lt_trichotomy m k with hm|rfl|hm
    · obtain ⟨hA,hB⟩ := ih hm
      exact ⟨hA,fun h => .tail (hB h) e⟩
    · exact ⟨fun _ => hprev,fun _ => .single e⟩
    · obtain ⟨hA,hB⟩ := needs_split e h₁ hm
      exact ⟨fun h => .tail hprev (hA h),fun h => .single (hB h)⟩
def canonical {M u} (T : Triangulation M u) (x y : ℕ) : Prop :=
  Forced T x y ∨ (x < y ∧ ¬Forced T y x)
theorem canonical_irrefl {M u} (T : Triangulation M u) (x) : ¬canonical T x x := by
  simp [canonical,forced_irrefl]
theorem canonical_total {M u} (T : Triangulation M u) {x y : ℕ} (h : x ≠ y) :
    canonical T x y ∨ canonical T y x := by
  unfold canonical
  rcases lt_or_gt_of_ne h with h|h <;> tauto
theorem canonical_trans {M u} {T : Triangulation M u} {x y z : ℕ}
    (h : canonical T x y) (g : canonical T y z) : canonical T x z := by
  have split {a b k : ℕ} (h : Forced T a b) (hk : b < k) (hk' : k < a) :
      Forced T a k ∨ Forced T k b := by
    have sp := forced_split h hk hk'
    cases hu : u k
    · exact Or.inr (sp.2 hu)
    · exact Or.inl (sp.1 hu)
  have tr {a b c : ℕ} : Forced T a b → Forced T b c → Forced T a c := Relation.TransGen.trans
  unfold canonical at *
  by_contra! hbad
  rcases lt_trichotomy x y with xy|xy|yx <;> rcases lt_trichotomy y z with yz|yz|zy <;>
    rcases lt_trichotomy x z with xz|xz|zx <;> grind [forced_irrefl]
open scoped Classical in
noncomputable def predecessors {M u} (T : Triangulation M u) (k : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 M).filter fun i => canonical T i k
noncomputable def canonicalTime {M u} (T : Triangulation M u) (k : ℕ) : ℕ :=
  (predecessors T k).card+1
private theorem canonicalTime_pos {M u} (T : Triangulation M u) (k : ℕ) : 0 < canonicalTime T k :=
  Nat.zero_lt_succ _
theorem canonicalTime_lt {M u} (T : Triangulation M u) {x y : ℕ} (hx : 0 < x ∧ x < M)
    (h : canonical T x y) : canonicalTime T x < canonicalTime T y := by
  classical
  apply Nat.succ_lt_succ
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro i hi
    obtain ⟨hb,hf⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hb,canonical_trans hf h⟩
  · intro heq
    have hm : x ∈ predecessors T y := Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hx,h⟩
    rw [← heq] at hm
    exact canonical_irrefl T x (Finset.mem_filter.mp hm).2
theorem canonicalTime_lt_iff {M u} (T : Triangulation M u) {x y : ℕ}
    (hx : 0 < x ∧ x < M) (hy : 0 < y ∧ y < M) :
    canonicalTime T x < canonicalTime T y ↔ canonical T x y := by
  refine ⟨fun hl => ?_,canonicalTime_lt T hx⟩
  have hne : x ≠ y := by rintro rfl; omega
  exact (canonical_total T hne).resolve_right (fun h => (Nat.not_le_of_gt hl) (canonicalTime_lt T hy h).le)
theorem canonicalTime_inj {M u} (T : Triangulation M u) {x y : ℕ}
    (hx : 0 < x ∧ x < M) (hy : 0 < y ∧ y < M)
    (h : canonicalTime T x = canonicalTime T y) : x = y := by
  by_contra ne
  rcases canonical_total T ne with hl|hl
  · exact (canonicalTime_lt T hx hl).ne h
  · exact (canonicalTime_lt T hy hl).ne h.symm
theorem canonicalTime_bounds {M u} (T : Triangulation M u) {x : ℕ} (hx : 0 < x ∧ x < M) :
    0 < canonicalTime T x ∧ canonicalTime T x < M := by
  classical
  refine ⟨canonicalTime_pos _ _,?_⟩
  have hsub : predecessors T x ⊂ Finset.Ioo 0 M := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset ..,?_⟩
    intro h
    have hm : x ∈ Finset.Ioo 0 M := Finset.mem_Ioo.mpr hx
    rw [← h] at hm
    exact canonical_irrefl T x (Finset.mem_filter.mp hm).2
  have hc := Finset.card_lt_card hsub
  rw [Nat.card_Ioo] at hc
  unfold canonicalTime
  omega
theorem canonicalTime_avoids {M u} (T : Triangulation M u) : Avoids M u (canonicalTime T) := by
  intro a k b h₀ ha hb hM hba
  have h := (canonicalTime_lt_iff T (by omega : 0 < b ∧ b < M) (by omega : 0 < a ∧ a < M)).mp hba
  have hf : Forced T b a := h.resolve_right (by omega)
  obtain ⟨h₁,h₂⟩ := forced_split hf ha hb
  exact ⟨fun h => canonicalTime_lt T (by omega) (Or.inl (h₁ h)),
    fun h => canonicalTime_lt T (by omega) (Or.inl (h₂ h))⟩
theorem canonicalTime_sweeps {M u} (T : Triangulation M u) :
    T = sweepTriangulation u (canonicalTime T) (fun k _ _ => canonicalTime_pos T k)
      (fun _ _ h₁ h₂ h₃ h₄ => canonicalTime_inj T ⟨h₁,h₂⟩ ⟨h₃,h₄⟩) := by
  apply (sweep_fiber ..).mpr
  intro e he i j hi hj
  have hv := T.valid e he
  have hbound : 0 < i ∧ i < M := by unfold starts at hi; unfold Valid at hv; grind
  exact canonicalTime_lt T hbound (Or.inl (.single ⟨e,he,hi,hj⟩))
end Reading

namespace TypeB
abbrev Rnk (n : ℕ) := Fin (2*n)
abbrev Grp (n : ℕ) := (CoxeterMatrix.B n).Group
abbrev csB (n : ℕ) := (CoxeterMatrix.B n).toCoxeterSystem
def rankEquiv (n : ℕ) : Letter n ≃ Rnk n where
  toFun x := ⟨if x.val.2 then x.val.1 else 2*n-1-x.val.1, by have := x.property; split <;> omega⟩
  invFun x := ⟨if x.val < n then (x.val,true) else (2*n-1-x.val,false), by
    have := x.isLt; split <;> simp <;> omega⟩
  left_inv := by
    grind
  right_inv := by
    grind
def oppositeRank {n : ℕ} (x : Rnk n) : Rnk n := ⟨2*n-1-x.val, by have := x.isLt; omega⟩
@[simp] theorem oppositeRank_opposite {n : ℕ} (x : Rnk n) :
    oppositeRank (oppositeRank x) = x := by apply Fin.ext; dsimp [oppositeRank]; omega
@[simp] theorem oppositeRank_lt {n : ℕ} (x y : Rnk n) :
    oppositeRank x < oppositeRank y ↔ y < x := by
  change 2*n-1-x.val < 2*n-1-y.val ↔ y.val < x.val
  have := x.isLt; have := y.isLt; omega
theorem rank_opposite {n : ℕ} (x : Letter n) :
    rankEquiv n (opposite x) = oppositeRank (rankEquiv n x) := by
  obtain ⟨⟨k,b⟩,hk⟩ := x
  apply Fin.ext
  cases b <;> simp [rankEquiv,oppositeRank,opposite] <;> omega
noncomputable def rankPerm (n : ℕ) : Grp n →* Equiv.Perm (Rnk n) :=
  (Equiv.permCongrHom (rankEquiv n)).toMonoidHom.comp (representation n)
theorem rankPerm_rank {n : ℕ} (w : Grp n) (x : Letter n) :
    rankPerm n w (rankEquiv n x) = rankEquiv n (representation n w x) := by
  simp [rankPerm, Equiv.permCongrHom]
@[simp] theorem rankPerm_opposite {n : ℕ} (w : Grp n) (x : Rnk n) :
    rankPerm n w (oppositeRank x) = oppositeRank (rankPerm n w x) := by
  obtain ⟨x,rfl⟩ := (rankEquiv n).surjective x
  rw [←rank_opposite,rankPerm_rank,rankPerm_rank,representation_signed w x,rank_opposite]
theorem rankPerm_injective (n : ℕ) : Function.Injective (rankPerm n) := by
  intro x y h
  apply (coxeterSignedEquiv n).injective
  apply Subtype.ext
  apply (Equiv.permCongrHom (rankEquiv n)).injective
  exact h
def loRank {n : ℕ} (i : Fin n) : Rnk n := ⟨i.val,by omega⟩
def hiRank {n : ℕ} (i : Fin n) : Rnk n := ⟨i.val+1,by omega⟩
theorem simple_rank_val {n : ℕ} (i : Fin n) (x : Rnk n) :
    (rankPerm n ((csB n).simple i) x).val =
      if x.val = i.val ∨ x.val = 2*n-2-i.val then x.val+1
      else if x.val = i.val+1 ∨ x.val = 2*n-1-i.val then x.val-1 else x.val := by
  obtain ⟨⟨⟨k,b⟩,hk⟩,rfl⟩ := (rankEquiv n).surjective x
  rw [rankPerm_rank, representation_simple]
  have hi := i.isLt
  cases b <;> simp only [rankEquiv, Equiv.coe_fn_mk, generator_val, Bool.false_eq_true,
    if_false, if_true] <;> unfold step <;> split_ifs <;> simp_all <;> omega
end TypeB

namespace TypeB
open scoped symmDiff
def wall {n : ℕ} (x y : Rnk n) : Finset (Rnk n × Rnk n) :=
  {(x,y),(y,x),(oppositeRank x,oppositeRank y),(oppositeRank y,oppositeRank x)}
@[simp] theorem wall_swap {n : ℕ} (x y : Rnk n) : wall y x = wall x y := by
  ext t
  simp only [wall,Finset.mem_insert,Finset.mem_singleton]
  tauto
@[simp] theorem wall_opposite {n : ℕ} (x y : Rnk n) :
    wall (oppositeRank x) (oppositeRank y) = wall x y := by
  ext t
  simp only [wall,Finset.mem_insert,Finset.mem_singleton,oppositeRank_opposite]
  tauto
theorem wall_eq_iff {n : ℕ} (x y a b : Rnk n) :
    wall x y = wall a b ↔ (x,y) ∈ wall a b := by
  constructor
  · intro h; rw [←h]; simp [wall]
  · simp only [wall,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq]
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
      change wall _ _ = wall _ _ <;> simp only [wall_swap,wall_opposite] <;> rfl
def before {n : ℕ} (u : Grp n) (x y : Rnk n) : Prop :=
  rankPerm n u⁻¹ x < rankPerm n u⁻¹ y
def separates {n : ℕ} (u v : Grp n) (x y : Rnk n) : Prop :=
  ¬(before u x y ↔ before v x y)
private theorem separates_swap {n : ℕ} (u v : Grp n) (x y : Rnk n) :
    separates u v y x ↔ separates u v x y := by
  by_cases he : x=y
  · subst y; rfl
  have hne (w : Grp n) : rankPerm n w⁻¹ x ≠ rankPerm n w⁻¹ y := (rankPerm n w⁻¹).injective.ne he
  unfold separates before
  rcases (hne u).lt_or_gt with h|h <;> rcases (hne v).lt_or_gt with h'|h' <;> grind
private theorem separates_opposite {n : ℕ} (u v : Grp n) (x y : Rnk n) :
    separates u v (oppositeRank x) (oppositeRank y) ↔ separates u v x y := by
  simpa only [separates,before,rankPerm_opposite,oppositeRank_lt] using separates_swap u v x y
noncomputable def separatingWalls {n : ℕ} (u v : Grp n) : Finset (Finset (Rnk n × Rnk n)) := by
  classical
  exact (Finset.univ.filter (fun p : Rnk n × Rnk n => separates u v p.1 p.2)).image (fun p => wall p.1 p.2)
theorem mem_separatingWalls {n : ℕ} (u v : Grp n) (x y : Rnk n) :
    wall x y ∈ separatingWalls u v ↔ separates u v x y := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩ := Finset.mem_image.mp h
    have hd : separates u v a b := (Finset.mem_filter.mp hab).2
    have hxy := (wall_eq_iff a b x y).mp he
    simp only [wall,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hd
    · exact (separates_swap ..).mp hd
    · exact (separates_opposite ..).mp hd
    · exact (separates_swap ..).mp ((separates_opposite ..).mp hd)
  · intro h
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
set_option maxHeartbeats 3000000 in
private theorem simple_flip {n : ℕ} (i : Fin n) (x y : Rnk n) :
    (¬(rankPerm n ((csB n).simple i) x < rankPerm n ((csB n).simple i) y ↔ x < y)) ↔
      (x,y) ∈ wall (loRank i) (hiRank i) := by
  simp only [wall, Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,
    ← Fin.val_inj,Fin.lt_def,loRank,hiRank,oppositeRank,simple_rank_val]
  have := x.isLt; have := y.isLt; have := i.isLt
  split_ifs <;> omega
private theorem perm_wall_mem {n : ℕ} (w : Grp n) (x y a b : Rnk n) :
    (rankPerm n w⁻¹ x, rankPerm n w⁻¹ y) ∈ wall a b ↔
      (x,y) ∈ wall (rankPerm n w a) (rankPerm n w b) := by
  have h (s t : Rnk n) : rankPerm n w⁻¹ s = t ↔ s = rankPerm n w t := by
    rw [map_inv]; exact (rankPerm n w).symm_apply_eq
  simp only [wall,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,h,rankPerm_opposite]
theorem step_flip {n : ℕ} (w : Grp n) (i : Fin n) (x y : Rnk n) :
    separates (w * (csB n).simple i) w x y ↔
      wall x y = wall (rankPerm n w (loRank i)) (rankPerm n w (hiRank i)) := by
  unfold separates before
  rw [mul_inv_rev,CoxeterSystem.inv_simple,map_mul]
  simp only [Equiv.Perm.mul_apply]
  rw [simple_flip,perm_wall_mem,wall_eq_iff]
end TypeB

namespace TypeB
open scoped symmDiff
private theorem exists_wall {n : ℕ} {w : Finset (Rnk n × Rnk n)} {a b : Grp n}
    (h : w ∈ separatingWalls a b) : ∃ x y, w = wall x y := by
  obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨x,y,rfl⟩
noncomputable def crossedWall {n : ℕ} (u : Grp n) (i : Fin n) :=
  wall (rankPerm n u (loRank i)) (rankPerm n u (hiRank i))
theorem walls_step {n : ℕ} (u v : Grp n) (i : Fin n) :
    separatingWalls (u*(csB n).simple i) v = separatingWalls u v ∆ {crossedWall u i} := by
  classical
  ext z
  by_cases hz : ∃ x y, z = wall x y
  · obtain ⟨x,y,rfl⟩ := hz
    rw [Finset.mem_symmDiff,mem_separatingWalls,mem_separatingWalls]
    simp only [Finset.mem_singleton, crossedWall, ← step_flip, separates]
    tauto
  · have hm (a b : Grp n) : z ∉ separatingWalls a b := fun h => hz (exists_wall h)
    have hne : z ≠ crossedWall u i := fun h => hz ⟨_,_,h⟩
    simp [Finset.mem_symmDiff,hm,hne]
private theorem vec_mono {N : ℕ} {p : Fin N → Fin N}
    (h : ∀ x y : Fin N, y.val = x.val+1 → p x < p y) : StrictMono p := by
  cases N with
  | zero => intro x; exact x.elim0
  | succ N => exact Fin.strictMono_iff_lt_succ.mpr fun i => h _ _ rfl
private theorem exists_descent {n : ℕ} {u v : Grp n} (hne : u ≠ v) :
    ∃ i : Fin n, crossedWall u i ∈ separatingWalls u v := by
  by_contra! h
  let w := v⁻¹*u
  have hneg (i : Fin n) : rankPerm n w (loRank i) < rankPerm n w (hiRank i) := by
    have hab : before u (rankPerm n u (loRank i)) (rankPerm n u (hiRank i)) := by
      simpa [before] using (show loRank i < hiRank i from Nat.lt_succ_self _)
    have hx := fun e => h i ((mem_separatingWalls _ _ _ _).mpr e)
    change ¬ separates u v _ _ at hx
    unfold separates at hx
    simpa only [w,map_mul,Equiv.Perm.mul_apply,before] using (Classical.not_not.mp hx).mp hab
  have hmono : StrictMono (rankPerm n w) := by
    apply vec_mono
    intro x y hxy
    by_cases hx : x.val < n
    · let i : Fin n := ⟨x.val,hx⟩
      have h1 : x = loRank i := rfl
      have h2 : y = hiRank i := Fin.ext hxy
      rw [h1,h2]; exact hneg i
    · let i : Fin n := ⟨2*n-1-y.val,by have := y.isLt; omega⟩
      have h1 : x = oppositeRank (hiRank i) := by
        apply Fin.ext; dsimp [oppositeRank,hiRank,i]; omega
      have h2 : y = oppositeRank (loRank i) := by
        apply Fin.ext; dsimp [oppositeRank,loRank,i]; omega
      rw [h1,h2,rankPerm_opposite,rankPerm_opposite,oppositeRank_lt]
      exact hneg i
  have he : rankPerm n w = 1 := by
    apply Equiv.ext
    intro x
    exact le_antisymm (hmono.le_id x) (hmono.id_le x)
  have hw : w = 1 := (rankPerm_injective n) (he.trans (map_one _).symm)
  exact hne (inv_mul_eq_one.mp hw).symm
private theorem walls_self {n : ℕ} (u : Grp n) : separatingWalls u u = ∅ := by
  classical
  simp [separatingWalls,separates]
private theorem card_step {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    s.card ≤ (s ∆ {a}).card + 1 := by
  have hs : s ⊆ insert a (s ∆ {a}) := by intro b hb; by_cases h : b = a <;> simp_all [Finset.mem_symmDiff]
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
private theorem card_step_down {α : Type*} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∈ s) :
    (s ∆ {a}).card + 1 = s.card := by
  have he : s ∆ {a} = s.erase a := by
    ext b
    by_cases h : b=a <;> simp_all [Finset.mem_symmDiff,and_comm]
  rw [he,Finset.card_erase_add_one ha]
private theorem card_le_word {n : ℕ} (u : Grp n) (l : List (Fin n)) :
    (separatingWalls u (u*(csB n).wordProd l)).card ≤ l.length := by
  induction l generalizing u with
  | nil => simp [walls_self]
  | cons i l ih =>
    rw [CoxeterSystem.wordProd_cons,←mul_assoc]
    let v := u * (csB n).simple i * (csB n).wordProd l
    have ha := card_step (crossedWall u i) (separatingWalls u v)
    rw [← walls_step] at ha
    exact ha.trans (Nat.succ_le_succ (ih _))
private theorem length_le_walls {n : ℕ} (u v : Grp n) :
    (csB n).length (u⁻¹*v) ≤ (separatingWalls u v).card := by
  by_cases he : u=v
  · subst v; simp
  obtain ⟨i,hi⟩ := exists_descent he
  let u' := u*(csB n).simple i
  have hd : (separatingWalls u' v).card + 1 = (separatingWalls u v).card := by
    rw [show u' = _ from rfl, walls_step]; exact card_step_down hi
  have hrec := length_le_walls u' v
  have hmul := (csB n).length_mul_le ((csB n).simple i) (u'⁻¹*v)
  have heq : (csB n).simple i * (u'⁻¹*v) = u⁻¹*v := by
    simp only [u',mul_inv_rev,CoxeterSystem.inv_simple,mul_assoc,CoxeterSystem.simple_mul_simple_cancel_left]
  rw [heq,CoxeterSystem.length_simple] at hmul
  omega
termination_by (separatingWalls u v).card
decreasing_by change (separatingWalls u' v).card < _; omega
theorem length_inv_mul_eq_wall_card {n : ℕ} (u v : Grp n) :
    (csB n).length (u⁻¹*v) = (separatingWalls u v).card := by
  apply Nat.le_antisymm (length_le_walls _ _)
  obtain ⟨l,hl,hp⟩ := (csB n).exists_isReduced (u⁻¹*v)
  have he : u*(csB n).wordProd l = v := by rw [←hp]; simp
  have ht := card_le_word u l
  rwa [he, ← hl.eq, ←hp] at ht
end TypeB

namespace TypeB
open scoped symmDiff
noncomputable def inversions {n : ℕ} (w : Grp n) := separatingWalls 1 w
theorem length_eq_inversions {n : ℕ} (w : Grp n) : (csB n).length w = (inversions w).card := by
  simpa [inversions] using length_inv_mul_eq_wall_card 1 w
theorem separators_eq_symmDiff {n : ℕ} (u v : Grp n) :
    separatingWalls u v = inversions u ∆ inversions v := by
  classical
  ext z
  by_cases hz : ∃ x y, z=wall x y
  · obtain ⟨x,y,rfl⟩ := hz
    simp only [Finset.mem_symmDiff,inversions,mem_separatingWalls,separates]
    tauto
  · have hm (a b : Grp n) : z ∉ separatingWalls a b := by
      intro h
      obtain ⟨⟨x,y⟩,_,rfl⟩ := Finset.mem_image.mp h
      exact hz ⟨x,y,rfl⟩
    simp [Finset.mem_symmDiff,hm,inversions]
private theorem addition_iff_subset {α : Type*} [DecidableEq α] (A B : Finset α) :
    A.card + (A ∆ B).card = B.card ↔ A ⊆ B := by
  rw [Finset.symmDiff_def,Finset.card_union_of_disjoint]
  · have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm B A] at h2
    constructor
    · intro h
      have he : (A \ B).card = 0 := by omega
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he)
    · intro h
      have he := Finset.sdiff_eq_empty_iff_subset.mpr h
      have ht := Finset.card_sdiff_add_card_eq_card h
      rw [he,Finset.card_empty]
      omega
  · apply Finset.disjoint_left.mpr
    intro a hA hB
    exact (Finset.mem_sdiff.mp hA).2 (Finset.mem_sdiff.mp hB).1
theorem weak_iff_inversions_subset {n : ℕ} (u v : Grp n) :
    (csB n).length u + (csB n).length (u⁻¹*v) = (csB n).length v ↔
      inversions u ⊆ inversions v := by
  rw [length_eq_inversions u,length_eq_inversions v,length_inv_mul_eq_wall_card,
    separators_eq_symmDiff,addition_iff_subset]
theorem mem_inversions_iff {n : ℕ} {x y : Rnk n} (hxy : x<y) (w : Grp n) :
    wall x y ∈ inversions w ↔ before w y x := by
  rw [inversions, mem_separatingWalls]
  have he : rankPerm n w⁻¹ x ≠ rankPerm n w⁻¹ y := (rankPerm n w⁻¹).injective.ne hxy.ne
  simp [separates,before,hxy,not_lt,le_iff_lt_or_eq,hxy.ne.symm]
theorem weak_iff_oneLine {n : ℕ} (u v : Grp n) :
    (csB n).length u + (csB n).length (u⁻¹*v) = (csB n).length v ↔
      ∀ x y : Rnk n, x<y → before u y x → before v y x := by
  rw [weak_iff_inversions_subset]
  constructor
  · intro h x y hxy hu
    exact (mem_inversions_iff hxy _).mp (h ((mem_inversions_iff hxy _).mpr hu))
  · intro h z hz
    obtain ⟨⟨x,y⟩,hsep,rfl⟩ := Finset.mem_image.mp hz
    have hz' : wall x y ∈ inversions u := hz
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact (mem_inversions_iff hxy _).mpr (h _ _ hxy ((mem_inversions_iff hxy _).mp hz'))
    · have : separates 1 u x x := (mem_separatingWalls ..).mp hz'
      simp [separates,before] at this
    · rw [wall_swap] at hz' ⊢
      exact (mem_inversions_iff hyx _).mpr (h _ _ hyx ((mem_inversions_iff hyx _).mp hz'))
end TypeB

namespace Reading
open Polygon TypeB
def Symmetric {M u} (T : Triangulation M u) : Prop :=
  ∀ a b, (a,b) ∈ T.edges → (M-b,M-a) ∈ T.edges
abbrev SignedTri {n : ℕ} (ω : List (Fin n)) :=
  {T : Triangulation (2*n+1) (upper ω) // Symmetric T}
private theorem reflected_needs {n : ℕ} {ω : List (Fin n)} {T : SignedTri ω} {i j : ℕ}
    (h : Needs T.val i j) : Needs T.val (2*n+1-j) (2*n+1-i) := by
  let M := 2*n+1
  obtain ⟨⟨a,b⟩,he,h₁,h₂⟩ := h
  obtain ⟨hab,hb⟩ := T.val.valid _ he
  change a < b at hab
  change b ≤ 2*n+1 at hb
  refine ⟨_,T.property a b he,?_,?_⟩
  · rcases h₂ with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩
    · exact Or.inl ⟨Or.inr rfl,by omega,by omega,by rw [upper_opposite ω ⟨h₀,hM⟩,hu]; rfl⟩
    · exact Or.inl ⟨Or.inl rfl,by omega,by omega,by rw [upper_opposite ω ⟨h₀,hM⟩,hu]; rfl⟩
    · change a < j at hl
      change j < b at hr
      exact Or.inr ⟨by dsimp; omega,by dsimp; omega,
        by rw [upper_opposite ω (by omega : 0 < j ∧ j < 2*n+1),hu]; rfl⟩
  · rcases h₁ with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩
    · exact Or.inl ⟨Or.inr rfl,by omega,by omega,by rw [upper_opposite ω ⟨h₀,hM⟩,hu]; rfl⟩
    · exact Or.inl ⟨Or.inl rfl,by omega,by omega,by rw [upper_opposite ω ⟨h₀,hM⟩,hu]; rfl⟩
    · change a < i at hl
      change i < b at hr
      exact Or.inr ⟨by dsimp; omega,by dsimp; omega,
        by rw [upper_opposite ω (by omega : 0 < i ∧ i < 2*n+1),hu]; rfl⟩
private theorem reflected_forced {n : ℕ} {ω : List (Fin n)} {T : SignedTri ω} {i j : ℕ}
    (h : Forced T.val i j) : Forced T.val (2*n+1-j) (2*n+1-i) := by
  induction h with
  | single h => exact .single (reflected_needs h)
  | tail _ h ih => exact (Relation.TransGen.single (reflected_needs h)).trans ih
private theorem reflected_canonical {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω)
    {x y : ℕ} (hx : x ≤ 2*n+1) (hy : y ≤ 2*n+1) (h : canonical T.val x y) :
    canonical T.val (2*n+1-y) (2*n+1-x) := by
  rcases h with hf | ⟨hh,hn⟩
  · exact Or.inl (reflected_forced hf)
  · refine Or.inr ⟨by omega, fun f => hn ?_⟩
    simpa only [show 2*n+1-(2*n+1-x)=x by omega, show 2*n+1-(2*n+1-y)=y by omega] using reflected_forced f
private noncomputable def rankMap {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) (x : Rnk n) : Rnk n :=
  ⟨canonicalTime T.val (x.val+1)-1,by
    have h := x.isLt
    have hc := canonicalTime_bounds T.val (x := x.val+1) (by omega : 0 < x.val+1 ∧ x.val+1 < 2*n+1)
    omega⟩
private theorem rankMap_lt {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) (x y : Rnk n) :
    rankMap T x < rankMap T y ↔ canonical T.val (x.val+1) (y.val+1) := by
  have hx := x.isLt
  have hy := y.isLt
  have bx := canonicalTime_bounds T.val (x := x.val+1) (by omega)
  have by' := canonicalTime_bounds T.val (x := y.val+1) (by omega)
  rw [← canonicalTime_lt_iff T.val (by omega) (by omega)]
  change canonicalTime T.val (x.val+1)-1 < canonicalTime T.val (y.val+1)-1 ↔ _
  omega
private noncomputable def rankOrder {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) :
    Equiv.Perm (Rnk n) := by
  have hi : Function.Injective (rankMap T) := by
    intro i j e
    by_contra h
    have ne : i.val+1 ≠ j.val+1 := by intro h'; apply h; exact Fin.ext (by omega)
    rcases canonical_total T.val ne with h|h
    · exact ((rankMap_lt T i j).mpr h).ne e
    · exact ((rankMap_lt T j i).mpr h).ne e.symm
  exact Equiv.ofBijective _ ⟨hi, (Finite.injective_iff_surjective).mp hi⟩
private theorem rankOrder_opposite {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) (x : Rnk n) :
    rankOrder T (oppositeRank x) = oppositeRank (rankOrder T x) := by
  let Q := rankOrder T
  have key (i j : Rnk n) (h : Q i < Q j) : Q (oppositeRank j) < Q (oppositeRank i) := by
    apply (rankMap_lt T _ _).mpr
    have hd := reflected_canonical T (x:=i.val+1) (y:=j.val+1)
      (by have := i.isLt; omega) (by have := j.isLt; omega) ((rankMap_lt T _ _).mp h)
    have off (k : Rnk n) : (oppositeRank k).val+1 = 2*n+1-(k.val+1) := by
      change (2*n-1-k.val)+1 = _
      have hk := k.isLt
      omega
    simpa only [off] using hd
  have mono : StrictMono (fun k : Rnk n => oppositeRank (Q (oppositeRank (Q.symm k)))) := by
    intro i j hij
    apply (oppositeRank_lt _ _).mpr
    apply key
    simpa using hij
  have he := congrFun mono.eq_id (Q x)
  change oppositeRank (Q (oppositeRank (Q.symm (Q x)))) = Q x at he
  rw [Q.symm_apply_apply] at he
  change Q (oppositeRank x) = oppositeRank (Q x)
  rw [← he,oppositeRank_opposite]
private theorem letterRank_offset {n : ℕ} (x : Letter n) :
    letterRank x = (rankEquiv n x).val+1 := by
  grind [letterRank, rankEquiv]
noncomputable def readTri {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) : signedPermutations n :=
  (⟨(rankEquiv n).trans ((rankOrder T).trans (rankEquiv n).symm),by
    intro x
    apply (rankEquiv n).injective
    simp [rank_opposite,rankOrder_opposite]⟩ : signedPermutations n)⁻¹
theorem readTri_time {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) {k : ℕ}
    (hk : 0 < k ∧ k < 2*n+1) : sweepTime (readTri T) k = canonicalTime T.val k := by
  let x := rankLetter k hk.1 hk.2
  have off : (rankEquiv n x).val+1 = k :=
    (letterRank_offset x).symm.trans (rank_letterRank ..)
  have hh := sweepTime_at_letter (readTri T) x
  rw [rank_letterRank] at hh
  rw [hh,letterRank_offset]
  change (rankEquiv n ((rankEquiv n).symm (rankOrder T (rankEquiv n x)))).val + 1 = _
  rw [Equiv.apply_symm_apply]
  change canonicalTime T.val ((rankEquiv n x).val+1)-1+1=_
  rw [off]
  have hh' := canonicalTime_bounds T.val hk
  omega
theorem eta_readTri {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) :
    eta ω (readTri T) = T.val := by
  symm
  apply (eta_fiber ..).mpr
  intro e he i j hi hj
  have ve := T.val.valid e he
  have bi : 0 < i ∧ i < 2*n+1 := by unfold starts at hi; unfold Valid at ve; grind
  have bj : 0 < j ∧ j < 2*n+1 := by unfold stops at hj; unfold Valid at ve; grind
  rw [readTri_time T bi,readTri_time T bj]
  exact canonicalTime_lt T.val bi (Or.inl (.single ⟨e,he,hi,hj⟩))
theorem readTri_avoids {n : ℕ} {ω : List (Fin n)} (T : SignedTri ω) :
    Avoids (2*n+1) (upper ω) (sweepTime (readTri T)) := by
  intro a k b ha hk hb hM
  rw [readTri_time T (by omega : 0 < a ∧ a < 2*n+1),
    readTri_time T (by omega : 0 < k ∧ k < 2*n+1),
    readTri_time T (by omega : 0 < b ∧ b < 2*n+1)]
  exact canonicalTime_avoids T.val a k b ha hk hb hM
theorem sweepTime_rankPerm {n : ℕ} (w : Grp n) (k : Rnk n) :
    sweepTime (signedRepresentation n w) (k.val+1) = (rankPerm n w⁻¹ k).val+1 := by
  obtain ⟨x,rfl⟩ := (rankEquiv n).surjective k
  rw [← letterRank_offset, sweepTime_at_letter,rankPerm_rank,letterRank_offset]
  change (rankEquiv n ((representation n w)⁻¹ x)).val+1 = _
  rw [map_inv]
theorem avoiding_le_of_eta_eq {n : ℕ} (ω : List (Fin n)) {v w : Grp n}
    (av : Avoids (2*n+1) (upper ω) (sweepTime (signedRepresentation n v)))
    (h : eta ω (signedRepresentation n v) = eta ω (signedRepresentation n w)) :
    (csB n).length v + (csB n).length (v⁻¹*w) = (csB n).length w := by
  apply (weak_iff_oneLine v w).mpr
  intro a b hab hi
  have pa := a.isLt
  have pb := b.isLt
  have hpre := (eta_fiber ω (signedRepresentation n w) _).mp h
  have hab' : a.val+1 < b.val+1 := Nat.succ_lt_succ hab
  have hi' : sweepTime (signedRepresentation n v) (b.val+1) <
      sweepTime (signedRepresentation n v) (a.val+1) := by
    rw [sweepTime_rankPerm, sweepTime_rankPerm]
    exact Nat.succ_lt_succ hi
  have H := avoiding_forces av hpre (a.val+1) (b.val+1) (by omega) hab' (by omega) hi'
  rw [sweepTime_rankPerm, sweepTime_rankPerm] at H
  exact Nat.lt_of_succ_lt_succ H
theorem eta_injective_avoiding {n : ℕ} (ω : List (Fin n)) {p q : signedPermutations n}
    (hp : Avoids (2*n+1) (upper ω) (sweepTime p))
    (hq : Avoids (2*n+1) (upper ω) (sweepTime q))
    (he : eta ω p = eta ω q) : p = q := by
  obtain ⟨v,rfl⟩ := (coxeterSignedEquiv n).surjective p
  obtain ⟨w,rfl⟩ := (coxeterSignedEquiv n).surjective q
  have h₁ := avoiding_le_of_eta_eq (v:=v) (w:=w) ω hp he
  have h₂ := avoiding_le_of_eta_eq (v:=w) (w:=v) ω hq he.symm
  have hInv : (csB n).length (v⁻¹*w) = (csB n).length (w⁻¹*v) := by
    rw [← (csB n).length_inv (v⁻¹*w), mul_inv_rev, inv_inv]
  have identity := (csB n).length_eq_zero_iff.mp (show (csB n).length (v⁻¹*w) = 0 by omega)
  exact congrArg (coxeterSignedEquiv n) (inv_mul_eq_one.mp identity)
noncomputable def avoidingTriEquiv {n : ℕ} (ω : List (Fin n)) :
    {p : signedPermutations n // Avoids (2*n+1) (upper ω) (sweepTime p)} ≃ SignedTri ω where
  toFun p := ⟨eta ω p.val,fun _ _ => eta_centrally_symmetric ω p.val⟩
  invFun T := ⟨readTri T,readTri_avoids T⟩
  left_inv p := by
    apply Subtype.ext
    apply eta_injective_avoiding ω (readTri_avoids _) p.property
    exact eta_readTri _
  right_inv T := Subtype.ext (eta_readTri T)
end Reading

namespace Reading
open Polygon
def Inside (M x : ℕ) := 0 < x ∧ x < M
structure Clock (M : ℕ) where
  time : ℕ → ℕ
  positive : ∀ x, 0 < x → x < M → 0 < time x
  inj : ∀ i j, 0 < i → i < M → 0 < j → j < M → time i=time j → i=j
def Clock.tri {M} (v : Clock M) (u : ℕ → Bool) :=
  sweepTriangulation u v.time v.positive v.inj
structure Exchange {M} (v w : Clock M) (i j : ℕ) : Prop where
  before : v.time i + 1 = v.time j
  afterSwap : w.time j + 1 = w.time i
  lost : ∀ p q, Inside M p → Inside M q → v.time p < v.time q → ¬w.time p < w.time q → p=i ∧ q=j
  gained : ∀ p q, Inside M p → Inside M q → w.time p < w.time q → ¬v.time p < v.time q → p=j ∧ q=i
theorem Exchange.symm {M v w i j} (h : @Exchange M v w i j) : Exchange w v j i :=
  ⟨h.afterSwap,h.before,h.gained,h.lost⟩
private theorem event_inside {M a b x} {u : ℕ → Bool} (ab : a < b) (bm : b ≤ M)
    (ev : starts M u a b x ∨ stops M u a b x) : Inside M x ∧ a ≤ x ∧ x ≤ b := by
  unfold Inside starts stops at *
  omega
private theorem lost_events {M v w i j a b u} (ex : @Exchange M v w i j)
    (old : (a,b) ∈ (v.tri u).edges) (missing : (a,b) ∉ (w.tri u).edges) :
    starts M u a b i ∧ stops M u a b j := by
  have ab := ((v.tri u).valid _ old).1
  have bm := ((v.tri u).valid _ old).2
  change a < b at ab
  change b ≤ M at bm
  change (a,b) ∈ sweepEdges M u v.time at old
  change (a,b) ∉ sweepEdges M u w.time at missing
  rw [sweepEdges_iff_precedence w.positive w.inj ab bm] at missing
  push Not at missing
  obtain ⟨p,q,hp,hq,t⟩ := missing
  have ord := (sweepEdges_iff_precedence v.positive v.inj ab bm).mp old p q hp hq
  obtain ⟨rfl,rfl⟩ := ex.lost p q (event_inside ab bm (Or.inl hp)).1
    (event_inside ab bm (Or.inr hq)).1 ord (by omega)
  exact ⟨hp,hq⟩
private theorem event_times {M t a b i j} {u : ℕ → Bool} {v : Clock M}
    (ai : starts M u a b i) (bj : stops M u a b j)
    (edge : pathEdge (active M u v.time t) a b) : v.time i ≤ t ∧ t < v.time j := by
  obtain ⟨ha,hb,empty⟩ := edge
  constructor
  · rcases ai with ⟨eq,lo,hi,up⟩|⟨lo,hi,down⟩
    · have atI : active M u v.time t i := eq.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
      simp [active,up,show i≠0 by omega,show i≠M by omega] at atI
      exact atI
    · have absent := empty i lo hi
      simp [active,down] at absent
      exact absent.2.2
  · rcases bj with ⟨eq,lo,hi,down⟩|⟨lo,hi,up⟩
    · have atJ : active M u v.time t j := eq.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
      simpa [active,down,show j≠0 by omega,show j≠M by omega] using atJ
    · have absent := empty j lo hi
      simp [active,up] at absent
      exact absent.2.2
private theorem lost_at {M v w i j a b u} (ex : @Exchange M v w i j)
    (old : (a,b) ∈ (v.tri u).edges) (missing : (a,b) ∉ (w.tri u).edges) :
    pathEdge (active M u v.time (v.time i)) a b ∧
    (a ≤ i ∧ i ≤ b) ∧ (a ≤ j ∧ j ≤ b) := by
  obtain ⟨st,sp⟩ := lost_events ex old missing
  obtain ⟨⟨ab,bm⟩,t,path⟩ := old
  have times := event_times st sp path
  have next := ex.before
  obtain rfl : t = v.time i := by omega
  exact ⟨path,(event_inside ab bm (Or.inl st)).2,(event_inside ab bm (Or.inr sp)).2⟩
private theorem overlap {P : ℕ → Prop} {i j a b c d : ℕ} (ne : i≠j)
    (p : pathEdge P a b) (q : pathEdge P c d)
    (hi : a ≤ i ∧ i ≤ b) (hj : a ≤ j ∧ j ≤ b) (ki : c ≤ i ∧ i ≤ d) (kj : c ≤ j ∧ j ≤ d) :
    (a,b)=(c,d) := by
  have l : a=c := by
    rcases lt_trichotomy a c with h|h|h
    · exact False.elim (p.2.2 c h (by omega) q.1)
    · exact h
    · exact False.elim (q.2.2 a h (by omega) p.1)
  have r : b=d := by
    rcases lt_trichotomy b d with h|h|h
    · exact False.elim (q.2.2 b (by omega) h p.2.1)
    · exact h
    · exact False.elim (p.2.2 d (by omega) h q.2.1)
  exact Prod.ext l r
theorem lost_unique {M v w i j u} (ex : @Exchange M v w i j) (ne : i≠j) {e f : Chord}
    (he : e ∈ (v.tri u).edges) (me : e ∉ (w.tri u).edges)
    (hf : f ∈ (v.tri u).edges) (mf : f ∉ (w.tri u).edges) : e = f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  obtain ⟨pe,ie,je⟩ := lost_at ex he me
  obtain ⟨pf,if_,jf⟩ := lost_at ex hf mf
  exact overlap ne pe pf ie je if_ jf
private theorem lost_shape {M v w i j a b u} (ij : i < j) (ex : @Exchange M v w i j)
    (old : (a,b) ∈ (v.tri u).edges) (missing : (a,b) ∉ (w.tri u).edges) :
    (if u i then a=i else a < i) ∧ (if u j then j < b else b=j) := by
  obtain ⟨st,sp⟩ := lost_events ex old missing
  obtain ⟨_,il,jl⟩ := lost_at ex old missing
  cases hi : u i <;> cases hj : u j <;> simp [starts,stops,hi,hj] at st sp ⊢ <;> omega
private theorem gained_shape {M v w i j c d u} (ij : i < j) (ex : @Exchange M v w i j)
    (new_ : (c,d) ∈ (w.tri u).edges) (missing : (c,d) ∉ (v.tri u).edges) :
    (if u i then c < i else c=i) ∧ (if u j then d=j else j < d) := by
  obtain ⟨st,sp⟩ := lost_events ex.symm new_ missing
  obtain ⟨_,jl,il⟩ := lost_at ex.symm new_ missing
  cases hi : u i <;> cases hj : u j <;> simp [starts,stops,hi,hj] at st sp ⊢ <;> omega
theorem adjacent_flip {M v w i j u} (ij : i < j) (ex : @Exchange M v w i j) :
    v.tri u = w.tri u ∨ ∃ q : Quad M, q.i=i ∧ q.j=j ∧ Flip q (v.tri u) (w.tri u) ∧
      (if u i then (q.a,q.r u) ∈ (w.tri u).edges else (q.i,q.s u) ∈ (w.tri u).edges) := by
  classical
  by_cases eq : v.tri u = w.tri u
  · exact Or.inl eq
  right
  have exists_lost {S T : Triangulation M u} (ne : S ≠ T) : ∃ e, e ∈ S.edges ∧ e ∉ T.edges := by
    by_contra! h
    have rev : T.edges ⊆ S.edges := fun e he => S.maximal _ (T.valid _ he)
      (fun f hf => T.compatible _ he _ (h f hf))
    have same : S.edges = T.edges := Set.Subset.antisymm (fun _ he => h _ he) rev
    cases S; cases T; cases same; exact ne rfl
  obtain ⟨⟨a,b⟩,old,mo⟩ := exists_lost eq
  obtain ⟨⟨c,d⟩,new_,mn⟩ := exists_lost (Ne.symm eq)
  have os := lost_shape ij ex old mo
  have ns := gained_shape ij ex new_ mn
  let l := min a c
  let r := max b d
  have lb : l < i := by cases hi : u i <;> simp [hi] at os ns <;> dsimp [l] <;> omega
  have ub : j < r := by cases hj : u j <;> simp [hj] at os ns <;> dsimp [r] <;> omega
  have om := ((v.tri u).valid _ old).2
  have nm := ((w.tri u).valid _ new_).2
  change b ≤ M at om
  change d ≤ M at nm
  let q : Quad M := ⟨l,i,j,r,lb,ij,ub,by dsimp [r]; omega⟩
  have forms : ((a,b) = (q.a,q.r u) ∧ (c,d) = (q.i,q.s u) ∧ u i=false) ∨
      ((a,b) = (q.i,q.s u) ∧ (c,d) = (q.a,q.r u) ∧ u i=true) := by
    cases hi : u i <;> cases hj : u j <;> simp [hi,hj] at os ns
    all_goals simp [Quad.r,Quad.s,q,l,r,hi,hj] <;> omega
  refine ⟨q,rfl,rfl,⟨?_,?_⟩,?_⟩
  · rcases forms with ⟨o,n,_⟩|⟨o,n,_⟩
    · exact Or.inl ⟨o ▸ old,n ▸ new_⟩
    · exact Or.inr ⟨o ▸ old,n ▸ new_⟩
  · intro e n₁ n₂
    constructor
    · intro he
      by_contra h
      have ox := lost_unique ex ij.ne he h old mo
      rcases forms with f|f
      · exact n₁ (ox.trans f.1)
      · exact n₂ (ox.trans f.1)
    · intro he
      by_contra h
      have nx := lost_unique ex.symm ij.ne.symm he h new_ mn
      rcases forms with f|f
      · exact n₂ (nx.trans f.2.1)
      · exact n₁ (nx.trans f.2.1)
  · rcases forms with ⟨_,h,k⟩|⟨_,h,k⟩ <;> simpa [k,h] using new_
def swapTick (k t : ℕ) := if t=k then k+1 else if t=k+1 then k else t
private theorem swapTick_twice (k t : ℕ) : swapTick k (swapTick k t) = t := by
  unfold swapTick; split_ifs <;> omega
def Clock.swap {M} (v : Clock M) (k : ℕ) (hk : 0 < k) : Clock M where
  time x := swapTick k (v.time x)
  positive x l h := by have := v.positive x l h; unfold swapTick; split_ifs <;> omega
  inj i j l h l' h' e := by
    have back := congrArg (swapTick k) e
    simp only [swapTick_twice] at back
    exact v.inj i j l h l' h' back
theorem exchange_swap {M} (v : Clock M) {i j : ℕ} (hi : Inside M i) (hj : Inside M j)
    (next : v.time i+1 = v.time j) :
    Exchange v (v.swap (v.time i) (v.positive i hi.1 hi.2)) i j := by
  constructor
  · exact next
  · simp [Clock.swap,swapTick,←next]
  · intro p q hp hq ord no
    change ¬ swapTick _ (v.time p) < swapTick _ (v.time q) at no
    unfold swapTick at no
    have h₁ : v.time p = v.time i := by split_ifs at no <;> omega
    have h₂ : v.time q = v.time j := by split_ifs at no <;> omega
    exact ⟨v.inj p i hp.1 hp.2 hi.1 hi.2 h₁,v.inj q j hq.1 hq.2 hj.1 hj.2 h₂⟩
  · intro p q hp hq ord no
    change swapTick _ (v.time p) < swapTick _ (v.time q) at ord
    unfold swapTick at ord
    have h₁ : v.time p = v.time j := by split_ifs at ord <;> omega
    have h₂ : v.time q = v.time i := by split_ifs at ord <;> omega
    exact ⟨v.inj p j hp.1 hp.2 hj.1 hj.2 h₁,v.inj q i hq.1 hq.2 hi.1 hi.2 h₂⟩
end Reading

namespace Polygon
def ordinate (M : ℕ) (u : ℕ → Bool) (x : ℕ) : ℚ :=
  if u x then (x : ℚ) * (M-x) else -((x : ℚ) * (M-x))
def slope (M : ℕ) (u : ℕ → Bool) (a b : ℕ) : ℚ :=
  (ordinate M u b - ordinate M u a) / ((b : ℚ)-a)
def lineAt (M : ℕ) (u : ℕ → Bool) (a b x : ℕ) : ℚ :=
  ordinate M u a + ((x : ℚ)-a) * slope M u a b
private theorem ordinate_bounds {M x : ℕ} (u : ℕ → Bool) (h : x ≤ M) :
    -((x : ℚ)*(M-x)) ≤ ordinate M u x ∧ ordinate M u x ≤ (x : ℚ)*(M-x) := by
  have hh : (x : ℚ) ≤ M := by exact_mod_cast h
  have p : 0 ≤ (x : ℚ)*(M-x) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  unfold ordinate
  split <;> constructor <;> linarith
theorem intermediate_vertex {M a i b : ℕ} (u : ℕ → Bool)
    (ai : a < i) (ib : i < b) (bm : b ≤ M) :
    (u i = true → lineAt M u a b i < ordinate M u i) ∧
    (u i = false → ordinate M u i < lineAt M u a b i) := by
  have pa : (0:ℚ) < i-a := by exact_mod_cast (show (a:ℤ) < i by exact_mod_cast ai) |> sub_pos.mpr
  have pb : (0:ℚ) < b-i := by exact_mod_cast (show (i:ℤ) < b by exact_mod_cast ib) |> sub_pos.mpr
  have w : (0:ℚ) < b-a := by linarith
  have l := ordinate_bounds u (show a ≤ M by omega)
  have r := ordinate_bounds u bm
  have line : (lineAt M u a b i)*((b:ℚ)-a) =
      ((b:ℚ)-i)*ordinate M u a + ((i:ℚ)-a)*ordinate M u b := by
    unfold lineAt slope
    field_simp
    ring
  constructor
  · intro ui
    rw [ordinate,if_pos ui]
    apply lt_of_mul_lt_mul_right (a := (b:ℚ)-a) <;> try exact w.le
    rw [line]
    have p := mul_le_mul_of_nonneg_left l.2 pb.le
    have q := mul_le_mul_of_nonneg_left r.2 pa.le
    nlinarith [mul_pos pa pb]
  · intro ui
    rw [ordinate,if_neg (by simp [ui])]
    apply lt_of_mul_lt_mul_right (a := (b:ℚ)-a) <;> try exact w.le
    rw [line]
    have p := mul_le_mul_of_nonneg_left l.1 pb.le
    have q := mul_le_mul_of_nonneg_left r.1 pa.le
    nlinarith [mul_pos pa pb]
end Polygon

section
namespace Polygon
private theorem at_left {M a b : ℕ} (u : ℕ → Bool) : lineAt M u a b a = ordinate M u a := by
  simp [lineAt]
private theorem at_right {M a b : ℕ} (ab : a < b) (u : ℕ → Bool) :
    lineAt M u a b b = ordinate M u b := by
  have H : (b : ℚ)-a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast ab.ne')
  unfold lineAt slope
  field_simp
  ring
private theorem slope_order {M a b c d i j : ℕ} (u : ℕ → Bool) (ij : i < j)
    (early : lineAt M u a b i < lineAt M u c d i)
    (late : lineAt M u c d j < lineAt M u a b j) :
    slope M u c d < slope M u a b := by
  have positive : (0 : ℚ) < j-i := sub_pos.mpr (by exact_mod_cast ij)
  unfold lineAt at early late
  by_contra! neg
  nlinarith [mul_nonneg positive.le (sub_nonneg.mpr neg)]
theorem oriented_quad {M : ℕ} (u : ℕ → Bool) (q : Quad M) :
    if u q.i then slope M u q.i (q.s u) < slope M u q.a (q.r u)
    else slope M u q.a (q.r u) < slope M u q.i (q.s u) := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  have ic := ij.trans jc
  have aj := ai.trans ij
  have jm := jc.le.trans cm
  cases hi : u i <;> cases hj : u j <;>
    simp only [Quad.r,Quad.s,hi,hj,Bool.false_eq_true,reduceCtorEq,if_false,if_true]
  · apply slope_order u ij
    · rw [at_left]
      exact (intermediate_vertex u ai ij jm).2 hi
    · rw [at_right aj]
      exact (intermediate_vertex u ij jc cm).2 hj
  · apply slope_order u ij
    · rw [at_left]
      exact (intermediate_vertex u ai ic cm).2 hi
    · rw [at_right ij]
      exact (intermediate_vertex u aj jc cm).1 hj
  · apply slope_order u ij
    · rw [at_left]
      exact (intermediate_vertex u ai ic cm).1 hi
    · rw [at_right ij]
      exact (intermediate_vertex u aj jc cm).2 hj
  · apply slope_order u ij
    · rw [at_left]
      exact (intermediate_vertex u ai ij jm).1 hi
    · rw [at_right aj]
      exact (intermediate_vertex u ij jc cm).1 hj
def UpFlip {M u} (T U : Triangulation M u) : Prop :=
  ∃ q : Quad M, Flip q T U ∧
    (((q.a,q.r u) ∈ T.edges ∧ (q.i,q.s u) ∈ U.edges ∧ slope M u q.a (q.r u) < slope M u q.i (q.s u)) ∨
     ((q.i,q.s u) ∈ T.edges ∧ (q.a,q.r u) ∈ U.edges ∧ slope M u q.i (q.s u) < slope M u q.a (q.r u)))
end Polygon
namespace Reading
open Polygon
theorem adjacent_swap_up {M u i j} {v w : Clock M} (ij : i < j) (ex : Exchange v w i j) :
    v.tri u = w.tri u ∨ UpFlip (v.tri u) (w.tri u) := by
  rcases adjacent_flip (u:=u) ij ex with h|⟨q,hi,_,f,new_⟩
  · exact Or.inl h
  subst i
  let T := v.tri u
  let U := w.tri u
  have no (S : Triangulation M u) (one : (q.a,q.r u) ∈ S.edges) (two : (q.i,q.s u) ∈ S.edges) :=
    S.compatible _ one _ two (q.cross u)
  have slope := oriented_quad u q
  refine Or.inr ⟨q,f,?_⟩
  cases ui : u q.i
  · simp [ui] at slope new_
    rcases f.exchange with h|h
    · exact Or.inl ⟨h.1,new_,slope⟩
    · exact False.elim (no U h.2 new_)
  · simp [ui] at slope new_
    rcases f.exchange with h|h
    · exact False.elim (no U new_ h.2)
    · exact Or.inr ⟨h.1,new_,slope⟩
end Reading
end

namespace Reading
open Polygon TypeB
private def Down {M u} (T : Triangulation M u) :=
  Relation.TransGen (fun x y => Needs T x y ∧ y < x)
private theorem down_forced {M u} {T : Triangulation M u} {x y : ℕ}
    (h : Down T x y) : Forced T x y := by
  induction h with
  | single h => exact .single h.1
  | tail _ h ih => exact .tail ih h.1
private theorem down_split {M u} {T : Triangulation M u} {x y k : ℕ}
    (h : Down T x y) (hk : y < k) (hk' : k < x) :
    (u k = true → Down T x k) ∧ (u k = false → Down T k y) := by
  induction h with
  | single h =>
    obtain ⟨A,B⟩ := needs_split h.1 hk hk'
    exact ⟨fun e => .single ⟨A e,hk'⟩,fun e => .single ⟨B e,hk⟩⟩
  | @tail m y hp h ih =>
    rcases lt_trichotomy m k with hm|rfl|hm
    · obtain ⟨A,B⟩ := ih hm
      exact ⟨A,fun e => .tail (B e) h⟩
    · exact ⟨fun _ => hp,fun _ => .single h⟩
    · obtain ⟨A,B⟩ := needs_split h.1 hk hm
      exact ⟨fun e => .tail hp ⟨A e,hm⟩,fun e => .single ⟨B e,hk⟩⟩
private theorem forced_down {M u} {T : Triangulation M u} {x y : ℕ}
    (h : Forced T x y) (hy : y < x) : Down T x y := by
  induction h with
  | single e => exact .single ⟨e,hy⟩
  | @tail m y hp e ih =>
    rcases lt_trichotomy m y with hm|rfl|hm
    · obtain ⟨A,B⟩ := down_split (ih (hm.trans hy)) hm hy
      cases hu : u y
      · exact False.elim (forced_irrefl T y (.tail (down_forced (B hu)) e))
      · exact A hu
    · exact False.elim (forced_irrefl T m (.single e))
    · rcases lt_trichotomy m x with hx|rfl|hx
      · exact .tail (ih hx) ⟨e,hm⟩
      · exact .single ⟨e,hy⟩
      · obtain ⟨A,B⟩ := needs_split e hy hx
        cases hu : u x
        · exact .single ⟨B hu,hy⟩
        · exact False.elim (forced_irrefl T x (.tail hp (A hu)))
private def edgeConstraints (M : ℕ) (u : ℕ → Bool) (R : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ x y, starts M u a b x → stops M u a b y → R x y
set_option maxHeartbeats 4000000 in
private theorem replace00 {M l i j r x y : ℕ} {u : ℕ → Bool} {R : ℕ → ℕ → Prop}
    (hli : l < i) (hij : i < j) (hjr : j < r) (hr : r ≤ M) (hxy : y < x)
    (ui : u i = false) (uj : u j = false)
    (hp : starts M u l j x) (hq : stops M u l j y)
    (e0 : edgeConstraints M u R l i)
    (e1 : edgeConstraints M u R j r)
    (e2 : edgeConstraints M u R l r)
    (e3 : edgeConstraints M u R i j)
    (e4 : edgeConstraints M u R i r)
    (tr : R x i → R i y → R x y) : R x y := by
  have h0xy := e0 x y
  have h0xi := e0 x i
  have h0iy := e0 i y
  have h1xy := e1 x y
  have h1xi := e1 x i
  have h1iy := e1 i y
  have h2xy := e2 x y
  have h2xi := e2 x i
  have h2iy := e2 i y
  have h3xy := e3 x y
  have h3xi := e3 x i
  have h3iy := e3 i y
  have h4xy := e4 x y
  have h4xi := e4 x i
  have h4iy := e4 i y
  clear e0 e1 e2 e3 e4
  unfold starts stops at *
  grind (splits := 60)
set_option maxHeartbeats 4000000 in
private theorem replace01 {M l i j r x y : ℕ} {u : ℕ → Bool} {R : ℕ → ℕ → Prop}
    (hli : l < i) (hij : i < j) (hjr : j < r) (hr : r ≤ M) (hxy : y < x)
    (ui : u i = false) (_uj : u j = true)
    (hp : starts M u l r x) (hq : stops M u l r y)
    (e0 : edgeConstraints M u R l i)
    (e1 : edgeConstraints M u R j r)
    (e2 : edgeConstraints M u R l j)
    (e3 : edgeConstraints M u R i r)
    (e4 : edgeConstraints M u R i j)
    (tr : R x i → R i y → R x y) : R x y := by
  have h0xy := e0 x y
  have h0xi := e0 x i
  have h0iy := e0 i y
  have h1xy := e1 x y
  have h1xi := e1 x i
  have h1iy := e1 i y
  have h2xy := e2 x y
  have h2xi := e2 x i
  have h2iy := e2 i y
  have h3xy := e3 x y
  have h3xi := e3 x i
  have h3iy := e3 i y
  have h4xy := e4 x y
  have h4xi := e4 x i
  have h4iy := e4 i y
  clear e0 e1 e2 e3 e4
  unfold starts stops at *
  grind (splits := 60)
set_option maxHeartbeats 4000000 in
private theorem replace10 {M l i j r x y : ℕ} {u : ℕ → Bool} {R : ℕ → ℕ → Prop}
    (hli : l < i) (hij : i < j) (hjr : j < r) (hr : r ≤ M) (hxy : y < x)
    (ui : u i = true) (uj : u j = false)
    (hp : starts M u i j x) (hq : stops M u i j y)
    (e0 : edgeConstraints M u R l i)
    (e1 : edgeConstraints M u R j r)
    (e2 : edgeConstraints M u R l j)
    (e3 : edgeConstraints M u R i r)
    (e4 : edgeConstraints M u R l r)
    (tr : R x i → R i y → R x y) : R x y := by
  have h0xy := e0 x y
  have h0xi := e0 x i
  have h0iy := e0 i y
  have h1xy := e1 x y
  have h1xi := e1 x i
  have h1iy := e1 i y
  have h2xy := e2 x y
  have h2xi := e2 x i
  have h2iy := e2 i y
  have h3xy := e3 x y
  have h3xi := e3 x i
  have h3iy := e3 i y
  have h4xy := e4 x y
  have h4xi := e4 x i
  have h4iy := e4 i y
  clear e0 e1 e2 e3 e4
  unfold starts stops at *
  grind (splits := 60)
set_option maxHeartbeats 4000000 in
private theorem replace11 {M l i j r x y : ℕ} {u : ℕ → Bool} {R : ℕ → ℕ → Prop}
    (hli : l < i) (hij : i < j) (hjr : j < r) (hr : r ≤ M) (hxy : y < x)
    (ui : u i = true) (_uj : u j = true)
    (hp : starts M u i r x) (hq : stops M u i r y)
    (e0 : edgeConstraints M u R l i)
    (e1 : edgeConstraints M u R j r)
    (e2 : edgeConstraints M u R l r)
    (e3 : edgeConstraints M u R i j)
    (e4 : edgeConstraints M u R l j)
    (tr : R x i → R i y → R x y) : R x y := by
  have h0xy := e0 x y
  have h0xi := e0 x i
  have h0iy := e0 i y
  have h1xy := e1 x y
  have h1xi := e1 x i
  have h1iy := e1 i y
  have h2xy := e2 x y
  have h2xi := e2 x i
  have h2iy := e2 i y
  have h3xy := e3 x y
  have h3xi := e3 x i
  have h3iy := e3 i y
  have h4xy := e4 x y
  have h4xi := e4 x i
  have h4iy := e4 i y
  clear e0 e1 e2 e3 e4
  unfold starts stops at *
  grind (splits := 60)
private theorem replaces_ascending {M u} {T U : Triangulation M u} (q : Quad M)
    (flip : Flip q T U)
    (dest : if u q.i then (q.a,q.r u) ∈ U.edges else (q.i,q.s u) ∈ U.edges)
    {x y : ℕ} (yx : y < x) (h : Needs T x y) : Forced U x y := by
  obtain ⟨z, hz, start, stop⟩ := h
  by_cases mem : z ∈ U.edges
  · exact .single ⟨z,mem,start,stop⟩
  have which : z = (q.a,q.r u) ∨ z = (q.i,q.s u) := by
    by_contra! hn
    exact mem ((flip.outside z hn.1 hn.2).mp hz)
  have side (l r : ℕ) (v : Valid M (l,r))
      (H : ((l = q.a ∨ l = q.r u) ∧ (r = q.i ∨ r = q.s u)) ∨
        ((r = q.a ∨ r = q.r u) ∧ (l = q.i ∨ l = q.s u))) : (l,r) ∈ U.edges := by
    rcases H with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact (flip.commonSide v h₁ h₂ (Or.inl rfl)).2
    · exact (flip.commonSide v h₁ h₂ (Or.inr rfl)).2
  have edges (l r : ℕ) (he : (l,r) ∈ U.edges) : edgeConstraints M u (Forced U) l r :=
    fun _ _ hp hq => .single ⟨(l,r),he,hp,hq⟩
  obtain ⟨l,i,j,r,li,ij,jr,bnd⟩ := q
  dsimp only at dest which side
  cases ui : u i <;> cases uj : u j
  · simp only [Quad.r,Quad.s,ui,uj,reduceCtorEq,if_false,if_true] at dest which side
    have old : z = (l,j) := which.resolve_right (fun eq => mem (eq ▸ dest))
    subst z
    apply replace00 li ij jr bnd yx ui uj start stop
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · exact edges _ _ dest
    · exact Relation.TransGen.trans
  · simp only [Quad.r,Quad.s,ui,uj,reduceCtorEq,if_false] at dest which side
    have old : z = (l,r) := which.resolve_right (fun eq => mem (eq ▸ dest))
    subst z
    apply replace01 li ij jr bnd yx ui uj start stop
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · exact edges _ _ dest
    · exact Relation.TransGen.trans
  · simp only [Quad.r,Quad.s,ui,uj,reduceCtorEq,if_false,if_true] at dest which side
    have old : z = (i,j) := which.resolve_left (fun eq => mem (eq ▸ dest))
    subst z
    apply replace10 li ij jr bnd yx ui uj start stop
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · exact edges _ _ dest
    · exact Relation.TransGen.trans
  · simp only [Quad.r,Quad.s,ui,uj,if_true] at dest which side
    have old : z = (i,r) := which.resolve_left (fun eq => mem (eq ▸ dest))
    subst z
    apply replace11 li ij jr bnd yx ui uj start stop
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · apply edges; apply side <;> first | (constructor <;> dsimp <;> omega) | tauto
    · exact edges _ _ dest
    · exact Relation.TransGen.trans
theorem upFlip_forced {M u} {T U : Triangulation M u} (f : UpFlip T U) {b a : ℕ}
    (hab : a < b) (h : Forced T b a) : Forced U b a := by
  obtain ⟨q,flip,orient⟩ := f
  have hdir := oriented_quad u q
  have dest : if u q.i then (q.a,q.r u) ∈ U.edges else (q.i,q.s u) ∈ U.edges := by
    grind
  have hd := forced_down h hab
  clear h hab
  induction hd with
  | single e => exact replaces_ascending q flip dest e.2 e.1
  | tail _ e ih => exact ih.trans (replaces_ascending q flip dest e.2 e.1)
end Reading

section
section
variable {I G : Type*} [Group G] {M : CoxeterMatrix I} (cs : CoxeterSystem M G)
def weak (x y : G) : Prop := cs.length x + cs.length (x⁻¹ * y) = cs.length y
private theorem length_bound (x z : G) :
    cs.length z ≤ cs.length x + cs.length (x⁻¹ * z) := by
  simpa using cs.length_mul_le x (x⁻¹ * z)
theorem weak_antisymm {x y : G} (h : weak cs x y) (k : weak cs y x) : x = y := by
  unfold weak at *
  have h0 : cs.length (x⁻¹ * y) = 0 := by omega
  exact inv_mul_eq_one.mp (cs.length_eq_zero_iff.mp h0)
theorem first_simple_step {x y : G} (h : weak cs x y) (ne : x ≠ y) :
    ∃ i : I, cs.length (x * cs.simple i) = cs.length x + 1 ∧
      weak cs x (x * cs.simple i) ∧ weak cs (x * cs.simple i) y := by
  have hne : x⁻¹ * y ≠ 1 := fun e => ne (inv_mul_eq_one.mp e)
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
  have desc := (cs.isLeftDescent_iff).mp hi
  have cancel : (x * cs.simple i)⁻¹ * y = cs.simple i * (x⁻¹ * y) := by
    simp [mul_assoc, cs.inv_simple]
  have hb := length_bound cs (x * cs.simple i) y
  rw [cancel] at hb
  have ha := cs.length_mul_le x (cs.simple i)
  rw [cs.length_simple] at ha
  unfold weak at h ⊢
  refine ⟨i, by omega, ?_, ?_⟩
  · simp only [inv_mul_cancel_left, cs.length_simple]
    omega
  · rw [cancel]
    omega
end
end

namespace Reading
open Polygon TypeB
private theorem rank_shift {n : ℕ} (x : Letter n) : letterRank x = (rankEquiv n x).val + 1 := by
  rcases x with ⟨⟨k,b⟩,hk⟩
  change k < n at hk
  cases b <;> simp [letterRank,rankEquiv] <;> omega
private theorem rank_agree {n : ℕ} (x : Rnk n) (hx : 0 < x.val+1) (hy : x.val+1 < 2*n+1) :
    rankEquiv n (rankLetter (x.val+1) hx hy) = x := by
  apply Fin.ext
  have h := rank_shift (rankLetter (x.val+1) hx hy)
  rw [rank_letterRank] at h
  omega
noncomputable def signedClock {n : ℕ} (g : Grp n) : Clock (2*n+1) where
  time := sweepTime (coxeterSignedEquiv n g)
  positive x a b := (sweepTime_bounds _ x a b).1
  inj p q a b c d eq := sweepTime_inj _ ⟨a,b⟩ ⟨c,d⟩ eq
theorem clock_rank {n : ℕ} (g : Grp n) (x : Rnk n) :
    (signedClock g).time (x.val+1) = (rankPerm n g⁻¹ x).val + 1 := by
  have hx : 0 < x.val+1 := by omega
  have hy : x.val+1 < 2*n+1 := by have := x.isLt; omega
  let a := rankLetter (x.val+1) hx hy
  change sweepTime _ _ = _
  rw [sweepTime,dif_pos ⟨hx,hy⟩,rank_shift]
  change (rankEquiv n ((representation n g).symm a)).val + 1 = _
  have H := rankPerm_rank g⁻¹ a
  rw [show rankEquiv n a = x from rank_agree x hx hy,map_inv (representation n)] at H
  exact congrArg (fun k : Rnk n => k.val+1) H.symm
theorem clkValue {n : ℕ} (g : Grp n) (x : Rnk n) :
    (signedClock g).time ((rankPerm n g x).val+1) = x.val+1 := by simp [clock_rank]
private theorem clock_outer {n : ℕ} (g : Grp n) {x : ℕ} (h : ¬Inside (2*n+1) x) :
    (signedClock g).time x = 0 := by
  change sweepTime _ _ = _
  exact dif_neg h
private theorem clock_ext {M : ℕ} {v w : Clock M} (eq : ∀ x, v.time x = w.time x) : v=w := by
  cases v; cases w
  congr 1
  exact funext eq
theorem clock_simple {n : ℕ} (g : Grp n) (i : Fin n) :
    let k := i.val+1
    let l := 2*n-1-i.val
    signedClock (g*(csB n).simple i) =
      if k=l then (signedClock g).swap k (by omega)
      else ((signedClock g).swap k (by omega)).swap l (by have := i.isLt; omega) := by
  dsimp only
  have hi := i.isLt
  split
  all_goals
    apply clock_ext
    intro x
    by_cases hx : Inside (2*n+1) x
    · obtain ⟨lo,high⟩ := hx
      let y : Rnk n := ⟨x-1,by omega⟩
      have eq : x=y.val+1 := by dsimp [y]; omega
      rw [eq,clock_rank,mul_inv_rev,(csB n).inv_simple,map_mul,Equiv.Perm.mul_apply,simple_rank_val]
      simp only [Clock.swap,clock_rank,swapTick]
      split_ifs <;> omega
    · rw [clock_outer _ hx]
      simp only [Clock.swap,clock_outer g hx,swapTick]
      split_ifs <;> omega
theorem pos_before_simple {n : ℕ} {g : Grp n} {i : Fin n}
    (asc : (csB n).length (g*(csB n).simple i) = (csB n).length g + 1) :
    rankPerm n g (loRank i) < rankPerm n g (hiRank i) := by
  have weak : (csB n).length g + (csB n).length (g⁻¹*(g*(csB n).simple i)) =
      (csB n).length (g*(csB n).simple i) := by rw [inv_mul_cancel_left,(csB n).length_simple]; exact asc.symm
  have ordered := (weak_iff_oneLine g _).mp weak
  let a := rankPerm n g (loRank i)
  let b := rankPerm n g (hiRank i)
  change a<b
  have ne : a ≠ b := (rankPerm n g).injective.ne (show loRank i ≠ hiRank i by
    intro h; have := congrArg Fin.val h; dsimp [loRank,hiRank] at this; omega)
  by_contra! no
  have first : before g a b := by simp [a,b,before,loRank,hiRank,Fin.lt_def]
  have blocked := ordered b a (lt_of_le_of_ne no ne.symm) first
  change rankPerm n ((g*(csB n).simple i)⁻¹) (rankPerm n g (loRank i)) <
    rankPerm n ((g*(csB n).simple i)⁻¹) (rankPerm n g (hiRank i)) at blocked
  rw [mul_inv_rev,(csB n).inv_simple,map_mul] at blocked
  simp [map_inv] at blocked
  have left : rankPerm n ((csB n).simple i) (loRank i) = hiRank i := by
    apply Fin.ext
    rw [simple_rank_val]
    simp [loRank,hiRank]
  have right : rankPerm n ((csB n).simple i) (hiRank i) = loRank i := by
    rw [←left,←Equiv.Perm.mul_apply,←map_mul,(csB n).simple_mul_simple_self,map_one]
    rfl
  exact (not_lt_of_ge (show loRank i ≤ hiRank i from Nat.le_succ _)) (left ▸ right ▸ blocked)
theorem signed_simple_up {n : ℕ} (g : Grp n) (i : Fin n) (u : ℕ → Bool)
    (asc : (csB n).length (g*(csB n).simple i) = (csB n).length g + 1) :
    ∃ T, ((signedClock g).tri u = T ∨ UpFlip ((signedClock g).tri u) T) ∧
      (T = (signedClock (g*(csB n).simple i)).tri u ∨ UpFlip T ((signedClock (g*(csB n).simple i)).tri u)) := by
  let v := signedClock g
  let a := rankPerm n g (loRank i)
  let b := rankPerm n g (hiRank i)
  let k := i.val+1
  let l := 2*n-1-i.val
  have hi := i.isLt
  have lo : a.val < b.val := pos_before_simple asc
  have int (x : Rnk n) : Inside (2*n+1) (x.val+1) := ⟨by omega,by have := x.isLt; omega⟩
  have ta : v.time (a.val+1) = k := clkValue g (loRank i)
  have tb : v.time (b.val+1) = k+1 := clkValue g (hiRank i)
  have ex := exchange_swap v (int a) (int b) (show v.time (a.val+1)+1=v.time (b.val+1) by omega)
  let mid := v.swap k (by dsimp [k]; omega)
  have ex' : Exchange v mid (a.val+1) (b.val+1) := by simpa only [ta] using ex
  have f := adjacent_swap_up (u:=u) (by omega : a.val+1 < b.val+1) ex'
  refine ⟨mid.tri u,f,?_⟩
  rw [clock_simple]
  by_cases cent : k=l
  · rw [if_pos cent]
    exact Or.inl rfl
  · rw [if_neg cent]
    let c := oppositeRank b
    let d := oppositeRank a
    have cl : c.val < d.val := (oppositeRank_lt b a).mpr lo
    have ct : v.time (c.val+1) = l := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (hiRank i))).val+1) = l
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,hiRank]; omega
    have dt : v.time (d.val+1) = l+1 := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (loRank i))).val+1) = l+1
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,loRank]
    have kl : k+1<l := by dsimp [k,l] at *; omega
    have cm : mid.time (c.val+1) = l := by change swapTick k _ = l; rw [ct]; unfold swapTick; split_ifs <;> omega
    have dm : mid.time (d.val+1) = l+1 := by change swapTick k _ = l+1; rw [dt]; unfold swapTick; split_ifs <;> omega
    have e := exchange_swap mid (int c) (int d) (show mid.time (c.val+1)+1=mid.time (d.val+1) by omega)
    have endex : Exchange mid (mid.swap l (by omega)) (c.val+1) (d.val+1) := by simpa only [cm] using e
    exact adjacent_swap_up (u:=u) (by omega : c.val+1 < d.val+1) endex
theorem weak_up_path {n : ℕ} (g h : Grp n) (u : ℕ → Bool) (gh : weak (csB n) g h) :
    Relation.ReflTransGen UpFlip ((signedClock g).tri u) ((signedClock h).tri u) := by
  by_cases eq : g=h
  · subst h; exact .refl
  obtain ⟨i,asc,_,tail⟩ := first_simple_step (csB n) gh eq
  obtain ⟨T,first,second⟩ := signed_simple_up g i u asc
  have lift {S U : Triangulation (2*n+1) u} (f : S=U ∨ UpFlip S U) :
      Relation.ReflTransGen UpFlip S U := f.elim (fun e => e ▸ .refl) Relation.ReflTransGen.single
  exact ((lift first).trans (lift second)).trans (weak_up_path _ h u tail)
termination_by (csB n).length h - (csB n).length g
decreasing_by unfold weak at tail; omega
end Reading

namespace TypeB
open scoped symmDiff
private theorem card_toggle_lt {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    (s ∆ {a}).card < s.card ↔ a ∈ s := by
  by_cases h : a ∈ s
  · have he : s ∆ {a} = s.erase a := by
      ext x; by_cases hx : x = a <;> simp_all [Finset.mem_symmDiff,and_comm]
    simp only [he,h,iff_true]; exact Finset.card_erase_lt_of_mem h
  · have he : s ∆ {a} = insert a s := by
      ext x; by_cases hx : x = a <;> simp_all [Finset.mem_symmDiff]
    simp [he,h]
theorem left_descent_iff {n : ℕ} (w : Grp n) (i : Fin n) :
    (csB n).length ((csB n).simple i * w) < (csB n).length w ↔ before w (hiRank i) (loRank i) := by
  have h (v : Grp n) : (separatingWalls v 1).card = (csB n).length v := by
    simpa only [mul_one,CoxeterSystem.length_inv] using (length_inv_mul_eq_wall_card v 1).symm
  have hf : separatingWalls ((w⁻¹)*(csB n).simple i) 1 =
      separatingWalls w⁻¹ 1 ∆ {crossedWall w⁻¹ i} := walls_step .. 
  have hg : ((w⁻¹)*(csB n).simple i)⁻¹ = (csB n).simple i * w := by rw [mul_inv_rev,CoxeterSystem.inv_simple,inv_inv]
  rw [←hg,CoxeterSystem.length_inv,←h,←(csB n).length_inv w,←h w⁻¹,hf,card_toggle_lt]
  unfold crossedWall
  rw [mem_separatingWalls]
  have hlt : before w⁻¹ (rankPerm n w⁻¹ (loRank i)) (rankPerm n w⁻¹ (hiRank i)) := by
    simpa [before] using (show loRank i < hiRank i from Nat.lt_succ_self _)
  have hn : rankPerm n w⁻¹ (hiRank i) ≠ rankPerm n w⁻¹ (loRank i) :=
    (rankPerm n w⁻¹).injective.ne (show hiRank i ≠ loRank i by intro e; have := congrArg Fin.val e; dsimp [hiRank,loRank] at this; omega)
  unfold separates
  simp only [hlt,true_iff]
  simp only [before,inv_one,map_one,Equiv.Perm.one_apply]
  exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hn, fun h => not_lt_of_gt h⟩
def preservesCut {n : ℕ} (i : Fin n) (w : Grp n) : Prop :=
  ∀ x : Rnk n, (rankPerm n w x).val ≤ i.val ↔ x.val ≤ i.val
theorem preservesCut_mul {n : ℕ} (i : Fin n) {u v : Grp n}
    (hu : preservesCut i u) (hv : preservesCut i v) : preservesCut i (u*v) := by
  intro x; rw [map_mul,Equiv.Perm.mul_apply,hu,hv]
theorem preservesCut_simple {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    preservesCut i ((csB n).simple j) := by
  intro x
  rw [simple_rank_val]
  have hi := i.isLt; have hj := j.isLt; have hx := x.isLt
  have he : j.val ≠ i.val := fun e => h (Fin.ext e)
  split_ifs <;> omega
theorem preservesCut_word {n : ℕ} (i : Fin n) (l : List (Fin n)) (h : i ∉ l) :
    preservesCut i ((csB n).wordProd l) := by
  induction l with
  | nil => intro x; simp
  | cons j l ih =>
    rw [CoxeterSystem.wordProd_cons]
    exact preservesCut_mul i (preservesCut_simple (by grind)) (ih (by grind))
theorem cut_no_descent {n : ℕ} {i : Fin n} {w : Grp n} (h : preservesCut i w) :
    ¬before w (hiRank i) (loRank i) := by
  have hl : (rankPerm n w⁻¹ (loRank i)).val ≤ i.val := (h _).mp (by simp [loRank])
  have hh : ¬(rankPerm n w⁻¹ (hiRank i)).val ≤ i.val := by
    intro hm
    have := (h _).mpr hm
    simpa [hiRank] using this
  exact fun e => hh (le_trans (Nat.le_of_lt (Fin.lt_def.mp e)) hl)
end TypeB

namespace TypeB
def avoids {N : ℕ} (upper : Fin N → Prop) (time : Equiv.Perm (Fin N)) : Prop :=
  ∀ a b c, a < b → b < c → time c < time a →
    (upper b → time c < time b) ∧ (¬upper b → time b < time a)
theorem avoids_relabel {N : ℕ} (U V : Fin N → Prop) (p g : Equiv.Perm (Fin N))
    (hu : ∀ a b c, a<b → b<c → g a<g b → g b<g c → (U b ↔ V (g b)))
    (hs : ∀ a b, a<b → g b<g a →
      (0 < a.val → (U a ↔ p b<p a)) ∧ (b.val+1 < N → (U b ↔ p a<p b)))
    (hv : avoids V (p * g⁻¹)) : avoids U p := by
  intro a b c hab hbc hca
  rcases (g.injective.ne hab.ne).lt_or_gt with hab'|hba'
  · rcases (g.injective.ne hbc.ne).lt_or_gt with hbc'|hcb'
    · have h := hv (g a) (g b) (g c) hab' hbc'
      simp only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at h
      exact ⟨fun hU => (h hca).1 ((hu _ _ _ hab hbc hab' hbc').mp hU),
        fun hn => (h hca).2 (fun hV => hn ((hu _ _ _ hab hbc hab' hbc').mpr hV))⟩
    · have h := (hs _ _ hbc hcb').1 (by have := Fin.lt_def.mp hab; omega)
      have hn := p.injective.ne hbc.ne
      exact ⟨h.mp, fun hU => lt_trans (lt_of_le_of_ne (le_of_not_gt fun e => hU (h.mpr e)) hn) hca⟩
  · have h := (hs _ _ hab hba').2 (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)
    have hn := p.injective.ne hab.ne.symm
    exact ⟨fun hU => hca.trans (h.mp hU), fun hU => lt_of_le_of_ne (le_of_not_gt fun e => hU (h.mpr e)) hn⟩
theorem avoids_separates_cut {N : ℕ} {U : Fin N → Prop} {p : Equiv.Perm (Fin N)}
    {l h : Fin N} (hadj : h.val=l.val+1) (hup : 0<l.val → U l)
    (hdown : h.val+1<N → ¬U h) (hp : avoids U p) (hpos : p l < p h)
    {a c : Fin N} (ha : a ≤ l) (hc : h ≤ c) : p a < p c := by
  have hlh : l<h := Fin.lt_def.mpr (by omega)
  have hac : a<c := lt_of_le_of_lt ha (lt_of_lt_of_le hlh hc)
  rcases (p.injective.ne hac.ne).lt_or_gt with h|hca
  · exact h
  exfalso
  have hcl : p c < p l := by
    rcases ha.lt_or_eq with hal|rfl
    · exact (hp a l c hal (lt_of_lt_of_le hlh hc) hca).1 (hup (by have := Fin.lt_def.mp hal; omega))
    · exact hca
  rcases hc.lt_or_eq with hhc|rfl
  · exact hpos.not_gt ((hp l h c hlh hhc hcl).2 (hdown (by have := Fin.lt_def.mp hhc; have := c.isLt; omega)))
  · exact hpos.not_gt hcl
private theorem cutImage {N : ℕ} (p : Equiv.Perm (Fin N)) (l : Fin N)
    (hs : ∀ x y, x ≤ l → l < y → p x < p y) : ∀ x, p x ≤ l ↔ x ≤ l := by
  classical
  let S := Finset.Iic l
  have hout (x : Fin N) (hx : l < x) : l < p x := by
    by_contra! hp
    have sub : S.image p ⊆ S := by
      grind
    have eq : S.image p = S := Finset.eq_of_subset_of_card_le sub
      (Finset.card_image_of_injective S p.injective).ge
    have mem : p x ∈ S.image p := by rw [eq]; exact Finset.mem_Iic.mpr hp
    obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp mem
    exact hx.not_ge (p.injective hax ▸ Finset.mem_Iic.mp ha)
  have sub : S.image p.symm ⊆ S := by
    grind [Equiv.apply_symm_apply]
  have eq : S.image p.symm = S := Finset.eq_of_subset_of_card_le sub
    (Finset.card_image_of_injective S p.symm.injective).ge
  intro x
  constructor
  · intro h; exact le_of_not_gt fun e => (hout _ e).not_ge h
  · intro h
    obtain ⟨a,ha,hax⟩ := Finset.mem_image.mp (show x ∈ S.image p.symm by rw [eq]; exact Finset.mem_Iic.mpr h)
    rw [←hax,Equiv.apply_symm_apply]; exact Finset.mem_Iic.mp ha
theorem cut_of_avoids {n : ℕ} (w : Grp n) (i : Fin n) (U : Rnk n → Prop)
    (hu : 0 < i.val → U (loRank i)) (hd : (hiRank i).val+1<2*n → ¬U (hiRank i))
    (ha : avoids U (rankPerm n w⁻¹)) (hn : ¬before w (hiRank i) (loRank i)) :
    preservesCut i w := by
  have hne : rankPerm n w⁻¹ (loRank i) ≠ rankPerm n w⁻¹ (hiRank i) :=
    (rankPerm n w⁻¹).injective.ne (show loRank i < hiRank i from Nat.lt_succ_self _).ne
  have hp := lt_of_le_of_ne (le_of_not_gt hn) hne
  have h := cutImage (rankPerm n w⁻¹) (loRank i) (fun x y hx hy =>
    avoids_separates_cut (l := loRank i) (h := hiRank i) rfl hu hd ha hp hx
      (show (hiRank i).val ≤ y.val from Fin.lt_def.mp hy))
  intro x
  have he := h (rankPerm n w x)
  change rankPerm n w x ≤ loRank i ↔ x ≤ loRank i
  simpa only [map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] using he.symm
end TypeB

namespace TypeB
def fullWord {n : ℕ} (ω : List (Fin n)) : Prop := ω.Nodup ∧ ∀ i, i∈ω
theorem full_rotate {n : ℕ} {i : Fin n} {t : List (Fin n)} (hf : fullWord (i::t)) :
    fullWord (t++[i]) := by
  rcases hf with ⟨hn,ha⟩
  exact ⟨by simp [List.nodup_append,List.disjoint_left] at hn ⊢; exact ⟨hn.2,fun x hx e => hn.1 (e ▸ hx)⟩,
    by intro j; simpa [or_comm] using ha j⟩
def edgeNumber (n k : ℕ) := min k (2*n-2-k)
def upperRank {n : ℕ} (ω : List (Fin n)) (x : Rnk n) : Prop :=
  (ω.map Fin.val).idxOf (edgeNumber n x.val) < (ω.map Fin.val).idxOf (edgeNumber n (x.val-1))
private noncomputable abbrev S {n : ℕ} (i : Fin n) := rankPerm n ((csB n).simple i)
theorem reflected_pair {n : ℕ} (i : Fin n) (a b : Rnk n) (hab : a < b)
    (hr : S i b < S i a) :
    (a=loRank i ∧ b=hiRank i) ∨ (a=oppositeRank (hiRank i) ∧ b=oppositeRank (loRank i)) := by
  have h (z : Rnk n) := simple_rank_val i z
  change (S i b).val < (S i a).val at hr
  change a.val < b.val at hab
  rw [h,h] at hr
  simp only [← Fin.val_inj,loRank,hiRank,oppositeRank]
  have := a.isLt; have := b.isLt; have := i.isLt
  split_ifs at hr <;> omega
theorem simple_moves_pair {n : ℕ} (i : Fin n) {a b : Rnk n} (hab : a < b) (hr : S i b < S i a) :
    S i a = b ∧ S i b = a := by
  have hl : S i (loRank i) = hiRank i := by
    apply Fin.ext
    rw [simple_rank_val]
    simp [loRank,hiRank]
  have hh : S i (hiRank i) = loRank i := by
    rw [←hl,←Equiv.Perm.mul_apply,←map_mul,CoxeterSystem.simple_mul_simple_self,map_one]
    rfl
  rcases reflected_pair i a b hab hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hl,hh⟩
  · exact ⟨(rankPerm_opposite ..).trans (congrArg _ hh),(rankPerm_opposite ..).trans (congrArg _ hl)⟩
private theorem edge_sides {n : ℕ} (i : Fin n) (x : Rnk n) (h₀ : 0<x.val) (hN : x.val+1<2*n) :
    let r := edgeNumber n x.val
    let l := edgeNumber n (x.val-1)
    r<n ∧ l<n ∧ r ≠ l ∧ ((S i x).val > x.val ↔ r=i.val) ∧ ((S i x).val < x.val ↔ l=i.val) := by
  simp only [edgeNumber,simple_rank_val]
  have := i.isLt
  simp only [min_def]
  split_ifs <;> omega
private theorem rotated_indices {n : ℕ} {i : Fin n} {t : List (Fin n)}
    (hf : fullWord (i::t)) (k : ℕ) (hk : k<n) :
    (t.map Fin.val).idxOf k < t.length ↔ k≠i.val := by
  have hn : i∉t := (List.nodup_cons.mp hf.1).1
  have hall := hf.2 ⟨k,hk⟩
  rw [←List.length_map (f := Fin.val),List.idxOf_lt_length_iff]
  simp only [List.mem_map]
  constructor
  · rintro ⟨j,hj,rfl⟩ h
    exact hn (Fin.ext h ▸ hj)
  · intro h
    exact ⟨⟨k,hk⟩,(List.mem_cons.mp hall).resolve_left (fun e => h (congrArg Fin.val e)),rfl⟩
private theorem priority {n : ℕ} {i : Fin n} {t : List (Fin n)}
    (hf : fullWord (i::t)) {a b : ℕ} (ha : a<n) (hb : b<n) (hne : a≠b) :
    let base := t.map Fin.val
    let old := (i::t).map Fin.val
    let new := (t++[i]).map Fin.val
    (old.idxOf a < old.idxOf b ↔ if a=i.val then True else if b=i.val then False else base.idxOf a<base.idxOf b) ∧
    (new.idxOf a < new.idxOf b ↔ if a=i.val then False else if b=i.val then True else base.idxOf a<base.idxOf b) := by
  have ha' := rotated_indices hf a ha
  have hb' := rotated_indices hf b hb
  have hn : i.val ∉ t.map Fin.val := by
    intro hm
    have := List.idxOf_lt_length_of_mem hm
    simp only [List.length_map] at this
    exact (rotated_indices hf _ i.isLt).mp this rfl
  have mem (k : ℕ) (hk : k<n) (hki : k≠i.val) : k∈t.map Fin.val :=
    List.idxOf_lt_length_iff.mp (by simpa only [List.length_map] using (rotated_indices hf _ hk).mpr hki)
  by_cases he : a=i.val
  · subst a
    have hbi : b≠i.val := hne.symm
    have hh := hb'.mpr hbi
    simp [List.idxOf_cons_ne _ hne,List.idxOf_append_of_notMem hn,
      List.idxOf_append_of_mem (mem b hb hbi),hh.le]
  · by_cases he' : b=i.val
    · subst b
      have hh := ha'.mpr he
      simp [List.idxOf_cons_ne _ (Ne.symm he),List.idxOf_append_of_notMem hn,
        List.idxOf_append_of_mem (mem a ha he),he,hh]
    · simp [List.idxOf_cons_ne _ (Ne.symm he),List.idxOf_cons_ne _ (Ne.symm he'),
        List.idxOf_append_of_mem (mem a ha he),List.idxOf_append_of_mem (mem b hb he'),he,he']
theorem upper_rotation {n : ℕ} {i : Fin n} {t : List (Fin n)}
    (hf : fullWord (i::t)) (x : Rnk n) (h₀ : 0 < x.val) (hN : x.val+1 < 2*n) :
    (S i x ≠ x → (upperRank (i::t) x ↔ x < S i x) ∧ (upperRank (t++[i]) x ↔ S i x < x)) ∧
    (S i x = x → (upperRank (i::t) x ↔ upperRank (t++[i]) x)) := by
  obtain ⟨hr,hl,hne,hu,hd⟩ := edge_sides i x h₀ hN
  obtain ⟨ho,hn⟩ := priority hf hr hl hne
  unfold upperRank
  rw [ho,hn]
  rcases lt_trichotomy x (S i x) with h|h|h
  · simp [hu.mp h,show edgeNumber n (x.val-1) ≠ i.val from fun e => (hd.mpr e).not_gt h,h,h.not_gt,h.ne.symm]
  · have h₁ : edgeNumber n x.val ≠ i.val := fun e => (hu.mpr e).ne (congrArg Fin.val h)
    have h₂ : edgeNumber n (x.val-1) ≠ i.val := fun e => (hd.mpr e).ne (congrArg Fin.val h.symm)
    simp only [if_neg h₁,if_neg h₂]
    exact ⟨fun he => (he h.symm).elim, fun _ => trivial⟩
  · simp [hd.mp h,show edgeNumber n x.val ≠ i.val from fun e => (hu.mpr e).not_gt h,h,h.not_gt,h.ne]
end TypeB

namespace TypeB
private noncomputable abbrev G {n : ℕ} (i : Fin n) := rankPerm n ((csB n).simple i)
private theorem gi {n : ℕ} (i : Fin n) : (G i)⁻¹ = G i := by
  rw [←map_inv,CoxeterSystem.inv_simple]
private theorem gg {n : ℕ} (i : Fin n) (x : Rnk n) : G i (G i x) = x := by
  rw [←Equiv.Perm.mul_apply,←map_mul,CoxeterSystem.simple_mul_simple_self,map_one]
  rfl
private theorem transfer_color {n : ℕ} {i : Fin n} {t : List (Fin n)} (hf : fullWord (i::t))
    (x : Rnk n) (z₁ : 0 < x.val) (z₂ : x.val+1 < 2*n)
    (s₁ : 0 < (G i x).val) (s₂ : (G i x).val+1 < 2*n) :
    upperRank (i::t) x ↔ upperRank (t++[i]) (G i x) := by
  by_cases he : G i x = x
  · rw [he]; exact (upper_rotation hf x z₁ z₂).2 he
  have he' : G i (G i x) ≠ G i x := (G i).injective.ne he
  rw [((upper_rotation hf x z₁ z₂).1 he).1,
      ((upper_rotation hf (G i x) s₁ s₂).1 he').2,gg]
private theorem swapped_time {n : ℕ} {i : Fin n} {w : Grp n}
    (h : before w (hiRank i) (loRank i)) (a b : Rnk n) (hab : a<b) (hg : G i b < G i a) :
    before w b a := by
  rcases reflected_pair i a b hab hg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · simpa only [before,rankPerm_opposite,oppositeRank_lt] using! h
theorem avoids_take {n : ℕ} {i : Fin n} {t : List (Fin n)} (hf : fullWord (i::t)) (w : Grp n)
    (h : before w (hiRank i) (loRank i)) :
    avoids (upperRank (i::t)) (rankPerm n w⁻¹) ↔
    avoids (upperRank (t++[i])) (rankPerm n (((csB n).simple i*w)⁻¹)) := by
  let p := rankPerm n w⁻¹
  let g := G i
  let U := upperRank (i::t)
  let V := upperRank (t++[i])
  have h₁ (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hag : g a<g b) (hbg : g b<g c) :
      U b ↔ V (g b) := transfer_color hf b (by have := Fin.lt_def.mp hab; omega)
        (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)
        (by change 0 < (g b).val; have := Fin.lt_def.mp hag; omega)
        (by change (g b).val+1 < 2*n; have := Fin.lt_def.mp hbg; have := (g c).isLt; omega)
  have h₂ (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hag : g a<g b) (hbg : g b<g c) :
      V b ↔ U (g b) := by
    have := h₁ (g a) (g b) (g c) hag hbg
    simpa only [g,gg] using! (this (by simpa only [g,gg] using hab) (by simpa only [g,gg] using hbc)).symm
  have hm (a b : Rnk n) (hab : a<b) (hg : g b < g a) := simple_moves_pair i hab hg
  have hp (a b : Rnk n) (hab : a<b) (hg : g b < g a) : p b < p a := swapped_time h _ _ hab hg
  have hpre (a b : Rnk n) (hab : a<b) (hg : g b<g a) :
      (0 < a.val → (U a ↔ p b<p a)) ∧ (b.val+1 < 2*n → (U b ↔ p a<p b)) := by
    obtain ⟨ha,hb⟩ := hm _ _ hab hg
    constructor
    · intro z
      have ar := ((upper_rotation hf a z (by have := b.isLt; have := Fin.lt_def.mp hab; omega)).1
        (show G i a ≠ a from ha.trans_ne hab.ne.symm)).1
      change upperRank (i::t) a ↔ _
      rw [ar,ha]
      exact iff_of_true hab (hp _ _ hab hg)
    · intro z
      have br := ((upper_rotation hf b (by have := Fin.lt_def.mp hab; omega) z).1
        (show G i b ≠ b from hb.trans_ne hab.ne)).1
      change upperRank (i::t) b ↔ _
      rw [br,hb]
      exact iff_of_false hab.not_gt (hp _ _ hab hg).not_gt
  have hpost (a b : Rnk n) (hab : a<b) (hg : g b<g a) :
      (0 < a.val → (V a ↔ (p*g) b<(p*g) a)) ∧ (b.val+1 < 2*n → (V b ↔ (p*g) a<(p*g) b)) := by
    obtain ⟨ha,hb⟩ := hm _ _ hab hg
    simp only [Equiv.Perm.mul_apply, (show g a = b from ha), (show g b = a from hb)]
    constructor
    · intro z
      have ar := ((upper_rotation hf a z (by have := b.isLt; have := Fin.lt_def.mp hab; omega)).1
        (show G i a ≠ a from ha.trans_ne hab.ne.symm)).2
      change upperRank (t++[i]) a ↔ _
      rw [ar,ha]
      exact iff_of_false hab.not_gt (hp _ _ hab hg).not_gt
    · intro z
      have br := ((upper_rotation hf b (by have := Fin.lt_def.mp hab; omega) z).1
        (show G i b ≠ b from hb.trans_ne hab.ne)).2
      change upperRank (t++[i]) b ↔ _
      rw [br,hb]
      exact iff_of_true hab (hp _ _ hab hg)
  rw [mul_inv_rev,CoxeterSystem.inv_simple,map_mul]
  change avoids U p ↔ avoids V (p*g)
  have hgi : g⁻¹=g := gi i
  constructor
  · intro hv
    apply avoids_relabel V U (p*g) g h₂ hpost
    simpa [mul_assoc] using hv
  · intro hv
    apply avoids_relabel U V p g h₁ hpre
    simpa only [hgi] using hv
private theorem cut_order {n : ℕ} {i : Fin n} {w : Grp n} (h : preservesCut i w)
    (a b : Rnk n) (ha : a.val ≤ i.val) (hb : i.val < b.val) : before w a b := by
  have h₁ := h (rankPerm n w⁻¹ a)
  have h₂ := h (rankPerm n w⁻¹ b)
  simp only [map_inv,Equiv.Perm.inv_def,Equiv.apply_symm_apply] at h₁ h₂
  have hl := h₁.mp ha
  have ht := h₂.not.mp hb.not_ge
  change (rankPerm n w⁻¹ a).val < (rankPerm n w⁻¹ b).val
  rw [map_inv]
  exact Nat.lt_of_le_of_lt hl (Nat.lt_of_not_ge ht)
theorem avoids_skip {n : ℕ} {i : Fin n} {t : List (Fin n)} (hf : fullWord (i::t)) (w : Grp n)
    (hcut : preservesCut i w) : avoids (upperRank (i::t)) (rankPerm n w⁻¹) ↔
    avoids (upperRank (t++[i])) (rankPerm n w⁻¹) := by
  have fixed (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hca : before w c a) : G i b = b := by
    have block : ¬(a.val ≤ i.val ∧ i.val < c.val) := fun ⟨ha,hc⟩ => hca.not_gt (cut_order hcut _ _ ha hc)
    have hr : before w (oppositeRank a) (oppositeRank c) := by
      simpa only [before,rankPerm_opposite,oppositeRank_lt] using! hca
    have mirror : ¬((oppositeRank c).val ≤ i.val ∧ i.val < (oppositeRank a).val) :=
      fun ⟨hc,ha⟩ => hr.not_gt (cut_order hcut _ _ hc ha)
    change ¬(2*n-1-c.val ≤ i.val ∧ i.val < 2*n-1-a.val) at mirror
    have hab' := Fin.lt_def.mp hab; have hbc' := Fin.lt_def.mp hbc
    apply Fin.ext
    rw [simple_rank_val]
    split_ifs <;> omega
  have he (a b c : Rnk n) (hab : a<b) (hbc : b<c) (hca : before w c a) :
      upperRank (i::t) b ↔ upperRank (t++[i]) b :=
    (upper_rotation hf b (by have := Fin.lt_def.mp hab; omega)
      (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)).2 (fixed _ _ _ hab hbc hca)
  constructor <;> intro hv a b c hab hbc hca
  · rw [←he _ _ _ hab hbc hca]; exact hv _ _ _ hab hbc hca
  · rw [he _ _ _ hab hbc hca]; exact hv _ _ _ hab hbc hca
end TypeB

namespace Coxeter
abbrev system (n : ℕ) := (CoxeterMatrix.B n).toCoxeterSystem
abbrev W (n : ℕ) := (CoxeterMatrix.B n).Group
def weakLE {n : ℕ} (u w : W n) : Prop :=
  (system n).length u + (system n).length (u⁻¹ * w) = (system n).length w
def sortable {n : ℕ} (ω : List (Fin n)) (w : W n) : Prop :=
  ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B => B ⊆ A) ∧
    (system n).IsReduced (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) ∧
    (system n).wordProd (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) = w
end Coxeter

namespace TypeB
def blockTrace {n : ℕ} (ω : List (Fin n)) (A : Finset (Fin n)) :=
  ω.map fun i => (i,decide (i∈A))
def selected {n : ℕ} : List (Fin n × Bool) → List (Fin n)
  | [] => []
  | (i,true)::t => i :: selected t
  | (_,false)::t => selected t
def greedyTrace {n : ℕ} : List (Fin n × Bool) → Grp n → Prop
  | [], w => w=1
  | (i,true)::t, w => before w (hiRank i) (loRank i) ∧ greedyTrace t ((csB n).simple i * w)
  | (i,false)::t, w => ¬before w (hiRank i) (loRank i) ∧ greedyTrace t w
def staysOff {n : ℕ} (x y : Fin n × Bool) : Prop :=
  x.2 = false → y.1 = x.1 → y.2 = false
theorem nested_staysOff {n : ℕ} (ω : List (Fin n)) {K : List (Finset (Fin n))}
    (hK : K.Pairwise (fun A B => B ⊆ A)) : (K.flatMap (blockTrace ω)).Pairwise staysOff := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro A _
    apply List.pairwise_map.mpr
    apply List.pairwise_of_forall
    intro i j hi hji
    change j=i at hji
    subst j
    exact hi
  · apply hK.imp
    intro A B hAB x hx y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    simp only [staysOff,decide_eq_false_iff_not]
    intro hi e h
    subst j
    exact hi (hAB h)
private theorem selected_append {n : ℕ} (a b : List (Fin n × Bool)) :
    selected (a++b) = selected a ++ selected b := by
  induction a with
  | nil => rfl
  | cons x l ih => obtain ⟨i,f⟩ := x; cases f <;> simp [selected,ih]
private theorem selected_block {n : ℕ} (ω : List (Fin n)) (A : Finset (Fin n)) :
    selected (blockTrace ω A) = ω.filter (fun i => decide (i∈A)) := by
  induction ω with
  | nil => rfl
  | cons i t ih =>
    by_cases h : i∈A <;> simp [blockTrace,selected,h] at * <;> exact ih
private theorem selected_nested {n : ℕ} (ω : List (Fin n)) (K : List (Finset (Fin n))) :
    selected (K.flatMap (blockTrace ω)) = K.flatMap (fun A => ω.filter (fun i => decide (i∈A))) := by
  induction K with
  | nil => rfl
  | cons a K ih => simp [selected_append,selected_block,ih]
theorem mem_selected {n : ℕ} (i : Fin n) (t : List (Fin n × Bool)) :
    i ∈ selected t ↔ (i,true) ∈ t := by
  induction t with
  | nil => simp [selected]
  | cons a t ih => obtain ⟨j,f⟩ := a; cases f <;> simp [selected,ih]
private theorem trace_of_reduced {n : ℕ} (t : List (Fin n × Bool)) (hp : t.Pairwise staysOff)
    (hr : (csB n).IsReduced (selected t)) :
    greedyTrace t ((csB n).wordProd (selected t)) := by
  induction t with
  | nil => exact (csB n).wordProd_nil
  | cons a t ih =>
    obtain ⟨i,f⟩ := a
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hp
    cases f with
    | false =>
      have hn : i ∉ selected t := by
        intro h
        exact Bool.noConfusion (hf (i,true) ((mem_selected _ _).mp h) rfl rfl)
      exact ⟨cut_no_descent (preservesCut_word i _ hn), ih ht hr⟩
    | true =>
      change (csB n).IsReduced (i :: selected t) at hr
      have red : (csB n).IsReduced (selected t) := hr.drop 1
      have h := hr.eq
      change before ((csB n).wordProd (i::selected t)) _ _ ∧ _
      rw [CoxeterSystem.wordProd_cons]
      constructor
      · apply (left_descent_iff ..).mp
        rw [CoxeterSystem.simple_mul_simple_cancel_left,red.eq,←CoxeterSystem.wordProd_cons,h]
        simp
      · change greedyTrace t ((csB n).simple i * ((csB n).simple i * (csB n).wordProd (selected t)))
        rw [CoxeterSystem.simple_mul_simple_cancel_left]
        exact ih ht red
theorem reduced_of_trace {n : ℕ} (t : List (Fin n × Bool)) (w : Grp n) (h : greedyTrace t w) :
    (csB n).IsReduced (selected t) ∧ (csB n).wordProd (selected t) = w := by
  induction t generalizing w with
  | nil =>
    change w=1 at h
    subst w; exact ⟨by simp [selected,CoxeterSystem.IsReduced], (csB n).wordProd_nil⟩
  | cons a t ih =>
    obtain ⟨i,f⟩ := a
    cases f with
    | false => exact ih w h.2
    | true =>
      obtain ⟨hr,hp⟩ := ih _ h.2
      have hl := (left_descent_iff ..).mpr h.1
      have hs := (csB n).length_simple_mul w i
      have he : (csB n).wordProd (i::selected t) = w := by
        rw [CoxeterSystem.wordProd_cons,hp,CoxeterSystem.simple_mul_simple_cancel_left]
      refine ⟨?_,he⟩
      change (csB n).length ((csB n).wordProd (i::selected t)) = (selected t).length+1
      rw [he,←hr.eq,hp]
      omega
theorem sortable_iff_greedy_nested {n : ℕ} (ω : List (Fin n)) (w : Grp n) :
    Coxeter.sortable ω w ↔ ∃ K : List (Finset (Fin n)),
      K.Pairwise (fun A B => B ⊆ A) ∧ greedyTrace (K.flatMap (blockTrace ω)) w := by
  constructor
  · rintro ⟨K,hpair,hred,rfl⟩
    rw [←selected_nested] at hred ⊢
    exact ⟨K,hpair,trace_of_reduced _ (nested_staysOff _ hpair) hred⟩
  · rintro ⟨K,hpair,hg⟩
    obtain ⟨hr,hp⟩ := reduced_of_trace _ _ hg
    rw [selected_nested] at hr hp
    exact ⟨K,hpair,hr,hp⟩
end TypeB

namespace TypeB
private def follows {n : ℕ} : List (Fin n × Bool) → List (Fin n) → Prop
  | [], _ => True
  | _::_, [] => False
  | (i,_)::r, j::t => i=j ∧ follows r (t++[j])
private theorem follows_partial {n : ℕ} (todo done_ : List (Fin n)) (A : Finset (Fin n))
    (r : List (Fin n × Bool)) :
    follows (blockTrace todo A ++ r) (todo++done_) ↔ follows r (done_++todo) := by
  induction todo generalizing done_ with
  | nil => simp [blockTrace]
  | cons i t ih =>
    change (i=i ∧ follows (blockTrace t A++r) ((t++done_)++[i])) ↔ _
    simpa only [true_and,List.append_assoc,List.singleton_append] using ih (done_++[i])
private theorem follows_nested {n : ℕ} (ω : List (Fin n)) (K : List (Finset (Fin n))) :
    follows (K.flatMap (blockTrace ω)) ω := by
  induction K with
  | nil => trivial
  | cons a K ih =>
    change follows (blockTrace ω a ++ K.flatMap (blockTrace ω)) ω
    simpa using (follows_partial ω [] a _).mpr (by simpa using ih)
private theorem aux {n : ℕ} (z : List (Fin n × Bool)) (ω : List (Fin n)) (w : Grp n)
    (hf : fullWord ω) (hs : follows z ω) (hn : z.Pairwise staysOff) (hg : greedyTrace z w) :
    avoids (upperRank ω) (rankPerm n w⁻¹) := by
  induction z generalizing ω w with
  | nil =>
    change w=1 at hg; subst w
    intro a b c hab hbc hca
    simp only [inv_one,map_one,Equiv.Perm.one_apply] at hca
    exact ((hab.trans hbc).not_gt hca).elim
  | cons a z ih =>
    obtain ⟨i,f⟩ := a
    cases ω with
    | nil => exact hs.elim
    | cons j t =>
      obtain ⟨rfl,hs⟩ := hs
      obtain ⟨hoff,hn'⟩ := List.pairwise_cons.mp hn
      cases f with
      | true => exact (avoids_take hf w hg.1).mpr (ih _ _ (full_rotate hf) hs hn' hg.2)
      | false =>
        have hno : i∉selected z := fun h =>
          Bool.noConfusion (hoff (i,true) ((mem_selected ..).mp h) rfl rfl)
        have hc := preservesCut_word i _ hno
        rw [(reduced_of_trace _ _ hg.2).2] at hc
        exact (avoids_skip hf w hc).mpr (ih _ _ (full_rotate hf) hs hn' hg.2)
theorem sortable_avoids {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω) (w : Grp n)
    (hw : Coxeter.sortable ω w) : avoids (upperRank ω) (rankPerm n w⁻¹) := by
  obtain ⟨K,hn,hg⟩ := (sortable_iff_greedy_nested _ _).mp hw
  exact aux _ _ _ hf (follows_nested _ _) (nested_staysOff _ hn) hg
end TypeB

namespace TypeB
private theorem cut_on_skip {n : ℕ} {i : Fin n} {t : List (Fin n)} (hf : fullWord (i::t))
    {w : Grp n} (ha : avoids (upperRank (i::t)) (rankPerm n w⁻¹))
    (hn : ¬before w (hiRank i) (loRank i)) : preservesCut i w := by
  have hlo : rankPerm n ((csB n).simple i) (loRank i) = hiRank i := by
    apply Fin.ext; rw [simple_rank_val]; simp [loRank,hiRank]
  have hhi : rankPerm n ((csB n).simple i) (hiRank i) = loRank i := by
    rw [←hlo,←Equiv.Perm.mul_apply,←map_mul,CoxeterSystem.simple_mul_simple_self,map_one]; rfl
  have hlt : loRank i < hiRank i := Nat.lt_succ_self _
  apply cut_of_avoids w i _ _ _ ha hn
  · intro h
    have hv := ((upper_rotation hf (loRank i) h (hiRank i).isLt).1 (hlo.trans_ne hlt.ne.symm)).1
    exact hv.mpr (hlo ▸ hlt)
  · intro h
    have hv := ((upper_rotation hf (hiRank i) (Nat.zero_lt_succ _) h).1 (hhi.trans_ne hlt.ne)).1
    exact fun he => hlt.not_gt (hhi ▸ hv.mp he)
private theorem gt_of_cut_all {n : ℕ} {w : Grp n} (h : ∀ i, preservesCut i w) : w=1 := by
  by_contra hn
  obtain ⟨i,hi⟩ := (csB n).exists_leftDescent_of_ne_one hn
  exact cut_no_descent (h i) ((left_descent_iff w i).mp hi)
private def runs {n : ℕ} : List (Fin n × Bool) → Grp n → Grp n → Prop
  | [], w, v => w=v
  | (i,true)::t, w, v => before w (hiRank i) (loRank i) ∧ runs t ((csB n).simple i*w) v
  | (i,false)::t, w, v => ¬before w (hiRank i) (loRank i) ∧ runs t w v
private theorem runs_append {n : ℕ} (t rest : List (Fin n × Bool)) {w v : Grp n}
    (h : runs t w v) (k : greedyTrace rest v) : greedyTrace (t++rest) w := by
  induction t generalizing w with
  | nil => change w=v at h; subst w; exact k
  | cons a t ih =>
    obtain ⟨i,f⟩ := a
    cases f <;> exact ⟨h.1,ih h.2⟩
private theorem ignore_insert {n : ℕ} {i : Fin n} {t : List (Fin n)} (A : Finset (Fin n))
    (hi : i∉t) : blockTrace t (insert i A) = blockTrace t A := by
  apply List.map_congr_left
  intro j hj
  have he : j≠i := fun h => hi (h ▸ hj)
  simp [he]
private theorem pass {n : ℕ} (todo done_ : List (Fin n)) (hf : fullWord (todo++done_)) (w : Grp n)
    (ha : avoids (upperRank (todo++done_)) (rankPerm n w⁻¹)) :
    ∃ (A : Finset (Fin n)) (v : Grp n),
      runs (blockTrace todo A) w v ∧ avoids (upperRank (done_++todo)) (rankPerm n v⁻¹) ∧
      (∀ i∈A, i∈todo) ∧ (∀ i, preservesCut i w → i∉A ∧ preservesCut i v) ∧
      (∀ i∈todo, i∉A → preservesCut i v) ∧ (csB n).length v+A.card=(csB n).length w := by
  classical
  induction todo generalizing done_ w with
  | nil =>
    refine ⟨∅,w,rfl,by simpa using ha,by simp,by simp,by simp,by simp⟩
  | cons i t ih =>
    have hf' : fullWord (i::(t++done_)) := hf
    have hin : i∉t := fun h => (List.nodup_cons.mp hf'.1).1 (List.mem_append_left _ h)
    have hnext : fullWord (t++(done_++[i])) := by simpa only [List.append_assoc] using full_rotate hf'
    by_cases hg : before w (hiRank i) (loRank i)
    · let w' := (csB n).simple i*w
      have ha' : avoids (upperRank (t++(done_++[i]))) (rankPerm n w'⁻¹) := by
        simpa only [List.append_assoc] using (avoids_take hf' w hg).mp ha
      obtain ⟨A,v,hr,hv,hA,hCut,hMiss,hLen⟩ := ih (done_++[i]) hnext w' ha'
      have hiA : i∉A := fun h => hin (hA _ h)
      refine ⟨insert i A,v,?_,by simpa only [List.append_assoc,List.singleton_append] using hv,?_,?_,?_,?_⟩
      · change runs ((i,decide (i∈insert i A))::blockTrace t (insert i A)) w v
        simp only [Finset.mem_insert_self,decide_true, ignore_insert A hin]
        exact ⟨hg,hr⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|h
        · simp
        · exact List.mem_cons_of_mem _ (hA _ h)
      · intro j hj
        have he : j≠i := by rintro rfl; exact (cut_no_descent hj) hg
        have hc := hCut j (preservesCut_mul j (preservesCut_simple he.symm) hj)
        exact ⟨by simpa [he] using hc.1, hc.2⟩
      · intro j hj hmi
        apply hMiss
        · rcases List.mem_cons.mp hj with rfl|h
          · exact (hmi (Finset.mem_insert_self ..)).elim
          · exact h
        · exact fun h => hmi (Finset.mem_insert_of_mem h)
      · have hd := (left_descent_iff w i).mpr hg
        have h₁ := (csB n).length_simple_mul w i
        change (csB n).length v + A.card = (csB n).length ((csB n).simple i * w) at hLen
        rw [Finset.card_insert_of_notMem hiA]; omega
    · have hc := cut_on_skip hf' ha hg
      have ha' : avoids (upperRank (t++(done_++[i]))) (rankPerm n w⁻¹) := by
        simpa only [List.append_assoc] using (avoids_skip hf' w hc).mp ha
      obtain ⟨A,v,hr,hv,hA,hCut,hMiss,hLen⟩ := ih (done_++[i]) hnext w ha'
      have hiA := (hCut i hc).1
      refine ⟨A,v,?_,by simpa only [List.append_assoc,List.singleton_append] using hv,
        fun j hj => List.mem_cons_of_mem _ (hA _ hj),hCut,?_,hLen⟩
      · change runs ((i,decide (i∈A))::blockTrace t A) w v
        simp only [hiA,decide_false]
        exact ⟨hg,hr⟩
      · intro j hj hmi
        rcases List.mem_cons.mp hj with rfl|h
        · exact (hCut _ hc).2
        · exact hMiss j h hmi
private theorem blocks {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω) (w : Grp n)
    (ha : avoids (upperRank ω) (rankPerm n w⁻¹)) :
    ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B => B⊆A) ∧
      greedyTrace (K.flatMap (blockTrace ω)) w ∧
      ∀ B∈K, ∀ i, preservesCut i w → i∉B := by
  classical
  by_cases he : w=1
  · exact ⟨[], by simp, he, by simp⟩
  obtain ⟨A,v,hRuns,hv,hA,hCut,hMiss,hLen⟩ := pass ω [] (by simpa using hf) w (by simpa using ha)
  have hpos : 0 < A.card := by
    by_contra! h
    have h0 : A=∅ := Finset.card_eq_zero.mp (by omega)
    have he' : v=1 := gt_of_cut_all (fun i => hMiss i (hf.2 i) (by simp [h0]))
    rw [he',h0,CoxeterSystem.length_one,Finset.card_empty] at hLen
    exact he ((csB n).length_eq_zero_iff.mp hLen.symm)
  have less : (csB n).length v < (csB n).length w := by omega
  obtain ⟨K,hNest,hG,hK⟩ := blocks ω hf v (by simpa using hv)
  refine ⟨A::K,List.pairwise_cons.mpr ⟨?_,hNest⟩,runs_append _ _ hRuns hG,?_⟩
  · intro B hB i hi
    by_contra h
    exact hK B hB i (hMiss _ (hf.2 _) h) hi
  · intro B hB i hi
    rcases List.mem_cons.mp hB with rfl|h
    · exact (hCut i hi).1
    · exact hK B h i (hCut i hi).2
termination_by (csB n).length w
theorem sortable_iff_avoids {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω) (w : Grp n) :
    Coxeter.sortable ω w ↔ avoids (upperRank ω) (rankPerm n w⁻¹) := by
  grind [sortable_avoids, blocks, sortable_iff_greedy_nested]
theorem fullWord_of_nodup_length {n : ℕ} {ω : List (Fin n)} (hn : ω.Nodup) (hl : ω.length=n) :
    fullWord ω := by
  have he : ω.toFinset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by simp [List.toFinset_card_of_nodup hn,hl])
  exact ⟨hn, fun i => List.mem_toFinset.mp (by rw [he]; exact Finset.mem_univ i)⟩
end TypeB

namespace Reading
open TypeB
theorem upperRank_offset {n : ℕ} {ω : List (Fin n)} (hf : fullWord ω) (b : Rnk n)
    (hl : 0 < b.val) (hr : b.val+1 < 2*n) :
    upper ω (b.val+1) = true ↔ upperRank ω b := by
  let ids := ω.map Fin.val
  have mem (k : ℕ) (hk : k<n) : k∈ids := List.mem_map.mpr ⟨⟨k,hk⟩,hf.2 _,rfl⟩
  rw [upper,if_neg (by omega : ¬ (b.val+1=0 ∨ 2*n+1 ≤ b.val+1))]
  by_cases hb : b.val < n
  · rw [if_pos (by omega : b.val+1 ≤ n)]
    simp only [negUpper,decide_eq_true_eq,upperRank,edgeNumber,
      show min b.val (2*n-2-b.val) = b.val from min_eq_left (by omega),
      show min (b.val-1) (2*n-2-(b.val-1)) = b.val-1 from min_eq_left (by omega)]
    simp [show 1 < b.val+1 by omega]
  · rw [if_neg (by omega : ¬ b.val+1 ≤ n)]
    let k := 2*n-1-b.val
    have hk : k<n := by dsimp [k]; omega
    have hk0 : 0<k := by dsimp [k]; omega
    have hne : ids.idxOf k ≠ ids.idxOf (k-1) := fun h => (show k≠k-1 by omega) ((List.idxOf_inj (mem _ hk)).mp h)
    have h₁ : 2*n+1-(b.val+1) = k+1 := by dsimp [k]; omega
    have h₂ : edgeNumber n b.val = k-1 := by unfold edgeNumber k; omega
    have h₃ : edgeNumber n (b.val-1) = k := by unfold edgeNumber k; omega
    rw [h₁,upperRank,h₂,h₃]
    simp only [negUpper,Bool.not_eq_true',decide_eq_false_iff_not,
      show 1 < k+1 by omega,true_and,Nat.add_sub_cancel,Nat.add_sub_add_right]
    change ¬ids.idxOf k < ids.idxOf (k-1) ↔ ids.idxOf (k-1) < ids.idxOf k
    omega
theorem registered_sortable_iff_sweep {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω) (w : Grp n) :
    Coxeter.sortable ω w ↔ Avoids (2*n+1) (upper ω) (sweepTime (signedRepresentation n w)) := by
  rw [sortable_iff_avoids ω hf w]
  let p := rankPerm n w⁻¹
  have coord (a b : Rnk n) :
      sweepTime (signedRepresentation n w) (a.val+1) < sweepTime (signedRepresentation n w) (b.val+1) ↔
      p a < p b := by rw [sweepTime_rankPerm,sweepTime_rankPerm]; exact Nat.succ_lt_succ_iff
  constructor
  · intro ha a b c ha₀ hab hbc hcN
    let A : Rnk n := ⟨a-1,by omega⟩
    let B : Rnk n := ⟨b-1,by omega⟩
    let C : Rnk n := ⟨c-1,by omega⟩
    have ea : A.val+1=a := by dsimp [A]; omega
    have eb : B.val+1=b := by dsimp [B]; omega
    have ec : C.val+1=c := by dsimp [C]; omega
    have H := ha A B C (by change a-1<b-1; omega) (by change b-1<c-1; omega)
    have color := upperRank_offset hf B (by dsimp [B]; omega) (by dsimp [B]; omega)
    rw [←ea,←eb,←ec,coord,coord,coord]
    intro h
    exact ⟨fun ht => (H h).1 (color.mp ht),fun hf => (H h).2 (fun hu => Bool.noConfusion (hf.symm.trans (color.mpr hu)))⟩
  · intro ha a b c hab hbc
    have H := ha (a.val+1) (b.val+1) (c.val+1) (by omega) (Nat.succ_lt_succ hab)
      (Nat.succ_lt_succ hbc) (by have := c.isLt; omega)
    rw [coord,coord,coord] at H
    have color := upperRank_offset hf b (by have := Fin.lt_def.mp hab; omega)
      (by have := Fin.lt_def.mp hbc; have := c.isLt; omega)
    intro h
    exact ⟨fun hu => (H h).1 (color.mpr hu),fun hn => (H h).2 (Bool.eq_false_iff.mpr (fun ht => hn (color.mp ht)))⟩
noncomputable def sortableTriEquiv {n : ℕ} (ω : List (Fin n)) (hn : ω.Nodup) (hl : ω.length=n) :
    {w : Grp n // Coxeter.sortable ω w} ≃ SignedTri ω :=
  ((coxeterSignedEquiv n).toEquiv.subtypeEquiv (fun w =>
    registered_sortable_iff_sweep ω (fullWord_of_nodup_length hn hl) w)).trans (avoidingTriEquiv ω)
end Reading

namespace Reading
open Polygon TypeB
theorem path_forced {M u} {T U : Triangulation M u} (h : Relation.ReflTransGen UpFlip T U)
    {a b : ℕ} (hab : a < b) (hf : Forced T b a) : Forced U b a := by
  induction h with
  | refl => exact hf
  | tail _ f ih => exact upFlip_forced f hab ih
theorem before_iff_forced {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω) {w : Grp n}
    (hs : Coxeter.sortable ω w) {a b : Rnk n} (ab : a < b) :
    before w b a ↔ Forced (eta ω (signedRepresentation n w)) (b.val+1) (a.val+1) := by
  let T : SignedTri ω := ⟨eta ω (signedRepresentation n w),
    fun _ _ => eta_centrally_symmetric ω (signedRepresentation n w)⟩
  have he : readTri T = signedRepresentation n w := eta_injective_avoiding ω (readTri_avoids T)
    ((registered_sortable_iff_sweep ω hf w).mp hs) (eta_readTri T)
  have times (k : Rnk n) : canonicalTime T.val (k.val+1) = (rankPerm n w⁻¹ k).val+1 := by
    have bound := k.isLt
    rw [← readTri_time T (by omega : 0 < k.val+1 ∧ k.val+1 < 2*n+1),he,sweepTime_rankPerm]
  have ha := a.isLt
  have hb := b.isLt
  have hlt : a.val+1 < b.val+1 := Nat.succ_lt_succ ab
  have h1 := canonicalTime_lt_iff T.val (by omega : 0 < b.val+1 ∧ b.val+1 < 2*n+1)
    (by omega : 0 < a.val+1 ∧ a.val+1 < 2*n+1)
  rw [times,times] at h1
  change (rankPerm n w⁻¹ b).val < (rankPerm n w⁻¹ a).val ↔ Forced T.val (b.val+1) (a.val+1)
  rw [← Nat.succ_lt_succ_iff,h1]
  exact ⟨fun h => h.resolve_right (by omega),Or.inl⟩
theorem registered_weak_iff_up_path {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω)
    {v w : Grp n} (hv : Coxeter.sortable ω v) (hw : Coxeter.sortable ω w) :
    weak (csB n) v w ↔ Relation.ReflTransGen UpFlip
      (eta ω (signedRepresentation n v)) (eta ω (signedRepresentation n w)) := by
  constructor
  · exact weak_up_path v w (upper ω)
  · intro path
    apply (weak_iff_oneLine v w).mpr
    intro x y hxy hinv
    exact (before_iff_forced ω hf hw hxy).mpr (path_forced path (Nat.succ_lt_succ hxy)
      ((before_iff_forced ω hf hv hxy).mp hinv))
end Reading

namespace Polygon
open Reading
structure CellTri (M : ℕ) (u : ℕ → Bool) (V : ℕ → Prop) where
  edges : Set Chord
  valid : ∀ e ∈ edges, Valid M e ∧ V e.1 ∧ V e.2
  compatible : ∀ e ∈ edges, ∀ f ∈ edges, ¬Crosses M u e f
  maximal : ∀ e, Valid M e → V e.1 → V e.2 → (∀ f ∈ edges, ¬Crosses M u e f) → e ∈ edges
theorem CellTri.ext {M u V} {A B : CellTri M u V} (h : A.edges = B.edges) : A = B := by
  cases A; cases B; congr
private theorem tr_ext {M u} {T U : Triangulation M u} (h : T.edges = U.edges) : T = U := by
  cases T; cases U; congr
def bank (M : ℕ) (u : ℕ → Bool) (d : Chord) (inner : Bool) (k : ℕ) : Prop :=
  let p := position M u d.1
  let q := position M u d.2
  let t := position M u k
  if inner then min p q ≤ t ∧ t ≤ max p q else t ≤ min p q ∨ max p q ≤ t
def onBank {M u d} (b : Bool) (e : Chord) := bank M u d b e.1 ∧ bank M u d b e.2
theorem bank_compatible {M u d e f} (he : @onBank M u d true e)
    (hf : @onBank M u d false f) : ¬Crosses M u e f := by
  grind [onBank, bank, Crosses, Alternates]
theorem bank_split {M u d e} (h : ¬Crosses M u d e) :
    @onBank M u d true e ∨ @onBank M u d false e := by
  unfold onBank bank
  simp only [if_true,if_false,reduceCtorEq]
  unfold Crosses Alternates at h
  omega
theorem cut_on_bank {M u} (d : Chord) (b : Bool) : @onBank M u d b d := by
  cases b <;> simp [onBank,bank]; omega
theorem cut_safe {M u} {d e : Chord} (b : Bool) (he : @onBank M u d b e) :
    ¬Crosses M u d e := by
  cases b
  · exact bank_compatible (cut_on_bank d true) he
  · exact fun h => bank_compatible he (cut_on_bank d false) (alternates_comm h)
theorem bank_both_eq {M u} {d e : Chord} (hd : Valid M d) (he : Valid M e)
    (h₁ : @onBank M u d true e) (h₂ : @onBank M u d false e) : e = d := by
  have pos {x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) (h : position M u x = position M u y) : x = y := by
    unfold position at h
    split_ifs at h <;> omega
  have endpoints (k : ℕ) (hm : k ≤ M) (hi : bank M u d true k)
      (ho : bank M u d false k) : k=d.1 ∨ k=d.2 := by
    unfold bank at *
    simp only [if_true,if_false,reduceCtorEq] at hi ho
    have hd' : d.1 ≤ M := hd.1.le.trans hd.2
    have eq : position M u k = position M u d.1 ∨ position M u k = position M u d.2 := by omega
    exact eq.imp (pos hm hd') (pos hm hd.2)
  have hA := endpoints _ (he.1.le.trans he.2) h₁.1 h₂.1
  have hB := endpoints _ he.2 h₁.2 h₂.2
  unfold Valid at *
  exact Prod.ext (by omega) (by omega)
def restrictCell {M u} (d : Chord) (b : Bool) (T : Triangulation M u) (hd : d ∈ T.edges) :
    CellTri M u (bank M u d b) where
  edges := {e | e ∈ T.edges ∧ @onBank M u d b e}
  valid e he := ⟨T.valid e he.1,he.2⟩
  compatible _ he _ hf := T.compatible _ he.1 _ hf.1
  maximal e hval h₁ h₂ safe := by
    refine ⟨T.maximal _ hval (fun f hf => ?_),h₁,h₂⟩
    have hsep := bank_split (T.compatible d hd f hf)
    cases b
    · exact hsep.elim (fun h => fun e' => bank_compatible h ⟨h₁,h₂⟩ (alternates_comm e'))
        (fun h => safe _ ⟨hf,h⟩)
    · exact hsep.elim (fun h => safe _ ⟨hf,h⟩) (fun h => bank_compatible ⟨h₁,h₂⟩ h)
theorem cell_cut {M u} {d : Chord} (hd : Valid M d) (b : Bool)
    (T : CellTri M u (bank M u d b)) : d ∈ T.edges := by
  apply T.maximal _ hd (cut_on_bank d b).1 (cut_on_bank d b).2
  exact fun e he => cut_safe b (T.valid e he).2
def joinCells {M u} {d : Chord} (hd : Valid M d) (A : CellTri M u (bank M u d true))
    (B : CellTri M u (bank M u d false)) : Triangulation M u where
  edges := A.edges ∪ B.edges
  valid e he := he.elim (fun h => (A.valid e h).1) (fun h => (B.valid e h).1)
  compatible e he f hf := by
    rcases he with ha|hb <;> rcases hf with hc|hg
    · exact A.compatible _ ha _ hc
    · exact bank_compatible (A.valid e ha).2 (B.valid f hg).2
    · exact fun h => bank_compatible (A.valid f hc).2 (B.valid e hb).2 (alternates_comm h)
    · exact B.compatible _ hb _ hg
  maximal e he safe := by
    have ncr : ¬Crosses M u d e := fun h => safe d (Or.inl (cell_cut hd true A)) (alternates_comm h)
    rcases bank_split ncr with h|h
    · exact Or.inl (A.maximal _ he h.1 h.2 (fun f hf => safe f (Or.inl hf)))
    · exact Or.inr (B.maximal _ he h.1 h.2 (fun f hf => safe f (Or.inr hf)))
theorem mem_join_true {M u d} (hd : Valid M d) {A : CellTri M u (bank M u d true)}
    {B : CellTri M u (bank M u d false)} {e : Chord} (he : @onBank M u d true e) :
    e ∈ (joinCells hd A B).edges ↔ e ∈ A.edges := by
  refine ⟨fun h => ?_,Or.inl⟩
  rcases h with h|h
  · exact h
  · exact (bank_both_eq hd (B.valid _ h).1 he (B.valid _ h).2) ▸ cell_cut hd true A
theorem mem_join_false {M u d} (hd : Valid M d) {A : CellTri M u (bank M u d true)}
    {B : CellTri M u (bank M u d false)} {e : Chord} (he : @onBank M u d false e) :
    e ∈ (joinCells hd A B).edges ↔ e ∈ B.edges := by
  refine ⟨fun h => ?_,Or.inr⟩
  rcases h with h|h
  · exact (bank_both_eq hd (A.valid _ h).1 (A.valid _ h).2 he) ▸ cell_cut hd false B
  · exact h
def cutEquiv {M u} (d : Chord) (hd : Valid M d) :
    {T : Triangulation M u // d ∈ T.edges} ≃
      CellTri M u (bank M u d true) × CellTri M u (bank M u d false) where
  toFun T := (restrictCell d true T.val T.property, restrictCell d false T.val T.property)
  invFun z := ⟨joinCells hd z.1 z.2,Or.inl (cell_cut hd true z.1)⟩
  left_inv T := by
    apply Subtype.ext
    apply tr_ext
    ext e
    change ((e ∈ T.val.edges ∧ _) ∨ (e ∈ T.val.edges ∧ _)) ↔ e ∈ T.val.edges
    constructor
    · exact fun h => h.elim And.left And.left
    · intro h
      exact (bank_split (T.val.compatible _ T.property _ h)).imp (And.intro h) (And.intro h)
  right_inv z := by
    obtain ⟨A,B⟩ := z
    apply Prod.ext <;> apply CellTri.ext <;> ext e
    · change (e ∈ (joinCells hd A B).edges ∧ _) ↔ e ∈ A.edges
      exact ⟨fun h => (mem_join_true hd h.2).mp h.1,fun h => ⟨Or.inl h,(A.valid _ h).2⟩⟩
    · change (e ∈ (joinCells hd A B).edges ∧ _) ↔ e ∈ B.edges
      exact ⟨fun h => (mem_join_false hd h.2).mp h.1,fun h => ⟨Or.inr h,(B.valid _ h).2⟩⟩
theorem common_chord_directed {M u} {T V U : Triangulation M u}
    (p : Relation.ReflTransGen UpFlip T V) (q : Relation.ReflTransGen UpFlip V U)
    {d : Chord} (ht : d ∈ T.edges) (hu : d ∈ U.edges) : d ∈ V.edges := by
  have hcan := canonicalTime_sweeps V
  have vh := T.valid d ht
  rw [hcan]
  apply (sweepEdges_iff_precedence (fun k h₀ hM => (canonicalTime_bounds V ⟨h₀,hM⟩).1)
    (fun _ _ h₀ hM h₁ hN => canonicalTime_inj V ⟨h₀,hM⟩ ⟨h₁,hN⟩) vh.1 vh.2).mpr
  intro x y hx hy
  have bx : 0 < x ∧ x < M := by unfold starts at hx; unfold Valid at vh; grind
  have by' : 0 < y ∧ y < M := by unfold stops at hy; unfold Valid at vh; grind
  apply canonicalTime_lt V bx
  have hT : Forced T x y := .single ⟨_,ht,hx,hy⟩
  have hU : Forced U x y := .single ⟨_,hu,hx,hy⟩
  rcases lt_trichotomy x y with h|rfl|h
  · exact Or.inr ⟨h,fun g => forced_irrefl U x (hU.trans (path_forced q h g))⟩
  · exact False.elim (forced_irrefl T x hT)
  · exact Or.inl (path_forced p h hT)
def departing {M} (q : Quad M) (u : ℕ → Bool) : Chord :=
  if u q.i then (q.i,q.s u) else (q.a,q.r u)
def arriving {M} (q : Quad M) (u : ℕ → Bool) : Chord :=
  if u q.i then (q.a,q.r u) else (q.i,q.s u)
theorem departing_crosses_arriving {M} (q : Quad M) (u : ℕ → Bool) :
    Crosses M u (departing q u) (arriving q u) := by
  cases h : u q.i <;> simp only [departing,arriving,h,if_true,if_false,reduceCtorEq]
  · exact q.cross u
  · exact alternates_comm (q.cross u)
def EdgeStep {M : ℕ} (u : ℕ → Bool) (q : Quad M) (E F : Set Chord) : Prop :=
  departing q u ∈ E ∧ arriving q u ∈ F ∧
    ∀ e, e ≠ departing q u → e ≠ arriving q u → (e ∈ E ↔ e ∈ F)
theorem upFlip_iff_edgeStep {M u} (T U : Triangulation M u) :
    UpFlip T U ↔ ∃ q : Quad M, EdgeStep u q T.edges U.edges := by
  constructor
  · rintro ⟨q,flip,orient⟩
    refine ⟨q,?_⟩
    have dh := oriented_quad u q
    cases h : u q.i <;>
      simp only [departing,arriving,h,if_true,if_false,reduceCtorEq,EdgeStep] at dh ⊢ <;>
      rcases orient with ⟨ha,hb,hc⟩|⟨ha,hb,hc⟩
    · exact ⟨ha,hb,flip.outside⟩
    · exact False.elim (lt_asymm hc dh)
    · exact False.elim (lt_asymm hc dh)
    · exact ⟨ha,hb,fun e hh₁ hh₂ => flip.outside e hh₂ hh₁⟩
  · rintro ⟨q,hd⟩
    refine ⟨q,?_⟩
    have ord := oriented_quad u q
    cases h : u q.i <;>
      simp only [EdgeStep,departing,arriving,h,if_true,if_false,reduceCtorEq] at hd ord
    · exact ⟨⟨Or.inl ⟨hd.1,hd.2.1⟩,hd.2.2⟩,Or.inl ⟨hd.1,hd.2.1,ord⟩⟩
    · exact ⟨⟨Or.inr ⟨hd.1,hd.2.1⟩,fun e h₁ h₂ => hd.2.2 e h₂ h₁⟩,Or.inr ⟨hd.1,hd.2.1,ord⟩⟩
def CellUp {M u V} (A B : CellTri M u V) : Prop := ∃ q : Quad M, EdgeStep u q A.edges B.edges
theorem on_some_bank {M u d e} {T : Triangulation M u}
    (hd : d ∈ T.edges) (he : e ∈ T.edges) (b : Bool) : @onBank M u d b e ∨ @onBank M u d (!b) e := by
  have H := bank_split (T.compatible _ hd _ he)
  cases b with
  | false => exact H.symm
  | true => exact H
theorem opp_sides {M u d e f} (b : Bool) (he : @onBank M u d b e)
    (hf : @onBank M u d (!b) f) : ¬Crosses M u e f := by
  cases b with
  | true => exact bank_compatible he hf
  | false => exact fun h => bank_compatible hf he (alternates_comm h)
private theorem change_bank {M u d} {T U : Triangulation M u} (ht : d ∈ T.edges) (hu : d ∈ U.edges)
    (q : Quad M) (step : EdgeStep u q T.edges U.edges) (b : Bool) (h₁ : @onBank M u d b (departing q u))
    (h₂ : @onBank M u d b (arriving q u)) :
    CellUp (restrictCell d b T ht) (restrictCell d b U hu) ∧
      restrictCell d (!b) T ht = restrictCell d (!b) U hu := by
  refine ⟨⟨q,⟨step.1,h₁⟩,⟨step.2.1,h₂⟩,fun e hd ha => and_congr_left fun _ => step.2.2 e hd ha⟩,?_⟩
  apply CellTri.ext
  ext e
  apply and_congr_left
  intro he
  have hne₁ : e ≠ departing q u := by
    grind [opp_sides, alternates_comm, departing_crosses_arriving]
  have hne₂ : e ≠ arriving q u := by
    intro h
    exact opp_sides b h₁ (h ▸ he) (departing_crosses_arriving q u)
  exact step.2.2 _ hne₁ hne₂
theorem upFlip_cut_iff {M u d} {T U : Triangulation M u} (ht : d ∈ T.edges) (hu : d ∈ U.edges) :
    UpFlip T U ↔ ∃ b, CellUp (restrictCell d b T ht) (restrictCell d b U hu) ∧
      restrictCell d (!b) T ht = restrictCell d (!b) U hu := by
  constructor
  · rintro h
    obtain ⟨q,s⟩ := (upFlip_iff_edgeStep _ _).mp h
    have sep (b : Bool) (hx : @onBank M u d b (departing q u)) :
        @onBank M u d b (arriving q u) :=
      (on_some_bank hu s.2.1 b).resolve_right (fun hy => opp_sides b hx hy (departing_crosses_arriving q u))
    rcases on_some_bank ht s.1 true with hb|hb
    · exact ⟨true,change_bank ht hu q s true hb (sep true hb)⟩
    · exact ⟨false,change_bank ht hu q s false hb (sep false hb)⟩
  · rintro ⟨b,⟨q,dep,arr,out⟩,fix⟩
    apply (upFlip_iff_edgeStep _ _).mpr
    refine ⟨q,dep.1,arr.1,?_⟩
    intro e h₁ h₂
    have H (A : Triangulation M u) (hA : d ∈ A.edges) : e ∈ A.edges ↔
        e ∈ (restrictCell d b A hA).edges ∨ e ∈ (restrictCell d (!b) A hA).edges :=
      ⟨fun h => (on_some_bank hA h b).imp (And.intro h) (And.intro h),fun h => h.elim And.left And.left⟩
    rw [H T ht,H U hu,fix,out e h₁ h₂]
theorem cut_order {M u d} {T U : Triangulation M u} (ht : d ∈ T.edges) (hu : d ∈ U.edges) :
    Relation.ReflTransGen UpFlip T U ↔
    Relation.ReflTransGen CellUp (restrictCell d true T ht) (restrictCell d true U hu) ∧
    Relation.ReflTransGen CellUp (restrictCell d false T ht) (restrictCell d false U hu) := by
  constructor
  · intro path
    induction path with
    | refl => exact ⟨.refl,.refl⟩
    | @tail V W tail edge ih =>
      have hv := common_chord_directed tail (.single edge) ht hu
      obtain ⟨p,q⟩ := ih hv
      obtain ⟨b,st,fix⟩ := (upFlip_cut_iff hv hu).mp edge
      cases b
      · exact ⟨fix ▸ p,q.tail st⟩
      · exact ⟨p.tail st,fix ▸ q⟩
  · rintro ⟨p,q⟩
    let E := cutEquiv (u:=u) d (T.valid d ht)
    let X := E ⟨T,ht⟩
    let Y := E ⟨U,hu⟩
    have move {x y : CellTri M u (bank M u d true) × CellTri M u (bank M u d false)}
        (step : CellUp x.1 y.1 ∧ x.2 = y.2 ∨ CellUp x.2 y.2 ∧ x.1 = y.1) :
        UpFlip (E.symm x).val (E.symm y).val := by
      apply (upFlip_cut_iff (E.symm x).property (E.symm y).property).mpr
      rcases step with h|h
      · refine ⟨true,?_⟩
        change CellUp (E (E.symm x)).1 (E (E.symm y)).1 ∧ (E (E.symm x)).2 = (E (E.symm y)).2
        simpa using h
      · refine ⟨false,?_⟩
        change CellUp (E (E.symm x)).2 (E (E.symm y)).2 ∧ (E (E.symm x)).1 = (E (E.symm y)).1
        simpa using h
    have left := Relation.ReflTransGen.lift (fun L => (E.symm (L,X.2)).val)
      (fun _ _ st => move (Or.inl ⟨st,rfl⟩)) X.1 Y.1 p
    have right := Relation.ReflTransGen.lift (fun R => (E.symm (Y.1,R)).val)
      (fun _ _ st => move (Or.inr ⟨st,rfl⟩)) X.2 Y.2 q
    have both := left.trans right
    change Relation.ReflTransGen UpFlip (E.symm X).val (E.symm Y).val at both
    simpa [X,Y] using both
end Polygon

section
namespace Polygon
structure CellCoordinates (M : ℕ) (V : ℕ → Prop) (m : ℕ) where
  label : ℕ → ℕ
  index : ℕ → ℕ
  valid : ∀ i, i ≤ m → label i ≤ M ∧ V (label i)
  bound : ∀ x, x ≤ M → V x → index x ≤ m
  leftInv : ∀ i, i ≤ m → index (label i)=i
  rightInv : ∀ x, x ≤ M → V x → label (index x)=x
  monotone : ∀ i j, i < j → j ≤ m → label i < label j
namespace CellCoordinates
noncomputable def vertices (M : ℕ) (V : ℕ → Prop) : Finset ℕ := by
  classical exact (Finset.range (M+1)).filter V
@[simp] theorem mem_vertices {M V x} : x∈vertices M V ↔ x ≤ M ∧ V x := by
  classical simp [vertices]
noncomputable def ofVertices {M V m} (hc : (vertices M V).card=m+1) : CellCoordinates M V m := by
  classical
  let E := (vertices M V).orderIsoOfFin hc
  let l (i : ℕ) := if hi : i ≤ m then (E ⟨i,by omega⟩).val else 0
  let k (x : ℕ) := if hx : x∈vertices M V then (E.symm ⟨x,hx⟩).val else 0
  refine ⟨l,k,?_,?_,?_,?_,?_⟩
  · intro i hi
    simp only [l,dif_pos hi]
    exact mem_vertices.mp (E ⟨i,by omega⟩).property
  · intro x xm xv
    have mem := mem_vertices.mpr ⟨xm,xv⟩
    simp only [k,dif_pos mem]
    exact Nat.le_of_lt_succ (E.symm ⟨x,mem⟩).isLt
  · intro i hi
    simp only [l,dif_pos hi,k,dif_pos (E ⟨i,by omega⟩).property,Subtype.coe_eta,E.symm_apply_apply]
  · intro x xm xv
    have mem := mem_vertices.mpr ⟨xm,xv⟩
    have hb := Nat.le_of_lt_succ (E.symm ⟨x,mem⟩).isLt
    simp only [k,dif_pos mem,l,dif_pos hb,Fin.eta,E.apply_symm_apply]
  · intro i j ij jm
    simp only [l,dif_pos jm,dif_pos (ij.le.trans jm)]
    exact E.strictMono (show (⟨i,by omega⟩ : Fin (m+1)) < ⟨j,by omega⟩ from ij)
theorem label_lt_iff {M V m} (C : CellCoordinates M V m) {i j} (im : i ≤ m) (jm : j ≤ m) :
    C.label i < C.label j ↔ i < j := by
  refine ⟨fun h => ?_,fun lt => C.monotone i j lt jm⟩
  rcases lt_trichotomy i j with lt|rfl|lt
  · exact lt
  · omega
  · have := C.monotone j i lt im; omega
theorem index_lt {M V m} (C : CellCoordinates M V m) {x y} (xy : x < y) (ym : y ≤ M) (vx : V x) (vy : V y) :
    C.index x < C.index y := by
  apply (C.label_lt_iff (C.bound x (xy.le.trans ym) vx) (C.bound y ym vy)).mp
  rwa [C.rightInv _ (xy.le.trans ym) vx,C.rightInv _ ym vy]
def mapPair (f : ℕ→ℕ) (d : Chord) : Chord := (f d.1,f d.2)
theorem valid_label {M V m} (C : CellCoordinates M V m) {d} (vd : Valid m d) :
    Valid M (mapPair C.label d) ∧ V (C.label d.1) ∧ V (C.label d.2) :=
  ⟨⟨C.monotone _ _ vd.1 vd.2,(C.valid _ vd.2).1⟩,
    (C.valid _ (vd.1.le.trans vd.2)).2,(C.valid _ vd.2).2⟩
theorem valid_index {M V m} (C : CellCoordinates M V m) {e} (ve : Valid M e) (v₁ : V e.1) (v₂ : V e.2) :
    Valid m (mapPair C.index e) :=
  ⟨C.index_lt ve.1 ve.2 v₁ v₂,C.bound _ ve.2 v₂⟩
theorem unmap {M V m} (C : CellCoordinates M V m) {d} (vd : Valid m d) :
    mapPair C.index (mapPair C.label d) = d :=
  Prod.ext (C.leftInv _ (vd.1.le.trans vd.2)) (C.leftInv _ vd.2)
theorem remap {M V m} (C : CellCoordinates M V m) {e} (ve : Valid M e) (v₁ : V e.1) (v₂ : V e.2) :
    mapPair C.label (mapPair C.index e)=e :=
  Prod.ext (C.rightInv _ (ve.1.le.trans ve.2) v₁) (C.rightInv _ ve.2 v₂)
private theorem pos_lt {M V m} (C : CellCoordinates M V m) (u : ℕ→Bool) {i j} (im : i ≤ m) (jm : j ≤ m) :
    position M u (C.label i) < position M u (C.label j) ↔
      position m (u ∘ C.label) i < position m (u ∘ C.label) j := by
  have li := (C.valid _ im).1
  have lj := (C.valid _ jm).1
  have ij := C.label_lt_iff im jm
  have ji := C.label_lt_iff jm im
  dsimp [position,Function.comp_def]
  split_ifs  <;> omega
theorem map_cross_iff {M V m} (C : CellCoordinates M V m) (u : ℕ→Bool) {d e}
    (vd : Valid m d) (ve : Valid m e) :
    Crosses M u (mapPair C.label d) (mapPair C.label e) ↔ Crosses m (u ∘ C.label) d e := by
  have d₁ := vd.1.le.trans vd.2
  have e₁ := ve.1.le.trans ve.2
  simp only [Crosses,mapPair,Alternates,C.pos_lt u d₁ ve.2,C.pos_lt u ve.2 d₁,
    C.pos_lt u d₁ e₁,C.pos_lt u e₁ d₁,C.pos_lt u vd.2 e₁,C.pos_lt u e₁ vd.2,
    C.pos_lt u vd.2 ve.2,C.pos_lt u ve.2 vd.2]
def restrict {M V m} (C : CellCoordinates M V m) {u} (A : CellTri M u V) :
    Triangulation m (u ∘ C.label) where
  edges := {e | Valid m e ∧ mapPair C.label e ∈ A.edges}
  valid _ h := h.1
  compatible _ hd _ he := fun cr => A.compatible _ hd.2 _ he.2 ((C.map_cross_iff u hd.1 he.1).mpr cr)
  maximal e v safe := by
    refine ⟨v,A.maximal _ (C.valid_label v).1 (C.valid_label v).2.1 (C.valid_label v).2.2 ?_⟩
    intro f hf cr
    obtain ⟨vf,v₁,v₂⟩ := A.valid f hf
    have w := C.valid_index vf v₁ v₂
    apply safe _ ⟨w, by rwa [C.remap vf v₁ v₂]⟩
    exact (C.map_cross_iff u v w).mp (by rwa [C.remap vf v₁ v₂])
def extend {M V m} (C : CellCoordinates M V m) {u} (T : Triangulation m (u ∘ C.label)) :
    CellTri M u V where
  edges := mapPair C.label '' T.edges
  valid := by rintro _ ⟨e,h,rfl⟩; exact C.valid_label (T.valid e h)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact (C.map_cross_iff u (T.valid e he) (T.valid f hf)).not.mpr (T.compatible _ he _ hf)
  maximal e v v₁ v₂ safe := by
    have w := C.valid_index v v₁ v₂
    refine ⟨_,T.maximal _ w ?_,C.remap v v₁ v₂⟩
    intro f hf cr
    have disj := safe _ ⟨f,hf,rfl⟩
    apply disj
    rw [← C.remap v v₁ v₂]
    exact (C.map_cross_iff u w (T.valid f hf)).mpr cr
def equiv {M V m} (C : CellCoordinates M V m) (u : ℕ→Bool) :
    CellTri M u V ≃ Triangulation m (u ∘ C.label) where
  toFun := C.restrict
  invFun := C.extend
  left_inv A := by
    apply CellTri.ext
    ext e
    constructor
    · rintro ⟨d,⟨_,h⟩,rfl⟩; exact h
    · intro h
      obtain ⟨v,v₁,v₂⟩ := A.valid e h
      have back := C.remap v v₁ v₂
      exact ⟨_,⟨C.valid_index v v₁ v₂,by rwa [back]⟩,back⟩
  right_inv T := by
    have edges : (C.restrict (C.extend T)).edges = T.edges := by
      ext e
      constructor
      · rintro ⟨v,d,hd,eq⟩
        have same := congrArg (mapPair C.index) eq
        rw [C.unmap v,C.unmap (T.valid d hd)] at same
        exact same ▸ hd
      · intro he
        exact ⟨T.valid _ he,e,he,rfl⟩
    generalize (C.restrict (C.extend T)) = U at *
    cases U; cases T; congr
def mapQuad {M V m} (C : CellCoordinates M V m) (q : Quad m) : Quad M where
  a := C.label q.a
  i := C.label q.i
  j := C.label q.j
  c := C.label q.c
  ai := C.monotone _ _ q.ai ((q.ij.le.trans q.jc.le).trans q.bound)
  ij := C.monotone _ _ q.ij (q.jc.le.trans q.bound)
  jc := C.monotone _ _ q.jc q.bound
  bound := (C.valid _ q.bound).1
private theorem changed_valid {m u} (q : Quad m) :
    Valid m (departing q u) ∧ Valid m (arriving q u) := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  dsimp [departing,arriving,Quad.r,Quad.s]
  split_ifs <;> dsimp [Valid] <;> omega
private theorem changed_map {M V m} (C : CellCoordinates M V m) (q : Quad m) (u : ℕ→Bool) :
    mapPair C.label (departing q (u ∘ C.label))=departing (C.mapQuad q) u ∧
      mapPair C.label (arriving q (u ∘ C.label))=arriving (C.mapQuad q) u := by
  grind [departing, arriving, mapQuad, Quad.r, Quad.s, mapPair]
private theorem map_inj {M V m} (C : CellCoordinates M V m) {e d} (ve : Valid m e) (vd : Valid m d)
    (same : mapPair C.label e=mapPair C.label d) : e=d := by
  have r := congrArg (mapPair C.index) same
  rwa [C.unmap ve,C.unmap vd] at r
theorem edgeStep_iff {M V m u} (C : CellCoordinates M V m) (q : Quad m) (A B : CellTri M u V) :
    EdgeStep u (C.mapQuad q) A.edges B.edges ↔
      EdgeStep (u ∘ C.label) q (C.restrict A).edges (C.restrict B).edges := by
  obtain ⟨dep,arr⟩ := C.changed_map q u
  obtain ⟨vdep,varr⟩ := changed_valid (u:=u ∘ C.label) q
  unfold EdgeStep
  rw [←dep,←arr]
  constructor
  · rintro ⟨hd,ha,out⟩
    refine ⟨⟨vdep,hd⟩,⟨varr,ha⟩,?_⟩
    intro e h₁ h₂
    change (Valid m e ∧ _) ↔ Valid m e ∧ _
    apply and_congr_right
    intro v
    exact out _ (fun eq => h₁ (C.map_inj v vdep eq)) (fun eq => h₂ (C.map_inj v varr eq))
  · rintro ⟨hd,ha,out⟩
    refine ⟨hd.2,ha.2,?_⟩
    intro e h₁ h₂
    by_cases good : Valid M e ∧ V e.1 ∧ V e.2
    · obtain ⟨v,v₁,v₂⟩ := good
      have w := C.valid_index v v₁ v₂
      have eq := C.remap v v₁ v₂
      have restore {d} (h : e≠mapPair C.label d) : mapPair C.index e≠d :=
        fun he => h (eq.symm.trans (congrArg (mapPair C.label) he))
      have shared := out _ (restore h₁) (restore h₂)
      change (Valid m _ ∧ _ ∈ A.edges) ↔ Valid m _ ∧ _ ∈ B.edges at shared
      simpa only [w,true_and,eq] using shared
    · exact ⟨fun he => False.elim (good (A.valid _ he)), fun he => False.elim (good (B.valid _ he))⟩
private theorem recover_quad {M V m u} (C : CellCoordinates M V m) (A B : CellTri M u V)
    {q : Quad M} (move : EdgeStep u q A.edges B.edges) : ∃ t : Quad m, C.mapQuad t=q := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  have dep := (A.valid _ move.1).2
  have arr := (B.valid _ move.2.1).2
  dsimp [departing,arriving,Quad.r,Quad.s] at dep arr
  have all : V a ∧ V i ∧ V j ∧ V c := by
    split_ifs at dep arr <;> exact ⟨by tauto,by tauto,by tauto,by tauto⟩
  obtain ⟨va,vi,vj,vc⟩ := all
  have jm := jc.le.trans cm
  have im := ij.le.trans jm
  have am := ai.le.trans im
  let t : Quad m := ⟨C.index a,C.index i,C.index j,C.index c,
    C.index_lt ai im va vi,C.index_lt ij jm vi vj,C.index_lt jc cm vj vc,C.bound _ cm vc⟩
  exact ⟨t,by simp [t,mapQuad,C.rightInv _ am va,C.rightInv _ im vi,C.rightInv _ jm vj,C.rightInv _ cm vc]⟩
theorem cellUp_iff {M V m u} (C : CellCoordinates M V m) (A B : CellTri M u V) :
    CellUp A B ↔ UpFlip (C.restrict A) (C.restrict B) := by
  rw [upFlip_iff_edgeStep]
  constructor
  · rintro ⟨q,step⟩
    obtain ⟨t,eq⟩ := C.recover_quad A B step
    exact ⟨t,(C.edgeStep_iff t A B).mp (eq ▸ step)⟩
  · rintro ⟨t,step⟩
    exact ⟨C.mapQuad t,(C.edgeStep_iff t A B).mpr step⟩
theorem path_iff {M V m u} (C : CellCoordinates M V m) (A B : CellTri M u V) :
    Relation.ReflTransGen CellUp A B ↔ Relation.ReflTransGen UpFlip (C.restrict A) (C.restrict B) := by
  constructor
  · exact Relation.ReflTransGen.lift C.restrict (fun X Y => (C.cellUp_iff X Y).mp) A B
  · intro path
    let E := C.equiv u
    have lift (S T : Triangulation m (u ∘ C.label)) (st : UpFlip S T) : CellUp (E.symm S) (E.symm T) := by
      apply (C.cellUp_iff _ _).mpr
      change UpFlip (E (E.symm S)) (E (E.symm T))
      simpa using st
    have h := Relation.ReflTransGen.lift E.symm lift (E A) (E B) path
    change Relation.ReflTransGen CellUp (E.symm (E A)) (E.symm (E B)) at h
    simpa using h
end CellCoordinates
end Polygon
end

section
namespace Polygon
def region {ι : Type*} (M : ℕ) (u : ℕ→Bool) (D : ι→Chord) (s : ι→Bool) (x : ℕ) : Prop :=
  ∀ i, bank M u (D i) (s i) x
structure Marks (ι : Type*) (M : ℕ) (u : ℕ→Bool) where
  chord : ι→Chord
  valid : ∀ i, Valid M (chord i)
  compatible : ∀ i j, ¬ Crosses M u (chord i) (chord j)
namespace Marks
abbrev Face {ι M u} (D : Marks ι M u) := {T : Triangulation M u // ∀ i, D.chord i ∈ T.edges}
abbrev Piece {ι M u} (D : Marks ι M u) (s : ι→Bool) := CellTri M u (region M u D.chord s)
private theorem sides {ι M u} (D : Marks ι M u) {e} (safe : ∀ i, ¬Crosses M u (D.chord i) e) :
    ∃ s : ι→Bool, ∀ i, @onBank M u (D.chord i) (s i) e := by
  classical
  refine ⟨fun i => if @onBank M u (D.chord i) true e then true else false,?_⟩
  intro i
  dsimp only
  split
  · assumption
  · exact (bank_split (safe i)).resolve_left (by assumption)
theorem separate {ι M u} (D : Marks ι M u) {e f : Chord} {s t : ι→Bool} (ne : s≠t)
    (es : ∀ i, @onBank M u (D.chord i) (s i) e) (ft : ∀ i, @onBank M u (D.chord i) (t i) f) :
    ¬Crosses M u e f := by
  classical
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have op : t i=!(s i) := by cases a:s i <;> cases b:t i <;> simp_all
  exact opp_sides (s i) (es i) (op ▸ ft i)
private theorem marked_on_both {ι M u} (D : Marks ι M u) {e : Chord} {s t : ι→Bool} (ne : s≠t)
    (v : Valid M e) (es : ∀ i, @onBank M u (D.chord i) (s i) e)
    (et : ∀ i, @onBank M u (D.chord i) (t i) e) : ∃ i, e = D.chord i := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  refine ⟨i,?_⟩
  have h₁ := es i
  have h₂ := et i
  cases si : s i <;> cases ti : t i <;> simp_all only [ne_eq,not_true_eq_false,reduceCtorEq]
  · exact bank_both_eq (D.valid i) v h₂ h₁
  · exact bank_both_eq (D.valid i) v h₁ h₂
def restrict {ι M u} (D : Marks ι M u) (T : D.Face) (s : ι→Bool) : D.Piece s where
  edges := { e | e∈T.val.edges ∧ ∀ i, @onBank M u (D.chord i) (s i) e }
  valid e he := ⟨T.val.valid e he.1,fun i => (he.2 i).1,fun i => (he.2 i).2⟩
  compatible e he f hf := T.val.compatible e he.1 f hf.1
  maximal e v v₁ v₂ safe := by
    refine ⟨T.val.maximal _ v ?_,fun i => ⟨v₁ i,v₂ i⟩⟩
    intro f hf
    obtain ⟨t,ht⟩ := D.sides (fun i => T.val.compatible _ (T.property i) _ hf)
    by_cases eq : s=t
    · exact safe f ⟨hf,eq ▸ ht⟩
    · exact D.separate eq (fun i => ⟨v₁ i,v₂ i⟩) ht
theorem marked_in {ι M u} (D : Marks ι M u) {s : ι→Bool} (X : D.Piece s) (j : ι)
    (fits : ∀ i, @onBank M u (D.chord i) (s i) (D.chord j)) : D.chord j∈X.edges := by
  apply X.maximal _ (D.valid j) (fun i => (fits i).1) (fun i => (fits i).2)
  intro e he
  obtain ⟨_,v₁,v₂⟩ := X.valid e he
  exact cut_safe (s j) ⟨v₁ j,v₂ j⟩
def join {ι M u} (D : Marks ι M u) (X : ∀ s, D.Piece s) : D.Face := by
  let T : Triangulation M u := {
    edges := {e | ∃ s, e∈(X s).edges}
    valid := by rintro e ⟨s,he⟩; exact ((X s).valid _ he).1
    compatible := by
      rintro e ⟨s,he⟩ f ⟨t,hf⟩
      by_cases eq : s=t
      · subst t; exact (X s).compatible _ he _ hf
      · obtain ⟨_,es₁,es₂⟩ := (X s).valid _ he
        obtain ⟨_,ft₁,ft₂⟩ := (X t).valid _ hf
        exact D.separate eq (fun i => ⟨es₁ i,es₂ i⟩) (fun i => ⟨ft₁ i,ft₂ i⟩)
    maximal := by
      intro e v safe
      have no (i : ι) : ¬Crosses M u (D.chord i) e := by
        obtain ⟨s,hs⟩ := D.sides (fun j => D.compatible j i)
        exact fun h => safe _ ⟨s,D.marked_in _ _ hs⟩ (alternates_comm h)
      obtain ⟨s,hs⟩ := D.sides no
      exact ⟨s,(X s).maximal _ v (fun i => (hs i).1) (fun i => (hs i).2)
        (fun f hf => safe _ ⟨s,hf⟩)⟩ }
  refine ⟨T,fun i => ?_⟩
  obtain ⟨s,hs⟩ := D.sides (fun j => D.compatible j i)
  exact ⟨s,D.marked_in _ _ hs⟩
def equiv {ι M u} (D : Marks ι M u) : D.Face ≃ (∀ s, D.Piece s) where
  toFun := D.restrict
  invFun := D.join
  left_inv T := by
    apply Subtype.ext
    have eq : (D.join (D.restrict T)).val.edges=T.val.edges := by
      ext e
      constructor
      · rintro ⟨s,h,_⟩; exact h
      · intro he
        obtain ⟨s,hs⟩ := D.sides (fun i => T.val.compatible _ (T.property i) _ he)
        exact ⟨s,he,hs⟩
    generalize (D.join (D.restrict T)).val=W at *
    cases W; obtain ⟨⟨_,_,_,_⟩,_⟩ := T; congr
  right_inv X := by
    funext s
    apply CellTri.ext
    ext e
    constructor
    · rintro ⟨⟨t,et⟩,es⟩
      by_cases eq : s=t
      · exact eq ▸ et
      · obtain ⟨v,et₁,et₂⟩ := (X t).valid _ et
        obtain ⟨i,hi⟩ := D.marked_on_both eq v es (fun i => ⟨et₁ i,et₂ i⟩)
        subst e
        exact D.marked_in _ _ es
    · intro e'
      obtain ⟨_,es₁,es₂⟩ := (X s).valid _ e'
      exact ⟨⟨s,e'⟩,fun i => ⟨es₁ i,es₂ i⟩⟩
def OneStep {ι : Type*} {β : ι→Type*} (r : ∀ i, β i→β i→Prop) (X Y : ∀ i, β i) :=
  ∃ i, r i (X i) (Y i) ∧ ∀ j, j≠i → X j=Y j
theorem flip_iff {ι M u} (D : Marks ι M u) (T U : D.Face) :
    UpFlip T.val U.val ↔ OneStep (fun _ => CellUp) (D.equiv T) (D.equiv U) := by
  constructor
  · intro f
    obtain ⟨q,dep,arr,out⟩ := (upFlip_iff_edgeStep _ _).mp f
    obtain ⟨s,es⟩ := D.sides (fun i => T.val.compatible _ (T.property i) _ dep)
    obtain ⟨t,ft⟩ := D.sides (fun i => U.val.compatible _ (U.property i) _ arr)
    have same : s=t := by
      by_contra no
      exact D.separate no es ft (departing_crosses_arriving q u)
    subst t
    refine ⟨s,⟨q,⟨dep,es⟩,⟨arr,ft⟩,fun e h₁ h₂ => and_congr_left fun _ => out e h₁ h₂⟩,?_⟩
    intro t ne
    apply CellTri.ext
    ext e
    apply and_congr_left
    intro inT
    apply out
    · intro eq
      exact D.separate ne (eq ▸ inT) ft (departing_crosses_arriving q u)
    · intro eq
      exact D.separate ne (eq ▸ inT) es (alternates_comm (departing_crosses_arriving q u))
  · rintro ⟨s,⟨q,dep,arr,out⟩,fix⟩
    apply (upFlip_iff_edgeStep _ _).mpr
    refine ⟨q,dep.1,arr.1,?_⟩
    intro e h₁ h₂
    have mem (A : D.Face) : e∈A.val.edges ↔ ∃ t, e∈(D.equiv A t).edges := by
      constructor
      · intro he
        obtain ⟨t,ht⟩ := D.sides (fun i => A.val.compatible _ (A.property i) _ he)
        exact ⟨t,he,ht⟩
      · rintro ⟨t,ht⟩; exact ht.1
    rw [mem T,mem U]
    apply exists_congr
    intro t
    by_cases ts : t=s
    · subst t; exact out e h₁ h₂
    · rw [fix t ts]
theorem product_path {ι : Type*} [Finite ι] {β : ι→Type*} (r : ∀ i, β i→β i→Prop)
    (X Y : ∀ i, β i) :
    Relation.ReflTransGen (OneStep r) X Y ↔ ∀ i, Relation.ReflTransGen (r i) (X i) (Y i) := by
  classical
  constructor
  · intro path
    induction path with
    | refl => exact fun _ => .refl
    | tail _ st ih =>
      obtain ⟨i,edge,fix⟩ := st
      intro j
      by_cases eq : j=i
      · subst j; exact (ih i).tail edge
      · exact fix j eq ▸ ih j
  · intro all
    let _ := Fintype.ofFinite ι
    let fill (S : Finset ι) (j : ι) := if j∈S then Y j else X j
    have build (S : Finset ι) : Relation.ReflTransGen (OneStep r) X (fill S) := by
      induction S using Finset.induction_on with
      | empty => simpa [fill] using (Relation.ReflTransGen.refl (r:=OneStep r) (a:=X))
      | @insert i S absent ih =>
        let change (v : β i) := Function.update (fill S) i v
        have st (a b : β i) (mv : r i a b) : OneStep r (change a) (change b) := by
          refine ⟨i,by simpa [change] using mv,?_⟩
          intro j ne
          simp [change,Function.update_of_ne ne]
        have p := Relation.ReflTransGen.lift change st _ _ (all i)
        change Relation.ReflTransGen (OneStep r) (change (X i)) (change (Y i)) at p
        have before : change (X i)=fill S := by
          grind
        have after : change (Y i)=fill (insert i S) := by
          funext j
          by_cases eq : j=i
          · subst j; simp [change,fill]
          · simp [change,fill,eq]
        rw [before,after] at p
        exact ih.trans p
    simpa [fill] using build Finset.univ
theorem path_iff {ι M u} [Finite ι] (D : Marks ι M u) (T U : D.Face) :
    Relation.ReflTransGen UpFlip T.val U.val ↔
      ∀ s, Relation.ReflTransGen CellUp (D.restrict T s) (D.restrict U s) := by
  constructor
  · intro path
    let A := T.val
    let B := U.val
    have take {S V : Triangulation M u} (iS : ∀ i, D.chord i∈S.edges)
        (iV : ∀ i, D.chord i∈V.edges) (p : Relation.ReflTransGen UpFlip S V) :
        Relation.ReflTransGen (OneStep (fun _ => CellUp)) (D.equiv ⟨S,iS⟩) (D.equiv ⟨V,iV⟩) := by
      induction p with
      | refl => exact .refl
      | @tail W Z tail st ih =>
        have iW := fun i => common_chord_directed tail (.single st) (iS i) (iV i)
        exact (ih iW).tail ((D.flip_iff ⟨W,iW⟩ ⟨Z,iV⟩).mp st)
    exact (product_path _ _ _).mp (take T.property U.property path)
  · intro coords
    have path := (product_path (fun _ => CellUp) (D.equiv T) (D.equiv U)).mpr coords
    let F (z : ∀ s, D.Piece s) := (D.equiv.symm z).val
    have st (z w : ∀ s, D.Piece s) (p : OneStep (fun _ => CellUp) z w) : UpFlip (F z) (F w) := by
      apply (D.flip_iff (D.equiv.symm z) (D.equiv.symm w)).mpr
      simpa using p
    have p := Relation.ReflTransGen.lift F st _ _ path
    change Relation.ReflTransGen UpFlip (D.equiv.symm (D.equiv T)).val (D.equiv.symm (D.equiv U)).val at p
    simpa using p
end Marks
end Polygon
end

namespace Polygon.BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
def side (j : Fin (p+1)) : Chord :=
  if j.val<p then (A.vertex j,A.vertex (j+1)) else (A.vertex 0,A.vertex p)
private theorem mono {i j : ℕ} (ij : i≤j) (jp : j≤p) : A.vertex i≤A.vertex j := by
  have := A.spread ij jp; omega
private theorem strict {i j : ℕ} (ij : i<j) (jp : j≤p) : A.vertex i<A.vertex j := by
  have := A.spread ij.le jp; omega
theorem side_valid (hp : 0<p) (j : Fin (p+1)) : Valid (p+m) (A.side j) := by
  have bm := A.bound
  unfold side; split
  · rename_i h
    exact ⟨A.inc _ h,(A.upper _).trans (by omega)⟩
  · exact ⟨A.strict hp le_rfl,by omega⟩
def outward (j : Fin (p+1)) : Bool := decide (j.val<p)
theorem exterior_iff (i : Fin (p+1)) (x : ℕ) :
    bank (p+m) (fun _=>false) (A.side i) (outward i) x ↔
      if i.val<p then A.vertex i≤x ∧ x≤A.vertex (i+1) else x≤A.vertex 0 ∨ A.vertex p≤x := by
  by_cases lo : i.val<p
  · have l := (A.inc _ lo).le
    simp [bank,side,outward,lo,position,min_eq_left l,max_eq_right l]
  · have l := A.lower p
    simp [bank,side,outward,lo,position,min_eq_left l,max_eq_right l]
private theorem interior_iff (i : Fin (p+1)) (x : ℕ) :
    bank (p+m) (fun _=>false) (A.side i) (!(outward i)) x ↔
      if i.val<p then x≤A.vertex i ∨ A.vertex (i+1)≤x else A.vertex 0≤x ∧ x≤A.vertex p := by
  by_cases lo : i.val<p
  · have l := (A.inc _ lo).le
    simp [bank,side,outward,lo,position,min_eq_left l,max_eq_right l]
  · have l := A.lower p
    simp [bank,side,outward,lo,position,min_eq_left l,max_eq_right l]
theorem outside_inside {i j : Fin (p+1)} (ne : i≠j) {x : ℕ}
    (out : bank (p+m) (fun _=>false) (A.side i) (outward i) x) :
    bank (p+m) (fun _=>false) (A.side j) (!(outward j)) x := by
  rw [A.exterior_iff] at out
  rw [A.interior_iff]
  have iv := i.isLt; have jv := j.isLt
  have nv : i.val≠j.val := fun e => ne (Fin.ext e)
  by_cases il : i.val<p <;> by_cases jl : j.val<p <;> simp only [il,jl,if_true,if_false] at out ⊢
  · rcases lt_or_gt_of_ne nv with ij|ji
    · exact Or.inl (out.2.trans (A.mono (i:=i.val+1) (j:=j.val) (by omega) (by omega)))
    · exact Or.inr ((A.mono (i:=j.val+1) (j:=i.val) (by omega) (by omega)).trans out.1)
  · exact ⟨(A.lower _).trans out.1,out.2.trans (A.upper _)⟩
  · exact out.imp (fun z => z.trans (A.lower _)) (fun z => (A.upper _).trans z)
  · omega
def marks (hp : 0<p) : Marks (Fin (p+1)) (p+m) (fun _=>false) where
  chord := A.side
  valid := A.side_valid hp
  compatible i j := by
    by_cases ij : i=j
    · subst j; exact cut_safe (outward i) (cut_on_bank (A.side i) (outward i))
    · have both := @cut_on_bank (p+m) (fun _=>false) (A.side j) (outward j)
      exact cut_safe (!(outward i)) ⟨A.outside_inside (Ne.symm ij) both.1,A.outside_inside (Ne.symm ij) both.2⟩
def code : Option (Fin (p+1))→Fin (p+1)→Bool
  | none,i => !(outward i)
  | some j,i => if i=j then outward i else !(outward i)
theorem code_injective : Function.Injective (@code p) := by
  intro a b eq
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => have := congrFun eq b; simp [code] at this
  | some a =>
    cases b with
    | none => have := congrFun eq a; simp [code] at this
    | some b =>
      apply congrArg some
      have k := congrFun eq a; simpa [code] using k
theorem gap_region (hp : 0<p) (i : Fin (p+1)) (x : ℕ) :
    region (p+m) (fun _=>false) (A.marks hp).chord (code (some i)) x ↔
      bank (p+m) (fun _=>false) (A.side i) (outward i) x := by
  constructor
  · intro H
    simpa [marks,code] using H i
  · intro hx j
    by_cases eq : j=i
    · subst j; simpa [marks,code] using hx
    · simpa only [marks,code,if_neg eq] using A.outside_inside (Ne.symm eq) hx
theorem hub_region (hp : 0<p) (x : ℕ) :
    region (p+m) (fun _=>false) (A.marks hp).chord (code none) x ↔ ∃ i : Fin (p+1), A.vertex i=x := by
  constructor
  · intro H
    have endSide := (A.interior_iff (Fin.last p) x).mp (H (Fin.last p))
    simp only [Fin.val_last,lt_irrefl,if_false] at endSide
    let P (i : ℕ) := x≤A.vertex i
    have can : ∃ i, P i := ⟨p,endSide.2⟩
    let i := Nat.find can
    have le : x≤A.vertex i := Nat.find_spec can
    have bound : i≤p := Nat.find_min' can endSide.2
    refine ⟨⟨i,by omega⟩,?_⟩
    by_cases zero : i=0
    · change A.vertex i=x; rw [zero] at le ⊢; omega
    · let j : Fin (p+1) := ⟨i-1,by omega⟩
      have jl : j.val<p := by dsimp [j]; omega
      have previous : ¬ x≤A.vertex j := Nat.find_min can (by change i-1 < i; omega)
      have inside := (A.interior_iff j x).mp (H j)
      rw [if_pos jl,show j.val+1=i by dsimp [j]; omega] at inside
      exact le_antisymm (inside.resolve_left previous) le
  · rintro ⟨k,rfl⟩ i
    apply (A.interior_iff i _).mpr
    by_cases il : i.val<p
    · rw [if_pos il]
      by_cases z : k.val ≤ i.val
      · exact Or.inl (A.mono z il.le)
      · exact Or.inr (A.mono (by omega : i.val+1≤k.val) (Nat.le_of_lt_succ k.isLt))
    · rw [if_neg il]; exact ⟨A.lower _,A.upper _⟩
private theorem two_outside {s : Fin (p+1)→Bool} (other : s∉Set.range (@code p)) :
    ∃ i j, i≠j ∧ s i=outward i ∧ s j=outward j := by
  classical
  have neq (a : Option (Fin (p+1))) : code a≠s := fun eq => other ⟨a,eq⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (neq none)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (neq (some i))
  have equalBit {a b : Bool} (h : (!a)≠b) : b=a := by cases a <;> cases b <;> simp_all
  have one := equalBit (a:=outward i) hi
  have ne : j≠i := by rintro rfl; exact hj (by simp [code,one])
  have diff : (!(outward j))≠s j := by simpa [code,ne] using hj
  exact ⟨i,j,Ne.symm ne,one,equalBit diff⟩
private theorem nothing_changes (hp : 0<p) {s : Fin (p+1)→Bool} (other : s∉Set.range (@code p))
    {A' B : (A.marks hp).Piece s} : A'=B := by
  obtain ⟨i,j,ne,si,sj⟩ := two_outside other
  have only (X : (A.marks hp).Piece s) {e} (h : e∈X.edges) : e=A.side i := by
    obtain ⟨ve,v₁,v₂⟩ := X.valid e h
    have on : @onBank (p+m) (fun _=>false) (A.side i) (outward i) e := si ▸ ⟨v₁ i,v₂ i⟩
    have oj : @onBank (p+m) (fun _=>false) (A.side j) (outward j) e := sj ▸ ⟨v₁ j,v₂ j⟩
    have off : @onBank (p+m) (fun _=>false) (A.side i) (!(outward i)) e :=
      ⟨A.outside_inside (Ne.symm ne) oj.1,A.outside_inside (Ne.symm ne) oj.2⟩
    cases b : outward i <;> simp only [b,Bool.not_false,Bool.not_true] at on off
    · exact bank_both_eq (A.side_valid hp i) ve off on
    · exact bank_both_eq (A.side_valid hp i) ve on off
  have sub (X Y : (A.marks hp).Piece s) (e : Chord) (he : e∈X.edges) : e∈Y.edges := by
    have x := X.valid e he
    exact Y.maximal _ x.1 x.2.1 x.2.2 (fun f hf => by
      have id : e=f := (only X he).trans (only Y hf).symm
      subst f
      exact cut_safe true (cut_on_bank e true))
  apply CellTri.ext
  exact Set.Subset.antisymm (sub A' B) (sub B A')
private theorem transport {α β : Type*} {F : β→Type*} {f : α→β} (Y : ∀ a, F (f a)) {a b : α}
    (e : a=b) (h : f a=f b) : (h ▸ Y a)=Y b := by subst b; rfl
noncomputable def pieces (hp : 0<p) (T₀ : (A.marks hp).Face) :
    (A.marks hp).Face ≃ (∀ z : Option (Fin (p+1)), (A.marks hp).Piece (code z)) := by
  classical
  let D := A.marks hp
  apply D.equiv.trans
  let unroll (Y : ∀ z : Option (Fin (p+1)), D.Piece (code z)) (s : Fin (p+1)→Bool) : D.Piece s :=
    if h : s∈Set.range code then (h.choose_spec ▸ Y h.choose) else D.restrict T₀ s
  refine ⟨fun X z => X (code z),unroll,?_,?_⟩
  · intro X; funext s
    by_cases hs : s∈Set.range code
    · obtain ⟨z,rfl⟩ := hs
      let ok : code z∈Set.range code := ⟨z,rfl⟩
      have id := code_injective ok.choose_spec
      simp only [unroll,dif_pos ok]
      exact transport (fun z => X (code z)) id _
    · exact A.nothing_changes hp hs
  · intro Y; funext z
    let ok : code z∈Set.range code := ⟨z,rfl⟩
    have id := code_injective ok.choose_spec
    simp only [unroll,dif_pos ok]
    exact transport Y id _
end Polygon.BoundaryHull

section
namespace Polygon
open Reading
private noncomputable def baseCell {M : ℕ} (V : ℕ→Prop) : CellTri M (fun _=>false) V := by
  classical
  let n := (CellCoordinates.vertices M V).card
  by_cases h : 0<n
  · let C := CellCoordinates.ofVertices (M:=M) (V:=V) (m:=n-1) (show n=n-1+1 by omega)
    exact C.extend (sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h))
  · refine ⟨∅,by simp,by simp,?_⟩
    intro e v va vb _
    exact (h (Finset.card_pos.mpr ⟨e.2,CellCoordinates.mem_vertices.mpr ⟨v.2,vb⟩⟩)).elim
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
noncomputable def vertexSet : Finset ℕ := Finset.univ.image (fun i : Fin (p+1) => A.vertex i)
theorem vertexSet_card : A.vertexSet.card=p+1 := by
  have mono : StrictMono (fun i : Fin (p+1) => A.vertex i) := by
    intro i j lt
    have z := j.isLt; have ij : i.val<j.val := lt
    have := A.spread ij.le (show j.val≤p by omega); change A.vertex i < A.vertex j; omega
  simp [vertexSet,Finset.card_image_of_injective _ mono.injective]
private theorem hub_card (hp : 0<p) :
    (CellCoordinates.vertices (p+m) (region (p+m) (fun _=>false) (A.marks hp).chord (code none))).card=p+1 := by
  have eq : CellCoordinates.vertices (p+m) (region (p+m) (fun _=>false) (A.marks hp).chord (code none))
      =A.vertexSet := by
    ext x
    simp only [CellCoordinates.mem_vertices,A.hub_region hp,vertexSet,Finset.mem_image,
      Finset.mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨by obtain ⟨i,rfl⟩ := h; have := A.upper i; have := A.bound; omega,h⟩⟩
  rw [eq,A.vertexSet_card]
private theorem gap_card (hp : 0<p) (j : Fin (p+1)) :
    (CellCoordinates.vertices (p+m) (region (p+m) (fun _=>false) (A.marks hp).chord (code (some j)))).card=A.width j+1 := by
  let V := CellCoordinates.vertices (p+m) (region (p+m) (fun _=>false) (A.marks hp).chord (code (some j)))
  have mem (x : ℕ) : x∈V ↔ x≤p+m ∧
      (if j.val<p then A.vertex j≤x ∧ x≤A.vertex (j+1) else x≤A.vertex 0 ∨ A.vertex p≤x) := by
    simp only [V,CellCoordinates.mem_vertices,A.gap_region hp,A.exterior_iff]
  change V.card=_
  by_cases jp : j.val<p
  · have E : V=Finset.Icc (A.vertex j) (A.vertex (j+1)) := by
      ext x; rw [mem,if_pos jp,Finset.mem_Icc]
      have := A.upper (j+1); have := A.bound; omega
    rw [E,Nat.card_Icc,width,if_pos jp]
    have := A.inc j jp; omega
  · have E : V=Finset.Icc 0 (A.vertex 0) ∪ Finset.Icc (A.vertex p) (p+m) := by
      ext x; rw [mem,if_neg jp,Finset.mem_union,Finset.mem_Icc,Finset.mem_Icc]
      have := A.lower p; have := A.bound; omega
    have strict := A.spread (Nat.zero_le p) le_rfl
    have disj : Disjoint (Finset.Icc 0 (A.vertex 0)) (Finset.Icc (A.vertex p) (p+m)) := by
      apply Finset.disjoint_left.mpr
      intro x h₁ h₂
      have lo := (Finset.mem_Icc.mp h₁).2; have hi := (Finset.mem_Icc.mp h₂).1; omega
    rw [E,Finset.card_union_of_disjoint disj,Nat.card_Icc,Nat.card_Icc,width,if_neg jp]
    have := A.bound; omega
noncomputable def insideCoordinates (hp : 0<p) :=
  CellCoordinates.ofVertices (A.hub_card hp)
noncomputable def gapCoordinates (hp : 0<p) (j : Fin (p+1)) :=
  CellCoordinates.ofVertices (A.gap_card hp j)
abbrev Fillings := ∀ j : Fin (p+1), Half (A.width j)
noncomputable def completions (hp : 0<p) : (A.marks hp).Face ≃ (Half p × A.Fillings) := by
  let D := A.marks hp
  let T₀ := D.join fun s => baseCell (region (p+m) (fun _=>false) D.chord s)
  apply (A.pieces hp T₀).trans
  let E : (∀ z : Option (Fin (p+1)), D.Piece (code z)) ≃
      (D.Piece (code none) × (∀ j : Fin (p+1), D.Piece (code (some j)))) :=
    ⟨fun X => (X none,fun j => X (some j)),
     fun Z z => match z with | none => Z.1 | some j => Z.2 j,
     fun X => by funext z; cases z <;> rfl,fun _ => rfl⟩
  apply E.trans
  exact Equiv.prodCongr ((A.insideCoordinates hp).equiv (fun _=>false))
    (Equiv.piCongrRight fun j => (A.gapCoordinates hp j).equiv (fun _=>false))
def outsideEdges (hp : 0<p) (T : (A.marks hp).Face) : Set Chord :=
  {e | ∃ j : Fin (p+1), e∈((A.marks hp).restrict T (code (some j))).edges}
abbrev Exterior (hp : 0<p) := {E : Set Chord // ∃ T : (A.marks hp).Face, E=A.outsideEdges hp T}
theorem outside_equal_iff (hp : 0<p) (T U : (A.marks hp).Face) :
    A.outsideEdges hp T=A.outsideEdges hp U ↔ (A.completions hp T).2=(A.completions hp U).2 := by
  let D := A.marks hp
  have back (B : D.Face) (j : Fin (p+1)) (e : Chord) :
      e∈(D.restrict B (code (some j))).edges ↔ e∈A.outsideEdges hp B ∧
        ∀ i, @onBank (p+m) (fun _=>false) (D.chord i) (code (some j) i) e := by
    constructor
    · intro he; exact ⟨⟨j,he⟩,he.2⟩
    · rintro ⟨⟨t,he⟩,ok⟩; exact ⟨he.1,ok⟩
  constructor
  · intro eq; funext j
    apply congrArg ((A.gapCoordinates hp j).equiv (fun _=>false))
    apply CellTri.ext; ext e
    change e∈(D.restrict T (code (some j))).edges ↔ e∈(D.restrict U (code (some j))).edges
    rw [back T j e,back U j e,eq]
  · intro eq
    have inner (j : Fin (p+1)) : D.restrict T (code (some j))=D.restrict U (code (some j)) :=
      ((A.gapCoordinates hp j).equiv (fun _=>false)).injective (congrFun eq j)
    ext e
    exact exists_congr (fun j => (congrArg (fun V : D.Piece (code (some j)) => e∈V.edges) (inner j)).to_iff)
noncomputable def outsideEquiv (hp : 0<p) : A.Exterior hp ≃ A.Fillings := by
  let read (E : A.Exterior hp) := (A.completions hp E.property.choose).2
  refine Equiv.ofBijective read ⟨?_,?_⟩
  · intro X Y same
    apply Subtype.ext
    exact X.property.choose_spec.trans (((A.outside_equal_iff hp _ _).mpr same).trans Y.property.choose_spec.symm)
  · intro R
    let H : Half p := sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
    let V := (A.completions hp).symm (H,R)
    let E : A.Exterior hp := ⟨A.outsideEdges hp V,⟨V,rfl⟩⟩
    refine ⟨E,?_⟩
    have eq := (A.outside_equal_iff hp V E.property.choose).mp E.property.choose_spec
    exact eq.symm.trans (congrArg Prod.snd ((A.completions hp).apply_symm_apply (H,R)))
end BoundaryHull
noncomputable def CyclicExterior.fillingEquiv (p m : ℕ) :
    CyclicExterior p m ≃ (A : BoundaryHull p m) × A.Fillings where
  toFun X := ⟨X.toBoundaryHull,fun j => X.gapTriangle (Nat.le_of_lt_succ j.isLt)⟩
  invFun z := {
    toBoundaryHull := z.1
    filling := fun j => if hj : j≤p then (z.2 ⟨j,by omega⟩).edges else ∅
    triangulated := fun j hj => ⟨z.2 ⟨j,by omega⟩,by simp only [dif_pos hj]⟩
    unused := fun j hj => dif_neg (by omega) }
  left_inv X := by
    apply CyclicExterior.ext
    · rfl
    funext j
    by_cases jp : j≤p
    · simp only [dif_pos jp,CyclicExterior.gap_edges]
    · simpa only [dif_neg jp] using (X.unused j (by omega)).symm
  right_inv z := by
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    funext j
    apply dissection_ext
    rw [CyclicExterior.gap_edges]
    exact dif_pos (Nat.le_of_lt_succ j.isLt)
noncomputable def hullExteriorEquiv {p m : ℕ} (hp : 0<p) :
    ((A : BoundaryHull p m) × A.Exterior hp) ≃ CyclicGaps p m :=
  (Equiv.sigmaCongrRight fun A => A.outsideEquiv hp).trans
    ((CyclicExterior.fillingEquiv p m).symm.trans (CyclicExterior.equiv p m).symm)
end Polygon
end

section
namespace Polygon
open Reading
def liftHalfEdges {h : ℕ} (i : Fin h) (E : Set Chord) : Set Chord :=
  Cyclic.chordMap (Cyclic.shift (2*h) i.val) '' (E ∪ oppHalf h '' E)
theorem liftHalfEdges_mono {h : ℕ} (i : Fin h) {E F : Set Chord} (incl : E ⊆ F) :
    liftHalfEdges i E ⊆ liftHalfEdges i F :=
  Set.image_mono (Set.union_subset_union incl (Set.image_mono incl))
@[simp] theorem liftHalfEdges_tri {h : ℕ} (hh : 0<h) (i : Fin h) (T : Half h) :
    liftHalfEdges i T.edges=(Cyclic.build hh (i,T)).1.edges := rfl
theorem liftHalfEdges_mem {h : ℕ} (i : Fin h) {E : Set Chord}
    (v : ∀ f∈E, Valid h f) {e : Chord} (ve : Valid h e) :
    Cyclic.chordMap (Cyclic.shift (2*h) i.val) e ∈ liftHalfEdges i E ↔ e∈E := by
  have hi := i.isLt
  have back {f : Chord} (hv : Valid (2*h-1) f) :
      Cyclic.chordMap (Cyclic.shift (2*h) (2*h-i.val))
        (Cyclic.chordMap (Cyclic.shift (2*h) i.val) f)=f := by
    have l := hv.1; have r := hv.2
    simpa only [show 2*h-(2*h-i.val)=i.val by omega] using
      Cyclic.rotateChord_back (s:=2*h-i.val) (N:=2*h) (by omega) (a:=f.1) (b:=f.2) l (by omega)
  have wide {f : Chord} (hv : Valid h f) : Valid (2*h-1) f :=
    ⟨hv.1,by have := hv.2; omega⟩
  constructor
  · rintro ⟨f,hf,eq⟩
    have vf : Valid (2*h-1) f := by
      rcases hf with mem|⟨⟨a,b⟩,mem,rfl⟩
      · exact wide (v f mem)
      · exact oppHalf_valid (v _ mem).1 (v _ mem).2
    have recover := congrArg (Cyclic.chordMap (Cyclic.shift (2*h) (2*h-i.val))) eq
    rw [back vf,back (wide ve)] at recover
    subst f
    rcases hf with mem|⟨⟨a,b⟩,mem,eq⟩
    · exact mem
    · have av := (v _ mem).1; have bv := (v _ mem).2
      change a<b at av; change b≤h at bv
      have eb := ve.2
      obtain ⟨x,y⟩ := e; change y≤h at eb
      dsimp [oppHalf] at eq
      split at eq <;> simp only [Prod.mk.injEq] at eq
      · obtain ⟨rfl,rfl⟩ : a=x ∧ b=y := by omega
        exact mem
      · omega
  · exact fun he => ⟨e,Or.inl he,rfl⟩
theorem liftHalfEdges_injective {h : ℕ} (i : Fin h) {E F : Set Chord}
    (ve : ∀ e∈E, Valid h e) (vf : ∀ e∈F, Valid h e)
    (eq : liftHalfEdges i E=liftHalfEdges i F) : E=F := by
  ext e
  by_cases valid : Valid h e
  · rw [←liftHalfEdges_mem i ve valid,eq,liftHalfEdges_mem i vf valid]
  · exact ⟨fun he => (valid (ve e he)).elim,fun hf => (valid (vf e hf)).elim⟩
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
theorem outside_valid (hp : 0<p) (E : A.Exterior hp) : ∀ e∈E.val, Valid (p+m) e := by
  obtain ⟨S,T,rfl⟩ := E
  rintro e ⟨j,mem⟩
  exact T.1.valid _ mem.1
noncomputable def fill (hp : 0<p) (E : A.Exterior hp) (T : Half p) : (A.marks hp).Face :=
  (A.completions hp).symm (T,A.outsideEquiv hp E)
theorem fill_inside (hp : 0<p) (E : A.Exterior hp) (T : Half p) :
    (A.completions hp (A.fill hp E T)).1=T :=
  congrArg Prod.fst ((A.completions hp).apply_symm_apply _)
theorem fill_exterior (hp : 0<p) (E : A.Exterior hp) (T : Half p) :
    A.outsideEdges hp (A.fill hp E T)=E.val := by
  rw [E.property.choose_spec]
  apply (A.outside_equal_iff hp _ _).mpr
  change ((A.completions hp) ((A.completions hp).symm (T,A.outsideEquiv hp E))).2=(A.outsideEquiv hp E)
  rw [Equiv.apply_symm_apply]
theorem fill_contains (hp : 0<p) (E : A.Exterior hp) (T : Half p) :
    E.val ⊆ (A.fill hp E T).1.edges := by
  rw [←A.fill_exterior hp E T]
  rintro f ⟨j,mem⟩
  exact mem.1
end BoundaryHull
structure OrdinaryHole (p m : ℕ) (hp : 0<p) where
  diameter : Fin (p+m)
  hull : BoundaryHull p m
  edges : Set Chord
  exterior : ∃ E : hull.Exterior hp, edges=liftHalfEdges diameter E.val
namespace OrdinaryHole
theorem ext {p m} {hp : 0<p} {X Y : OrdinaryHole p m hp}
    (d : X.diameter=Y.diameter) (h : X.hull=Y.hull) (e : X.edges=Y.edges) : X=Y := by
  cases X; cases Y; congr
noncomputable def encode {p m : ℕ} (hp : 0<p) :
    OrdinaryHole p m hp ≃ Fin (p+m) × ((A : BoundaryHull p m) × A.Exterior hp) where
  toFun X := (X.diameter,⟨X.hull,X.exterior.choose⟩)
  invFun z := ⟨z.1,z.2.1,liftHalfEdges z.1 z.2.2.val,⟨z.2.2,rfl⟩⟩
  left_inv X := ext rfl rfl X.exterior.choose_spec.symm
  right_inv z := by
    obtain ⟨i,A,E⟩ := z
    refine Prod.ext rfl ?_
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    apply Subtype.ext
    let X : OrdinaryHole p m hp := ⟨i,A,liftHalfEdges i E.val,⟨E,rfl⟩⟩
    exact liftHalfEdges_injective i (A.outside_valid hp X.exterior.choose)
      (A.outside_valid hp E) X.exterior.choose_spec.symm
noncomputable def equiv {p m : ℕ} (hp : 0<p) :
    OrdinaryHole p m hp ≃ Fin (p+m) × CyclicGaps p m :=
  (encode hp).trans (Equiv.prodCongr (Equiv.refl _) (hullExteriorEquiv hp))
theorem count {n k : ℕ} (hk : k<n) :
    Nat.card (OrdinaryHole (k+2) (n-k-1) (by omega))=(n+1)*(2*n-k).choose (n+1) := by
  rw [Nat.card_congr (equiv (show 0<k+2 by omega)),show k+2+(n-k-1)=n+1 by omega]
  exact ordinary_gap_faces hk
noncomputable def complete {p m} {hp : 0<p} (X : OrdinaryHole p m hp) (T : Half p) :
    Cyclic.CentrallySymmetric (p+m) :=
  Cyclic.build (by omega) (X.diameter,(X.hull.fill hp X.exterior.choose T).1)
theorem complete_contains {p m} {hp : 0<p} (X : OrdinaryHole p m hp) (T : Half p) :
    X.edges ⊆ (X.complete T).1.edges := by
  rw [X.exterior.choose_spec]
  exact liftHalfEdges_mono X.diameter (X.hull.fill_contains hp X.exterior.choose T)
end OrdinaryHole
end Polygon
end

section
namespace Polygon
open Reading
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
def cutHull : BoundaryHull (p+1) m where
  vertex j := if j≤p then A.vertex j-A.vertex 0 else p+1+m
  last j hj := by simp [show ¬j≤p by omega]
  inc j hj := by
    by_cases jp : j<p
    · simp only [if_pos (show j≤p by omega),if_pos (show j+1≤p by omega)]
      have := A.inc j jp; have := A.lower j; omega
    · have eq : j=p := by omega
      subst j
      simp only [le_rfl,if_true,Nat.not_succ_le_self,if_false]
      have := A.bound; omega
  bound := by simp
def pole : Fin (p+1+m) := ⟨A.vertex 0,by have := A.lower p; have := A.bound; omega⟩
@[simp] theorem cut_first : A.cutHull.vertex 0=0 := by simp [cutHull]
@[simp] theorem cut_last : A.cutHull.vertex (p+1)=p+1+m := by simp [cutHull]
theorem cut_width {j : ℕ} (hj : j≤p) : A.cutHull.width j=A.width j := by
  simp only [width,if_pos (show j<p+1 by omega)]
  by_cases jp : j<p
  · simp only [if_pos jp,cutHull,if_pos hj,if_pos (show j+1≤p by omega)]
    have := A.lower j; have := A.lower (j+1); omega
  · have eq : j=p := by omega
    subst j
    simp only [lt_irrefl,if_false,cutHull,le_rfl,if_true,Nat.not_succ_le_self]
    have := A.lower p; have := A.bound; omega
@[simp] theorem cut_wrap_width : A.cutHull.width (p+1)=1 := by
  simp [width]
private theorem only_segment {w : ℕ} (hw : w=1) (X Y : Half w) : X=Y := by
  subst w
  apply dissection_ext
  ext ⟨a,b⟩
  have only (T : Half 1) (e : (a,b)∈T.edges) : a=0 ∧ b=1 := by
    have ab := (T.valid _ e).1; have bo := (T.valid _ e).2
    change a<b at ab; change b≤1 at bo; omega
  exact ⟨fun h => (only X h).1 ▸ (only X h).2 ▸ outer_edge (by omega) Y,
    fun h => (only Y h).1 ▸ (only Y h).2 ▸ outer_edge (by omega) X⟩
noncomputable def cutFillings : A.Fillings ≃ A.cutHull.Fillings where
  toFun F j := if hj : j.val≤p then resize (A.cut_width hj).symm (F ⟨j.val,by omega⟩)
    else sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  invFun F j := resize (A.cut_width (show j.val≤p by have := j.isLt; omega)) (F ⟨j.val,by have := j.isLt; omega⟩)
  left_inv F := by
    funext j; apply dissection_ext
    simp only [resize_edges,dif_pos (show j.val≤p by have := j.isLt; omega)]
  right_inv F := by
    funext j
    by_cases hj : j.val≤p
    · apply dissection_ext; simp only [dif_pos hj,resize_edges]
    · have eq : j.val=p+1 := by have := j.isLt; omega
      exact only_segment (by rw [eq,A.cut_wrap_width]) _ _
theorem outer_in_exterior (hp : 0<p) (E : A.Exterior hp) : (0,p+m)∈E.val := by
  obtain ⟨X,T,rfl⟩ := E
  refine ⟨Fin.last p,outer_edge (by omega) T.1,?_⟩
  have outward0 : bank (p+m) (fun _=>false) (A.side (Fin.last p)) (outward (Fin.last p)) 0 :=
    (A.exterior_iff _ _).mpr (by simp)
  have outwardM : bank (p+m) (fun _=>false) (A.side (Fin.last p)) (outward (Fin.last p)) (p+m) :=
    (A.exterior_iff _ _).mpr (by simp only [Fin.val_last,lt_irrefl,if_false]; right; have := A.bound; omega)
  exact fun i => ⟨(A.gap_region hp _ _).mpr outward0 i,(A.gap_region hp _ _).mpr outwardM i⟩
def centralEdges (E : A.cutHull.Exterior (by omega)) : Set Chord :=
  liftHalfEdges A.pole (E.val \ {(0,p+1+m)})
theorem centralEdges_injective : Function.Injective A.centralEdges := by
  intro E F eq
  have same := liftHalfEdges_injective A.pole
    (E:=E.val \ {(0,p+1+m)}) (F:=F.val \ {(0,p+1+m)})
    (fun f hf => A.cutHull.outside_valid _ E f hf.1)
    (fun f hf => A.cutHull.outside_valid _ F f hf.1) eq
  apply Subtype.ext; ext e
  by_cases hd : e=(0,p+1+m)
  · subst e
    exact ⟨fun _ => A.cutHull.outer_in_exterior _ F,fun _ => A.cutHull.outer_in_exterior _ E⟩
  · have f := Set.ext_iff.mp same e
    simpa [hd] using f
end BoundaryHull
structure CentralHole (p m : ℕ) where
  hull : BoundaryHull p m
  edges : Set Chord
  exterior : ∃ E, edges=hull.centralEdges E
namespace CentralHole
theorem ext {p m} {X Y : CentralHole p m}
    (h : X.hull=Y.hull) (e : X.edges=Y.edges) : X=Y := by cases X; cases Y; congr
noncomputable def encode (p m : ℕ) :
    CentralHole p m ≃ ((A : BoundaryHull p m) × A.cutHull.Exterior (by omega)) where
  toFun X := ⟨X.hull,X.exterior.choose⟩
  invFun z := ⟨z.1,z.1.centralEdges z.2,⟨z.2,rfl⟩⟩
  left_inv X := ext rfl X.exterior.choose_spec.symm
  right_inv z := by
    obtain ⟨A,E⟩ := z
    refine Sigma.ext rfl ?_
    apply heq_of_eq
    let X : CentralHole p m := ⟨A,A.centralEdges E,⟨E,rfl⟩⟩
    exact A.centralEdges_injective X.exterior.choose_spec.symm
noncomputable def equiv (p m : ℕ) : CentralHole p m ≃ CyclicGaps p m :=
  (encode p m).trans ((Equiv.sigmaCongrRight
    (fun A => (A.cutHull.outsideEquiv (by omega)).trans A.cutFillings.symm)).trans
    ((CyclicExterior.fillingEquiv p m).symm.trans (CyclicExterior.equiv p m).symm))
theorem count {n k : ℕ} (hk : k≤n) :
    Nat.card (CentralHole k (n-k))=(2*n-k).choose n :=
  (Nat.card_congr (equiv k (n-k))).trans (central_gap_faces hk)
noncomputable def complete {p m} (X : CentralHole p m) (T : Half (p+1)) :
    Cyclic.CentrallySymmetric (p+1+m) :=
  Cyclic.build (by omega) (X.hull.pole,(X.hull.cutHull.fill (by omega) X.exterior.choose T).1)
theorem complete_contains {p m} (X : CentralHole p m) (T : Half (p+1)) :
    X.edges ⊆ (X.complete T).1.edges := by
  rw [X.exterior.choose_spec]
  exact liftHalfEdges_mono X.hull.pole (fun _ hf => X.hull.cutHull.fill_contains _
    X.exterior.choose T hf.1)
end CentralHole
end Polygon
end

section
namespace Polygon
def FreeChord (M : ℕ) (E : Set Chord) (e : Chord) : Prop :=
  Valid M e ∧ e∉E ∧ ∀ f∈E, ¬Crosses M (fun _=>false) e f
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
theorem mem_vertexSet (x : ℕ) : x ∈ A.vertexSet ↔ ∃ j : Fin (p+1), A.vertex j=x := by
  simp [vertexSet]
theorem monotone_fin : StrictMono (fun j : Fin (p+1) => A.vertex j) := by
  intro i j lt
  have ij : i.val<j.val := lt; have hj := j.isLt
  have := A.spread ij.le (show j.val≤p by omega)
  change A.vertex i<A.vertex j; omega
noncomputable def ofSet (V : Finset ℕ) (card : V.card=p+1) (bound : ∀ x∈V, x≤p+m) :
    BoundaryHull p m where
  vertex j := V.orderEmbOfFin card ⟨min j p,by omega⟩
  last j hj := by simp [min_eq_right hj]
  inc j hj := (V.orderEmbOfFin card).strictMono (show (⟨min j p,by omega⟩ : Fin (p+1)).val
    < (⟨min (j+1) p,by omega⟩ : Fin (p+1)).val by dsimp; omega)
  bound := Nat.lt_succ_of_le (bound _ (V.orderEmbOfFin_mem card _))
@[simp] theorem ofSet_vertexSet (V : Finset ℕ) (card : V.card=p+1) (bound : ∀ x∈V, x≤p+m) :
    (ofSet V card bound).vertexSet=V := by
  have eq (i : Fin (p+1)) : (ofSet V card bound).vertex i=V.orderEmbOfFin card i := by
    change V.orderEmbOfFin card _=_
    congr 1
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  unfold vertexSet
  simp only [eq,Finset.image_orderEmbOfFin_univ]
theorem vertexSet_injective : Function.Injective (BoundaryHull.vertexSet (p:=p) (m:=m)) := by
  intro A B eq
  let V := A.vertexSet
  have hA : (fun i : Fin (p+1) => A.vertex i)=V.orderEmbOfFin A.vertexSet_card :=
    Finset.orderEmbOfFin_unique _ (fun i => (A.mem_vertexSet _).mpr ⟨i,rfl⟩) A.monotone_fin
  have hB : (fun i : Fin (p+1) => B.vertex i)=V.orderEmbOfFin A.vertexSet_card :=
    Finset.orderEmbOfFin_unique _ (fun i => by change B.vertex i∈A.vertexSet; rw [eq]; exact (B.mem_vertexSet _).mpr ⟨i,rfl⟩) B.monotone_fin
  apply ext; funext j
  let i : Fin (p+1) := ⟨min j p,by omega⟩
  have t := congrFun (hA.trans hB.symm) i
  by_cases hj : j≤p
  · simpa only [i,min_eq_left hj] using t
  · rw [A.last j (by omega),B.last j (by omega)]
    simpa only [i,min_eq_right (show p≤j by omega)] using t
theorem sides_outside (hp : 0<p) (T : (A.marks hp).Face) (i : Fin (p+1)) :
    A.side i∈A.outsideEdges hp T := by
  have endpoints := @cut_on_bank (p+m) (fun _=>false) (A.side i) (outward i)
  exact ⟨i,T.2 i,fun j => ⟨(A.gap_region hp i _).mpr endpoints.1 j,
    (A.gap_region hp i _).mpr endpoints.2 j⟩⟩
theorem free_in_hub (hp : 0<p) (E : A.Exterior hp) {e : Chord}
    (free : FreeChord (p+m) E.val e) : e.1∈A.vertexSet ∧ e.2∈A.vertexSet := by
  obtain ⟨S,T,rfl⟩ := E
  have inside (i : Fin (p+1)) : @onBank (p+m) (fun _=>false) (A.side i) (!(outward i)) e := by
    have off : ¬@onBank (p+m) (fun _=>false) (A.side i) (outward i) e := by
      intro z
      apply free.2.1
      refine ⟨i,((A.marks hp).restrict T (code (some i))).maximal e free.1
        ((A.gap_region hp i _).mpr z.1) ((A.gap_region hp i _).mpr z.2) (fun f hf => free.2.2 f ⟨i,hf⟩)⟩
    have z := bank_split (fun cross => free.2.2 _ (A.sides_outside hp T i) (alternates_comm cross))
    cases h : outward i <;> simp only [h,Bool.not_false,Bool.not_true] at off ⊢
    · exact z.resolve_right off
    · exact z.resolve_left off
  exact ⟨(A.mem_vertexSet _).mpr ((A.hub_region hp _).mp (fun j => (inside j).1)),
    (A.mem_vertexSet _).mpr ((A.hub_region hp _).mp (fun j => (inside j).2))⟩
theorem hub_safe (hp : 0<p) (E : A.Exterior hp) {e : Chord}
    (a : e.1∈A.vertexSet) (b : e.2∈A.vertexSet) : ∀ f∈E.val, ¬Crosses (p+m) (fun _=>false) e f := by
  obtain ⟨S,T,rfl⟩ := E
  rintro f ⟨j,mem⟩
  have ba := (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp a) j
  have bb := (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp b) j
  exact fun cross => opp_sides (outward j) (by simpa [marks,code] using mem.2 j)
    ⟨ba,bb⟩ (alternates_comm cross)
private theorem free_cross (hp : 0<p) (E : A.Exterior hp) (a b c d : ℕ)
    (ab : a<b) (bc : b<c) (cd : c<d) (dp : d≤p) :
    FreeChord (p+m) E.val (A.vertex a,A.vertex c) ∧ FreeChord (p+m) E.val (A.vertex b,A.vertex d) := by
  have mono {i j : ℕ} (ij : i<j) (jp : j≤p) : A.vertex i<A.vertex j := by
    have := A.spread ij.le jp; omega
  have mab := mono ab (by omega); have mbc := mono bc (by omega); have mcd := mono cd dp
  have vb := A.upper d; have bnd := A.bound
  have mem (i : ℕ) (ip : i≤p) : A.vertex i∈A.vertexSet := (A.mem_vertexSet _).mpr ⟨⟨i,by omega⟩,rfl⟩
  have safe₁ := A.hub_safe hp E (e:=(A.vertex a,A.vertex c)) (mem a (by omega)) (mem c (by omega))
  have safe₂ := A.hub_safe hp E (e:=(A.vertex b,A.vertex d)) (mem b (by omega)) (mem d dp)
  have cross := (cyclic_cross (M:=p+m) (mab.trans mbc) (mbc.trans mcd)).mpr (Or.inl ⟨mab,mbc,mcd⟩)
  exact ⟨⟨⟨mab.trans mbc,by omega⟩,fun h => safe₂ _ h (alternates_comm cross),safe₁⟩,
    ⟨⟨mbc.trans mcd,by omega⟩,fun h => safe₁ _ h cross,safe₂⟩⟩
theorem vertexSet_iff_free (hp : 3≤p) (E : A.Exterior (by omega)) (x : ℕ) :
    x∈A.vertexSet ↔ ∃ e, FreeChord (p+m) E.val e ∧ (x=e.1 ∨ x=e.2) := by
  constructor
  · intro xh
    obtain ⟨i,rfl⟩ := (A.mem_vertexSet _).mp xh
    have iv := i.isLt
    have base := A.free_cross (by omega) E 0 1 2 p (by omega) (by omega) (by omega) le_rfl
    by_cases i0 : i.val=0
    · exact ⟨_,base.1,Or.inl (congrArg A.vertex i0)⟩
    by_cases i1 : i.val=1
    · exact ⟨_,base.2,Or.inl (congrArg A.vertex i1)⟩
    by_cases ip : i.val=p
    · exact ⟨_,base.2,Or.inr (congrArg A.vertex ip)⟩
    exact ⟨_,(A.free_cross (by omega) E 0 1 i.val p (by omega) (by omega) (by omega) le_rfl).1,Or.inr rfl⟩
  · rintro ⟨e,he,rfl|rfl⟩
    · exact (A.free_in_hub (by omega) E he).1
    · exact (A.free_in_hub (by omega) E he).2
end BoundaryHull
end Polygon
end

section
namespace Polygon
open Reading
def diameterAt (h x : ℕ) : Chord := (x,x+h)
private theorem rotate_diameter {h r x : ℕ} (hr : r<h) (hx : x<h) :
    Cyclic.chordMap (Cyclic.shift (2*h) r) (diameterAt h x)=
    diameterAt h (Cyclic.shift h r x) := by
  grind [Cyclic.chordMap, Cyclic.shift, diameterAt, orderedChord]
private theorem half_unshift {h i x : ℕ} (hi : i<h) (hx : x<h) :
    Cyclic.shift h i (Cyclic.shift h (h-i) x)=x ∧ Cyclic.shift h (h-i) x<h := by
  dsimp [Cyclic.shift]; split_ifs <;> omega
namespace OrdinaryHole
theorem diameter_mem {p m} {hp : 0<p} (X : OrdinaryHole p m hp) :
    diameterAt (p+m) X.diameter.val ∈ X.edges := by
  rw [X.exterior.choose_spec]
  refine ⟨(0,p+m),Or.inl (X.hull.outer_in_exterior hp X.exterior.choose),?_⟩
  have i := X.diameter.isLt
  simpa [diameterAt,Cyclic.shift,i] using rotate_diameter (x:=0) i (by omega)
theorem edges_injective {p m} (hp : 3≤p) :
    Function.Injective (OrdinaryHole.edges (p:=p) (m:=m) (hp:=by omega)) := by
  intro X Y eq
  let T : Half p := sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  let S := Y.complete T
  obtain ⟨x,_,unique⟩ := unique_diameter (show 0<p+m by omega) S.val S.property
  have d : X.diameter=Y.diameter := by
    apply Fin.ext
    exact (unique _ ⟨X.diameter.isLt,Y.complete_contains T (eq ▸ X.diameter_mem)⟩).trans
      (unique _ ⟨Y.diameter.isLt,Y.complete_contains T Y.diameter_mem⟩).symm
  have same : X.exterior.choose.val=Y.exterior.choose.val := by
    apply liftHalfEdges_injective X.diameter (X.hull.outside_valid _ _) (Y.hull.outside_valid _ _)
    rw [←X.exterior.choose_spec,d,←Y.exterior.choose_spec,eq]
  apply OrdinaryHole.ext d _ eq
  apply BoundaryHull.vertexSet_injective
  ext x; rw [X.hull.vertexSet_iff_free hp X.exterior.choose,Y.hull.vertexSet_iff_free hp Y.exterior.choose,same]
end OrdinaryHole
private theorem crosses_diameter {h x a b : ℕ} (hx : x<h) (ab : a<b) (bh : b≤h)
    (_ne : (a,b)≠(0,h)) :
    (Crosses (2*h-1) (fun _=>false) (diameterAt h x) (a,b) ↔ a<x ∧ x<b) ∧
    (Crosses (2*h-1) (fun _=>false) (diameterAt h x) (oppHalf h (a,b)) ↔ a<x ∧ x<b) := by
  grind [cyclic_cross, diameterAt, oppHalf]
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
theorem cut_spanned (positive : 0<p) (E : A.cutHull.Exterior (by omega)) {x : ℕ} (hx : x<p+1+m) :
    (∃ e∈E.val, e≠(0,p+1+m) ∧ e.1<x ∧ x<e.2) ↔ x∉A.cutHull.vertexSet := by
  obtain ⟨S,T,rfl⟩ := E
  let D := A.cutHull
  have hp : 0<p+1 := by omega
  constructor
  · rintro ⟨e,⟨j,mem⟩,ne,lo,hi⟩ vx
    obtain ⟨i,ei⟩ := (D.mem_vertexSet _).mp vx
    have c := ((D.marks hp).restrict T (code (some j))).valid _ mem
    have a := (D.exterior_iff _ _).mp ((D.gap_region hp j _).mp c.2.1)
    have b := (D.exterior_iff _ _).mp ((D.gap_region hp j _).mp c.2.2)
    by_cases jv : j.val<p+1
    · rw [if_pos jv] at a b
      by_cases ij : i.val≤j.val
      · have := D.spread ij (show j.val≤p+1 by omega); omega
      · have := D.spread (i:=j.val+1) (j:=i.val) (by omega) (Nat.le_of_lt_succ i.isLt); omega
    · simp only [if_neg jv,D,cut_first,cut_last] at a b
      have l := c.1.1; have r := c.1.2
      exact ne (Prod.ext (by omega) (by omega))
  · intro missed
    have reachable : ∃ i, x≤D.vertex i := ⟨p+1,by simp [D]; omega⟩
    let k := Nat.find reachable
    have ki : x≤D.vertex k := Nat.find_spec reachable
    have kb : k≤p+1 := Nat.find_min' reachable (show x≤D.vertex (p+1) by simp [D]; omega)
    have ne : ∀ i≤p+1, D.vertex i ≠ x := fun i hi eq => missed ((D.mem_vertexSet x).mpr ⟨⟨i,by omega⟩,eq⟩)
    have kz : 0<k := by
      by_contra! h; obtain z : k=0 := by omega
      rw [z,show D.vertex 0=0 from A.cut_first] at ki
      exact ne 0 (by omega) (by rw [show D.vertex 0=0 from A.cut_first]; omega)
    let j : Fin (p+1+1) := ⟨k-1,by omega⟩
    have jl : j.val<p+1 := by dsimp [j]; omega
    have jnext : j.val+1=k := by dsimp [j]; omega
    have previous : ¬x≤D.vertex j := Nat.find_min reachable (by change k-1<k; omega)
    have siden : D.side j=(D.vertex j,D.vertex k) := by simp [side,jl,jnext]
    refine ⟨D.side j,D.sides_outside hp T j,?_,?_,?_⟩
    · intro eq
      rw [siden,Prod.mk.injEq] at eq
      by_cases jk : j.val=0
      · have k1 : k=1 := by omega
        have last : D.vertex (p+1)=p+1+m := A.cut_last
        have step := D.spread (i:=k) (j:=p+1) (by omega) le_rfl; omega
      · have step := D.spread (Nat.zero_le j.val) (show j.val≤p+1 by omega); omega
    · rw [siden]; exact Nat.lt_of_not_ge previous
    · rw [siden]; exact lt_of_le_of_ne ki (Ne.symm (ne k kb))
theorem diameter_safe_iff (hp : 0<p) (E : A.cutHull.Exterior (by omega)) {x : ℕ} (hx : x<p+1+m) :
    (∀ f∈A.centralEdges E, ¬Crosses (2*(p+1+m)-1) (fun _=>false) (diameterAt (p+1+m) x) f) ↔
    x∈A.vertexSet := by
  let h := p+1+m
  let r := A.pole.val
  have hr : r<h := A.pole.isLt
  let y := Cyclic.shift h (h-r) x
  obtain ⟨back,hy⟩ := half_unshift hr hx
  change Cyclic.shift h r y=x at back
  change y<h at hy
  have rot := rotate_diameter hr hy
  rw [back] at rot
  have aligned : (∀ f∈A.centralEdges E, ¬Crosses (2*h-1) (fun _=>false) (diameterAt h x) f) ↔
      ¬∃ e∈E.val, e≠(0,h) ∧ e.1<y ∧ y<e.2 := by
    have test {e : Chord} (he : Valid (2*h-1) e) :
        Crosses (2*h-1) (fun _=>false) (diameterAt h x) (Cyclic.chordMap (Cyclic.shift (2*h) r) e) ↔
        Crosses (2*h-1) (fun _=>false) (diameterAt h y) e := by
      rw [←rot]
      obtain ⟨a,b⟩ := e
      obtain ⟨ab,bh⟩ := he
      change a<b at ab; change b≤2*h-1 at bh
      exact Cyclic.rot_cross (by omega) (by omega) (by omega) (by omega) (by omega)
    constructor
    · rintro safe ⟨⟨a,b⟩,he,ne,lo,hi⟩
      obtain ⟨ab,bh⟩ := A.cutHull.outside_valid _ E _ he
      change a<b at ab; change b≤h at bh
      apply safe _ ⟨(a,b),Or.inl ⟨he,ne⟩,rfl⟩
      exact (test (e:=(a,b)) ⟨ab,by change b≤2*h-1; omega⟩).mpr
        ((crosses_diameter hy ab bh ne).1.mpr ⟨lo,hi⟩)
    · rintro no _ ⟨f,hf,rfl⟩
      rcases hf with ⟨he,ne⟩|⟨⟨a,b⟩,⟨he,ne⟩,rfl⟩
      · obtain ⟨a,b⟩ := f
        obtain ⟨ab,bh⟩ := A.cutHull.outside_valid _ E _ he
        change a<b at ab; change b≤h at bh
        intro cross
        exact no ⟨(a,b),he,ne,(crosses_diameter hy ab bh ne).1.mp
          ((test (e:=(a,b)) ⟨ab,by change b≤2*h-1; omega⟩).mp cross)⟩
      · obtain ⟨ab,bh⟩ := A.cutHull.outside_valid _ E _ he
        change a<b at ab; change b≤h at bh
        intro cross
        exact no ⟨(a,b),he,ne,(crosses_diameter hy ab bh ne).2.mp ((test (oppHalf_valid ab bh)).mp cross)⟩
  rw [aligned,A.cut_spanned hp E hy,not_not,A.cutHull.mem_vertexSet,A.mem_vertexSet]
  have br := A.bound
  constructor
  · rintro ⟨j,eq⟩
    by_cases jp : j.val≤p
    · refine ⟨⟨j,by omega⟩,?_⟩
      change A.vertex j=x
      change (if j.val≤p then A.vertex j-A.vertex 0 else h)=y at eq
      rw [if_pos jp] at eq
      have lo := A.lower j; have hi := A.upper j
      dsimp [Cyclic.shift,r,pole,h] at back
      dsimp [h] at hy
      split at back <;> omega
    · have last : j.val=p+1 := by have := j.isLt; omega
      rw [last,A.cut_last] at eq; omega
  · rintro ⟨j,eq⟩
    refine ⟨⟨j.val,by have := j.isLt; omega⟩,?_⟩
    have jp : j.val≤p := by have := j.isLt; omega
    change (if j.val≤p then A.vertex j-A.vertex 0 else h)=y
    rw [if_pos jp]
    have lo := A.lower j; have hi := A.upper j
    dsimp [Cyclic.shift,r,pole,h] at back
    dsimp [h] at hy
    split at back <;> omega
end BoundaryHull
namespace CentralHole
theorem edges_injective {p m} (hp : 0<p) : Function.Injective (CentralHole.edges (p:=p) (m:=m)) := by
  intro X Y eq
  apply ext _ eq
  apply BoundaryHull.vertexSet_injective
  ext x
  by_cases hx : x<p+1+m
  · rw [←X.hull.diameter_safe_iff hp X.exterior.choose hx,←Y.hull.diameter_safe_iff hp Y.exterior.choose hx,
      ←X.exterior.choose_spec,←Y.exterior.choose_spec,eq]
  · have none (A : BoundaryHull p m) : x∉A.vertexSet := by
      rintro mem
      obtain ⟨i,rfl⟩ := (A.mem_vertexSet _).mp mem
      have := A.upper i; have := A.bound; omega
    exact iff_of_false (none X.hull) (none Y.hull)
end CentralHole
end Polygon
end

section
section
theorem length_sum (n : ℕ) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.range n, (2 * n - (j + 2) + 1).choose n) =
      (2 * n).choose (n + 1) := by
  calc
    _ = ∑ j ∈ Finset.range n, ((n - 1 - j) + n).choose n := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      congr 1
      omega
    _ = ∑ j ∈ Finset.range n, (j + n).choose n :=
      Finset.sum_range_reflect (fun j => (j + n).choose n) n
    _ = _ := by
      have h := Nat.sum_range_add_choose (n - 1) n
      rwa [show n - 1 + 1 = n by omega, show n - 1 + n + 1 = 2 * n by omega] at h
theorem interval_count_sum (n : ℕ) (hn : 1 ≤ n) :
    (2 * n).choose n + n * (2 * n).choose n / 2 +
      (∑ j ∈ Finset.range n, (n - 1) * (2 * n - (j + 2) + 1).choose n) +
      (2 * n - 2).choose n =
    (2 * n).choose n * (2 * n + 1) / 2 + n * (2 * n - 2).choose n +
      (n - 1) * (2 * n - 2).choose (n + 1) := by
  rw [← Finset.mul_sum, length_sum n hn]
  have hsym : (2 * n - 1).choose (n - 1) = (2 * n - 1).choose n :=
    Nat.choose_symm_of_eq_add (by omega)
  have hcentral : (2 * n).choose n = 2 * (2 * n - 1).choose n := by
    rw [Nat.choose_eq_choose_pred_add (by omega) (by omega), hsym]
    exact (two_mul _).symm
  have hnear : (2 * n).choose (n + 1) = (2 * n - 1).choose n +
      ((2 * n - 2).choose n + (2 * n - 2).choose (n + 1)) := by
    rw [Nat.choose_succ_right (2 * n) n (by omega),
      Nat.choose_succ_right (2 * n - 1) n (by omega)]
    rfl
  rw [hcentral, hnear]
  have hdivide (a b : ℕ) : a * (2 * b) / 2 = a * b := by
    rw [Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide)]
  rw [hdivide, Nat.mul_comm (2 * (2 * n - 1).choose n) (2 * n + 1), hdivide]
  cases n with
  | zero => omega
  | succ m => simp only [Nat.succ_sub_one]; ring
end
end

section
section
def centralFaces (n k : ℕ) := (2*n-k).choose n
def ordinaryFaces (n k : ℕ) := (n+1)*(2*n-k).choose (n+1)
theorem face_weight (n k : ℕ) (hk : k≤n) :
    ordinaryFaces n k + k*centralFaces n k = n * (2*n-k).choose n := by
  have h := Nat.choose_succ_right_eq (2*n-k) n
  rw [show 2*n-k-n=n-k by omega] at h
  unfold ordinaryFaces centralFaces
  nlinarith only [h,congrArg (fun z : ℕ => z*(2*n-k).choose n) (Nat.sub_add_cancel hk)]
theorem weighted_face_sum (n : ℕ) (hn : 1≤n) :
    (2*n).choose n +
      (∑ j ∈ Finset.range n, (if j=0 then 1 else 2) *
        (ordinaryFaces n (j+1) + (j+1)*centralFaces n (j+1))) + centralFaces n 2 =
      (2*n).choose n*(2*n+1)/2 + n*(2*n-2).choose n + (n-1)*(2*n-2).choose (n+1) := by
  let B := (2*n).choose n
  let C := (2*n).choose (n+1)
  let F (j : ℕ) := (2*n-(j+1)).choose n
  have sums : (∑ j ∈ Finset.range n, F j)=C := by
    dsimp only [C]; rw [←length_sum n hn]; apply Finset.sum_congr rfl
    intro j h
    have bound := Finset.mem_range.mp h
    unfold F; congr 1; omega
  have zero : 2*(F 0)=B := by
    change 2*(2*n-1).choose n=(2*n).choose n
    have eq := Nat.choose_eq_choose_pred_add (n:=2*n) (k:=n) (by omega) (by omega)
    rw [Nat.choose_symm_of_eq_add (show 2*n-1=(n-1)+n by omega)] at eq
    simpa only [two_mul] using eq.symm
  have near := Nat.choose_succ_right_eq (2*n) n
  change C*(n+1)=B*(2*n-n) at near
  rw [show 2*n-n=n by omega] at near
  have weights (j : ℕ) (hj : j∈Finset.range n) :
      (if j=0 then 1 else 2)*(ordinaryFaces n (j+1)+(j+1)*centralFaces n (j+1)) +
        (if j=0 then n*(F 0) else 0) = 2*n*(F j) := by
    grind [face_weight]
  have adjust := Finset.sum_congr (s₁:=Finset.range n) rfl weights
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hn),
    ←Finset.mul_sum,sums] at adjust
  have ref := interval_count_sum n hn
  rw [←Finset.mul_sum,length_sum n hn] at ref
  rw [←ref]
  change B + _ + centralFaces n 2 = B+n*B/2 + (n-1)*C + centralFaces n 2
  have half : n*B/2=n*F 0 := by rw [←zero,Nat.mul_left_comm n 2,Nat.mul_div_cancel_left _ (by decide)]
  rw [half]
  have minus : n-1+1=n := by omega
  nlinarith only [adjust,near,congrArg (fun z : ℕ => n*z) zero,congrArg (fun z : ℕ => z*C) minus]
end
end

section
section
def linearIntervalPairs {α : Type*} (r : α → α → Prop) : Set (α × α) :=
  {p | r p.1 p.2 ∧ ∀ x y, r p.1 x → r x p.2 → r p.1 y → r y p.2 → r x y ∨ r y x}
theorem sortable_interval_ncard {α : Type*} (sortable : α → Prop) (weakLE : α → α → Prop) :
    {p : α × α | sortable p.1 ∧ sortable p.2 ∧ weakLE p.1 p.2 ∧
      ∀ z₁ z₂, sortable z₁ → sortable z₂ → weakLE p.1 z₁ → weakLE z₁ p.2 →
        weakLE p.1 z₂ → weakLE z₂ p.2 → weakLE z₁ z₂ ∨ weakLE z₂ z₁}.ncard =
    (linearIntervalPairs (fun x y : Subtype sortable => weakLE x.val y.val)).ncard := by
  apply Set.ncard_congr'
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨⟨x, y⟩, hx, hy, hxy, chain⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy, fun a b => chain a b a.property b.property⟩
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, chain⟩
    exact ⟨(x, y), hx, hy, hxy, fun a b ha hb => chain ⟨a, ha⟩ ⟨b, hb⟩⟩
  · rintro ⟨⟨x, y⟩, hx, hy, hxy, chain⟩
    rfl
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, chain⟩
    rfl
private theorem map_mem {a b : Type*} {u : a → a → Prop} {v : b → b → Prop}
    (f : a ≃ b) (hf : ∀ x y, u x y ↔ v (f x) (f y)) {p : a × a}
    (hp : p ∈ linearIntervalPairs u) : (f p.1, f p.2) ∈ linearIntervalPairs v := by
  refine ⟨(hf _ _).mp hp.1, ?_⟩
  intro x y
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  intro h₁ h₂ h₃ h₄
  exact (hp.2 x y ((hf _ _).mpr h₁) ((hf _ _).mpr h₂)
    ((hf _ _).mpr h₃) ((hf _ _).mpr h₄)).imp (hf _ _).mp (hf _ _).mp
theorem linear_interval_ncard_congr {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : α ≃ β) (he : ∀ x y, r x y ↔ s (e x) (e y)) :
    (linearIntervalPairs r).ncard = (linearIntervalPairs s).ncard := by
  apply Set.ncard_congr'
  have he' : ∀ x y, s x y ↔ r (e.symm x) (e.symm y) := fun x y => by
    simpa using (he (e.symm x) (e.symm y)).symm
  exact {
    toFun := fun p => ⟨(e p.val.1, e p.val.2), map_mem e he p.property⟩
    invFun := fun p => ⟨(e.symm p.val.1, e.symm p.val.2), map_mem e.symm he' p.property⟩
    left_inv := fun p => Subtype.ext (by simp)
    right_inv := fun p => Subtype.ext (by simp) }
end
end

namespace Reading
open Polygon TypeB
def geometricOrder {n : ℕ} {ω : List (Fin n)} (T U : SignedTri ω) : Prop :=
  Relation.ReflTransGen UpFlip T.val U.val
noncomputable def geometricCount {n : ℕ} (ω : List (Fin n)) : ℕ :=
  (linearIntervalPairs (@geometricOrder n ω)).ncard
theorem registered_geometric_ncard (n : ℕ) (ω : List (Fin n)) (hn : ω.Nodup) (hl : ω.length = n) :
    let cs := (CoxeterMatrix.B n).toCoxeterSystem
    let weakLE : (CoxeterMatrix.B n).Group → (CoxeterMatrix.B n).Group → Prop :=
      fun u w => cs.length u + cs.length (u⁻¹ * w) = cs.length w
    let sortable : (CoxeterMatrix.B n).Group → Prop := fun w =>
      ∃ K : List (Finset (Fin n)), K.Pairwise (fun A B => B ⊆ A) ∧
        cs.IsReduced (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) ∧
        cs.wordProd (K.flatMap (fun A => ω.filter (fun i => decide (i ∈ A)))) = w
    {p : (CoxeterMatrix.B n).Group × (CoxeterMatrix.B n).Group |
      sortable p.1 ∧ sortable p.2 ∧ weakLE p.1 p.2 ∧
      ∀ z₁ z₂, sortable z₁ → sortable z₂ → weakLE p.1 z₁ → weakLE z₁ p.2 →
        weakLE p.1 z₂ → weakLE z₂ p.2 → weakLE z₁ z₂ ∨ weakLE z₂ z₁}.ncard = geometricCount ω := by
  apply (sortable_interval_ncard (Coxeter.sortable ω) (weak (csB n))).trans
  exact linear_interval_ncard_congr (sortableTriEquiv ω hn hl)
    (fun x y => registered_weak_iff_up_path ω (fullWord_of_nodup_length hn hl) x.property y.property)
end Reading

namespace Polygon
private theorem cross_sorted {M a b x y : ℕ} (ab : a < b) (xy : x < y) :
    Crosses M (fun _ => false) (a,b) (x,y) ↔
      a < x ∧ x < b ∧ b < y ∨ x < a ∧ a < y ∧ y < b := by
  simp only [Crosses, position, Bool.false_eq_true, if_false, Alternates]
  omega
def splitLink {M : ℕ} (T : Half M) (k : ℕ) : Prop :=
  2 ≤ k ∧ ((0,k) ∈ T.edges ∨ (1,k) ∈ T.edges)
theorem split_apex {M : ℕ} (hM : 2 ≤ M) (T : Half M) :
    ∃! j, splitLink T j ∧ (0,j) ∈ T.edges ∧ (1,j) ∈ T.edges ∧
      ∀ k, 2 ≤ k →
        ((0,k) ∈ T.edges ↔ splitLink T k ∧ j ≤ k) ∧
        ((1,k) ∈ T.edges ↔ splitLink T k ∧ k ≤ j) := by
  classical
  have edge : (1,2) ∈ T.edges := by
    apply T.maximal _ ⟨by decide,hM⟩
    rintro ⟨a,b⟩ he
    have hv := (T.valid _ he).1
    rw [cross_sorted (by decide : 1 < 2) hv]
    omega
  let R := (Finset.range (M+1)).filter (fun k => (1,k) ∈ T.edges)
  have mem : ∀ k, k ∈ R ↔ k < M+1 ∧ (1,k) ∈ T.edges := by simp [R]
  have two : 2 ∈ R := (mem 2).mpr ⟨by omega,edge⟩
  let j := R.max' ⟨2,two⟩
  obtain ⟨bound,right⟩ := (mem j).mp (R.max'_mem ⟨2,two⟩)
  have lo : 2 ≤ j := R.le_max' 2 two
  have right_le : ∀ {b}, (1,b) ∈ T.edges → b ≤ j := by
    intro b hb
    have h := (T.valid _ hb).2
    change b ≤ M at h
    exact R.le_max' b ((mem b).mpr ⟨by omega,hb⟩)
  have left : (0,j) ∈ T.edges := by
    apply T.maximal _ ⟨by change 0 < j; omega,by change j ≤ M; omega⟩
    rintro ⟨a,b⟩ e
    have hv := (T.valid _ e).1
    rw [cross_sorted (by omega : 0 < j) hv]
    by_cases ha : a = 1
    · subst a
      have := right_le e
      omega
    · have h := T.compatible _ right _ e
      rw [cross_sorted (by omega : 1 < j) hv] at h
      omega
  have left_ge : ∀ {k}, 2 ≤ k → (0,k) ∈ T.edges → j ≤ k := by
    intro k hk he
    have h := T.compatible _ he _ right
    rw [cross_sorted (by omega : 0 < k) (by omega : 1 < j)] at h
    omega
  refine ⟨j, ⟨⟨lo,Or.inl left⟩,left,right,?_⟩,?_⟩
  · intro k hk
    constructor
    · constructor
      · intro he
        exact ⟨⟨hk,Or.inl he⟩,left_ge hk he⟩
      · rintro ⟨⟨_,he|he⟩,h⟩
        · exact he
        · have := right_le he
          simpa [show k=j by omega] using left
    · constructor
      · intro he
        exact ⟨⟨hk,Or.inr he⟩,right_le he⟩
      · rintro ⟨⟨_,he|he⟩,h⟩
        · have := left_ge hk he
          simpa [show k=j by omega] using right
        · exact he
  · intro k ⟨link,hl,hr,_⟩
    exact Nat.le_antisymm (right_le hr) (left_ge link.1 hl)
def sameContraction {M : ℕ} (T U : Half M) : Prop :=
  (∀ k, splitLink T k ↔ splitLink U k) ∧
  (∀ a b, 2 ≤ a → ((a,b) ∈ T.edges ↔ (a,b) ∈ U.edges))
theorem lift_unique {M : ℕ} (hM : 2 ≤ M) {T U : Half M} (h : sameContraction T U)
    {j : ℕ} (hj : 2 ≤ j) (tj : (0,j) ∈ T.edges ∧ (1,j) ∈ T.edges)
    (uj : (0,j) ∈ U.edges ∧ (1,j) ∈ U.edges) : T = U := by
  have chart (S : Half M) (sj : (0,j) ∈ S.edges ∧ (1,j) ∈ S.edges) :
      ∀ k, 2 ≤ k → ((0,k) ∈ S.edges ↔ splitLink S k ∧ j ≤ k) ∧
        ((1,k) ∈ S.edges ↔ splitLink S k ∧ k ≤ j) := by
    obtain ⟨k,⟨_,_,_,H⟩,_⟩ := split_apex hM S
    have hk := H j hj
    obtain rfl : k = j := Nat.le_antisymm (hk.1.mp sj.1).2 (hk.2.mp sj.2).2
    exact H
  have ht := chart T tj
  have hu := chart U uj
  have edge (S : Half M) : (0,1) ∈ S.edges := by
    apply S.maximal _ ⟨by decide,by change 1 ≤ M; omega⟩
    rintro ⟨a,b⟩ he
    rw [cross_sorted (by decide : 0 < 1) (S.valid _ he).1]
    omega
  suffices T.edges = U.edges by
    cases T
    cases U
    cases this
    rfl
  ext ⟨a,b⟩
  by_cases ab : a < b
  · by_cases hb : 2 ≤ b
    · rcases a with _|⟨_|a⟩
      · rw [(ht b hb).1, (hu b hb).1, h.1]
      · rw [(ht b hb).2, (hu b hb).2, h.1]
      · exact h.2 _ _ (by omega)
    · obtain ⟨rfl,rfl⟩ : a=0 ∧ b=1 := by omega
      exact ⟨fun _ => edge U,fun _ => edge T⟩
  · exact ⟨fun e => False.elim (ab (T.valid _ e).1), fun e => False.elim (ab (U.valid _ e).1)⟩
private theorem link_bound {M k : ℕ} {T : Half M} (h : splitLink T k) : k ≤ M := by
  rcases h.2 with h|h <;> exact (T.valid _ h).2
theorem splitLink_iff_visible {M k : ℕ} (hM : 2 ≤ M) (T : Half M) (lo : 2 ≤ k) (hi : k ≤ M) :
    splitLink T k ↔ ∀ a b, 2 ≤ a → (a,b) ∈ T.edges → ¬(a < k ∧ k < b) := by
  constructor
  · intro h a b ha he
    rcases h.2 with z|z
    · have no := T.compatible _ z _ he
      rw [cross_sorted (by omega : 0 < k) (T.valid _ he).1] at no
      omega
    · have no := T.compatible _ z _ he
      rw [cross_sorted (by omega : 1 < k) (T.valid _ he).1] at no
      omega
  · intro vis
    obtain ⟨j,⟨link,_,_,chart⟩,_⟩ := split_apex hM T
    let p := if k ≤ j then 1 else 0
    have hp : p ≤ 1 := by unfold p; split <;> omega
    have pk : (p,k) ∈ T.edges := by
      apply T.maximal _ ⟨by change p < k; omega, hi⟩
      rintro ⟨a,b⟩ he
      have hab := (T.valid _ he).1
      change a < b at hab
      rw [cross_sorted (by omega : p < k) hab]
      by_cases ha : 2 ≤ a
      · have := vis a b ha he
        omega
      by_cases hb : 2 ≤ b
      · rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
        · have := ((chart b hb).1.mp he).2
          dsimp [p]; split <;> omega
        · have := ((chart b hb).2.mp he).2
          dsimp [p]; split <;> omega
      · omega
    refine ⟨lo,?_⟩
    rcases (show p=0 ∨ p=1 by omega) with h|h
    · exact Or.inl (h ▸ pk)
    · exact Or.inr (h ▸ pk)
def liftEdges {M : ℕ} (T : Half M) (j : ℕ) : Set Chord := {e | Valid M e ∧
    (e = (0,1) ∨ (2 ≤ e.1 ∧ e ∈ T.edges) ∨
      (splitLink T e.2 ∧ ((e.1 = 0 ∧ j ≤ e.2) ∨ (e.1 = 1 ∧ e.2 ≤ j))))}
private theorem lift_spec {M j a b : ℕ} {T : Half M} : (a,b) ∈ liftEdges T j ↔
    a < b ∧ b ≤ M ∧ ((a=0 ∧ b=1) ∨ (2 ≤ a ∧ (a,b) ∈ T.edges) ∨
      (splitLink T b ∧ ((a=0 ∧ j ≤ b) ∨ (a=1 ∧ b ≤ j)))) := by
  simp [liftEdges, Valid, and_assoc]
private theorem far_lift {M j a b : ℕ} {T : Half M} (ha : 2 ≤ a) :
    (a,b) ∈ liftEdges T j ↔ (a,b) ∈ T.edges := by
  rw [lift_spec]
  constructor
  · rintro ⟨_,_,h|h|h⟩
    · omega
    · exact h.2
    · omega
  · intro he
    exact ⟨(T.valid _ he).1,(T.valid _ he).2,Or.inr (Or.inl ⟨ha,he⟩)⟩
private theorem link_lift {M j k : ℕ} {T : Half M} (h : splitLink T k) :
    ∃ p, p ≤ 1 ∧ (p,k) ∈ liftEdges T j := by
  have lo := h.1
  have bound := link_bound h
  by_cases cut : j ≤ k
  · exact ⟨0,by decide,lift_spec.mpr ⟨by omega,bound,Or.inr (Or.inr ⟨h,Or.inl ⟨rfl,cut⟩⟩)⟩⟩
  · exact ⟨1,by decide,lift_spec.mpr ⟨by omega,bound,Or.inr (Or.inr ⟨h,Or.inr ⟨rfl,by omega⟩⟩)⟩⟩
theorem lift_compatible {M j : ℕ} (hM : 2 ≤ M) {T : Half M}
    {e f : Chord} (he : e ∈ liftEdges T j) (hf : f ∈ liftEdges T j) :
    ¬ Crosses M (fun _ => false) e f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨x,y⟩ := f
  rw [lift_spec] at he hf
  rw [cross_sorted he.1 hf.1]
  have ff (ha : 2 ≤ a) (hx : 2 ≤ x) (h : (a,b) ∈ T.edges) (g : (x,y) ∈ T.edges) :=
    (cross_sorted (M:=M) he.1 hf.1).not.mp (T.compatible _ h _ g)
  have lf (l : splitLink T b) (hx : 2 ≤ x) (g : (x,y) ∈ T.edges) :=
    ((splitLink_iff_visible hM T l.1 he.2.1).mp l) x y hx g
  have fl (l : splitLink T y) (ha : 2 ≤ a) (g : (a,b) ∈ T.edges) :=
    ((splitLink_iff_visible hM T l.1 hf.2.1).mp l) a b ha g
  rcases he.2.2 with h|⟨ha',h⟩|⟨hl,h⟩ <;> rcases hf.2.2 with f|⟨hx',f⟩|⟨fl',f⟩ <;>
    first | omega | exact ff ha' hx' h f | have := lf hl hx' f; omega | have := fl fl' ha' h; omega
def liftAt {M : ℕ} (hM : 2 ≤ M) (T : Half M) (j : ℕ) (hj : splitLink T j) : Half M where
  edges := liftEdges T j
  valid _ h := h.1
  compatible _ he _ hf := lift_compatible hM he hf
  maximal := by
    rintro ⟨a,b⟩ ⟨hab,hb⟩ comp
    change a < b at hab
    change b ≤ M at hb
    have safe : ∀ p q, (p,q) ∈ liftEdges T j →
        ¬ (a<p ∧ p<b ∧ b<q ∨ p<a ∧ a<q ∧ q<b) := by
      intro p q he
      exact (cross_sorted hab (lift_spec.mp he).1).not.mp (comp _ he)
    by_cases ha : 2 ≤ a
    · apply (far_lift ha).mpr
      apply T.maximal _ ⟨hab,hb⟩
      rintro ⟨x,y⟩ hxy
      have lt := (T.valid _ hxy).1
      change x < y at lt
      rw [cross_sorted hab lt]
      by_cases hx : 2 ≤ x
      · exact safe x y ((far_lift hx).mpr hxy)
      by_cases hy : 2 ≤ y
      · have link : splitLink T y := by
          refine ⟨hy,?_⟩
          rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
          · exact Or.inl hxy
          · exact Or.inr hxy
        obtain ⟨p,hp,he⟩ := link_lift (j:=j) link
        have := safe p y he
        omega
      · omega
    apply lift_spec.mpr
    refine ⟨hab,hb,?_⟩
    by_cases lo : 2 ≤ b
    · have link : splitLink T b := by
        apply (splitLink_iff_visible hM T lo hb).mpr
        intro x y hx hxy
        have := safe x y ((far_lift hx).mpr hxy)
        omega
      right; right
      refine ⟨link,?_⟩
      have jl := hj.1
      have jh := link_bound hj
      have h0 : (0,j) ∈ liftEdges T j := lift_spec.mpr ⟨by omega,jh,Or.inr (Or.inr ⟨hj,Or.inl ⟨rfl,le_rfl⟩⟩)⟩
      have h1 : (1,j) ∈ liftEdges T j := lift_spec.mpr ⟨by omega,jh,Or.inr (Or.inr ⟨hj,Or.inr ⟨rfl,le_rfl⟩⟩)⟩
      have := safe 0 j h0
      have := safe 1 j h1
      omega
    · omega
theorem liftAt_spec {M j : ℕ} (hM : 2 ≤ M) (T : Half M) (hj : splitLink T j) :
    let U := liftAt hM T j hj
    sameContraction T U ∧ (0,j) ∈ U.edges ∧ (1,j) ∈ U.edges := by
  dsimp only
  have lo := hj.1
  have hi := link_bound hj
  refine ⟨⟨?_,fun a b h => (far_lift h).symm⟩,
    lift_spec.mpr ⟨by omega,hi,Or.inr (Or.inr ⟨hj,Or.inl ⟨rfl,le_rfl⟩⟩)⟩,
    lift_spec.mpr ⟨by omega,hi,Or.inr (Or.inr ⟨hj,Or.inr ⟨rfl,le_rfl⟩⟩)⟩⟩
  intro k
  constructor
  · intro hk
    obtain ⟨p,hp,he⟩ := link_lift (j:=j) hk
    refine ⟨hk.1,?_⟩
    rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
    · exact Or.inl he
    · exact Or.inr he
  · rintro ⟨hk,h|h⟩
    · have he := (lift_spec (T:=T) (a:=0) (b:=k) (j:=j)).mp h
      rcases he.2.2 with h|h|h
      · omega
      · omega
      · exact h.1
    · have he := (lift_spec (T:=T) (a:=1) (b:=k) (j:=j)).mp h
      rcases he.2.2 with h|h|h
      · omega
      · omega
      · exact h.1
theorem in_fibre_iff {M : ℕ} (hM : 2 ≤ M) (T U : Half M) :
    sameContraction T U ↔ ∃ j, ∃ hj : splitLink T j, liftAt hM T j hj = U := by
  constructor
  · intro h
    obtain ⟨j,⟨link,lo,hi,_⟩,_⟩ := split_apex hM U
    have hj := (h.1 j).mpr link
    have spec := liftAt_spec hM T hj
    refine ⟨j,hj,lift_unique hM ⟨fun k => (spec.1.1 k).symm.trans (h.1 k),
      fun a b ha => (spec.1.2 a b ha).symm.trans (h.2 a b ha)⟩ hj.1 spec.2 ⟨lo,hi⟩⟩
  · rintro ⟨j,hj,rfl⟩
    exact (liftAt_spec hM T hj).1
end Polygon

namespace Polygon
def foldVertex (h x : ℕ) : ℕ := if x≤1 then 0 else if x≤h then x-1 else x-2
def projected (h : ℕ) (T : Half (2*h-1)) : Set Chord :=
  {e | e.1 < e.2 ∧ e ∈ imageChord (foldVertex h) '' T.edges}
def halfProjected {h : ℕ} (T : Half h) : Set Chord :=
  {e | e.1 < e.2 ∧ ∃ f∈T.edges, (f.1-1,f.2-1) = e}
theorem fold_lower {h x} (xh : x≤h) : foldVertex h x = x-1 := by
  dsimp [foldVertex]
  split_ifs <;> omega
theorem fold_lower_edge {h a b : ℕ} (ab : a<b) (bh : b≤h) :
    imageChord (foldVertex h) (a,b) = (a-1,b-1) := by
  grind [imageChord, fold_lower, ab.le]
theorem fold_upper_edge {h a b : ℕ} (hh : 2≤h) (ab : a<b) (bh : b≤h) :
    imageChord (foldVertex h) (oppHalf h (a,b)) = oppHalf (h-1) (a-1,b-1) := by
  dsimp [imageChord,oppHalf,foldVertex]
  split_ifs <;> ext <;> dsimp <;> omega
theorem fold_opp_strict {h a b : ℕ} (hh : 2≤h) (ab : a<b) (bh : b≤h) :
    (oppHalf (h-1) (a-1,b-1)).1 < (oppHalf (h-1) (a-1,b-1)).2 ↔ a-1<b-1 := by
  dsimp [oppHalf]
  split <;> dsimp <;> omega
theorem projected_glue {h} (hh : 2≤h) (T : Half h) :
    projected h (glueHalf (by omega) T) = halfProjected T ∪ oppHalf (h-1) '' halfProjected T := by
  ext e
  constructor
  · rintro ⟨lt,⟨g,(hg|⟨⟨a,b⟩,hab,rfl⟩),rfl⟩⟩
    · obtain ⟨a,b⟩ := g
      have v := T.valid _ hg
      rw [fold_lower_edge v.1 v.2] at lt ⊢
      exact Or.inl ⟨lt,_,hg,rfl⟩
    · have v := T.valid _ hab
      rw [fold_upper_edge hh v.1 v.2] at lt ⊢
      exact Or.inr ⟨_,⟨(fold_opp_strict hh v.1 v.2).mp lt,_,hab,rfl⟩,rfl⟩
  · rintro (⟨lt,⟨⟨a,b⟩,hg,rfl⟩⟩|⟨g,⟨lt,⟨⟨a,b⟩,hg,rfl⟩⟩,rfl⟩)
    · have v := T.valid _ hg
      exact ⟨lt,_,Or.inl hg,fold_lower_edge v.1 v.2⟩
    · have v := T.valid _ hg
      exact ⟨(fold_opp_strict hh v.1 v.2).mpr lt,_,Or.inr ⟨_,hg,rfl⟩,fold_upper_edge hh v.1 v.2⟩
theorem projected_far {h a b : ℕ} (T : Half h) (ha : 0<a) :
    (a,b) ∈ halfProjected T ↔ (a+1,b+1) ∈ T.edges := by
  constructor
  · rintro ⟨lt,⟨⟨x,y⟩,e,eq⟩⟩
    change a<b at lt
    simp only [Prod.mk.injEq] at eq
    simpa [show a+1=x by omega,show b+1=y by omega] using e
  · intro e
    have lt := (T.valid _ e).1
    change a+1 < b+1 at lt
    exact ⟨by change a<b; omega,(a+1,b+1),e,by simp⟩
theorem projected_spoke {h k : ℕ} (T : Half h) :
    (0,k) ∈ halfProjected T ↔ splitLink T (k+1) := by
  constructor
  · rintro ⟨lt,⟨⟨x,y⟩,e,eq⟩⟩
    change 0<k at lt
    simp only [Prod.mk.injEq] at eq
    refine ⟨by omega,?_⟩
    rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact Or.inl (by simpa [show k+1=y by omega] using e)
    · exact Or.inr (by simpa [show k+1=y by omega] using e)
  · rintro ⟨lo,e|e⟩
    · exact ⟨by change 0<k; omega,_,e,by simp⟩
    · exact ⟨by change 0<k; omega,_,e,by simp⟩
theorem halfProjected_eq_iff {h} (T U : Half h) :
    halfProjected T = halfProjected U ↔ sameContraction T U := by
  constructor
  · intro eq
    constructor
    · intro k
      by_cases hk : 2≤k
      · simpa [show k-1+1=k by omega] using
          ((projected_spoke (k:=k-1) T).symm.trans ((Set.ext_iff.mp eq _).trans (projected_spoke U)))
      · exact ⟨fun h => False.elim (hk h.1),fun h => False.elim (hk h.1)⟩
    · intro a b ha
      by_cases hb : 0<b
      · have hp : 0<a-1 := by omega
        simpa [show a-1+1=a by omega,show b-1+1=b by omega] using
          ((projected_far (b:=b-1) T hp).symm.trans ((Set.ext_iff.mp eq _).trans (projected_far U hp)))
      · constructor <;> intro e
        · have lt := (T.valid _ e).1
          change a<b at lt; omega
        · have lt := (U.valid _ e).1
          change a<b at lt; omega
  · intro same
    ext ⟨a,b⟩
    by_cases ha : a=0
    · rw [ha,projected_spoke,projected_spoke]
      exact same.1 _
    · rw [projected_far T (by omega),projected_far U (by omega)]
      exact same.2 _ _ (by omega)
theorem project_bound {h} (T : Half h) {e} (he : e ∈ halfProjected T) : e.2 ≤ h-1 := by
  obtain ⟨_,⟨⟨a,b⟩,mem,rfl⟩⟩ := he
  exact Nat.sub_le_sub_right (T.valid _ mem).2 1
theorem mem_lower_projection {h a b} (hh : 2≤h) (T : Half h) (bh : b≤h-1) :
    (a,b) ∈ projected h (glueHalf (by omega) T) ↔ (a,b) ∈ halfProjected T := by
  rw [projected_glue hh]
  constructor
  · rintro (he|⟨⟨x,y⟩,he,eq⟩)
    · exact he
    have xy := he.1
    change x<y at xy
    have yh := project_bound T he
    change y≤h-1 at yh
    dsimp [oppHalf] at eq
    split at eq <;> simp only [Prod.mk.injEq] at eq
    · have ab : a=0 ∧ b=h-1 := by omega
      rw [ab.1,ab.2]
      exact ⟨by change 0<h-1; omega,_,outer_edge (by omega) T,rfl⟩
    · omega
  · exact Or.inl
theorem projected_glue_eq_iff {h} (hh : 2≤h) (T U : Half h) :
    projected h (glueHalf (by omega) T) = projected h (glueHalf (by omega) U) ↔ sameContraction T U := by
  rw [←halfProjected_eq_iff]
  constructor
  · intro eq
    ext ⟨a,b⟩
    by_cases bh : b≤h-1
    · exact (mem_lower_projection hh T bh).symm.trans ((Set.ext_iff.mp eq _).trans (mem_lower_projection hh U bh))
    · exact ⟨fun he => False.elim (bh (project_bound _ he)),fun he => False.elim (bh (project_bound _ he))⟩
  · intro eq
    rw [projected_glue hh,projected_glue hh,eq]
theorem first_diameter_fibre {h} (hh : 2≤h) (T : Half h) (U : Half (2*h-1))
    (hs : HalfTurnInvariant U) (d : (0,h)∈U.edges) :
    projected h U = projected h (glueHalf (by omega) T) ↔
      ∃ k, ∃ hk : splitLink T k, glueHalf (by omega) (liftAt hh T k hk) = U := by
  let W := cutHalf (by omega) U d
  have eq : glueHalf (by omega) W = U := glue_cut _ _ _ hs
  constructor
  · intro proj
    have same := (projected_glue_eq_iff hh T W).mp (by rw [eq]; exact proj.symm)
    obtain ⟨k,hk,cut⟩ := (in_fibre_iff hh T W).mp same
    exact ⟨k,hk,by rwa [cut]⟩
  · rintro ⟨k,hk,rfl⟩
    exact ((projected_glue_eq_iff hh T _).mpr (liftAt_spec hh T hk).1).symm
end Polygon

namespace Polygon
def reflectLabel (M k x : ℕ) := if x≤k then k-x else M+1+k-x
theorem reflect_bound {M k x} (hk : k≤M) (hx : x≤M) : reflectLabel M k x ≤ M := by
  unfold reflectLabel; split <;> omega
theorem reflect_twice {M k x} (hk : k≤M) (hx : x≤M) :
    reflectLabel M k (reflectLabel M k x) = x := by
  unfold reflectLabel; split_ifs <;> omega
theorem comm_ordered (x y : ℕ) : orderedChord x y = orderedChord y x := by
  simp only [orderedChord,min_comm,max_comm]
theorem image_ordered (φ : ℕ→ℕ) (x y : ℕ) :
    imageChord φ (orderedChord x y) = orderedChord (φ x) (φ y) := by
  grind [imageChord, orderedChord, comm_ordered]
theorem sorted_alt (a b x y : ℕ) :
    Alternates (min a b) (max a b) (min x y) (max x y) ↔ Alternates a b x y := by
  grind [alternates_swap₂, alternates_swap₁]
set_option maxHeartbeats 4000000 in
private theorem alt_reflect_one {M k a b x y : ℕ} (hk : k≤M) (ha : a≤M) (hb : b≤M)
    (hx : x≤M) (hy : y≤M) (h : Alternates a b x y) :
    Alternates (reflectLabel M k a) (reflectLabel M k b) (reflectLabel M k x) (reflectLabel M k y) := by
  unfold reflectLabel Alternates at *
  split_ifs <;> rcases h with h|h|h|h|h|h|h|h <;> omega
abbrev reflectEdge (M k : ℕ) := imageChord (reflectLabel M k)
theorem reflect_valid {M k} (hk : k≤M) {e : Chord} (hv : Valid M e) : Valid M (reflectEdge M k e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := hv
  change a<b at ab
  change b≤M at bh
  have ah := le_trans ab.le bh
  have ne : reflectLabel M k a ≠ reflectLabel M k b := by
    grind [reflectLabel, reflect_twice]
  have h₁ := reflect_bound hk ah
  have h₂ := reflect_bound hk bh
  change min (reflectLabel M k a) (reflectLabel M k b) < max (reflectLabel M k a) (reflectLabel M k b) ∧ max (reflectLabel M k a) (reflectLabel M k b) ≤ M
  omega
theorem reflectEdge_twice {M k} (hk : k≤M) {e : Chord} (v : Valid M e) :
    reflectEdge M k (reflectEdge M k e) = e := by
  obtain ⟨a,b⟩ := e
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered, reflect_twice hk (le_trans v.1.le v.2), reflect_twice hk v.2]
  exact Prod.ext (min_eq_left v.1.le) (max_eq_right v.1.le)
theorem reflected_cross {M k} (hk : k≤M) {e f : Chord} (ve : Valid M e) (vf : Valid M f) :
    Crosses M (fun _ => false) e f → Crosses M (fun _ => false) (reflectEdge M k e) (reflectEdge M k f) := by
  intro hc
  exact (sorted_alt _ _ _ _).mpr (alt_reflect_one hk (le_trans ve.1.le ve.2) ve.2 (le_trans vf.1.le vf.2) vf.2 hc)
def reflected {M} (k : ℕ) (hk : k≤M) (T : Half M) : Half M where
  edges := reflectEdge M k '' T.edges
  valid := by rintro _ ⟨e,he,rfl⟩; exact reflect_valid hk (T.valid _ he)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩ hc
    have bare := reflected_cross hk (reflect_valid hk (T.valid _ he)) (reflect_valid hk (T.valid _ hf)) hc
    rw [reflectEdge_twice hk (T.valid _ he),reflectEdge_twice hk (T.valid _ hf)] at bare
    exact T.compatible _ he _ hf bare
  maximal := by
    intro e v ok
    refine ⟨reflectEdge M k e,T.maximal _ (reflect_valid hk v) ?_,reflectEdge_twice hk v⟩
    intro f hf hc
    have bare := reflected_cross hk (reflect_valid hk v) (T.valid _ hf) hc
    rw [reflectEdge_twice hk v] at bare
    exact ok _ ⟨f,hf,rfl⟩ bare
theorem reflected_involutive {M} (k : ℕ) (hk : k≤M) (T : Half M) :
    reflected k hk (reflected k hk T) = T := by
  apply half_ext
  ext e
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rwa [reflectEdge_twice hk (T.valid _ hf)]
  · intro he
    exact ⟨_,⟨e,he,rfl⟩,reflectEdge_twice hk (T.valid _ he)⟩
theorem halfTurn_reflect {h k x} (hh : 0<h) (hk : k<2*h) (hx : x<2*h) :
    halfTurn h (reflectLabel (2*h-1) k x) = reflectLabel (2*h-1) k (halfTurn h x) := by
  unfold halfTurn reflectLabel; split_ifs <;> omega
theorem reflected_symmetric {h k : ℕ} (hh : 0<h) (hk : k≤2*h-1) (T : Half (2*h-1))
    (hs : HalfTurnInvariant T) : HalfTurnInvariant (reflected k hk T) := by
  rintro _ ⟨⟨a,b⟩,he,rfl⟩
  obtain ⟨ab,bh⟩ := T.valid _ he
  change a<b at ab
  change b≤2*h-1 at bh
  refine ⟨_,hs _ he,?_⟩
  change imageChord _ (orderedChord _ _) = imageChord _ (orderedChord _ _)
  rw [image_ordered,image_ordered,halfTurn_reflect hh (by omega) (by omega : a<2*h),
    halfTurn_reflect hh (by omega) (by omega : b<2*h)]
theorem reflect_fold {h x} (hh : 2≤h) (hx : x<2*h) :
    foldVertex h (reflectLabel (2*h-1) (h+1) x) =
      reflectLabel (2*(h-1)-1) (h-1) (foldVertex h x) := by
  unfold reflectLabel foldVertex; split_ifs <;> omega
theorem fold_bound {h x} (hh : 2≤h) (hx : x<2*h) : foldVertex h x ≤ 2*(h-1)-1 := by
  unfold foldVertex; split_ifs <;> omega
theorem fold_bounds {h} (hh : 2≤h) {T : Half (2*h-1)} {e} (he : e∈projected h T) :
    Valid (2*(h-1)-1) e := by
  obtain ⟨lt,⟨⟨a,b⟩,mem,rfl⟩⟩ := he
  obtain ⟨ab,bh⟩ := T.valid _ mem
  change a<b at ab; change b≤2*h-1 at bh
  exact ⟨lt,max_le (fold_bound hh (by omega)) (fold_bound hh (by omega))⟩
theorem projected_reflected {h} (hh : 2≤h) (T : Half (2*h-1)) :
    projected h (reflected (h+1) (by omega) T) =
      reflectEdge (2*(h-1)-1) (h-1) '' projected h T := by
  have comm {e : Chord} (v : Valid (2*h-1) e) :
      imageChord (foldVertex h) (reflectEdge (2*h-1) (h+1) e) =
        reflectEdge (2*(h-1)-1) (h-1) (imageChord (foldVertex h) e) := by
    obtain ⟨a,b⟩ := e
    have ab := v.1; have bh := v.2
    change a<b at ab; change b≤2*h-1 at bh
    change imageChord _ (orderedChord _ _) = imageChord _ (orderedChord _ _)
    rw [image_ordered,image_ordered,reflect_fold hh (by omega : a<2*h),reflect_fold hh (by omega : b<2*h)]
  ext e
  constructor
  · rintro ⟨lt,_,⟨g,hg,rfl⟩,rfl⟩
    have v := T.valid _ hg
    rw [comm v] at lt ⊢
    refine ⟨_,⟨?_,_,hg,rfl⟩,rfl⟩
    change min _ _ < max _ _ at lt ⊢
    by_contra bad
    have fs : foldVertex h g.1 = foldVertex h g.2 := by omega
    simp [reflectEdge,imageChord,fs] at lt
  · rintro ⟨_,⟨lt,_,hg,rfl⟩,rfl⟩
    have v := T.valid _ hg
    have vv := fold_bounds hh (T:=T) ⟨lt,_,hg,rfl⟩
    exact ⟨(reflect_valid (by omega : h-1 ≤ 2*(h-1)-1) vv).1,_,⟨_,hg,rfl⟩,comm v⟩
end Polygon

namespace Polygon
theorem fanMembership {m j a b : ℕ} : (a,b) ∈ fanEdges m j ↔
    a < b ∧ b ≤ m ∧ (b = a+1 ∨ (a = 0 ∧ b = m) ∨ (a = 0 ∧ b ≤ j) ∨ (b = m ∧ j ≤ a)) := by
  simp [fanEdges,Valid,and_assoc]
theorem doubleFan_link {h j k : ℕ} (lo : 2≤j) (hi : j<h) :
    splitLink (doubleFan (M:=h) j (by omega) hi) k ↔ 2≤k ∧ (k≤j ∨ k=h) := by
  change 2≤k ∧ ((0,k) ∈ fanEdges h j ∨ (1,k) ∈ fanEdges h j) ↔ _
  rw [fanMembership,fanMembership]
  omega
theorem halfProjected_fan {h j : ℕ} (lo : 2≤j) (hi : j<h) :
    halfProjected (doubleFan j (by omega) hi) = fanEdges (h-1) (j-1) := by
  ext ⟨a,b⟩
  by_cases az : a=0
  · rw [az,projected_spoke,doubleFan_link lo hi,fanMembership]
    omega
  · rw [projected_far _ (by omega)]
    change (a+1,b+1) ∈ fanEdges h j ↔ _
    rw [fanMembership,fanMembership]
    omega
def fanCore {h : ℕ} (j : ℕ) (lo : 2≤j) (hi : j<h) : Half (2*(h-1)-1) :=
  glueHalf (by omega) (doubleFan (j-1) (by omega) (by omega : j-1 < h-1))
theorem fanCore_projection {h j : ℕ} (lo : 2≤j) (hi : j<h) :
    projected h (glueHalf (by omega) (doubleFan j (by omega) hi)) = (fanCore j lo hi).edges := by
  rw [projected_glue (by omega),halfProjected_fan lo hi]; rfl
private theorem reverseFan {m j a b : ℕ} (lo : 1≤j) (hi : j < m) (vf : (a,b)∈fanEdges m j) :
    (m-b,m-a) ∈ fanEdges m (m-j) := by
  rw [fanMembership] at *
  omega
theorem reflect_half_lower {m a b : ℕ} (ab : a<b) (bh : b ≤ m) :
    reflectEdge (2*m-1) m (a,b) = (m-b,m-a) := by
  have ah := le_trans ab.le bh
  simp [reflectEdge,imageChord,reflectLabel,ah,bh,min_eq_right (Nat.sub_le_sub_left ab.le m),
    max_eq_left (Nat.sub_le_sub_left ab.le m)]
theorem reflect_oppHalf {m a b : ℕ} (hm : 0 < m) (ab : a<b) (bh : b ≤ m) :
    reflectEdge (2*m-1) m (oppHalf m (a,b)) = oppHalf m (m-b,m-a) := by
  rw [←oppHalf_turn ab bh]
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered,←halfTurn_reflect hm (by omega) (by omega : a<2*m),
    ←halfTurn_reflect hm (by omega) (by omega : b<2*m)]
  have ah := le_trans ab.le bh
  simp only [reflectLabel,if_pos ah,if_pos bh]
  rw [comm_ordered,oppHalf_turn (by omega : m-b < m-a) (Nat.sub_le ..)]
theorem core_reflect_subset {h j : ℕ} (lo : 2≤j) (hi : j<h) :
    reflectEdge (2*(h-1)-1) (h-1) '' (fanCore j lo hi).edges ⊆
      (fanCore (h:=h) (h+1-j) (by omega) (by omega)).edges := by
  rintro _ ⟨_,(he|⟨⟨a,b⟩,he,rfl⟩),rfl⟩
  · rename_i e
    obtain ⟨a,b⟩ := e
    change (a,b)∈fanEdges (h-1) (j-1) at he
    have ⟨ab,bh,_⟩ := fanMembership.mp he
    rw [reflect_half_lower ab bh]
    apply Or.inl
    change _ ∈ fanEdges _ _
    simpa only [show h+1-j-1 = (h-1)-(j-1) by omega] using
      (reverseFan (by omega : 1≤j-1) (by omega : j-1<h-1) he)
  · change (a,b)∈fanEdges (h-1) (j-1) at he
    have ⟨ab,bh,_⟩ := fanMembership.mp he
    rw [reflect_oppHalf (by omega) ab bh]
    refine Or.inr ⟨_,?_,rfl⟩
    change _ ∈ fanEdges _ _
    simpa only [show h+1-j-1 = (h-1)-(j-1) by omega] using
      (reverseFan (by omega : 1≤j-1) (by omega : j-1<h-1) he)
theorem core_reflect {h j : ℕ} (lo : 2≤j) (hi : j<h) :
    reflectEdge (2*(h-1)-1) (h-1) '' (fanCore j lo hi).edges =
      (fanCore (h:=h) (h+1-j) (by omega) (by omega)).edges := by
  apply Set.Subset.antisymm (core_reflect_subset lo hi)
  intro e he
  have back := core_reflect_subset (by omega : 2≤h+1-j) (by omega : h+1-j<h)
    (Set.mem_image_of_mem _ he)
  have jj : h+1-(h+1-j)=j := by omega
  have eq : fanCore (h+1-(h+1-j)) (by omega) (by omega : h+1-(h+1-j)<h) = fanCore j lo hi := by congr 1
  rw [eq] at back
  exact ⟨_,back,reflectEdge_twice (by omega) ((fanCore _ _ _).valid _ he)⟩
def leftLift {h j} (lo : 2≤j) (hi : j<h) (k : ℕ) (link : 2≤k ∧ (k≤j ∨ k=h)) : Half (2*h-1) :=
  glueHalf (by omega) (liftAt (by omega) (doubleFan j (by omega) hi) k ((doubleFan_link lo hi).mpr link))
def rightLift {h j} (lo : 2≤j) (hi : j<h) (k : ℕ) (link : 2≤k ∧ (k≤h+1-j ∨ k=h)) : Half (2*h-1) :=
  reflected (h+1) (by omega) (leftLift (by omega : 2≤h+1-j) (by omega : h+1-j<h) k link)
theorem leftLift_symmetric {h j k} (lo : 2≤j) (hi : j<h) (lk : 2≤k ∧ (k≤j ∨ k=h)) :
    HalfTurnInvariant (leftLift lo hi k lk) := glue_symmetric _ _
theorem leftLift_diameter {h j k} (lo : 2≤j) (hi : j<h) (lk : 2≤k ∧ (k≤j ∨ k=h)) :
    (0,h) ∈ (leftLift lo hi k lk).edges := Or.inl (outer_edge (by omega) _)
theorem leftLift_projection {h j k} (lo : 2≤j) (hi : j<h) (lk : 2≤k ∧ (k≤j ∨ k=h)) :
    projected h (leftLift lo hi k lk) = (fanCore j lo hi).edges := by
  rw [←fanCore_projection lo hi]
  exact ((projected_glue_eq_iff (by omega) _ _).mpr (liftAt_spec _ _ _).1).symm
theorem rightLift_symmetric {h j k} (lo : 2≤j) (hi : j<h) (lk : 2≤k ∧ (k≤h+1-j ∨ k=h)) :
    HalfTurnInvariant (rightLift lo hi k lk) := reflected_symmetric (by omega) _ _ (leftLift_symmetric _ _ _)
theorem rightLift_projection {h j k} (lo : 2≤j) (hi : j<h) (lk : 2≤k ∧ (k≤h+1-j ∨ k=h)) :
    projected h (rightLift lo hi k lk) = (fanCore j lo hi).edges := by
  grind [rightLift, projected_reflected, leftLift_projection, core_reflect]
theorem diameters_over_core {h j} (lo : 2≤j) (hi : j<h) (T : Half (2*h-1))
    (hs : HalfTurnInvariant T) (hp : projected h T = (fanCore j lo hi).edges) :
    (0,h) ∈ T.edges ∨ (1,h+1) ∈ T.edges := by
  obtain ⟨x,⟨xh,ed⟩,_⟩ := unique_diameter (by omega) T hs
  by_cases xl : x≤1
  · rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
    · exact Or.inl (by simpa using ed)
    · exact Or.inr (by simpa [Nat.add_comm] using ed)
  have z : imageChord (foldVertex h) (x,x+h) = (x-1,x+h-2) := by
    have f₁ := fold_lower (le_of_lt xh)
    have f₂ : foldVertex h (x+h) = x+h-2 := by unfold foldVertex; split_ifs <;> omega
    simp [imageChord,f₁,f₂,min_eq_left (by omega : x-1≤x+h-2),max_eq_right (by omega : x-1≤x+h-2)]
  have hit : (x-1,x+h-2) ∈ (fanCore j lo hi).edges := hp ▸ ⟨by change x-1<x+h-2;omega,_,ed,z⟩
  have diam : (0,h-1) ∈ (fanCore j lo hi).edges := Or.inl (outer_edge (by omega) _)
  exfalso
  apply (fanCore j lo hi).compatible _ diam _ hit
  rw [cyclic_cross (by omega : 0<h-1) (by omega : x-1<x+h-2)]
  omega
theorem reflect_d1 {h : ℕ} (hh : 2≤h) :
    reflectEdge (2*h-1) (h+1) (1,h+1) = (0,h) := by
  simp [reflectEdge,imageChord,reflectLabel]
theorem symmetric_fibre {h j} (lo : 2≤j) (hi : j<h) (T : Half (2*h-1)) :
    (HalfTurnInvariant T ∧ projected h T = (fanCore j lo hi).edges) ↔
      (∃ k, ∃ lk : 2≤k ∧ (k≤j ∨ k=h), leftLift lo hi k lk = T) ∨
      (∃ k, ∃ lk : 2≤k ∧ (k≤h+1-j ∨ k=h), rightLift lo hi k lk = T) := by
  constructor
  · rintro ⟨hs,hp⟩
    have rep {l} (ll : 2≤l) (lh : l<h) {U : Half (2*h-1)} (su : HalfTurnInvariant U)
        (uv : projected h U = (fanCore l ll lh).edges) (d : (0,h)∈U.edges) :
        ∃ k, ∃ lk : 2≤k ∧ (k≤l ∨ k=h), leftLift ll lh k lk = U := by
      rw [←fanCore_projection ll lh] at uv
      obtain ⟨k,lk,eq⟩ := (first_diameter_fibre (by omega) _ _ su d).mp uv
      exact ⟨k,(doubleFan_link ll lh).mp lk,eq⟩
    rcases diameters_over_core lo hi T hs hp with d|d
    · exact Or.inl (rep lo hi hs hp d)
    · right
      let R := reflected (h+1) (by omega) T
      have su : HalfTurnInvariant R := reflected_symmetric (by omega) _ _ hs
      have uv : projected h R = (fanCore (h+1-j) (by omega) (by omega : h+1-j<h)).edges := by
        grind [reflected, projected_reflected, core_reflect]
      have dR : (0,h)∈R.edges := ⟨_,d,reflect_d1 (by omega)⟩
      obtain ⟨k,lk,eq⟩ := rep (by omega) (by omega) su uv dR
      exact ⟨k,lk,by unfold rightLift; rw [eq]; exact reflected_involutive _ _ _⟩
  · rintro (⟨k,lk,rfl⟩|⟨k,lk,rfl⟩)
    · exact ⟨leftLift_symmetric lo hi lk,leftLift_projection lo hi lk⟩
    · exact ⟨rightLift_symmetric lo hi lk,rightLift_projection lo hi lk⟩
end Polygon

namespace Polygon
def turnChord (h : ℕ) := imageChord (halfTurn h)
theorem turn_double {h} (hh : 0<h) {e : Chord} (hv : Valid (2*h-1) e) :
    turnChord h (turnChord h e) = e := by
  obtain ⟨a,b⟩ := e
  have ab := hv.1; have bh := hv.2
  change a<b at ab; change b≤2*h-1 at bh
  have twice (x : ℕ) (hx : x<2*h) : halfTurn h (halfTurn h x) = x := by
    unfold halfTurn; split_ifs <;> omega
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered,twice a (by omega), twice b (by omega)]
  exact Prod.ext (min_eq_left ab.le) (max_eq_right ab.le)
def Lose {M} (T U : Half M) (e : Chord) := e∈T.edges ∧ e∉U.edges
def OneOrbit {h} (T U : Half (2*h-1)) :=
  ∃ e, Lose T U e ∧ ∀ g, Lose T U g → g=e ∨ g=turnChord h e
def OrbitAdjacent {h} (T U : Half (2*h-1)) := OneOrbit T U ∧ OneOrbit U T
theorem oneOrbit_pair {h} (hh : 0<h) {T U : Half (2*h-1)} (one : OneOrbit T U)
    {e f} (hle : Lose T U e) (hlf : Lose T U f) : f=e ∨ f=turnChord h e := by
  obtain ⟨w,hw,all⟩ := one
  rcases all e hle with rfl|rfl <;> rcases all f hlf with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr (turn_double hh (T.valid _ hw.1)).symm
  · exact Or.inl rfl
theorem lose_glued {h} (hh : 0<h) (T U : Half h) (f : Chord) :
    Lose (glueHalf hh T) (glueHalf hh U) f ↔
      ∃ e, Lose T U e ∧ (f=e ∨ f=oppHalf h e) := by
  constructor
  · rintro ⟨he,hn⟩
    rcases he with e|⟨x,hx,rfl⟩
    · exact ⟨_,⟨e,fun mem => hn (Or.inl mem)⟩,Or.inl rfl⟩
    · exact ⟨_,⟨hx,fun mem => hn (Or.inr ⟨_,mem,rfl⟩)⟩,Or.inr rfl⟩
  · rintro ⟨⟨a,b⟩,⟨he,hn⟩,rfl|rfl⟩
    · exact ⟨Or.inl he,fun z => hn ((mem_glue_lower hh U (T.valid _ he).2).mp z)⟩
    · refine ⟨Or.inr ⟨_,he,rfl⟩,?_⟩
      intro mem
      have z := glue_symmetric hh U _ mem
      rw [oppHalf_twice (T.valid _ he).1 (T.valid _ he).2] at z
      exact hn ((mem_glue_lower hh U (T.valid _ he).2).mp z)
abbrev Index (h j k : ℕ) := 2≤k ∧ (k≤j ∨ k=h)
abbrev branchHalf {h j} (lo : 2≤j) (hi : j<h) (k) (lk : Index h j k) :=
  liftAt (by omega) (doubleFan j (by omega) hi) k ((doubleFan_link lo hi).mpr lk)
theorem branch_change {h j k l a b} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l) :
    Lose (branchHalf lo hi k hk) (branchHalf lo hi l hl) (a,b) ↔
      Index h j b ∧ ((a=0 ∧ k≤b ∧ b<l) ∨ (a=1 ∧ b≤k ∧ l<b)) := by
  change (a,b) ∈ liftEdges (doubleFan j (by omega) hi) k ∧
    (a,b) ∉ liftEdges (doubleFan j (by omega) hi) l ↔ _
  simp only [liftEdges,Set.mem_ofPred_eq,Valid,Prod.mk.injEq,doubleFan_link lo hi]
  unfold Index at *
  by_cases az : a=0
  · subst a
    simp <;> omega
  by_cases ao : a=1
  · subst a
    simp <;> omega
  simp [az,ao]
  exact fun x y z w => ⟨x,y,z,w⟩
theorem left_lose {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l)
    (f : Chord) :
    Lose (leftLift lo hi k hk) (leftLift lo hi l hl) f ↔
      ∃ a b, (Index h j b ∧ ((a=0 ∧ k≤b ∧ b<l) ∨ (a=1 ∧ b≤k ∧ l<b))) ∧
        (f=(a,b) ∨ f=oppHalf h (a,b)) := by
  rw [show (leftLift lo hi k hk)=glueHalf (by omega) (branchHalf lo hi k hk) from rfl,
    show (leftLift lo hi l hl)=glueHalf (by omega) (branchHalf lo hi l hl) from rfl,lose_glued]
  constructor
  · rintro ⟨⟨a,b⟩,he,eq⟩
    exact ⟨a,b,(branch_change lo hi hk hl).mp he,eq⟩
  · rintro ⟨a,b,he,eq⟩
    exact ⟨(a,b),(branch_change lo hi hk hl).mpr he,eq⟩
theorem left_flip_iff {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l)
    (kl : k<l) :
    OrbitAdjacent (leftLift lo hi k hk) (leftLift lo hi l hl) ↔
      ∀ m, Index h j m → ¬(k < m ∧ m < l) := by
  have kb : k≤h := by rcases hk.2 with h|h <;> omega
  have lb : l≤h := by rcases hl.2 with h|h <;> omega
  have k2 := hk.1; have l2 := hl.1
  have rem (z) (hz : Index h j z) (kz : k≤z) (zl : z<l) :
      Lose (leftLift lo hi k hk) (leftLift lo hi l hl) (0,z) :=
    (left_lose lo hi hk hl _).mpr ⟨0,z,⟨hz,Or.inl ⟨rfl,kz,zl⟩⟩,Or.inl rfl⟩
  have add : Lose (leftLift lo hi l hl) (leftLift lo hi k hk) (1,l) :=
    (left_lose lo hi hl hk _).mpr ⟨1,l,⟨hl,Or.inr ⟨rfl,le_rfl,kl⟩⟩,Or.inl rfl⟩
  constructor
  · intro adj m hm ⟨km,ml⟩
    have g := oneOrbit_pair (by omega) adj.1 (rem k hk le_rfl kl) (rem m hm km.le ml)
    change (0,m)=(0,k) ∨ (0,m)=orderedChord (halfTurn h 0) (halfTurn h k) at g
    rw [oppHalf_turn (by omega : 0<k) kb] at g
    simp only [oppHalf,if_neg (by omega : k≠h),Prod.mk.injEq] at g
    omega
  · intro near
    constructor
    · refine ⟨(0,k),rem k hk le_rfl kl,?_⟩
      intro f hf
      obtain ⟨a,b,⟨hb,hp⟩,eq⟩ := (left_lose lo hi hk hl _).mp hf
      have nm := near b hb
      obtain ⟨aa,bb⟩ : a=0 ∧ b=k := by omega
      rw [aa,bb] at eq
      simpa only [turnChord,show imageChord (halfTurn h) (0,k) = oppHalf h (0,k) from oppHalf_turn (by omega) kb] using eq
    · refine ⟨(1,l),add,?_⟩
      intro f hf
      obtain ⟨a,b,⟨hb,hp⟩,eq⟩ := (left_lose lo hi hl hk _).mp hf
      have nm := near b hb
      obtain ⟨aa,bb⟩ : a=1 ∧ b=l := by omega
      rw [aa,bb] at eq
      simpa only [turnChord,show imageChord (halfTurn h) (1,l) = oppHalf h (1,l) from oppHalf_turn (by omega) lb] using eq
theorem branch_apex_unique {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h j l)
    (eq : leftLift lo hi k hk = leftLift lo hi l hl) : k=l := by
  have impossible {a b} (ha : Index h j a) (hb : Index h j b) (lt : a<b)
      (he : leftLift lo hi a ha = leftLift lo hi b hb) : False := by
    have z := (left_lose lo hi ha hb (0,a)).mpr ⟨0,a,⟨ha,Or.inl ⟨rfl,le_rfl,lt⟩⟩,Or.inl rfl⟩
    exact z.2 (he ▸ z.1)
  rcases lt_trichotomy k l with lt|same|gt
  · exact (impossible hk hl lt eq).elim
  · exact same
  · exact (impossible hl hk gt eq.symm).elim
theorem rightLift_diameter {h j k} (lo : 2≤j) (hi : j<h) (lk : Index h (h+1-j) k) :
    (1,h+1) ∈ (rightLift lo hi k lk).edges := by
  have eq := reflectEdge_twice (k:=h+1) (by omega : h+1≤2*h-1)
    (show Valid (2*h-1) (1,h+1) from ⟨by change 1<h+1;omega,by change h+1≤2*h-1;omega⟩)
  rw [reflect_d1 (by omega)] at eq
  exact ⟨_,leftLift_diameter _ _ _,eq⟩
theorem branches_distinct {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h (h+1-j) l) :
    leftLift lo hi k hk ≠ rightLift lo hi l hl := by
  intro eq
  have d := leftLift_diameter lo hi hk
  rw [eq] at d
  have bad := (rightLift lo hi l hl).compatible _ d _ (rightLift_diameter lo hi hl)
  rw [cyclic_cross (by omega : 0<h) (by omega : 1<h+1)] at bad
  omega
def indexAt (h j t : ℕ) := if t+2 ≤ j then t+2 else h
theorem indexAt_ok {h j} (lo : 2≤j) (hi : j<h) (t : Fin j) : Index h j (indexAt h j t) := by
  unfold Index indexAt; split <;> omega
theorem indexAt_bijective {h j} (lo : 2≤j) (hi : j<h) :
    Function.Bijective (fun t : Fin j => (⟨indexAt h j t,indexAt_ok lo hi t⟩ : {k // Index h j k})) := by
  constructor
  · intro a b eq
    have val := congrArg Subtype.val eq
    change indexAt h j a = indexAt h j b at val
    have ha := a.isLt; have hb := b.isLt
    apply Fin.ext
    unfold indexAt at val; split_ifs at val <;> omega
  · rintro ⟨k,⟨lk,ord|top⟩⟩
    · refine ⟨⟨k-2,by omega⟩,Subtype.ext ?_⟩
      change indexAt h j (k-2)=k
      unfold indexAt; split <;> omega
    · refine ⟨⟨j-1,by omega⟩,Subtype.ext ?_⟩
      change indexAt h j (j-1)=k
      unfold indexAt; split <;> omega
end Polygon

namespace Polygon
theorem turn_d0 {h : ℕ} (hh : 0<h) : turnChord h (0,h) = (0,h) := by
  simp [turnChord,imageChord,halfTurn,hh]
theorem turn_d1 {h : ℕ} (hh : 2≤h) : turnChord h (1,h+1) = (1,h+1) := by
  have small : 1<h := by omega
  simp [turnChord,imageChord,halfTurn,small,show 1≤1+h by omega,Nat.add_comm]
theorem left_central_side {h j k} (lo : 2≤j) (hi : j<h) (hk : Index h j k) :
    (1,h) ∈ (leftLift lo hi k hk).edges ↔ k=h := by
  rw [show leftLift lo hi k hk=glueHalf (by omega) (branchHalf lo hi k hk) from rfl,mem_glue_lower _ _ le_rfl]
  change (1,h)∈liftEdges (doubleFan j (by omega) hi) k ↔ _
  simp only [liftEdges,Set.mem_ofPred_eq,Valid,Prod.mk.injEq,doubleFan_link lo hi]
  have hb : k≤h := by rcases hk.2 with z|z <;> omega
  simp <;> omega
theorem right_central_side {h j k} (lo : 2≤j) (hi : j<h) (hk : Index h (h+1-j) k) :
    (1,h) ∈ (rightLift lo hi k hk).edges ↔ k=h := by
  have fix : reflectEdge (2*h-1) (h+1) (1,h) = (1,h) := by
    simp [reflectEdge,imageChord,reflectLabel,show 1≤h by omega]
  rw [←left_central_side (by omega : 2≤h+1-j) (by omega : h+1-j<h) hk]
  constructor
  · rintro ⟨e,he,eq⟩
    have v := (leftLift _ _ _ hk).valid _ he
    have same := reflectEdge_twice (k:=h+1) (by omega) v
    rw [eq,fix] at same
    rwa [same]
  · exact fun he => ⟨_,he,fix⟩
private theorem new_cross_only_old {h a b : ℕ} (hh : 2≤h) (ab : a<b) (bh : b<2*h)
    (p : ¬Crosses (2*h-1) (fun _ => false) (1,h) (a,b))
    (q : ¬Crosses (2*h-1) (fun _ => false) (0,h+1) (a,b))
    (d : ¬Crosses (2*h-1) (fun _ => false) (0,h) (a,b))
    (hit : Crosses (2*h-1) (fun _ => false) (1,h+1) (a,b)) : (a,b)=(0,h) := by
  grind [cyclic_cross]
def diameterExchange {h} (hh : 2≤h) (T : Half (2*h-1)) (d : (0,h)∈T.edges)
    (s : (1,h)∈T.edges) (s' : (0,h+1)∈T.edges) : Half (2*h-1) where
  edges := {e | e=(1,h+1) ∨ e∈T.edges ∧ e≠(0,h)}
  valid := by
    rintro _ (rfl|⟨he,_⟩)
    · exact ⟨by change 1<h+1;omega,by change h+1≤2*h-1;omega⟩
    · exact T.valid _ he
  compatible := by
    rintro e (rfl|⟨he,ne⟩) f (rfl|⟨hf,nf⟩)
    · rw [cyclic_cross (by omega : 1<h+1) (by omega : 1<h+1)]; omega
    · obtain ⟨a,b⟩ := f
      obtain ⟨ab,bh⟩ := T.valid _ hf
      change b≤2*h-1 at bh
      exact fun h => nf (new_cross_only_old hh ab (by omega) (T.compatible _ s _ hf)
        (T.compatible _ s' _ hf) (T.compatible _ d _ hf) h)
    · obtain ⟨a,b⟩ := e
      obtain ⟨ab,bh⟩ := T.valid _ he
      change b≤2*h-1 at bh
      exact fun h => ne (new_cross_only_old hh ab (by omega) (T.compatible _ s _ he)
        (T.compatible _ s' _ he) (T.compatible _ d _ he) (alternates_comm h))
    · exact T.compatible _ he _ hf
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bh⟩ comp
    change a<b at ab
    change b≤2*h-1 at bh
    have safes := comp (1,h) (Or.inr ⟨s,by simp⟩)
    have safes' := comp (0,h+1) (Or.inr ⟨s',by simp⟩)
    have safed := comp (1,h+1) (Or.inl rfl)
    rw [cyclic_cross ab (by omega : 1<h)] at safes
    rw [cyclic_cross ab (by omega : 0<h+1)] at safes'
    rw [cyclic_cross ab (by omega : 1<h+1)] at safed
    by_cases hit : Crosses (2*h-1) (fun _ => false) (a,b) (0,h)
    · rw [cyclic_cross ab (by omega : 0<h)] at hit
      exact Or.inl (by ext <;> dsimp <;> omega)
    · refine Or.inr ⟨T.maximal _ ⟨ab,bh⟩ ?_,?_⟩
      · intro g hg
        by_cases eq : g=(0,h)
        · rwa [eq]
        · exact comp _ (Or.inr ⟨hg,eq⟩)
      · intro eq
        simp only [Prod.mk.injEq] at eq
        omega
theorem exchanged_symmetric {h} (hh : 2≤h) {T : Half (2*h-1)} (hs : HalfTurnInvariant T)
    (d : (0,h)∈T.edges) (s : (1,h)∈T.edges) (s' : (0,h+1)∈T.edges) :
    HalfTurnInvariant (diameterExchange hh T d s s') := by
  rintro e (rfl|⟨he,ne⟩)
  · exact Or.inl (turn_d1 hh)
  · change turnChord h e = _ ∨ _
    exact Or.inr ⟨hs _ he,fun eq => ne (by
      change turnChord h e = (0,h) at eq
      have z := congrArg (turnChord h) eq
      rwa [turn_double (by omega) (T.valid _ he),turn_d0 (by omega)] at z)⟩
theorem exchanged_projection {h} (hh : 2≤h) {T : Half (2*h-1)}
    (d : (0,h)∈T.edges) (s : (1,h)∈T.edges) (s' : (0,h+1)∈T.edges) :
    projected h (diameterExchange hh T d s s') = projected h T := by
  have same : imageChord (foldVertex h) (0,h) = imageChord (foldVertex h) (1,h+1) := by
    simp [imageChord,foldVertex,show ¬h≤1 by omega,show ¬h+1≤1 by omega]
  ext g
  constructor
  · rintro ⟨hg,⟨e,(rfl|⟨he,_⟩),rfl⟩⟩
    · exact ⟨hg,_,d,same⟩
    · exact ⟨hg,_,he,rfl⟩
  · rintro ⟨hg,⟨e,he,rfl⟩⟩
    by_cases eq : e=(0,h)
    · subst e
      exact ⟨hg,_,Or.inl rfl,same.symm⟩
    · exact ⟨hg,_,Or.inr ⟨he,eq⟩,rfl⟩
theorem cross_branch_iff {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (hl : Index h (h+1-j) l) :
    OrbitAdjacent (leftLift lo hi k hk) (rightLift lo hi l hl) ↔ k=h ∧ l=h := by
  let L := leftLift lo hi k hk
  let R := rightLift lo hi l hl
  have hd := leftLift_diameter lo hi hk
  have hr := rightLift_diameter lo hi hl
  have noL : (1,h+1)∉L.edges := by
    intro e
    have := L.compatible _ hd _ e
    rw [cyclic_cross (by omega : 0<h) (by omega : 1<h+1)] at this
    omega
  have noR : (0,h)∉R.edges := by
    intro e
    have := R.compatible _ e _ hr
    rw [cyclic_cross (by omega : 0<h) (by omega : 1<h+1)] at this
    omega
  constructor
  · rintro ⟨adj,rev⟩
    let q : Quad (2*h-1) := ⟨0,1,h,h+1,by omega,by omega,by omega,by omega⟩
    have f : Flip q L R := by
      refine ⟨Or.inl ⟨hd,hr⟩,?_⟩
      intro e n₀ n₁
      constructor
      · intro he
        by_contra hn
        have old := oneOrbit_pair (by omega) adj (show Lose L R (0,h) from ⟨hd,noR⟩) (show Lose L R e from ⟨he,hn⟩)
        rw [turn_d0 (by omega)] at old
        exact old.elim n₀ n₀
      · intro he
        by_contra hn
        have old := oneOrbit_pair (by omega) rev (show Lose R L (1,h+1) from ⟨hr,noL⟩) (show Lose R L e from ⟨he,hn⟩)
        rw [turn_d1 (by omega)] at old
        exact old.elim n₁ n₁
    have sides := f.commonSide (e:=(1,h)) (x:=h) (y:=1) ⟨by change 1<h;omega,by change h≤2*h-1;omega⟩ (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
    exact ⟨(left_central_side lo hi hk).mp sides.1,(right_central_side lo hi hl).mp sides.2⟩
  · rintro ⟨ck,cl⟩
    subst k
    subst l
    have s := (left_central_side lo hi hk).mpr rfl
    have sp := leftLift_symmetric lo hi hk _ s
    change orderedChord (halfTurn _ 1) (halfTurn _ _) ∈ _ at sp
    rw [oppHalf_turn (by omega : 1<_) (le_refl _)] at sp
    simp [oppHalf] at sp
    let W := diameterExchange (by omega) L hd s sp
    have ws : HalfTurnInvariant W := exchanged_symmetric (by omega) (leftLift_symmetric lo hi hk) hd s sp
    have wp : projected _ W = (fanCore j lo hi).edges :=
      (exchanged_projection (by omega) hd s sp).trans (leftLift_projection lo hi hk)
    have side : (1,_)∈W.edges := Or.inr ⟨s,by simp⟩
    have noD : (0,h)∉W.edges := by rintro (bad|⟨_,bad⟩); simp at bad; exact bad rfl
    have eq : R=W := by
      rcases (symmetric_fibre lo hi W).mp ⟨ws,wp⟩ with ⟨a,la,e⟩|⟨a,la,e⟩
      · exact (noD (e ▸ leftLift_diameter lo hi la)).elim
      · have st := e.symm ▸ side
        have top := (right_central_side lo hi la).mp st
        subst a
        exact e
    change OrbitAdjacent L R
    rw [eq]
    constructor
    · refine ⟨_,⟨hd,noD⟩,?_⟩
      intro e he
      by_cases eq : e=(0,h)
      · exact Or.inl eq
      · exact (he.2 (Or.inr ⟨he.1,eq⟩)).elim
    · refine ⟨_,⟨Or.inl rfl,noL⟩,?_⟩
      rintro e ⟨he,hn⟩
      rcases he with eq|⟨inL,_⟩
      · exact Or.inl eq
      · exact (hn inL).elim
end Polygon

namespace Polygon
theorem mem_reflected_edge {M k} (hk : k≤M) (T : Half M) {e : Chord} (v : Valid M e) :
    reflectEdge M k e ∈ (reflected k hk T).edges ↔ e∈T.edges := by
  constructor
  · rintro ⟨g,hg,eq⟩
    have z := congrArg (reflectEdge M k) eq
    rw [reflectEdge_twice hk (T.valid _ hg),reflectEdge_twice hk v] at z
    rwa [←z]
  · exact fun h => ⟨_,h,rfl⟩
theorem comm_turn_reflect {h k} (hh : 0<h) (hk : k≤2*h-1) {e : Chord} (v : Valid (2*h-1) e) :
    reflectEdge (2*h-1) k (turnChord h e) = turnChord h (reflectEdge (2*h-1) k e) := by
  obtain ⟨a,b⟩ := e
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤2*h-1 at bh
  change imageChord _ (orderedChord _ _) = imageChord _ (orderedChord _ _)
  rw [image_ordered,image_ordered,halfTurn_reflect hh (by omega) (by omega : a<2*h),
    halfTurn_reflect hh (by omega) (by omega : b<2*h)]
theorem reflected_orbit {h k} (hh : 0<h) (hk : k≤2*h-1) {T U : Half (2*h-1)}
    (one : OneOrbit T U) : OneOrbit (reflected k hk T) (reflected k hk U) := by
  obtain ⟨e,he,look⟩ := one
  refine ⟨reflectEdge _ k e,⟨⟨_,he.1,rfl⟩,fun hit => he.2 ((mem_reflected_edge hk U (T.valid _ he.1)).mp hit)⟩,?_⟩
  rintro _ ⟨⟨f,hf,rfl⟩,no⟩
  rcases look f ⟨hf,fun hit => no ⟨_,hit,rfl⟩⟩ with rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr (comm_turn_reflect hh hk (T.valid _ he.1))
theorem right_flip_iff {h j k l} (lo : 2≤j) (hi : j<h) (hk : Index h (h+1-j) k) (hl : Index h (h+1-j) l)
    (kl : k<l) :
    OrbitAdjacent (rightLift lo hi k hk) (rightLift lo hi l hl) ↔
      ∀ m, Index h (h+1-j) m → ¬(k < m ∧ m < l) := by
  rw [←left_flip_iff (by omega : 2≤h+1-j) (by omega : h+1-j<h) hk hl kl]
  constructor
  · rintro ⟨f,g⟩
    have ff := reflected_orbit (by omega) (by omega : h+1≤2*h-1) f
    have gg := reflected_orbit (by omega) (by omega : h+1≤2*h-1) g
    unfold rightLift at ff gg
    rw [reflected_involutive,reflected_involutive] at ff gg
    exact ⟨ff,gg⟩
  · rintro ⟨f,g⟩
    exact ⟨reflected_orbit (by omega) _ f,reflected_orbit (by omega) _ g⟩
theorem cyclic_boundary {M a b : ℕ} (ab : a<b) (bh : b≤M) :
    Boundary M (fun _ => false) (a,b) ↔ b=a+1 ∨ a=0 ∧ b=M := by
  constructor
  · intro bd
    by_contra! hn
    by_cases full : b=M
    · have low : 0<a := by by_contra zero; exact hn.2 (by omega) full
      have z := bd.2 (a-1,a+1) ⟨by change a-1<a+1;omega,by change a+1≤M;omega⟩
      rw [cyclic_cross ab (by omega : a-1<a+1)] at z
      omega
    · have z := bd.2 (a+1,b+1) ⟨by change a+1<b+1;omega,by change b+1≤M;omega⟩
      rw [cyclic_cross ab (by omega : a+1<b+1)] at z
      omega
  · intro edges
    refine ⟨⟨ab,bh⟩,?_⟩
    rintro ⟨x,y⟩ ⟨xy,yh⟩
    change y≤M at yh
    rw [cyclic_cross ab xy]
    omega
theorem branch_mem {h j k a b} (lo : 2≤j) (hi : j<h) (hk : Index h j k) :
    (a,b)∈(branchHalf lo hi k hk).edges ↔ a<b ∧ b≤h ∧
      ((a=0 ∧ b=1) ∨ (2≤a ∧ (b=a+1 ∨ (b=h ∧ j≤a))) ∨
        (Index h j b ∧ ((a=0 ∧ k≤b) ∨ (a=1 ∧ b≤k)))) := by
  change (a,b)∈liftEdges (doubleFan j (by omega) hi) k ↔ _
  simp only [liftEdges,Set.mem_ofPred_eq,Valid,Prod.mk.injEq,doubleFan_link lo hi]
  change ((a<b ∧ b≤h) ∧ ((a=0 ∧ b=1) ∨ (2≤a ∧ (a,b)∈fanEdges h j) ∨ _)) ↔ _
  rw [fanMembership]
  unfold Index
  omega
theorem left_lower {h j k a b} (lo : 2≤j) (hi : j<h) (hk : Index h j k) (bh : b≤h) :
    (a,b)∈(leftLift lo hi k hk).edges ↔ (a,b)∈(branchHalf lo hi k hk).edges :=
  mem_glue_lower _ _ bh
theorem right_lower {h j k a b} (lo : 2≤j) (hi : j<h) (hk : Index h (h+1-j) k)
    (az : 1≤a) (ab : a<b) (bh : b≤h) :
    (a,b)∈(rightLift lo hi k hk).edges ↔
      (h+1-b,h+1-a)∈(branchHalf (by omega : 2≤h+1-j) (by omega : h+1-j<h) k hk).edges := by
  have v : Valid (2*h-1) (a,b) := ⟨ab,by change b≤2*h-1; omega⟩
  have eq : reflectEdge (2*h-1) (h+1) (a,b)=(h+1-b,h+1-a) := by
    simp [reflectEdge,imageChord,reflectLabel,show a≤h+1 by omega,show b≤h+1 by omega,
      min_eq_right (Nat.sub_le_sub_left ab.le _),max_eq_left (Nat.sub_le_sub_left ab.le _)]
  have reform := mem_reflected_edge (by omega : h+1≤2*h-1)
    (leftLift (by omega : 2≤h+1-j) (by omega : h+1-j<h) k hk)
    (reflect_valid (by omega : h+1≤2*h-1) v)
  rw [reflectEdge_twice (by omega) v,eq] at reform
  exact reform.trans (left_lower _ _ _ (by omega))
theorem spanning_halves_iff {h} (hh : 2≤h) (T : Half h) (U : Half (2*h-1))
    (hs : HalfTurnInvariant U) :
    Spanning (glueHalf (by omega) T) U ↔
      ∀ a b, (a,b)∈T.edges → (a,b)∈U.edges → b=a+1 := by
  constructor
  · intro sp a b he hu
    have v := T.valid _ he
    have hb := v.2; change b≤h at hb
    have bd := sp _ (Or.inl he) hu
    have e := (cyclic_boundary v.1 (by omega)).mp bd
    omega
  · rintro all _ (he|⟨⟨a,b⟩,he,rfl⟩) hu
    · rename_i e
      obtain ⟨a,b⟩ := e
      have v := T.valid _ he
      have hb := v.2; change b≤h at hb
      exact (cyclic_boundary v.1 (by omega)).mpr (Or.inl (all _ _ he hu))
    · have v := T.valid _ he
      have z := hs _ hu
      rw [oppHalf_twice v.1 v.2] at z
      have step := all a b he z
      have hb := v.2; change b≤h at hb
      have val := oppHalf_valid v.1 v.2
      apply (cyclic_boundary val.1 val.2).mpr
      dsimp [oppHalf]
      split <;> dsimp <;> omega
theorem spanning_lifts_iff {h j k l} (lo : 2≤j) (hi : j<h)
    (hk : Index h j k) (hl : Index h (h+1-j) l) :
    Spanning (leftLift lo hi k hk) (rightLift lo hi l hl) ↔
      (k=2 ∨ j=2) ∧ (l=2 ∨ h+1-j=2) ∧ (k≠h ∨ l≠h) := by
  rw [show leftLift lo hi k hk=glueHalf (by omega) (branchHalf lo hi k hk) from rfl,
    spanning_halves_iff (by omega) _ _ (rightLift_symmetric lo hi hl)]
  have ja : 2≤h+1-j := by omega
  have jb : h+1-j<h := by omega
  have klow := hk.1; have llow := hl.1
  constructor
  · intro all
    refine ⟨?_,?_,?_⟩
    · by_contra! hn
      have a : (1,3)∈(branchHalf lo hi k hk).edges := (branch_mem lo hi hk).mpr (by unfold Index; omega)
      have b := (right_lower lo hi hl (by omega : 1≤1) (by omega : 1<3) (by omega : 3≤h)).mpr
        ((branch_mem ja jb hl).mpr (by unfold Index; omega))
      have := all _ _ a b
      omega
    · by_contra! hn
      have a : (h-2,h)∈(branchHalf lo hi k hk).edges := (branch_mem lo hi hk).mpr (by unfold Index; omega)
      have b := (right_lower lo hi hl (by omega : 1≤h-2) (by omega : h-2<h) (by omega : h≤h)).mpr
        ((branch_mem ja jb hl).mpr (by unfold Index; omega))
      have := all _ _ a b
      omega
    · by_contra! hn
      have a : (1,h)∈(branchHalf lo hi k hk).edges := (branch_mem lo hi hk).mpr (by unfold Index; omega)
      have b := (right_lower lo hi hl (by omega : 1≤1) (by omega : 1<h) (by omega : h≤h)).mpr
        ((branch_mem ja jb hl).mpr (by unfold Index; omega))
      have := all _ _ a b
      omega
  · rintro ⟨left,right,central⟩ a b he hu
    have raw := (branch_mem lo hi hk).mp he
    have ab := raw.1
    have bh := raw.2.1
    by_cases za : a=0
    · have no := (rightLift lo hi l hl).compatible _ hu _ (rightLift_diameter lo hi hl)
      rw [cyclic_cross ab (by omega : 1<h+1)] at no
      omega
    · have opp := (branch_mem ja jb hl).mp ((right_lower lo hi hl (by omega) ab bh).mp hu)
      unfold Index at *
      omega
end Polygon

namespace Polygon
def pathLift {h j} (lo : 2≤j) (hi : j<h) (t : ℕ) (ht : t≤h) : Half (2*h-1) :=
  if z : t<j then leftLift lo hi _ (indexAt_ok lo hi ⟨t,z⟩)
  else rightLift lo hi _ (indexAt_ok (by omega : 2≤h+1-j) (by omega : h+1-j<h) ⟨h-t,by omega⟩)
private theorem indexAt_strict {h j a b} (hi : j<h) (ab : a<b) (bj : b<j) :
    indexAt h j a < indexAt h j b := by unfold indexAt; split_ifs <;> omega
private theorem indexAt_consecutive {h j a b} (lo : 2≤j) (hi : j<h) (ab : a<b) (bj : b<j) :
    (∀ m, Index h j m → ¬(indexAt h j a < m ∧ m < indexAt h j b)) ↔ b=a+1 := by
  grind [indexAt_ok, indexAt, indexAt_strict]
theorem pathLift_adjacent {h j t s} (lo : 2≤j) (hi : j<h) (ts : t<s) (sh : s≤h) :
    OrbitAdjacent (pathLift lo hi t (by omega)) (pathLift lo hi s sh) ↔ s=t+1 := by
  unfold pathLift
  split <;> split
  · rw [left_flip_iff _ _ _ _ (indexAt_strict hi ts (by omega))]
    exact indexAt_consecutive lo hi ts (by omega)
  · rw [cross_branch_iff]
    unfold indexAt
    dsimp
    split_ifs <;> omega
  · omega
  · have swap {T U : Half (2*h-1)} : OrbitAdjacent T U ↔ OrbitAdjacent U T := and_comm
    rw [swap,right_flip_iff lo hi _ _ (indexAt_strict (j:=h+1-j) (by omega) (by omega : h-s<h-t) (by omega))]
    rw [indexAt_consecutive (by omega) (by omega) (by omega : h-s<h-t) (by omega)]
    omega
theorem same_branch_no_span {M} {T U : Half M} {e : Chord} (te : e∈T.edges) (ue : e∈U.edges)
    (non : ¬Boundary M (fun _ => false) e) : ¬Spanning T U := fun sp => non (sp _ te ue)
theorem path_spanning_iff {h j t s} (lo : 2≤j) (hi : j<h) (ts : t<s) (sh : s≤h) :
    Spanning (pathLift lo hi t (by omega)) (pathLift lo hi s sh) ↔
      (t=0 ∧ s=h) ∨ (j=2 ∧ t=1 ∧ s=h) ∨ (j=h-1 ∧ t=0 ∧ s=h-1) := by
  have nod0 : ¬Boundary (2*h-1) (fun _=>false) (0,h) := by rw [cyclic_boundary (by omega) (by omega)]; omega
  have nod1 : ¬Boundary (2*h-1) (fun _=>false) (1,h+1) := by rw [cyclic_boundary (by omega) (by omega)]; omega
  unfold pathLift
  split <;> split
  · rw [iff_false_left (same_branch_no_span (leftLift_diameter _ _ _) (leftLift_diameter _ _ _) nod0)]
    omega
  · rw [spanning_lifts_iff]
    dsimp [indexAt]
    split_ifs <;> omega
  · omega
  · rw [iff_false_left (same_branch_no_span (rightLift_diameter _ _ _) (rightLift_diameter _ _ _) nod1)]
    omega
def SpanningData (h d : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {w | ∃ (jl : 2≤w.1) (jh : w.1<h) (ts : w.2.1<w.2.2) (sh : w.2.2≤h),
    w.2.2 - w.2.1 = d ∧ Spanning (pathLift jl jh w.2.1 (by omega)) (pathLift jl jh w.2.2 sh)}
theorem data_iff {h j t s d : ℕ} :
    (j,t,s)∈SpanningData h d ↔ 2≤j ∧ j<h ∧
      (((t=0 ∧ s=h) ∧ d=h) ∨
        (((j=2 ∧ t=1 ∧ s=h) ∨ (j=h-1 ∧ t=0 ∧ s=h-1)) ∧ d=h-1)) := by
  constructor
  · rintro ⟨lo,hi,ts,sh,eq,sp⟩
    rcases (path_spanning_iff lo hi ts sh).mp sp with f|f|f
    all_goals dsimp at *; omega
  · rintro ⟨lo,hi,shape⟩
    have ts : t<s := by omega
    have sh : s≤h := by omega
    exact ⟨lo,hi,ts,sh,by dsimp;omega,(path_spanning_iff lo hi ts sh).mpr (by omega)⟩
theorem spanning_inventory {h : ℕ} (hh : 3≤h) (d : ℕ) :
    (SpanningData h d).ncard = if d=h then h-2 else if d=h-1 then 2 else 0 := by
  classical
  by_cases full : d=h
  · subst d
    rw [if_pos rfl]
    let f (x : ℕ) := (x,0,h)
    have eq : SpanningData h h = f '' Set.Ico 2 h := by
      grind [data_iff]
    have inj : Function.Injective f := fun _ _ eq => congrArg Prod.fst eq
    rw [eq,Set.ncard_image_of_injective _ inj]
    simp
  rw [if_neg full]
  by_cases short : d=h-1
  · rw [if_pos short]
    have eq : SpanningData h d = {(2,1,h),(h-1,0,h-1)} := by
      grind [data_iff]
    rw [eq,Set.ncard_pair (by simp)]
  · rw [if_neg short]
    have eq : SpanningData h d = ∅ := by
      ext ⟨j,t,s⟩
      rw [data_iff]
      simp [full,short]
    rw [eq,Set.ncard_empty]
end Polygon

namespace Polygon
structure RankedPolygon (h : ℕ) where
  rank : ℕ → ℕ
  upper : ℕ → Bool
  bound : ∀ x, x<2*h → rank x < 2*h
  inj : ∀ x y, x<2*h → y<2*h → rank x=rank y → x=y
  onto : ∀ r, r<2*h → ∃ x, x<2*h ∧ rank x=r
  cyclic : ∀ a b x y, a<2*h → b<2*h → x<2*h → y<2*h → Alternates a b x y →
    Crosses (2*h-1) upper (rank a,rank b) (rank x,rank y)
  antipodal : ∀ x, x<h → rank (x+h)=2*h-1-rank x
theorem strips {M a b x y : ℕ} {u : ℕ→Bool} (ab : a≠b) (xy : x≠y)
    (ax : a<x) (ay : a<y) (bx : b<x) (by' : b<y) (xm : x≤M) (ym : y≤M) :
    ¬ Crosses M u (a,b) (x,y) := by
  intro cross
  rcases lt_or_gt_of_ne ab with ab|ba <;> rcases lt_or_gt_of_ne xy with xy|yx
  · exact (quadrilateral_crossings u (⟨a,b,x,y,ab,bx,xy,ym⟩ : Quad M)).1 cross
  · exact (quadrilateral_crossings u (⟨a,b,y,x,ab,by',yx,xm⟩ : Quad M)).1 (alternates_swap₂ cross)
  · exact (quadrilateral_crossings u (⟨b,a,x,y,ba,ax,xy,ym⟩ : Quad M)).1 (alternates_swap₁ cross)
  · exact (quadrilateral_crossings u (⟨b,a,y,x,ba,ay,yx,xm⟩ : Quad M)).1 (alternates_swap₂ (alternates_swap₁ cross))
theorem RankedPolygon.low_high {h} (P : RankedPolygon h) {a b x y} (aa : a<2*h) (bb : b<2*h)
    (xx : x<2*h) (yy : y<2*h) (ab : a≠b) (xy : x≠y)
    (ax : P.rank a<P.rank x) (ay : P.rank a<P.rank y) (bx : P.rank b<P.rank x) (by' : P.rank b<P.rank y) :
    ¬Alternates a b x y := by
  have hm := P.bound x xx
  have hn := P.bound y yy
  exact fun cross => strips (fun eq => ab (P.inj a b aa bb eq)) (fun eq => xy (P.inj x y xx yy eq))
    ax ay bx by' (by omega) (by omega) (P.cyclic a b x y aa bb xx yy cross)
theorem pivot_halves {h} (hh : 3≤h) (P : RankedPolygon h)
    (start : P.rank 0 < P.rank 1) (first : P.rank 1 < h) :
    (∀ x, 2≤x → x≤h+1 → P.rank 1 < P.rank x) ∧
      (1<P.rank 1 → P.rank (2*h-1) < P.rank 1) := by
  have op0 := P.antipodal 0 (by omega)
  have op1 := P.antipodal 1 (by omega)
  simp only [Nat.zero_add] at op0
  rw [Nat.add_comm 1 h] at op1
  constructor
  · intro x xl xh
    by_cases end0 : x=h
    · rw [end0,op0]; omega
    by_cases end1 : x=h+1
    · rw [end1,op1]; omega
    by_contra no
    have neq : P.rank x ≠ P.rank 1 := fun eq => (show x≠1 by omega) (P.inj x 1 (by omega) (by omega) eq)
    have bad := P.low_high (a:=0) (b:=x) (x:=1) (y:=h) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) start (by omega) (by omega) (by omega)
    exact bad (Or.inl ⟨by omega,by omega,by omega⟩)
  · intro p
    by_contra last
    let v := if P.rank 0=0 then 1 else 0
    have small : v<P.rank 1 ∧ v≠P.rank 0 := by dsimp [v]; split <;> omega
    obtain ⟨t,th,eq⟩ := P.onto v (by omega)
    have low : 1<t := by
      by_contra bad
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> omega
    have mid : t<2*h-1 := by
      by_contra bad
      obtain rfl : t=2*h-1 := by omega
      omega
    have bad := P.low_high (a:=0) (b:=t) (x:=1) (y:=2*h-1) (by omega) th (by omega)
      (by omega) (by omega) (by omega) start (by omega) (by omega) (by omega)
    exact bad (Or.inl ⟨by omega,low,mid⟩)
def otherEnds (h j t : ℕ) : Chord :=
  if t+1<j then (indexAt h j t,indexAt h j (t+1))
  else if t<j then (h,h+1)
  else (2*h+1-indexAt h (h+1-j) (h-t),2*h+1-indexAt h (h+1-j) (h-(t+1)))
theorem other_bounds {h j t} (lo : 2≤j) (hi : j<h) (th : t<h) :
    2≤(otherEnds h j t).1 ∧ (otherEnds h j t).1 < (otherEnds h j t).2 ∧ (otherEnds h j t).2 < 2*h := by
  dsimp [otherEnds,indexAt]; split_ifs <;> dsimp <;> omega
theorem other_forward {h j t} (lo : 2≤j) (hi : j<h) (tj : t<j) :
    (otherEnds h j t).2 ≤ h+1 := by
  dsimp [otherEnds,indexAt]; split_ifs <;> dsimp <;> omega
theorem other_last {h j} (lo : 2≤j) (hi : j<h) : (otherEnds h j (h-1)).2=2*h-1 := by
  dsimp [otherEnds,indexAt]; split_ifs <;> dsimp <;> omega
def Admissible {h} (P : RankedPolygon h) (j t s : ℕ) : Prop :=
  ∀ z, t≤z → z<s →
    P.rank 1 < P.rank (otherEnds h j z).1 ∧ P.rank 1 < P.rank (otherEnds h j z).2
theorem ranked_inventory {h j t s} (lo : 2≤j) (hi : j<h) (ts : t<s) (sh : s≤h)
    (P : RankedPolygon h) (start : P.rank 0<P.rank 1) (low : P.rank 1<h) :
    (Spanning (pathLift lo hi t (by omega)) (pathLift lo hi s sh) ∧ Admissible P j t s) ↔
      (P.rank 1=1 ∧ ((t=0 ∧ s=h) ∨ (j=2 ∧ t=1 ∧ s=h) ∨ (j=h-1 ∧ t=0 ∧ s=h-1))) ∨
      (1<P.rank 1 ∧ j=h-1 ∧ t=0 ∧ s=h-1) := by
  rw [path_spanning_iff lo hi ts sh]
  have hh : 3≤h := by omega
  obtain ⟨high,last⟩ := pivot_halves hh P start low
  by_cases pivot : P.rank 1=1
  · have zero : P.rank 0=0 := by omega
    have all : ∀ x, 2≤x → x<2*h → P.rank 1 < P.rank x := by
      intro x xl xh
      have n0 : P.rank x ≠ P.rank 0 := fun eq => (show x≠0 by omega) (P.inj _ _ xh (by omega) eq)
      have n1 : P.rank x ≠ P.rank 1 := fun eq => (show x≠1 by omega) (P.inj _ _ xh (by omega) eq)
      omega
    have every : Admissible P j t s := by
      intro z _ zs
      have b := other_bounds lo hi (by omega : z<h)
      exact ⟨all _ b.1 (by omega),all _ (by omega) b.2.2⟩
    simp [pivot,every]
  · have large : 1<P.rank 1 := by omega
    constructor
    · rintro ⟨shape,ok⟩
      have notfull : s≠h := by
        intro eq
        subst s
        have test := (ok (h-1) (by omega) (by omega)).2
        rw [other_last lo hi] at test
        have := last large
        omega
      exact Or.inr (by omega)
    · rintro (⟨eq,_⟩|⟨_,jj,tt,ss⟩)
      · exact False.elim (pivot eq)
      refine ⟨Or.inr (Or.inr ⟨jj,tt,ss⟩),?_⟩
      intro z _ zs
      have b := other_bounds lo hi (by omega : z<h)
      have f := other_forward lo hi (by omega : z<j)
      exact ⟨high _ b.1 (by omega),high _ (by omega) f⟩
end Polygon

namespace Polygon
theorem lose_reflected {M k} (hk : k≤M) {T U : Half M} {e} (lost : Lose T U e) :
    Lose (reflected k hk T) (reflected k hk U) (reflectEdge M k e) :=
  ⟨⟨_,lost.1,rfl⟩,fun g => lost.2 ((mem_reflected_edge hk U (T.valid _ lost.1)).mp g)⟩
theorem lose_antipode {h} (hh : 0<h) {T U : Half (2*h-1)} (st : HalfTurnInvariant T)
    (su : HalfTurnInvariant U) {e} (lost : Lose T U e) : Lose T U (turnChord h e) := by
  refine ⟨st _ lost.1,?_⟩
  intro present
  have before := su _ present
  change turnChord h (turnChord h e) ∈ U.edges at before
  rw [turn_double hh (T.valid _ lost.1)] at before
  exact lost.2 before
theorem reflect_turn_spoke {h k a : ℕ} (low : 2≤k) (high : k≤h) (one : a≤1) :
    turnChord h (reflectEdge (2*h-1) (h+1) (a,k)) = (1-a,2*h+1-k) := by
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered]
  dsimp [reflectLabel,halfTurn,orderedChord]
  split_ifs <;> ext <;> dsimp <;> omega
private theorem rankAt_lt {h j a b} (hi : j<h) (ab : a<b) (bj : b<j) :
    indexAt h j a < indexAt h j b := by unfold indexAt; split_ifs <;> omega
theorem path_exchanges {h j z} (lo : 2≤j) (hi : j<h) (zh : z<h) :
    let ab := otherEnds h j z
    let T := pathLift lo hi z (by omega)
    let U := pathLift lo hi (z+1) (by omega)
    Lose T U (0,ab.1) ∧ Lose U T (1,ab.2) := by
  dsimp only
  by_cases pre : z+1<j
  · have zz : z<j := by omega
    let k := indexAt h j z
    let l := indexAt h j (z+1)
    have hk : Index h j k := indexAt_ok lo hi ⟨z,zz⟩
    have hl : Index h j l := indexAt_ok lo hi ⟨z+1,pre⟩
    have kl : k<l := rankAt_lt hi (by omega) pre
    simp only [pathLift,otherEnds,dif_pos zz,dif_pos pre,if_pos pre]
    exact ⟨(left_lose lo hi hk hl _).mpr ⟨0,k,⟨hk,Or.inl ⟨rfl,le_rfl,kl⟩⟩,Or.inl rfl⟩,
      (left_lose lo hi hl hk _).mpr ⟨1,l,⟨hl,Or.inr ⟨rfl,le_rfl,kl⟩⟩,Or.inl rfl⟩⟩
  by_cases central : z<j
  · simp only [pathLift,otherEnds,dif_pos central,dif_neg pre,if_pos central,if_neg pre]
    constructor
    · refine ⟨leftLift_diameter _ _ _,?_⟩
      intro bad
      have nc := (rightLift lo hi _ _).compatible _ bad _ (rightLift_diameter _ _ _)
      rw [cyclic_cross (by omega : 0<h) (by omega : 1<h+1)] at nc
      omega
    · refine ⟨rightLift_diameter _ _ _,?_⟩
      intro bad
      have nc := (leftLift lo hi _ _).compatible _ (leftLift_diameter _ _ _) _ bad
      rw [cyclic_cross (by omega : 0<h) (by omega : 1<h+1)] at nc
      omega
  · let r := h+1-j
    have rl : 2≤r := by dsimp [r]; omega
    have rh : r<h := by dsimp [r]; omega
    let k := indexAt h r (h-z)
    let l := indexAt h r (h-(z+1))
    have hk : Index h r k := indexAt_ok rl rh ⟨h-z,by dsimp [r];omega⟩
    have hl : Index h r l := indexAt_ok rl rh ⟨h-(z+1),by dsimp [r];omega⟩
    have lk : l<k := rankAt_lt rh (by omega) (by dsimp [r];omega)
    have old := (left_lose rl rh hk hl (1,k)).mpr ⟨1,k,⟨hk,Or.inr ⟨rfl,le_rfl,lk⟩⟩,Or.inl rfl⟩
    have new := (left_lose rl rh hl hk (0,l)).mpr ⟨0,l,⟨hl,Or.inl ⟨rfl,le_rfl,lk⟩⟩,Or.inl rfl⟩
    have oldR : Lose (rightLift lo hi k hk) (rightLift lo hi l hl) _ := lose_reflected (by omega) old
    have newR : Lose (rightLift lo hi l hl) (rightLift lo hi k hk) _ := lose_reflected (by omega) new
    have sold := lose_antipode (by omega) (rightLift_symmetric _ _ hk) (rightLift_symmetric _ _ hl) oldR
    have snew := lose_antipode (by omega) (rightLift_symmetric _ _ hl) (rightLift_symmetric _ _ hk) newR
    have kb : k≤h := by rcases hk.2 with q|q <;> omega
    have lb : l≤h := by rcases hl.2 with q|q <;> omega
    rw [reflect_turn_spoke hk.1 kb (by decide : 1≤1)] at sold
    rw [reflect_turn_spoke hl.1 lb (by decide : 0≤1)] at snew
    simp only [pathLift,otherEnds,dif_neg central,dif_neg pre,if_neg central,if_neg pre]
    exact ⟨sold,snew⟩
end Polygon

namespace Polygon
def RankedData {h} (P : RankedPolygon h) (d : ℕ) : Set (ℕ×ℕ×ℕ) :=
  {w | w∈SpanningData h d ∧ Admissible P w.1 w.2.1 w.2.2}
theorem rankedData_iff {h d j t s} (P : RankedPolygon h) (start : P.rank 0 < P.rank 1)
    (low : P.rank 1<h) :
    (j,t,s) ∈ RankedData P d ↔ (j,t,s) ∈ SpanningData h d ∧
      (P.rank 1=1 ∨ (j=h-1 ∧ t=0 ∧ s=h-1)) := by
  constructor
  · rintro ⟨data,ok⟩
    obtain ⟨jl,jh,ts,sh,_,sp⟩ := data
    have shape := (ranked_inventory jl jh ts sh P start low).mp ⟨sp,ok⟩
    exact ⟨⟨jl,jh,ts,sh,by assumption,sp⟩,by dsimp at *; omega⟩
  · rintro ⟨data,key⟩
    refine ⟨data,?_⟩
    obtain ⟨jl,jh,ts,sh,_,sp⟩ := data
    have geo := (path_spanning_iff jl jh ts sh).mp sp
    exact ((ranked_inventory jl jh ts sh P start low).mpr (by dsimp at *; omega)).2
theorem ranked_ncard {h} (hh : 3≤h) (P : RankedPolygon h)
    (start : P.rank 0 < P.rank 1) (low : P.rank 1<h) (d : ℕ) :
    (RankedData P d).ncard = if P.rank 1=1 then
      (if d=h then h-2 else if d=h-1 then 2 else 0) else (if d=h-1 then 1 else 0) := by
  classical
  by_cases p : P.rank 1=1
  · have eq : RankedData P d=SpanningData h d := by
      ext ⟨j,t,s⟩; rw [rankedData_iff P start low]; simp [p]
    rw [eq,if_pos p,spanning_inventory hh d]
  rw [if_neg p]
  by_cases short : d=h-1
  · rw [if_pos short]
    have eq : RankedData P d = {(h-1,0,h-1)} := by
      ext ⟨j,t,s⟩
      rw [rankedData_iff P start low,data_iff]
      simp only [Set.mem_singleton_iff,Prod.mk.injEq]
      omega
    rw [eq,Set.ncard_singleton]
  · rw [if_neg short]
    have eq : RankedData P d=∅ := by
      ext ⟨j,t,s⟩
      rw [rankedData_iff P start low,data_iff]
      simp only [Set.mem_empty_iff_false,iff_false]
      omega
    rw [eq,Set.ncard_empty]
theorem all_pivot_inventory {h} (hh : 3≤h) (P : ℕ→RankedPolygon h)
    (labels : ∀ p<h-1, (P p).rank 1=p+1)
    (edge : ∀ p<h-1, (P p).rank 0 < (P p).rank 1) (d : ℕ) :
    ∑ p ∈ Finset.range (h-1), (RankedData (P p) d).ncard =
      if d=h then h-2 else if d=h-1 then h else 0 := by
  classical
  have count {p : ℕ} (hp : p<h-1) : (RankedData (P p) d).ncard =
      if p=0 then (if d=h then h-2 else if d=h-1 then 2 else 0) else (if d=h-1 then 1 else 0) := by
    rw [ranked_ncard hh (P p) (edge p hp) (by have := labels p hp; omega),labels p hp]
    simp
  have pos : 0<h-1 := by omega
  rw [show h-1=(h-2)+1 by omega,Finset.sum_range_succ']
  rw [count pos]
  simp only [ite_true]
  have rest : (∑ k ∈ Finset.range (h-2), (RankedData (P (k+1)) d).ncard) =
      (h-2)*(if d=h-1 then 1 else 0) := by
    calc
      _ = ∑ k ∈ Finset.range (h-2), (if d=h-1 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [count (by omega : k+1<h-1),if_neg (by omega : k+1≠0)]
      _ = _ := by simp
  rw [rest]
  split_ifs <;> omega
end Polygon

namespace Polygon
def contractHalf {h : ℕ} (hh : 2≤h) (T : Half h) : Half (h-1) where
  edges := halfProjected T
  valid _ he := ⟨he.1,project_bound T he⟩
  compatible := by
    rintro _ ⟨lt,⟨⟨a,b⟩,he,rfl⟩⟩ _ ⟨lt',⟨⟨x,y⟩,hf,rfl⟩⟩ cross
    change a-1<b-1 at lt
    change x-1<y-1 at lt'
    rw [cyclic_cross lt lt'] at cross
    apply T.compatible _ he _ hf
    rw [cyclic_cross (T.valid _ he).1 (T.valid _ hf).1]
    omega
  maximal := by
    rintro ⟨a,b⟩ ⟨ab,bh⟩ comp
    change a<b at ab; change b≤h-1 at bh
    by_cases az : a=0
    · subst a
      apply (projected_spoke T).mpr
      apply (splitLink_iff_visible hh T (by omega) (by omega)).mpr
      intro x y xl he
      have xy := (T.valid _ he).1
      change x<y at xy
      have far : (x-1,y-1)∈halfProjected T := (projected_far T (by omega)).mpr (by
        simpa [show x-1+1=x by omega,show y-1+1=y by omega] using he)
      have bad := comp _ far
      rw [cyclic_cross ab (by omega : x-1<y-1)] at bad
      omega
    · apply (projected_far T (by omega)).mpr
      apply T.maximal _ ⟨by change a+1<b+1;omega,by change b+1≤h;omega⟩
      rintro ⟨x,y⟩ he
      have xy := (T.valid _ he).1
      change x<y at xy
      rw [cyclic_cross (by omega : a+1<b+1) xy]
      by_cases collapsed : y≤1
      · omega
      · have px : x-1<y-1 := by omega
        have proj : (x-1,y-1)∈halfProjected T := ⟨px,_,he,rfl⟩
        have bad := comp _ proj
        rw [cyclic_cross ab px] at bad
        omega
theorem projection_first {h} (hh : 2≤h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T)
    (d : (0,h)∈T.edges) :
    ∃ C : Half (2*(h-1)-1), HalfTurnInvariant C ∧ (0,h-1)∈C.edges ∧ C.edges=projected h T := by
  let S := cutHalf (by omega) T d
  let W := contractHalf hh S
  refine ⟨glueHalf (by omega) W,glue_symmetric _ _,Or.inl (outer_edge (by omega) W),?_⟩
  have eq : glueHalf (by omega) S=T := glue_cut _ _ _ hs
  rw [←eq,projected_glue hh]
  rfl
theorem projection_is_triangulated {h} (hh : 3≤h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T)
    (dia : (0,h)∈T.edges ∨ (1,h+1)∈T.edges) :
    ∃ C : Half (2*(h-1)-1), HalfTurnInvariant C ∧ (0,h-1)∈C.edges ∧ C.edges=projected h T := by
  rcases dia with d|d
  · exact projection_first (by omega) T hs d
  let R := reflected (h+1) (by omega) T
  have rd : (0,h)∈R.edges := ⟨_,d,reflect_d1 (by omega)⟩
  obtain ⟨C,cs,cd,eq⟩ := projection_first (by omega) R (reflected_symmetric (by omega) _ _ hs) rd
  refine ⟨reflected (h-1) (by omega) C,reflected_symmetric (by omega) _ _ cs,?_,?_⟩
  · refine ⟨_,cd,?_⟩
    simp [reflectEdge,imageChord,reflectLabel]
  · have two := projected_reflected (by omega : 2≤h) R
    rw [reflected_involutive (h+1) (by omega) T] at two
    change reflectEdge _ _ '' C.edges=_
    rw [eq,←two]
def avoidsSplits (h x : ℕ) : Prop := x≠0 ∧ x≠1 ∧ x≠h ∧ x≠h+1
def onlySplitSpokes {h} (T : Half (2*h-1)) : Prop :=
  ∀ a b, (a,b)∈T.edges → avoidsSplits h a → avoidsSplits h b → Boundary (2*h-1) (fun _ => false) (a,b)
theorem split_diameter {h} (hh : 3≤h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T)
    (sp : onlySplitSpokes T) : (0,h)∈T.edges ∨ (1,h+1)∈T.edges := by
  obtain ⟨x,⟨xh,d⟩,_⟩ := unique_diameter (by omega) T hs
  by_cases x0 : x=0
  · subst x; exact Or.inl (by simpa using d)
  by_cases x1 : x=1
  · subst x; exact Or.inr (by simpa [Nat.add_comm] using d)
  have no := sp _ _ d (by unfold avoidsSplits; omega) (by unfold avoidsSplits; omega)
  rw [cyclic_boundary (by omega) (by omega)] at no
  omega
theorem projected_internal_poles {h s t} (hh : 3≤h) (T : Half (2*h-1)) (sp : onlySplitSpokes T)
    (he : (s,t)∈projected h T) :
    t=s+1 ∨ s=0 ∨ t=h-1 ∨ s=h-1 := by
  obtain ⟨lt,⟨⟨a,b⟩,mem,eq⟩⟩ := he
  obtain ⟨ab,bh⟩ := T.valid _ mem
  change a<b at ab; change b≤2*h-1 at bh; change s<t at lt
  have monotone : foldVertex h a ≤ foldVertex h b := by unfold foldVertex; split_ifs <;> omega
  have info : foldVertex h a=s ∧ foldVertex h b=t := by
    grind [imageChord]
  by_cases low : avoidsSplits h a
  · by_cases high : avoidsSplits h b
    · have side := (cyclic_boundary ab bh).mp (sp a b mem low high)
      unfold avoidsSplits at low high
      unfold foldVertex at info; split_ifs at info <;> omega
    · unfold avoidsSplits at high
      unfold foldVertex at info; split_ifs at info <;> omega
  · unfold avoidsSplits at low
    unfold foldVertex at info; split_ifs at info <;> omega
theorem unique_core_of_split_spokes {h} (hh : 3≤h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T)
    (sp : onlySplitSpokes T) :
    ∃! j, ∃ (lo : 2≤j) (hi : j<h), projected h T=(fanCore j lo hi).edges := by
  obtain ⟨C,cs,cd,eq⟩ := projection_is_triangulated hh T hs (split_diameter hh T hs sp)
  let H := cutHalf (by omega) C cd
  have poles : polesOnly H := by
    intro a b mem
    have h := mem.2
    change b≤_ at h
    have z := projected_internal_poles hh T sp (eq ▸ mem.1)
    have v := (H.valid _ mem).1
    change a<b at v
    omega
  obtain ⟨j,⟨⟨lo,hi⟩,fan⟩,_⟩ := (polesOnly_iff (by omega : 2≤h-1) H).mp poles
  have hlo : 2≤j+1 := by omega
  have hhi : j+1<h := by omega
  have same : H=doubleFan j lo hi := half_ext fan
  have core : projected h T=(fanCore (j+1) hlo hhi).edges := by
    rw [←eq,←glue_cut (by omega) C cd cs]
    unfold fanCore
    have primary : doubleFan (j+1-1) (by omega) (by omega : j+1-1<h-1) = H := by simpa using same.symm
    rw [primary]
  refine ⟨j+1,⟨hlo,hhi,core⟩,?_⟩
  rintro k ⟨kl,kh,cp⟩
  have both := cp.symm.trans core
  have halves : fanEdges (h-1) (k-1) = fanEdges (h-1) (j+1-1) := by
    ext ⟨a,b⟩
    by_cases bh : b≤h-1
    · exact (mem_glue_lower (by omega : 0<h-1) (doubleFan (k-1) (by omega) (by omega : k-1<h-1)) bh).symm.trans
        ((Set.ext_iff.mp both _).trans (mem_glue_lower (by omega : 0<h-1) (doubleFan (j+1-1) (by omega) (by omega : j+1-1<h-1)) bh))
    · rw [fanMembership,fanMembership]; omega
  have samej := fan_unique_index (by constructor <;> omega : 1≤k-1 ∧ k-1<h-1)
    (by constructor <;> omega : 1≤j+1-1 ∧ j+1-1<h-1) halves
  omega
end Polygon

namespace Polygon
private theorem alt_distinct {a b x y} (hc : Alternates a b x y) :
    a≠b ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y ∧ x≠y := by
  unfold Alternates at hc; omega
set_option maxHeartbeats 1500000 in
private theorem alt_other {a b x y : ℕ} (diff : a≠b ∧ a≠x ∧ a≠y ∧ b≠x ∧ b≠y ∧ x≠y)
    (none : ¬Alternates a b x y) : Alternates a x b y ∨ Alternates a y b x := by
  by_cases h10 : b < a
  · by_cases h20 : x < b
    · by_cases h30 : y < x
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega⟩))))))))
      · by_cases h31 : y < b
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega⟩))))))))
        · by_cases h32 : y < a
          · exact False.elim (none (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))
    · by_cases h21 : x < a
      · by_cases h30 : y < b
        · exact False.elim (none (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega⟩)))))))))
        · by_cases h31 : y < x
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))))
          · by_cases h32 : y < a
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))))
            · exact False.elim (none (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))
      · by_cases h30 : y < b
        · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))
        · by_cases h31 : y < a
          · exact False.elim (none (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))))
          · by_cases h32 : y < x
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))))
  · by_cases h20 : x < a
    · by_cases h30 : y < x
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))
      · by_cases h31 : y < a
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))
        · by_cases h32 : y < b
          · exact False.elim (none (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))))))
    · by_cases h21 : x < b
      · by_cases h30 : y < a
        · exact False.elim (none (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))))))))
        · by_cases h31 : y < x
          · exact Or.inl (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))
          · by_cases h32 : y < b
            · exact Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩)))
            · exact False.elim (none (Or.inl (⟨by omega,by omega,by omega⟩)))
      · by_cases h30 : y < a
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))))))
        · by_cases h31 : y < b
          · exact False.elim (none (Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))))
          · by_cases h32 : y < x
            · exact Or.inr (Or.inl (⟨by omega,by omega,by omega⟩))
            · exact Or.inl (Or.inl (⟨by omega,by omega,by omega⟩))
private theorem alt_exclusive {a b x y : ℕ} (hc : Alternates a b x y) :
    ¬Alternates a x b y ∧ ¬Alternates a y b x := by
  unfold Alternates at *; rcases hc with h|h|h|h|h|h|h|h <;> omega
theorem RankedPolygon.cross_iff {h} (P : RankedPolygon h) {a b x y}
    (aa : a<2*h) (bb : b<2*h) (xx : x<2*h) (yy : y<2*h) :
    Alternates a b x y ↔ Crosses (2*h-1) P.upper (P.rank a,P.rank b) (P.rank x,P.rank y) := by
  refine ⟨P.cyclic _ _ _ _ aa bb xx yy,?_⟩
  intro hc
  have diff := alt_distinct hc
  let p t := position (2*h-1) P.upper (P.rank t)
  change p a≠p b ∧ p a≠p x ∧ p a≠p y ∧ p b≠p x ∧ p b≠p y ∧ p x≠p y at diff
  have pull {s t} (neq : p s≠p t) : s≠t := fun eq => neq (congrArg p eq)
  by_contra no
  have ex := alt_exclusive hc
  rcases alt_other ⟨pull diff.1,pull diff.2.1,pull diff.2.2.1,pull diff.2.2.2.1,
    pull diff.2.2.2.2.1,pull diff.2.2.2.2.2⟩ no with bad|bad
  · exact ex.1 (P.cyclic _ _ _ _ aa xx bb yy bad)
  · exact ex.2 (P.cyclic _ _ _ _ aa yy bb xx bad)
noncomputable def RankedPolygon.unrank {h} (P : RankedPolygon h) (r : ℕ) :=
  if hr : r<2*h then Classical.choose (P.onto r hr) else 0
theorem RankedPolygon.unrank_spec {h} (P : RankedPolygon h) {r} (hr : r<2*h) :
    P.unrank r<2*h ∧ P.rank (P.unrank r)=r := by
  grind [RankedPolygon.unrank]
theorem RankedPolygon.unrank_rank {h} (P : RankedPolygon h) {t} (ht : t<2*h) : P.unrank (P.rank t)=t :=
  P.inj _ _ (P.unrank_spec (P.bound t ht)).1 ht (P.unrank_spec (P.bound t ht)).2
theorem chord_valid_iff {M a b} : Valid M (orderedChord a b) ↔ a≠b ∧ a≤M ∧ b≤M := by
  dsimp [Valid,orderedChord]; omega
theorem image_image (φ ψ : ℕ→ℕ) (e : Chord) :
    imageChord φ (imageChord ψ e) = imageChord (fun x => φ (ψ x)) e := image_ordered φ _ _
theorem image_valid_rank {h} (hh : 0<h) (P : RankedPolygon h) {e : Chord} (v : Valid (2*h-1) e) :
    Valid (2*h-1) (imageChord P.rank e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤2*h-1 at bh
  have aa : a<2*h := by omega
  have bb : b<2*h := by omega
  have ba := P.bound a aa; have bz := P.bound b bb
  change Valid _ (orderedChord (P.rank a) (P.rank b))
  exact chord_valid_iff.mpr ⟨fun eq => ab.ne (P.inj _ _ aa bb eq),by omega,by omega⟩
theorem image_valid_unrank {h} (hh : 0<h) (P : RankedPolygon h) {e : Chord} (v : Valid (2*h-1) e) :
    Valid (2*h-1) (imageChord P.unrank e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤2*h-1 at bh
  have t := P.unrank_spec (by omega : a<2*h)
  have z := P.unrank_spec (by omega : b<2*h)
  change Valid _ (orderedChord (P.unrank a) (P.unrank b))
  exact chord_valid_iff.mpr ⟨fun eq => ab.ne (t.2.symm.trans ((congrArg _ eq).trans z.2)),by omega,by omega⟩
theorem unrank_rank_chord {h} (hh : 0<h) (P : RankedPolygon h) {e} (v : Valid (2*h-1) e) :
    imageChord P.unrank (imageChord P.rank e)=e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤2*h-1 at bh
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered,P.unrank_rank (by omega : a<2*h),P.unrank_rank (by omega : b<2*h)]
  exact Prod.ext (min_eq_left ab.le) (max_eq_right ab.le)
theorem rank_unrank_chord {h} (hh : 0<h) (P : RankedPolygon h) {e} (v : Valid (2*h-1) e) :
    imageChord P.rank (imageChord P.unrank e)=e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤2*h-1 at bh
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered,(P.unrank_spec (by omega : a<2*h)).2,(P.unrank_spec (by omega : b<2*h)).2]
  exact Prod.ext (min_eq_left ab.le) (max_eq_right ab.le)
theorem positioned_sorted {M u a b x y} :
    Crosses M u (orderedChord a b) (orderedChord x y) ↔ Crosses M u (a,b) (x,y) := by
  by_cases ab : a≤b <;> by_cases xy : x≤y
  · simp [orderedChord,min_eq_left ab,max_eq_right ab,min_eq_left xy,max_eq_right xy]
  · have yx := le_of_lt (lt_of_not_ge xy)
    simp only [orderedChord,min_eq_left ab,max_eq_right ab,min_eq_right yx,max_eq_left yx]
    exact ⟨alternates_swap₂,alternates_swap₂⟩
  · have ba := le_of_lt (lt_of_not_ge ab)
    simp only [orderedChord,min_eq_right ba,max_eq_left ba,min_eq_left xy,max_eq_right xy]
    exact ⟨alternates_swap₁,alternates_swap₁⟩
  · have ba := le_of_lt (lt_of_not_ge ab)
    have yx := le_of_lt (lt_of_not_ge xy)
    simp only [orderedChord,min_eq_right ba,max_eq_left ba,min_eq_right yx,max_eq_left yx]
    exact ⟨fun z => alternates_swap₁ (alternates_swap₂ z),fun z => alternates_swap₁ (alternates_swap₂ z)⟩
theorem rank_chord_cross {h} (hh : 0<h) (P : RankedPolygon h) {e f} (ve : Valid (2*h-1) e) (vf : Valid (2*h-1) f) :
    Crosses (2*h-1) (fun _=>false) e f ↔ Crosses (2*h-1) P.upper (imageChord P.rank e) (imageChord P.rank f) := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  obtain ⟨ab,bh⟩ := ve; obtain ⟨xy,yh⟩ := vf
  change a<b at ab; change b≤2*h-1 at bh
  change x<y at xy; change y≤2*h-1 at yh
  exact (P.cross_iff (a:=a) (b:=b) (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)).trans positioned_sorted.symm
noncomputable def pullTri {h} (hh : 0<h) (P : RankedPolygon h)
    (T : Triangulation (2*h-1) P.upper) : Half (2*h-1) where
  edges := {e | Valid (2*h-1) e ∧ imageChord P.rank e∈T.edges}
  valid _ he := he.1
  compatible _ he _ hf := fun bad => T.compatible _ he.2 _ hf.2 ((rank_chord_cross hh P he.1 hf.1).mp bad)
  maximal := by
    intro e v ok
    refine ⟨v,T.maximal _ (image_valid_rank hh P v) ?_⟩
    intro f hf cross
    have fv := T.valid _ hf
    have uv := image_valid_unrank hh P fv
    have eq := rank_unrank_chord hh P fv
    apply ok _ ⟨uv,by rwa [eq]⟩
    apply (rank_chord_cross hh P v uv).mpr
    rwa [eq]
theorem pull_image {h} (hh : 0<h) (P : RankedPolygon h) (T : Triangulation (2*h-1) P.upper) :
    (pullTri hh P T).edges = imageChord P.unrank '' T.edges := by
  ext e
  constructor
  · rintro ⟨v,he⟩
    exact ⟨_,he,unrank_rank_chord hh P v⟩
  · rintro ⟨f,hf,rfl⟩
    have v := T.valid _ hf
    exact ⟨image_valid_unrank hh P v,by rwa [rank_unrank_chord hh P v]⟩
def HorizontalSymmetric {M u} (T : Triangulation M u) := ∀ e∈T.edges, imageChord (fun x => M-x) e ∈ T.edges
theorem RankedPolygon.opposite {h} (P : RankedPolygon h) {x} (hx : x<2*h) :
    P.rank (halfTurn h x)=2*h-1-P.rank x := by
  by_cases small : x<h
  · simpa [halfTurn,small] using P.antipodal x small
  · have eq := P.antipodal (x-h) (by omega)
    rw [show x-h+h=x by omega] at eq
    have bound := P.bound (x-h) (by omega)
    simp only [halfTurn,if_neg small]
    omega
theorem pull_symmetric {h} (hh : 0<h) (P : RankedPolygon h)
    (T : Triangulation (2*h-1) P.upper) (symm : HorizontalSymmetric T) : HalfTurnInvariant (pullTri hh P T) := by
  rintro ⟨a,b⟩ ⟨v,he⟩
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤2*h-1 at bh
  have av : a<2*h := by omega
  have bv : b<2*h := by omega
  have valid : Valid (2*h-1) (turnChord h (a,b)) := by
    apply chord_valid_iff.mpr
    dsimp [halfTurn]
    split_ifs <;> omega
  refine ⟨valid,?_⟩
  have new := symm _ he
  change imageChord _ (orderedChord _ _) ∈ _ at new ⊢
  rw [image_ordered] at new ⊢
  rw [P.opposite av,P.opposite bv]
  exact new
end Polygon

namespace Polygon
open Reading
private def lowerChoice (h : ℕ) (u : ℕ → Bool) (i : Fin h) : ℕ :=
  if u i then 2*h-1-i else i
private theorem choice_inj {h u} : Function.Injective (lowerChoice h u) := by
  intro a b eq
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  unfold lowerChoice at eq
  split_ifs at eq <;> omega
private def lowers (h : ℕ) (u : ℕ → Bool) : Finset ℕ :=
  Finset.univ.image (lowerChoice h u)
private theorem lowers_card (h u) : (lowers h u).card = h := by
  simp [lowers, Finset.card_image_of_injective _ choice_inj]
private def lowerAt (h : ℕ) (u : ℕ → Bool) (i : Fin h) : ℕ :=
  (lowers h u).orderEmbOfFin (lowers_card h u) i
private theorem lower_lt {h u} {i j : Fin h} (lt : i<j) : lowerAt h u i < lowerAt h u j :=
  ((lowers h u).orderEmbOfFin (lowers_card h u)).strictMono lt
private theorem lower_mem {h u} (i : Fin h) : lowerAt h u i ∈ lowers h u :=
  Finset.orderEmbOfFin_mem _ _ _
private theorem lower_onto {h u} {x : ℕ} (hx : x∈lowers h u) :
    ∃ i : Fin h, lowerAt h u i = x := by
  exact ⟨((lowers h u).orderIsoOfFin (lowers_card h u)).symm ⟨x,hx⟩,
    Subtype.ext_iff.mp (((lowers h u).orderIsoOfFin (lowers_card h u)).apply_symm_apply ⟨x,hx⟩)⟩
structure OppositeArcs (h : ℕ) (u : ℕ → Bool) : Prop where
  zero : u 0 = false
  last : u (2*h-1) = false
  opposite : ∀ x, 0<x → x<2*h-1 → u (2*h-1-x)=!(u x)
private theorem lower_spec {h u} (arc : OppositeArcs h u) (i : Fin h) :
    lowerAt h u i < 2*h-1 ∧ u (lowerAt h u i)=false ∧
    (lowerAt h u i = 0 ∨ u (2*h-1-lowerAt h u i)=true) := by
  have mem := lower_mem (u:=u) i
  obtain ⟨z,_,eq⟩ := Finset.mem_image.mp mem
  rw [← eq]
  have zh := z.isLt
  have hm : (z:ℕ)<2*h-1 ∨ (z:ℕ)=0 := by omega
  by_cases zz : (z:ℕ)=0
  · simp [lowerChoice,zz,arc.zero]; omega
  · have hi : (z:ℕ)<2*h-1 := hm.resolve_right zz
    have flip := arc.opposite z (by omega) hi
    have invol : 2*h-1-(2*h-1-(z:ℕ))=z := by omega
    cases dec : u z <;> simp_all [lowerChoice]
    omega
def boundaryLabel (h : ℕ) (u : ℕ → Bool) (k : ℕ) : ℕ :=
  if f : k<h then lowerAt h u ⟨k,f⟩
  else if f : k<2*h then 2*h-1-lowerAt h u ⟨k-h,by omega⟩ else 0
private theorem label_lower {h u i} (hi : i<h) :
    boundaryLabel h u i = lowerAt h u ⟨i,hi⟩ := dif_pos hi
private theorem label_upper {h u i} (hi : i<h) :
    boundaryLabel h u (i+h) = 2*h-1-lowerAt h u ⟨i,hi⟩ := by
  have bound : i+h<2*h := by omega
  simp [boundaryLabel,show ¬i+h<h by omega,bound]
private theorem boundary_bound {h u} (arc : OppositeArcs h u) {i} (hi : i<2*h) :
    boundaryLabel h u i<2*h := by
  by_cases first : i<h
  · rw [label_lower first]; have := (lower_spec arc ⟨i,first⟩).1; omega
  · have val := label_upper (u:=u) (i:=i-h) (by omega : i-h<h)
    rw [show i-h+h=i by omega] at val
    omega
private theorem boundary_onto {h u} {r} (hr : r<2*h) :
    ∃ x, x<2*h ∧ boundaryLabel h u x=r := by
  let z : Fin h := ⟨min r (2*h-1-r),by omega⟩
  have mem : lowerChoice h u z ∈ lowers h u := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  obtain ⟨i,eq⟩ := lower_onto mem
  have ih := i.isLt
  have alt : lowerAt h u i=r ∨ 2*h-1-lowerAt h u i=r := by
    rw [eq]; unfold lowerChoice; dsimp [z]; split <;> omega
  exact alt.elim (fun e => ⟨i,by omega,(label_lower ih).trans e⟩)
    (fun e => ⟨i+h,by omega,(label_upper ih).trans e⟩)
private theorem position_lower {h u} (arc : OppositeArcs h u) (i : Fin h) :
    position (2*h-1) u (lowerAt h u i) = lowerAt h u i := by
  simp [position,(lower_spec arc i).2.1]
private theorem position_upper {h u} (arc : OppositeArcs h u) (i : Fin h) :
    position (2*h-1) u (2*h-1-lowerAt h u i) =
      if lowerAt h u i=0 then 2*h-1 else 2*h+lowerAt h u i := by
  have hi := (lower_spec arc i).1
  have bound := i.isLt
  rcases (lower_spec arc i).2.2 with zero|up
  · simp [zero,position,arc.last]
  · by_cases zero : lowerAt h u i=0
    · simp [zero,position,arc.last]
    · simp [position,up,zero]; omega
theorem boundary_position_strict {h u} (arc : OppositeArcs h u) {i j} (ij : i<j) (jh : j<2*h) :
    position (2*h-1) u (boundaryLabel h u i) < position (2*h-1) u (boundaryLabel h u j) := by
  by_cases il : i<h
  · rw [label_lower il,position_lower arc]
    by_cases jl : j<h
    · rw [label_lower jl,position_lower arc]
      exact lower_lt (show (⟨i,il⟩ : Fin h)<⟨j,jl⟩ from ij)
    · have vu := label_upper (u:=u) (i:=j-h) (by omega : j-h<h)
      rw [show j-h+h=j by omega] at vu
      rw [vu,position_upper arc]
      have := (lower_spec arc ⟨i,il⟩).1
      split <;> omega
  · have vi := label_upper (u:=u) (i:=i-h) (by omega : i-h<h)
    have vj := label_upper (u:=u) (i:=j-h) (by omega : j-h<h)
    rw [show i-h+h=i by omega] at vi
    rw [show j-h+h=j by omega] at vj
    rw [vi,vj,position_upper arc,position_upper arc]
    have ord := lower_lt (u:=u) (show (⟨i-h,by omega⟩ : Fin h)<⟨j-h,by omega⟩ from (by change i-h<j-h; omega))
    split_ifs <;> omega
def rankedBoundary {h u} (arc : OppositeArcs h u) : RankedPolygon h where
  rank := boundaryLabel h u
  upper := u
  bound _ := boundary_bound arc
  inj := by
    intro a b ah bh eq
    rcases lt_trichotomy a b with ab|ab|ba
    · have v := boundary_position_strict arc ab bh
      rw [eq] at v; omega
    · exact ab
    · have v := boundary_position_strict arc ba ah
      rw [eq] at v; omega
  onto _ := boundary_onto
  cyclic := by
    intro a b x y ah bh xh yh cross
    unfold Crosses Alternates at *
    rcases cross with t|t|t|t|t|t|t|t
    · exact Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩
    · exact Or.inr (Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨boundary_position_strict arc t.1 (by assumption),boundary_position_strict arc t.2.1 (by assumption),boundary_position_strict arc t.2.2 (by assumption)⟩)))))))
  antipodal := by
    intro i hi
    rw [label_upper hi,label_lower hi]
private def reindex {h} (P : RankedPolygon h) (f : ℕ → ℕ)
    (bounded : ∀ i, i<2*h → f i<2*h)
    (inj : ∀ i j, i<2*h → j<2*h → f i=f j → i=j)
    (onto : ∀ i, i<2*h → ∃ j, j<2*h ∧ f j=i)
    (alternates : ∀ a b x y, a<2*h→b<2*h→x<2*h→y<2*h→
      Alternates a b x y→Alternates (f a) (f b) (f x) (f y))
    (commute : ∀ i, i<h → f (i+h)=halfTurn h (f i)) : RankedPolygon h where
  rank i := P.rank (f i)
  upper := P.upper
  bound i hi := P.bound _ (bounded i hi)
  inj i j hi hj eq := inj i j hi hj (P.inj _ _ (bounded i hi) (bounded j hj) eq)
  onto r hr := by
    obtain ⟨i,hi,eq⟩ := P.onto r hr
    obtain ⟨j,hj,eq'⟩ := onto i hi
    exact ⟨j,hj,eq' ▸ eq⟩
  cyclic a b x y ha hb hx hy alt := P.cyclic _ _ _ _ (bounded _ ha) (bounded _ hb)
    (bounded _ hx) (bounded _ hy) (alternates _ _ _ _ ha hb hx hy alt)
  antipodal i hi := (congrArg P.rank (commute _ hi)).trans (P.opposite (bounded i (by omega)))
def RankedPolygon.shifted {h} (P : RankedPolygon h) (s : ℕ) (hs : s≤2*h) : RankedPolygon h :=
  reindex P (Cyclic.shift (2*h) s)
    (by intro i hi; unfold Cyclic.shift; split <;> omega)
    (by intro i j hi hj eq; unfold Cyclic.shift at eq; split_ifs at eq <;> omega)
    (by intro i hi; refine ⟨Cyclic.shift (2*h) (2*h-s) i,?_,?_⟩ <;>
        unfold Cyclic.shift <;> split_ifs <;> omega)
    (by
      intro a b x y ha hb hx hy alt
      have cr := (Cyclic.rot_cross hs ha hb hx hy).mpr alt
      exact (positioned_sorted (u:=fun _=>false)).mp cr)
    (by intro i hi; unfold Cyclic.shift halfTurn; split_ifs <;> omega)
def RankedPolygon.reversed {h} (P : RankedPolygon h) : RankedPolygon h :=
  reindex P (fun i => 2*h-1-i)
    (by intro i hi; omega)
    (by intro i j hi hj eq; omega)
    (by intro i hi; exact ⟨2*h-1-i,by omega,by omega⟩)
    (by intro a b x y ha hb hx hy alt; unfold Alternates at *; rcases alt with g|g|g|g|g|g|g|g <;> omega)
    (by intro i hi; unfold halfTurn; split <;> omega)
private def prevIndex (N t : ℕ) := if t=0 then N-1 else t-1
private def shiftPivot {h} (P : RankedPolygon h) {t : ℕ} (ht : t<2*h) : RankedPolygon h :=
  P.shifted (prevIndex (2*h) t) (by unfold prevIndex; split <;> omega)
private theorem shiftPivot_zero {h} (P : RankedPolygon h) {t : ℕ} (ht : t<2*h) :
    (shiftPivot P ht).rank 0 = P.rank (prevIndex (2*h) t) := by
  change P.rank (Cyclic.shift _ _ 0) = _
  congr 1
  unfold Cyclic.shift prevIndex
  split_ifs <;> omega
private theorem shiftPivot_one {h} (P : RankedPolygon h) {t : ℕ} (ht : t<2*h) :
    (shiftPivot P ht).rank 1 = P.rank t := by
  change P.rank (Cyclic.shift _ _ 1) = _
  congr 1
  unfold Cyclic.shift prevIndex
  split_ifs <;> omega
private theorem lower_zero {h u} (arc : OppositeArcs h u) (hh : 0<h) :
    lowerAt h u ⟨0,hh⟩=0 := by
  have mem : 0∈lowers h u := Finset.mem_image.mpr
    ⟨⟨0,hh⟩,Finset.mem_univ _,by simp [lowerChoice,arc.zero]⟩
  obtain ⟨i,eq⟩ := lower_onto mem
  rcases Nat.eq_zero_or_pos i.val with low|low
  · rwa [show i=⟨0,hh⟩ from Fin.ext low] at eq
  · have lt := lower_lt (u:=u) (i:=⟨0,hh⟩) (j:=i) low
    omega
theorem exists_ranked_pivot {h u} (arc : OppositeArcs h u) {p : ℕ} (hp : 0<p) (ph : p<h) :
    ∃ P : RankedPolygon h, P.upper=u ∧ P.rank 1=p ∧ P.rank 0<P.rank 1 := by
  let B := rankedBoundary arc
  let z : Fin h := ⟨p,ph⟩
  have mem : lowerChoice h u z ∈ lowers h u := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  obtain ⟨i,eq⟩ := lower_onto mem
  have ih := i.isLt
  have zero := lower_zero arc (by omega : 0<h)
  cases dec : u p with
  | false =>
    have ei : lowerAt h u i=p := by simpa [lowerChoice,z,dec] using eq
    have nz : 0 < i.val := by
      grind
    have ht : (i:ℕ)<2*h := by omega
    refine ⟨shiftPivot B ht,rfl,(shiftPivot_one _ _).trans ((label_lower ih).trans ei),?_⟩
    rw [shiftPivot_zero,shiftPivot_one]
    change boundaryLabel h u (prevIndex _ i) < boundaryLabel h u i
    have sub : (i:ℕ)-1<h := by omega
    rw [prevIndex,if_neg (by omega : (i:ℕ)≠0),label_lower sub,label_lower ih]
    exact lower_lt (show (⟨i.val-1,sub⟩ : Fin h) < i from (by change i.val-1 < i.val; omega))
  | true =>
    have ei : lowerAt h u i=2*h-1-p := by simpa [lowerChoice,z,dec] using eq
    let t := h-1-i.val
    have th : t<2*h := by dsimp [t]; omega
    have index : 2*h-1-t=i.val+h := by dsimp [t]; omega
    have pivot : B.reversed.rank t=p := by
      change boundaryLabel h u (2*h-1-t)=p
      rw [index,label_upper ih,ei]; omega
    refine ⟨shiftPivot B.reversed th,rfl,(shiftPivot_one _ _).trans pivot,?_⟩
    rw [shiftPivot_zero,shiftPivot_one,pivot]
    change boundaryLabel h u (2*h-1-prevIndex (2*h) t)<p
    by_cases tz : t=0
    · rw [prevIndex,if_pos tz,Nat.sub_self,label_lower (by omega : 0<h),zero]
      exact hp
    · have succ : i.val+1<h := by dsimp [t] at tz; omega
      have next : 2*h-1-prevIndex (2*h) t=(i.val+1)+h := by
        rw [prevIndex,if_neg tz]; dsimp [t]; omega
      rw [next,label_upper succ]
      have lt := lower_lt (u:=u) (show i < (⟨i.val+1,succ⟩ : Fin h) from Nat.lt_succ_self _)
      omega
theorem reading_arcs {n} (ω : List (Fin n)) : OppositeArcs (n+1) (upper ω) := by
  have size : 2*(n+1)-1=2*n+1 := by omega
  refine ⟨by simp [upper],by simp [size,upper],?_⟩
  intro x lo hi
  rw [size] at hi ⊢
  exact upper_opposite ω ⟨lo,hi⟩
end Polygon

namespace Polygon
theorem pull_boundary_iff {h} (hh : 0<h) (P : RankedPolygon h) {e} (v : Valid (2*h-1) e) :
    Boundary (2*h-1) (fun _=>false) e ↔ Boundary (2*h-1) P.upper (imageChord P.rank e) := by
  constructor
  · intro g
    refine ⟨image_valid_rank hh P v,?_⟩
    intro f vf crosses
    have inv := image_valid_unrank hh P vf
    apply g.2 _ inv
    apply (rank_chord_cross hh P v inv).mpr
    rwa [rank_unrank_chord hh P vf]
  · intro g
    exact ⟨v,fun f vf hc => g.2 _ (image_valid_rank hh P vf) ((rank_chord_cross hh P v vf).mp hc)⟩
theorem rank_away {h} (hh : 3≤h) (P : RankedPolygon h) {x} (xh : x<2*h) (a : avoidsSplits h x) :
    Away (2*h-1) (P.rank 0) (P.rank 1) (P.rank x) := by
  have h0 := P.antipodal 0 (by omega)
  have h1 := P.antipodal 1 (by omega)
  simp only [Nat.zero_add] at h0
  rw [Nat.add_comm 1 h] at h1
  rw [Away,←h0,←h1]
  exact ⟨fun eq => a.1 (P.inj _ _ xh (by omega) eq),fun eq => a.2.1 (P.inj _ _ xh (by omega) eq),
    fun eq => a.2.2.1 (P.inj _ _ xh (by omega) eq),fun eq => a.2.2.2 (P.inj _ _ xh (by omega) eq)⟩
theorem pull_only_split {h} (hh : 3≤h) (P : RankedPolygon h) (T : Triangulation (2*h-1) P.upper)
    (stand : ∀ e∈T.edges, Away (2*h-1) (P.rank 0) (P.rank 1) e.1 →
      Away (2*h-1) (P.rank 0) (P.rank 1) e.2 → Boundary (2*h-1) P.upper e) :
    onlySplitSpokes (pullTri (by omega) P T) := by
  rintro a b ⟨v,edge⟩ f g
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤2*h-1 at bh
  have fa := rank_away hh P (by omega) f
  have fb := rank_away hh P (by omega) g
  apply (pull_boundary_iff (by omega) P v).mpr
  apply stand _ edge
  · change Away _ _ _ (min (P.rank a) (P.rank b))
    rcases le_total (P.rank a) (P.rank b) with le|ge
    · rwa [min_eq_left le]
    · rwa [min_eq_right ge]
  · change Away _ _ _ (max (P.rank a) (P.rank b))
    rcases le_total (P.rank a) (P.rank b) with le|ge
    · rwa [max_eq_right le]
    · rwa [max_eq_left ge]
theorem projected_pull {h} (hh : 0<h) (P : RankedPolygon h) (T : Triangulation (2*h-1) P.upper) :
    projected h (pullTri hh P T) =
      {e | e.1<e.2 ∧ e∈imageChord (fun r => foldVertex h (P.unrank r)) '' T.edges} := by
  unfold projected
  rw [pull_image,Set.image_image]
  simp only [Function.comp_def,image_image]
theorem same_folded_pull {h} (hh : 3≤h) (P : RankedPolygon h) {S T : Triangulation (2*h-1) P.upper}
    (eq : imageChord (collapse (2*h-1) (P.rank 0) (P.rank 1)) '' S.edges =
      imageChord (collapse (2*h-1) (P.rank 0) (P.rank 1)) '' T.edges) :
    projected h (pullTri (by omega) P S) = projected h (pullTri (by omega) P T) := by
  let φ r := foldVertex h (P.unrank r)
  let κ := collapse (2*h-1) (P.rank 0) (P.rank 1)
  have h0 := P.antipodal 0 (by omega)
  have h1 := P.antipodal 1 (by omega)
  simp only [Nat.zero_add] at h0
  rw [Nat.add_comm 1 h] at h1
  have comp (r) : φ (κ r) = φ r := by
    grind [collapse, P.unrank_rank, foldVertex]
  have same := congrArg (fun E : Set Chord => imageChord φ '' E) eq
  change imageChord φ '' (imageChord κ '' S.edges) = imageChord φ '' (imageChord κ '' T.edges) at same
  simp only [Set.image_image,Function.comp_def,image_image,comp] at same
  rw [projected_pull,projected_pull]
  change {e : Chord | e.1<e.2 ∧ e∈imageChord φ '' S.edges} = _
  rw [same]
theorem fixed_path_core {h} (hh : 3≤h) (P : RankedPolygon h)
    (start : P.rank 0<P.rank 1) (low : P.rank 1<h)
    {S V : Triangulation (2*h-1) P.upper} (path : Relation.TransGen (Anchored (P.rank 1)) S V)
    (sp : Spanning S V) (sym : HorizontalSymmetric S) :
    ∃ j, ∃ (jl : 2≤j) (jh : j<h),
      ∀ {T}, Relation.ReflTransGen (Anchored (P.rank 1)) S T →
        Relation.ReflTransGen (Anchored (P.rank 1)) T V →
          projected h (pullTri (by omega) P T) = (fanCore j jl jh).edges := by
  have small : P.rank 1 < 2*h-1-P.rank 1 := by omega
  obtain ⟨a,ap,ba,all⟩ := spanning_fixed_pivot small path sp
  have cv : Valid (2*h-1) (0,1) := ⟨by decide,by change 1≤2*h-1;omega⟩
  have cb := (pull_boundary_iff (by omega) P cv).mp ((cyclic_boundary cv.1 cv.2).mpr (Or.inl rfl))
  change Boundary _ _ (min (P.rank 0) (P.rank 1),max (P.rank 0) (P.rank 1)) at cb
  rw [min_eq_left start.le,max_eq_right start.le] at cb
  have fixed := boundary_lower_unique (by omega : P.rank 1<2*h-1) ba cb
  subst a
  have spS := pull_only_split hh P S ((all Relation.ReflTransGen.refl path.to_reflTransGen).2)
  obtain ⟨j,⟨jl,jh,core⟩,_⟩ := unique_core_of_split_spokes hh _ (pull_symmetric (by omega) P S sym) spS
  refine ⟨j,jl,jh,?_⟩
  intro T st tv
  exact (same_folded_pull hh P (all st tv).1).symm.trans core
end Polygon

namespace Polygon
noncomputable def pushTri {h} (hh : 0<h) (P : RankedPolygon h) (T : Half (2*h-1)) :
    Triangulation (2*h-1) P.upper where
  edges := imageChord P.rank '' T.edges
  valid := by rintro _ ⟨_,he,rfl⟩; exact image_valid_rank hh _ (T.valid _ he)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩ bad
    exact T.compatible _ he _ hf ((rank_chord_cross hh P (T.valid _ he) (T.valid _ hf)).mpr bad)
  maximal := by
    intro e v ok
    have eq := rank_unrank_chord hh P v
    refine ⟨_,T.maximal _ (image_valid_unrank hh P v) ?_,eq⟩
    intro f hf crosses
    have hc := (rank_chord_cross hh P (image_valid_unrank hh P v) (T.valid _ hf)).mp crosses
    rw [eq] at hc
    exact ok _ ⟨_,hf,rfl⟩ hc
theorem pull_push {h} (hh : 0<h) (P : RankedPolygon h) (T : Half (2*h-1)) :
    pullTri hh P (pushTri hh P T) = T := by
  apply half_ext
  rw [pull_image]
  ext e
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rwa [unrank_rank_chord hh P (T.valid _ hf)]
  · intro he
    exact ⟨_,⟨_,he,rfl⟩,unrank_rank_chord hh P (T.valid _ he)⟩
theorem push_pull {h} (hh : 0<h) (P : RankedPolygon h) (T : Triangulation (2*h-1) P.upper) :
    pushTri hh P (pullTri hh P T) = T := by
  suffices eq : (pushTri hh P (pullTri hh P T)).edges=T.edges by
    generalize pushTri hh P (pullTri hh P T)=U at eq ⊢
    cases U; cases T; cases eq; rfl
  ext e
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact hf.2
  · intro he
    have v := T.valid _ he
    have eq := rank_unrank_chord hh P v
    exact ⟨_,⟨image_valid_unrank hh P v,by rwa [eq]⟩,eq⟩
noncomputable def polygonEquiv {h} (hh : 0<h) (P : RankedPolygon h) :
    Triangulation (2*h-1) P.upper ≃ Half (2*h-1) where
  toFun := pullTri hh P
  invFun := pushTri hh P
  left_inv := push_pull hh P
  right_inv := pull_push hh P
theorem rank_turn {h} (hh : 0<h) (P : RankedPolygon h) {e} (v : Valid (2*h-1) e) :
    imageChord P.rank (turnChord h e) = imageChord (fun x => 2*h-1-x) (imageChord P.rank e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤2*h-1 at bh
  change imageChord _ (orderedChord _ _) = imageChord _ (orderedChord _ _)
  rw [image_ordered,image_ordered,P.opposite (by omega : a<2*h),P.opposite (by omega : b<2*h)]
theorem push_symmetric {h} (hh : 0<h) (P : RankedPolygon h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T) :
    HorizontalSymmetric (pushTri hh P T) := by
  rintro _ ⟨e,he,rfl⟩
  exact ⟨_,hs _ he,rank_turn hh P (T.valid _ he)⟩
noncomputable def symmetricPolygonEquiv {h} (hh : 0<h) (P : RankedPolygon h) :
    {T : Triangulation (2*h-1) P.upper // HorizontalSymmetric T} ≃
      {T : Half (2*h-1) // HalfTurnInvariant T} where
  toFun T := ⟨pullTri hh P T.1,pull_symmetric hh P T.1 T.2⟩
  invFun T := ⟨pushTri hh P T.1,push_symmetric hh P T.1 T.2⟩
  left_inv T := Subtype.ext (push_pull hh P T.1)
  right_inv T := Subtype.ext (pull_push hh P T.1)
theorem state_has_index {h j} (lo : 2≤j) (hi : j<h) (T : Half (2*h-1)) (hs : HalfTurnInvariant T)
    (hp : projected h T=(fanCore j lo hi).edges) :
    ∃ t, ∃ ht : t≤h, pathLift lo hi t ht=T := by
  rcases (symmetric_fibre lo hi T).mp ⟨hs,hp⟩ with ⟨k,lk,eq⟩|⟨k,lk,eq⟩
  · obtain ⟨t,te⟩ := (indexAt_bijective lo hi).2 ⟨k,lk⟩
    obtain rfl : indexAt h j t=k := congrArg Subtype.val te
    have lt := t.isLt
    exact ⟨t,by omega,by simpa only [pathLift,dif_pos lt] using eq⟩
  · obtain ⟨t,te⟩ := (indexAt_bijective (by omega : 2≤h+1-j) (by omega : h+1-j<h)).2 ⟨k,lk⟩
    obtain rfl : indexAt h (h+1-j) t=k := congrArg Subtype.val te
    have lt := t.isLt
    refine ⟨h-t,by omega,?_⟩
    unfold pathLift
    rw [dif_neg (by omega : ¬h-t<j)]
    have tt : h-(h-(t:ℕ))=t := by omega
    simpa only [tt] using eq
theorem fixed_path_positions {h} (hh : 3≤h) (P : RankedPolygon h) (start : P.rank 0<P.rank 1) (low : P.rank 1<h)
    {S V : Triangulation (2*h-1) P.upper} (path : Relation.TransGen (Anchored (P.rank 1)) S V)
    (sp : Spanning S V) (sym : HorizontalSymmetric S) :
    ∃ j, ∃ (jl : 2≤j) (jh : j<h), ∀ {T}, HorizontalSymmetric T →
      Relation.ReflTransGen (Anchored (P.rank 1)) S T → Relation.ReflTransGen (Anchored (P.rank 1)) T V →
        ∃ t, ∃ ht : t≤h, pushTri (by omega) P (pathLift jl jh t ht)=T := by
  obtain ⟨j,jl,jh,cores⟩ := fixed_path_core hh P start low path sp sym
  refine ⟨j,jl,jh,?_⟩
  intro T hs st tv
  obtain ⟨t,ht,eq⟩ := state_has_index jl jh _ (pull_symmetric (by omega) P T hs) (cores st tv)
  exact ⟨t,ht,by rw [eq,push_pull]⟩
end Polygon

namespace Reading
open Polygon
theorem symmetric_iff_horizontal {M u} (T : Triangulation M u) : Symmetric T ↔ HorizontalSymmetric T := by
  constructor
  · rintro sym ⟨a,b⟩ e
    have v := T.valid _ e
    change a<b ∧ b≤M at v
    have ed : imageChord (fun x => M-x) (a,b) = (M-b,M-a) :=
      Prod.ext (min_eq_right (by dsimp; omega)) (max_eq_left (by dsimp; omega))
    exact ed ▸ sym a b e
  · intro sym a b e
    have v := T.valid _ e
    change a<b ∧ b≤M at v
    have ed : imageChord (fun x => M-x) (a,b) = (M-b,M-a) :=
      Prod.ext (min_eq_right (by dsimp; omega)) (max_eq_left (by dsimp; omega))
    exact ed ▸ sym (a,b) e
noncomputable def geometricCyclicEquiv {n : ℕ} (ω : List (Fin n)) :
    SignedTri ω ≃ Cyclic.CentrallySymmetric (n+1) := by
  let E := symmetricPolygonEquiv (by omega : 0<n+1) (rankedBoundary (reading_arcs ω))
  change {T : Triangulation (2*n+1) (upper ω) // Symmetric T} ≃ _
  apply Equiv.trans _ E
  change _ ≃ {T : Triangulation (2*(n+1)-1) (upper ω) // HorizontalSymmetric T}
  rw [show 2*(n+1)-1=2*n+1 by omega]
  exact Equiv.subtypeEquivRight (fun T => symmetric_iff_horizontal T)
theorem geometric_card {n : ℕ} (ω : List (Fin n)) : Nat.card (SignedTri ω) = (2*n).choose n :=
  (Nat.card_congr (geometricCyclicEquiv ω)).trans (Cyclic.central_count n)
end Reading

namespace Polygon
open Reading
abbrev PairedFace (n k : ℕ) := if k<n then OrdinaryHole (k+2) (n-k-1) (by omega) else Empty
abbrev CentralFace (n k : ℕ) := CentralHole k (n-k)
abbrev FaceKey (n : ℕ) := (j : Fin n) × (PairedFace n (j.val+1) ⊕ CentralFace n (j.val+1))
theorem paired_size {n k} (bound : k≤n) : Nat.card (PairedFace n k)=ordinaryFaces n k := by
  by_cases ok : k<n
  · simpa [PairedFace,ok,ordinaryFaces] using OrdinaryHole.count ok
  · have eq : k=n := by omega
    subst k
    simp [PairedFace,ordinaryFaces,Nat.choose_eq_zero_of_lt (show 2*n-n<n+1 by omega)]
theorem central_size_count {n k} (bound : k≤n) : Nat.card (CentralFace n k)=centralFaces n k :=
  CentralHole.count bound
theorem paired_finite (n k : ℕ) : Finite (PairedFace n k) := by
  unfold PairedFace; split
  · letI := (cyclic_gaps_series (k+2) (n-k-1)).1
    exact Finite.of_equiv _ (OrdinaryHole.equiv (p:=k+2) (m:=n-k-1) (by omega)).symm
  · infer_instance
theorem central_finite (n k : ℕ) : Finite (CentralFace n k) := by
  letI := (cyclic_gaps_series k (n-k)).1
  exact Finite.of_equiv _ (CentralHole.equiv k (n-k)).symm
def faceWeight {n : ℕ} : FaceKey n→ℕ
  | ⟨j,.inl _⟩ => if j.val=0 then 1 else 2
  | ⟨j,.inr _⟩ => (if j.val=0 then 1 else 2)*(j.val+1) + (if j.val=1 then 1 else 0)
theorem face_total {n : ℕ} (hn : 1≤n) (α : Type*) (E : FaceKey n→Type*) [∀ s, Finite (E s)]
    (split : α ≃ (Fin ((2*n).choose n) ⊕ (s : FaceKey n) × E s))
    (size : ∀ s, Nat.card (E s)=faceWeight s) :
    Nat.card α=(2*n).choose n*(2*n+1)/2+n*(2*n-2).choose n+(n-1)*(2*n-2).choose (n+1) := by
  classical
  letI : ∀ j : Fin n, Finite (PairedFace n (j.val+1)) := fun _ => paired_finite ..
  letI : ∀ j : Fin n, Finite (CentralFace n (j.val+1)) := fun _ => central_finite ..
  letI (j : Fin n) := Fintype.ofFinite (PairedFace n (j.val+1))
  letI (j : Fin n) := Fintype.ofFinite (CentralFace n (j.val+1))
  change α ≃ (Fin ((2*n).choose n) ⊕ (s : (j : Fin n) × (PairedFace n (j.val+1) ⊕ CentralFace n (j.val+1))) × E s) at split
  letI : Fintype (FaceKey n) := Sigma.instFintype
  rw [Nat.card_congr split,Nat.card_sum,Nat.card_fin,Nat.card_sigma]
  simp_rw [size]
  rw [Fintype.sum_sigma,←weighted_face_sum n hn]
  have each (j : Fin n) :
      (∑ f : PairedFace n (j.val+1) ⊕ CentralFace n (j.val+1), faceWeight ⟨j,f⟩) =
      (if j.val=0 then 1 else 2)*(ordinaryFaces n (j.val+1)+(j.val+1)*centralFaces n (j.val+1)) +
      (if j.val=1 then centralFaces n (j.val+1) else 0) := by
    rw [Fintype.sum_sum_type]
    simp only [faceWeight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,
      paired_size (show j.val+1≤n from j.isLt),central_size_count (show j.val+1≤n from j.isLt)]
    simp only [Nat.cast_id]
    split_ifs <;> ring
  simp_rw [each]
  rw [Finset.sum_add_distrib,Fin.sum_univ_eq_sum_range (fun j => (if j=0 then 1 else 2)*(ordinaryFaces n (j+1)+(j+1)*centralFaces n (j+1))) n,Fin.sum_univ_eq_sum_range (fun j => if j=1 then centralFaces n (j+1) else 0) n,Finset.sum_ite_eq']
  by_cases two : 1<n
  · simp [Finset.mem_range,two,Nat.add_assoc]
  · obtain rfl : n=1 := by omega
    simp [centralFaces]
end Polygon

namespace Polygon
open Reading
noncomputable def safePoles (h : ℕ) (E : Set Chord) : Finset ℕ := by
  classical
  exact (Finset.range h).filter (fun x => ∀ f∈E, ¬Crosses (2*h-1) (fun _=>false) (diameterAt h x) f)
theorem central_poles {p m} (X : CentralHole p m) (hp : 0<p) :
    safePoles (p+1+m) X.edges=X.hull.vertexSet := by
  classical
  ext x; unfold safePoles; rw [Finset.mem_filter,Finset.mem_range,X.exterior.choose_spec]
  constructor
  · exact fun ⟨hx,h⟩ => (X.hull.diameter_safe_iff hp X.exterior.choose hx).mp h
  · intro h
    obtain ⟨i,eq⟩ := (X.hull.mem_vertexSet x).mp h
    have bound := X.hull.bound; have hi := X.hull.upper i
    have hx : x<p+1+m := by omega
    exact ⟨hx,(X.hull.diameter_safe_iff hp X.exterior.choose hx).mpr h⟩
theorem paired_poles {p m hp} (X : OrdinaryHole p m hp) :
    safePoles (p+m) X.edges={X.diameter.val} := by
  classical
  let h := p+m
  let T : Half p := sweepTriangulation (fun _ => false) id (fun _ a _ => a) (fun _ _ _ _ _ _ a => a)
  let W := X.complete T
  have inW := X.complete_contains T
  have lim := X.diameter.isLt
  ext x
  simp only [safePoles,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
  constructor
  · rintro ⟨hx,safe⟩
    have cmp := safe _ X.diameter_mem
    change ¬Crosses (2*h-1) (fun _=>false) (x,x+h) (X.diameter.val,X.diameter.val+h) at cmp
    rw [cyclic_cross (by dsimp [h]; omega) (by dsimp [h]; omega)] at cmp
    dsimp [h] at *; omega
  · rintro rfl
    exact ⟨lim,fun e he => W.val.compatible _ (inW X.diameter_mem) _ (inW he)⟩
noncomputable def undouble (h r : ℕ) (E : Set Chord) : Set Chord :=
  {e | Valid h e ∧ Cyclic.chordMap (Cyclic.shift (2*h) r) e∈E}
theorem undouble_edges {p m hp} (X : OrdinaryHole p m hp) :
    undouble (p+m) X.diameter.val X.edges=X.exterior.choose.val := by
  ext e
  change (Valid (p+m) e ∧ _) ↔ _
  conv_lhs => rw [X.exterior.choose_spec]
  have ok := X.hull.outside_valid hp X.exterior.choose
  exact ⟨fun ⟨v,he⟩ => (liftHalfEdges_mem X.diameter ok v).mp he,
    fun he => ⟨ok e he,(liftHalfEdges_mem X.diameter ok (ok e he)).mpr he⟩⟩
noncomputable def freeVertices (h : ℕ) (E : Set Chord) : Finset ℕ := by
  classical
  exact (Finset.range (h+1)).filter (fun x => ∃ e, FreeChord h E e ∧ (x=e.1 ∨ x=e.2))
theorem paired_vertices {p m hp} (X : OrdinaryHole p m hp) (large : 3≤p) :
    freeVertices (p+m) (undouble (p+m) X.diameter.val X.edges)=X.hull.vertexSet := by
  ext x
  rw [undouble_edges, X.hull.vertexSet_iff_free large X.exterior.choose]
  simp only [freeVertices,Finset.mem_filter,Finset.mem_range,and_iff_right_iff_imp]
  rintro ⟨e,h,a|a⟩
  · have l := h.1.1; have b := h.1.2; omega
  · have b := h.1.2; omega
def unpair {n k} (h : k<n) : PairedFace n k ≃ OrdinaryHole (k+2) (n-k-1) (by omega) := Equiv.cast (if_pos h)
def noPair {n k} (h : ¬k<n) : PairedFace n k ≃ Empty := Equiv.cast (if_neg h)
def pairedEdges {n k} (f : PairedFace n k) : Set Chord :=
  if hk : k<n then (unpair hk f).edges else Empty.elim (noPair hk f)
def faceEdges {n : ℕ} : FaceKey n → Set Chord
  | ⟨_,.inl f⟩ => pairedEdges f
  | ⟨_,.inr f⟩ => f.edges
private theorem paired_exists {n k} (A : PairedFace n k) :
    ∃ (hk : k<n) (X : OrdinaryHole (k+2) (n-k-1) (by omega)), X.edges=pairedEdges A := by
  by_cases ok : k<n
  · exact ⟨ok,unpair ok A,by simp only [pairedEdges,dif_pos ok]⟩
  · exact Empty.elim (noPair ok A)
theorem key_poles {n} (s : FaceKey n) :
    (safePoles (n+1) (faceEdges s)).card=match s.2 with | .inl _ => 1 | .inr _ => s.1.val+2 := by
  rcases s with ⟨j,A|A⟩
  · obtain ⟨ok,X,eq⟩ := paired_exists A
    have size : j.val+1+2+(n-(j.val+1)-1)=n+1 := by omega
    change (safePoles _ (pairedEdges A)).card=1
    rw [←eq,←size,paired_poles,Finset.card_singleton]
  · have size : j.val+1+1+(n-(j.val+1))=n+1 := by have := j.isLt; omega
    change (safePoles _ A.edges).card=j.val+2
    rw [←size,central_poles A (by omega),A.hull.vertexSet_card]
theorem paired_key_rank {n k l} (A : PairedFace n k) (B : PairedFace n l) (pk : 0<k) (pl : 0<l)
    (eq : pairedEdges A=pairedEdges B) : k=l := by
  obtain ⟨ka,X,ex⟩ := paired_exists A
  obtain ⟨lb,Y,ey⟩ := paired_exists B
  have e : X.edges=Y.edges := ex.trans (eq.trans ey.symm)
  have h₁ : k+2+(n-k-1)=n+1 := by omega
  have h₂ : l+2+(n-l-1)=n+1 := by omega
  have a := paired_poles X; have b := paired_poles Y
  have dp := a.symm.trans ((congrArg₂ safePoles (h₁.trans h₂.symm) e).trans b)
  have d : X.diameter.val=Y.diameter.val := Finset.singleton_inj.mp dp
  have left := paired_vertices X (by omega)
  have right := paired_vertices Y (by omega)
  have hd := h₁.trans h₂.symm
  have core : undouble (k+2+(n-k-1)) X.diameter.val X.edges=undouble (l+2+(n-l-1)) Y.diameter.val Y.edges :=
    congrArg₂ (fun h di => undouble h di X.edges) hd d |>.trans (congrArg (undouble _ _) e)
  have same := left.symm.trans ((congrArg₂ freeVertices hd core).trans right)
  have z := congrArg Finset.card same
  rw [X.hull.vertexSet_card,Y.hull.vertexSet_card] at z; omega
theorem faceEdges_injective (n : ℕ) : Function.Injective (@faceEdges n) := by
  rintro ⟨j,A|A⟩ ⟨i,B|B⟩ eq
  · have k := paired_key_rank A B (by omega) (by omega) eq
    obtain rfl : j=i := Fin.ext (by omega)
    by_cases ok : j.val+1<n
    · have same : (unpair ok A).edges=(unpair ok B).edges := by simpa only [faceEdges,pairedEdges,dif_pos ok] using eq
      obtain rfl := (unpair ok).injective (OrdinaryHole.edges_injective (by omega) same)
      rfl
    · exact Empty.elim (noPair ok A)
  · have a := key_poles (n:=n) ⟨j,.inl A⟩; have b := key_poles (n:=n) ⟨i,.inr B⟩
    have z := a.symm.trans ((congrArg (fun E => (safePoles (n+1) E).card) eq).trans b)
    change 1=i.val+2 at z; omega
  · have a := key_poles (n:=n) ⟨j,.inr A⟩; have b := key_poles (n:=n) ⟨i,.inl B⟩
    have z := a.symm.trans ((congrArg (fun E => (safePoles (n+1) E).card) eq).trans b)
    change j.val+2=1 at z; omega
  · have a := key_poles (n:=n) ⟨j,.inr A⟩; have b := key_poles (n:=n) ⟨i,.inr B⟩
    have z := a.symm.trans ((congrArg (fun E => (safePoles (n+1) E).card) eq).trans b)
    change j.val+2=i.val+2 at z
    obtain rfl : j=i := Fin.ext (by omega)
    obtain rfl := CentralHole.edges_injective (by omega) eq
    rfl
end Polygon

namespace Polygon
def Removed {M u} (T U : Triangulation M u) (e : Chord) := e∈T.edges ∧ e∉U.edges
theorem flip_removes_one {M u} {q : Quad M} {T U : Triangulation M u}
    (f : Flip q T U) {e g} (x : Removed T U e) (y : Removed T U g) : e=g := by
  have opts {h} (hv : Removed T U h) : h=(q.a,q.r u) ∨ h=(q.i,q.s u) := by
    by_contra! no
    exact hv.2 ((f.outside h no.1 no.2).mp hv.1)
  rcases opts x with rfl|rfl <;> rcases opts y with rfl|rfl <;>
    first | rfl | rcases f.exchange with z|z <;> exfalso <;> first | exact x.2 z.2 | exact y.2 z.2
def AtMostTwo {α : Type} (s : α→Prop) := ∀ x y z, s x → s y → s z → x=y ∨ x=z ∨ y=z
theorem two_flip_removals {M u} {q r : Quad M} {T W U : Triangulation M u}
    (f : Flip q T W) (g : Flip r W U) : AtMostTwo (Removed T U) := by
  intro x y z hx hy hz
  by_cases xw : x∈W.edges <;> by_cases yw : y∈W.edges <;> by_cases zw : z∈W.edges
  all_goals first
    | exact Or.inl (flip_removes_one g ⟨xw,hx.2⟩ ⟨yw,hy.2⟩)
    | exact Or.inr (Or.inl (flip_removes_one g ⟨xw,hx.2⟩ ⟨zw,hz.2⟩))
    | exact Or.inr (Or.inr (flip_removes_one g ⟨yw,hy.2⟩ ⟨zw,hz.2⟩))
    | exact Or.inl (flip_removes_one f ⟨hx.1,xw⟩ ⟨hy.1,yw⟩)
    | exact Or.inr (Or.inl (flip_removes_one f ⟨hx.1,xw⟩ ⟨hz.1,zw⟩))
    | exact Or.inr (Or.inr (flip_removes_one f ⟨hy.1,yw⟩ ⟨hz.1,zw⟩))
theorem orbit_changes_two {M u} {q : Quad M} {T U : Triangulation M u} (o : OrbitFlip q T U) :
    AtMostTwo (Removed T U) ∧ AtMostTwo (Removed U T) := by
  cases o with
  | single f => exact ⟨fun _ _ _ x y _ => Or.inl (flip_removes_one f x y),
        fun _ _ _ x y _ => Or.inl (flip_removes_one f.symm x y)⟩
  | paired f g => exact ⟨two_flip_removals f g,two_flip_removals g.symm f.symm⟩
theorem fixed_turn_diameter {h a b} (hh : 0<h) (ab : a<b) (bh : b<2*h)
    (fixed : turnChord h (a,b)=(a,b)) : a<h ∧ b=a+h := by
  dsimp [turnChord,imageChord,halfTurn] at fixed
  split_ifs at fixed <;> simp only [Prod.mk.injEq] at fixed <;> omega
theorem little_delta_orbit {h} (hh : 0<h) {T U : Half (2*h-1)} (st : HalfTurnInvariant T) (su : HalfTurnInvariant U)
    (non : T≠U) (atMost : AtMostTwo (Lose T U)) : OneOrbit T U := by
  classical
  have ex : ∃ e, Lose T U e := by
    by_contra! none
    apply non
    apply half_ext
    have sub : T.edges⊆U.edges := by
      intro e he
      by_contra absent
      exact none e ⟨he,absent⟩
    exact Set.Subset.antisymm sub (fun e he => T.maximal _ (U.valid _ he) (fun f hf => U.compatible _ he _ (sub hf)))
  obtain ⟨e,he⟩ := ex
  by_cases has : ∃ e, Lose T U e ∧ e≠turnChord h e
  · obtain ⟨f,hf,ne⟩ := has
    have other := lose_antipode hh st su hf
    refine ⟨f,hf,?_⟩
    intro g hg
    rcases atMost f (turnChord h f) g hf other hg with bad|eq|eq
    · exact (ne bad).elim
    · exact Or.inl eq.symm
    · exact Or.inr eq.symm
  · push_neg at has
    obtain ⟨a,b⟩ := e
    have va := T.valid _ he.1
    have bh := va.2; change b≤2*h-1 at bh
    have fa := fixed_turn_diameter hh va.1 (by omega) (has (a,b) he).symm
    refine ⟨(a,b),he,?_⟩
    rintro ⟨x,y⟩ hg
    have vx := T.valid _ hg.1
    have yh := vx.2; change y≤2*h-1 at yh
    have fx := fixed_turn_diameter hh vx.1 (by omega) (has (x,y) hg).symm
    have bad := T.compatible _ he.1 _ hg.1
    rw [cyclic_cross va.1 vx.1] at bad
    exact Or.inl (by ext <;> dsimp <;> omega)
theorem pull_removed {h} (hh : 0<h) (P : RankedPolygon h) {S T : Triangulation (2*h-1) P.upper} {e}
    (loss : Lose (pullTri hh P S) (pullTri hh P T) e) : Removed S T (imageChord P.rank e) :=
  ⟨loss.1.2,fun he => loss.2 ⟨loss.1.1,he⟩⟩
theorem pull_atMostTwo {h} (hh : 0<h) (P : RankedPolygon h) {S T : Triangulation (2*h-1) P.upper}
    (small : AtMostTwo (Removed S T)) : AtMostTwo (Lose (pullTri hh P S) (pullTri hh P T)) := by
  intro e f g he hf hg
  have unique {a b} (ha : Lose (pullTri hh P S) (pullTri hh P T) a)
      (hb : Lose (pullTri hh P S) (pullTri hh P T) b) (eq : imageChord P.rank a = imageChord P.rank b) : a=b := by
    have z := congrArg (imageChord P.unrank) eq
    rwa [unrank_rank_chord hh P ha.1.1,unrank_rank_chord hh P hb.1.1] at z
  rcases small _ _ _ (pull_removed hh P he) (pull_removed hh P hf) (pull_removed hh P hg) with z|z|z
  · exact Or.inl (unique he hf z)
  · exact Or.inr (Or.inl (unique he hg z))
  · exact Or.inr (Or.inr (unique hf hg z))
theorem pull_actual_orbit {h} (hh : 0<h) (P : RankedPolygon h) {q : Quad (2*h-1)}
    {S T : Triangulation (2*h-1) P.upper} (f : OrbitFlip q S T) (ne : S≠T)
    (ss : HorizontalSymmetric S) (st : HorizontalSymmetric T) :
    OrbitAdjacent (pullTri hh P S) (pullTri hh P T) := by
  have sv := pull_symmetric hh P S ss
  have tv := pull_symmetric hh P T st
  have n : pullTri hh P S≠pullTri hh P T := fun eq => ne ((polygonEquiv hh P).injective eq)
  have b := orbit_changes_two f
  exact ⟨little_delta_orbit hh sv tv n (pull_atMostTwo hh P b.1),
    little_delta_orbit hh tv sv n.symm (pull_atMostTwo hh P b.2)⟩
theorem actual_step_admissible {h j z} (lo : 2≤j) (hi : j<h) (zh : z<h) (P : RankedPolygon h)
    (start : P.rank 0<P.rank 1) (small : P.rank 1<h)
    (f : Anchored (P.rank 1) (pushTri (by omega) P (pathLift lo hi z (by omega)))
      (pushTri (by omega) P (pathLift lo hi (z+1) (by omega))) ∨
      Anchored (P.rank 1) (pushTri (by omega) P (pathLift lo hi (z+1) (by omega)))
      (pushTri (by omega) P (pathLift lo hi z (by omega)))) :
    P.rank 1<P.rank (otherEnds h j z).1 ∧ P.rank 1<P.rank (otherEnds h j z).2 := by
  have pre := path_exchanges lo hi zh
  let S := pathLift lo hi z (by omega)
  let T := pathLift lo hi (z+1) (by omega)
  have frozen (e : Chord) (le : e.2≤P.rank 1) :
      e∈(pushTri (by omega) P S).edges ↔ e∈(pushTri (by omega) P T).edges := by
    rcases f with ⟨q,qi,o⟩|⟨q,qi,o⟩
    · exact o.preserve (by omega) (by omega)
    · exact (o.preserve (by omega) (by omega)).symm
  have transport {X Y : Half (2*h-1)} {e} (hy : Lose X Y e) :
      Removed (pushTri (by omega) P X) (pushTri (by omega) P Y) (imageChord P.rank e) := by
    refine ⟨⟨_,hy.1,rfl⟩,?_⟩
    intro mem
    have now : e∈(pullTri (by omega) P (pushTri (by omega) P Y)).edges := ⟨X.valid _ hy.1,mem⟩
    rw [pull_push] at now
    exact hy.2 now
  have a := transport pre.1; have b := transport pre.2
  constructor
  · by_contra! bad
    have sm : (imageChord P.rank (0,(otherEnds h j z).1)).2≤P.rank 1 := max_le start.le bad
    exact a.2 ((frozen _ sm).mp a.1)
  · by_contra! bad
    have sm : (imageChord P.rank (1,(otherEnds h j z).2)).2≤P.rank 1 := max_le le_rfl bad
    exact b.2 ((frozen _ sm).mpr b.1)
end Polygon

namespace Reading
open Polygon TypeB
def ClockLE {M} (v w : Clock M) :=
  ∀ a b, Inside M a → Inside M b → a < b → v.time b < v.time a → w.time b < w.time a
theorem Exchange.ascends {M v w a b} (e : @Exchange M v w a b) (ab : a < b) : ClockLE v w := by
  intro x y hx hy xy f
  by_contra bad
  obtain ⟨rfl,rfl⟩ := e.lost _ _ hy hx f bad
  omega
theorem chord_convex {M} {v w z : Clock M} (u : ℕ → Bool) (h : ClockLE v w) (h' : ClockLE w z) :
    (v.tri u).edges ∩ (z.tri u).edges ⊆ (w.tri u).edges := by
  rintro ⟨a,b⟩ ⟨ev,ez⟩
  have ab : a < b := ((v.tri u).valid _ ev).1
  have bm : b≤M := ((v.tri u).valid _ ev).2
  have prec (v : Clock M) := sweepEdges_iff_precedence (u:=u) v.positive v.inj ab bm
  apply (prec w).mpr
  intro p q hp hq
  have vp := (prec v).mp ev p q hp hq
  have zp := (prec z).mp ez p q hp hq
  have pi : Inside M p := by unfold starts at hp; unfold Inside; omega
  have qi : Inside M q := by unfold stops at hq; unfold Inside; omega
  rcases lt_trichotomy p q with pq|rfl|qp
  · by_contra! no
    have ne := w.inj p q pi.1 pi.2 qi.1 qi.2
    have wq : w.time q < w.time p := lt_of_le_of_ne no (fun t => pq.ne (ne t.symm))
    exact zp.not_gt (h' _ _ pi qi pq wq)
  · exact False.elim (vp.ne rfl)
  · exact h _ _ qi pi qp vp
private theorem active_swap {M k t x} (v : Clock M) (u : ℕ → Bool) (hk : 0 < k) (diff : t≠k) :
    active M u (v.swap k hk).time t x ↔ active M u v.time t x := by
  have b : swapTick k (v.time x) ≤ t ↔ v.time x ≤ t := by unfold swapTick; split_ifs <;> omega
  simp only [active,Clock.swap,b]
theorem no_temporary {M k l} (v : Clock M) (u : ℕ → Bool) (hk : 0 < k) (hl : 0 < l) (ne : k≠l) :
    let w := v.swap k hk
    (w.tri u).edges ⊆ (v.tri u).edges ∪ ((w.swap l hl).tri u).edges := by
  dsimp only
  rintro ⟨a,b⟩ ⟨valid,t,ha,hb,mid⟩
  by_cases atK : t=k
  · have far : t≠l := by omega
    have pass := fun x => active_swap (x:=x) (v.swap k hk) u hl far
    exact Or.inr ⟨valid,t,(pass a).mpr ha,(pass b).mpr hb,fun x ax xb h => mid x ax xb ((pass x).mp h)⟩
  · have pass := fun x => active_swap (x:=x) v u hk atK
    exact Or.inl ⟨valid,t,(pass a).mp ha,(pass b).mp hb,fun x ax xb h => mid x ax xb ((pass x).mpr h)⟩
def mirror (M : ℕ) (e : Chord) : Chord := (M-e.2,M-e.1)
theorem mirror_back {M} {e : Chord} (he : Valid M e) : mirror M (mirror M e) = e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bm⟩ := he
  change a < b at ab
  change b≤M at bm
  apply Prod.ext <;> dsimp [mirror] <;> omega
theorem mirror_valid {M} {e : Chord} (he : Valid M e) : Valid M (mirror M e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bm⟩ := he
  change a < b at ab
  change b≤M at bm
  constructor <;> dsimp [mirror] <;> omega
theorem symm_mem {M u} {T : Triangulation M u} (sym : Symmetric T) {e : Chord}
    (h : Valid M e) : mirror M e ∈ T.edges ↔ e ∈ T.edges := by
  constructor
  · intro he
    have back := sym _ _ he
    change mirror M (mirror M e) ∈ T.edges at back
    rwa [mirror_back h] at back
  · exact sym _ _
def Anti (M : ℕ) (u : ℕ → Bool) := ∀ i, 0 < i → i < M → u (M-i) = !(u i)
theorem fixed_unique {M u} {T : Triangulation M u} (anti : Anti M u)
    {e f : Chord} (he : e ∈ T.edges) (hf : f ∈ T.edges)
    (me : mirror M e=e) (mf : mirror M f=f) : e=f := by
  obtain ⟨a,b⟩ := e
  obtain ⟨c,d⟩ := f
  have inv {a b c d} (he : (a,b) ∈ T.edges) (hf : (c,d) ∈ T.edges)
      (mb : M-a=b) (md : M-c=d) (ac : a < c) : False := by
    obtain ⟨cd,dm⟩ := T.valid _ hf
    obtain ⟨ab,bm⟩ := T.valid _ he
    change c < d at cd
    change b≤M at bm
    let q : Quad M := ⟨a,c,d,b,ac,cd,by omega,bm⟩
    have nc : u c ≠ u d := by
      have := anti c (by omega) (by omega)
      rw [md] at this
      cases hc : u c <;> simp [hc] at this ⊢ <;> simp_all
    exact T.compatible _ he _ hf ((quadrilateral_crossings u q).2.2.mpr nc)
  obtain ⟨_,b'⟩ := Prod.mk.inj me
  obtain ⟨_,d'⟩ := Prod.mk.inj mf
  rcases lt_trichotomy a c with h|rfl|h
  · exact (inv he hf b' d' h).elim
  · exact Prod.ext rfl (b'.symm.trans d')
  · exact (inv hf he d' b' h).elim
structure Change {M u} (S T : Triangulation M u) (old new_ : Chord) : Prop where
  old_s : old ∈ S.edges
  old_t : old ∉ T.edges
  new_s : new_ ∉ S.edges
  new_t : new_ ∈ T.edges
  rest : ∀ e, e≠old → e≠new_ → (e ∈ S.edges ↔ e ∈ T.edges)
def Labels {M} (u : ℕ → Bool) (q : Quad M) (old new_ : Chord) :=
  (old=(q.a,q.r u) ∧ new_=(q.i,q.s u)) ∨ (old=(q.i,q.s u) ∧ new_=(q.a,q.r u))
theorem flip_changes {M u} {q : Quad M} {S T : Triangulation M u} (f : Flip q S T) :
    ∃ o g, Change S T o g ∧ Labels u q o g := by
  have no (V : Triangulation M u) (he : (q.a,q.r u) ∈ V.edges) (hf : (q.i,q.s u) ∈ V.edges) :=
    V.compatible _ he _ hf (q.cross u)
  rcases f.exchange with ⟨h,g⟩|⟨h,g⟩
  · exact ⟨_,_,⟨h,fun v => no _ v g,no _ h,g,f.outside⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨_,_,⟨h,no _ g,fun v => no _ v h,g,fun e b a => f.outside e a b⟩,Or.inr ⟨rfl,rfl⟩⟩
theorem change_flip {M u} {q : Quad M} {S T : Triangulation M u} {o g}
    (h : Change S T o g) (tags : Labels u q o g) : Flip q S T := by
  rcases tags with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Or.inl ⟨h.old_s,h.new_t⟩,h.rest⟩
  · exact ⟨Or.inr ⟨h.old_s,h.new_t⟩,fun e a b => h.rest e b a⟩
private theorem labels_mirror {M u} (anti : Anti M u) {q : Quad M} {a b}
    (p : Labels u q a b) : Labels u q.opposite (mirror M a) (mirror M b) := by
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have hi := anti q.i (by omega) (by omega)
  have hj := anti q.j (by omega) (by omega)
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases ei : u q.i <;> cases ej : u q.j <;> simp [Labels,mirror,Quad.opposite,Quad.r,Quad.s,hi,hj,ei,ej]
theorem changed_only {M u} {S T : Triangulation M u} {a b} (f : Change S T a b) {e}
    (old : e∈S.edges) (gone : e∉T.edges) : e=a := by
  by_contra ne
  exact gone ((f.rest e ne (fun h => f.new_s (h ▸ old))).mp old)
theorem gained_only {M u} {S T : Triangulation M u} {a b} (f : Change S T a b) {e}
    (absent : e∉S.edges) (now : e∈T.edges) : e=b := by
  by_contra ne
  exact absent ((f.rest e (fun h => f.old_t (h ▸ now)) ne).mpr now)
private theorem two_orbit {M u} {S T : Triangulation M u} (ss : Symmetric S) (st : Symmetric T) (anti : Anti M u)
    {a b : Chord} (as_ : a∈S.edges) (bs : b∈S.edges) (at_ : a∉T.edges) (bt : b∉T.edges) (ne : a≠b)
    (only : ∀ e, e∈S.edges → e∉T.edges → e=a ∨ e=b) : mirror M a=b := by
  have perm {e : Chord} (es : e∈S.edges) (et : e∉T.edges) : mirror M e=a ∨ mirror M e=b := by
    have v := S.valid _ es
    exact only _ ((symm_mem ss v).mpr es) ((symm_mem st v).not.mpr et)
  rcases perm as_ at_ with aFixed|right
  · rcases perm bs bt with bad|bFixed
    · have v := congrArg (mirror M) bad
      rw [mirror_back (S.valid _ bs),aFixed] at v
      exact (ne v.symm).elim
    · exact (ne (fixed_unique anti as_ bs aFixed bFixed)).elim
  · exact right
theorem pair_independent_flips {M u} (anti : Anti M u) {S W T : Triangulation M u}
    (symS : Symmetric S) (symT : Symmetric T) (pers : S.edges ∩ T.edges ⊆ W.edges)
    (nt : W.edges ⊆ S.edges ∪ T.edges) {q r : Quad M} (first : Flip q S W) (second : Flip r W T) :
    Flip q.opposite W T := by
  obtain ⟨a,b,f,labels⟩ := flip_changes first
  obtain ⟨c,d,g,_⟩ := flip_changes second
  have sa : a∉T.edges := fun h => f.old_t (pers ⟨f.old_s,h⟩)
  have sb : b∈T.edges := (nt f.new_t).resolve_left f.new_s
  have sc : c∈S.edges := (nt g.old_s).resolve_right g.old_t
  have sd : d∉S.edges := fun h => g.new_s (pers ⟨h,g.new_t⟩)
  have lost := two_orbit symS symT anti f.old_s sc sa g.old_t
    (fun eq => f.old_t (eq ▸ g.old_s)) (fun e es et => by
      by_cases mid : e∈W.edges
      · exact Or.inr (changed_only g mid et)
      · exact Or.inl (changed_only f es mid))
  have gain := two_orbit symT symS anti sb g.new_t f.new_s sd
    (fun eq => g.new_s (eq ▸ f.new_t)) (fun e et es => by
      by_cases mid : e∈W.edges
      · exact Or.inl (gained_only f es mid)
      · exact Or.inr (gained_only g mid et))
  apply change_flip g
  simpa [lost,gain] using labels_mirror anti labels
end Reading

namespace Reading
open Polygon TypeB
def OrbitRise {M u} (S T : Triangulation M u) : Prop :=
  Symmetric S ∧ Symmetric T ∧
    (UpFlip S T ∨ ∃ (q : Quad M) (W : Triangulation M u), Flip q S W ∧ Flip q.opposite W T ∧
      UpFlip S W ∧ UpFlip W T)
private theorem orbit_single {M u} {S T : Triangulation M u} (hs : Symmetric S) (ht : Symmetric T)
    (up : UpFlip S T) : OrbitRise S T := ⟨hs,ht,Or.inl up⟩
theorem orbit_to_path {M u} {S T : Triangulation M u} (step : OrbitRise S T) :
    Relation.ReflTransGen UpFlip S T := by
  rcases step.2.2 with one|⟨q,W,_,_,first,second⟩
  · exact .single one
  · exact (Relation.ReflTransGen.single first).tail second
theorem signed_simple_orbit {n : ℕ} (g : Grp n) (i : Fin n) (ω : List (Fin n))
    (asc : (csB n).length (g*(csB n).simple i) = (csB n).length g + 1) :
    (signedClock g).tri (upper ω) = (signedClock (g*(csB n).simple i)).tri (upper ω) ∨
    OrbitRise ((signedClock g).tri (upper ω)) ((signedClock (g*(csB n).simple i)).tri (upper ω)) := by
  let v := signedClock g
  let a := rankPerm n g (loRank i)
  let b := rankPerm n g (hiRank i)
  let k := i.val+1
  let l := 2*n-1-i.val
  have hi := i.isLt
  have lo : a.val < b.val := pos_before_simple asc
  have int (x : Rnk n) : Inside (2*n+1) (x.val+1) := ⟨by omega,by have := x.isLt; omega⟩
  have ta : v.time (a.val+1) = k := clkValue g (loRank i)
  have tb : v.time (b.val+1) = k+1 := clkValue g (hiRank i)
  have ex := exchange_swap v (int a) (int b) (show v.time (a.val+1)+1=v.time (b.val+1) by omega)
  let mid := v.swap k (by dsimp [k]; omega)
  have ex' : Exchange v mid (a.val+1) (b.val+1) := by simpa only [ta] using ex
  have f := adjacent_swap_up (u:=upper ω) (by omega : a.val+1 < b.val+1) ex'
  have symmetry (w : Grp n) : Symmetric ((signedClock w).tri (upper ω)) :=
    fun _ _ => eta_centrally_symmetric ω (signedRepresentation n w)
  have symEnd := symmetry (g*(csB n).simple i)
  rw [clock_simple] at symEnd ⊢
  by_cases cent : k=l
  · rw [if_pos cent] at symEnd ⊢
    exact f.imp_right (orbit_single (symmetry g) symEnd)
  · rw [if_neg cent] at symEnd ⊢
    let c := oppositeRank b
    let d := oppositeRank a
    have cl : c.val < d.val := (oppositeRank_lt b a).mpr lo
    have ct : v.time (c.val+1) = l := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (hiRank i))).val+1) = l
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,hiRank]; omega
    have dt : v.time (d.val+1) = l+1 := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (loRank i))).val+1) = l+1
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,loRank]
    have kl : k+1<l := by dsimp [k,l] at *; omega
    have cm : mid.time (c.val+1) = l := by change swapTick k _ = l; rw [ct]; unfold swapTick; split_ifs <;> omega
    have dm : mid.time (d.val+1) = l+1 := by change swapTick k _ = l+1; rw [dt]; unfold swapTick; split_ifs <;> omega
    have e := exchange_swap mid (int c) (int d) (show mid.time (c.val+1)+1=mid.time (d.val+1) by omega)
    have endex : Exchange mid (mid.swap l (by omega)) (c.val+1) (d.val+1) := by simpa only [cm] using e
    have second := adjacent_swap_up (u:=upper ω) (by omega : c.val+1 < d.val+1) endex
    rcases f with same|f
    · rw [same]
      exact second.imp_right (orbit_single (same ▸ symmetry g) symEnd)
    rcases second with same|gmove
    · rw [←same]
      exact Or.inr (orbit_single (symmetry g) (same ▸ symEnd) f)
    right
    have persist := chord_convex (upper ω) (ex'.ascends (by omega)) (endex.ascends (by omega))
    have cover := no_temporary v (upper ω) (by dsimp [k]; omega : 0 < k)
      (by dsimp [l]; omega : 0 < l) (by omega : k≠l)
    obtain ⟨q,flip₁,_⟩ := f
    obtain ⟨r,flip₂,_⟩ := gmove
    have secondQ := pair_independent_flips (fun x a b => upper_opposite ω ⟨a,b⟩)
      (symmetry g) symEnd persist cover flip₁ flip₂
    exact ⟨symmetry g,symEnd,Or.inr ⟨q,_,flip₁,secondQ,⟨q,flip₁,by assumption⟩,⟨r,flip₂,by assumption⟩⟩⟩
theorem weak_orbit_path {n : ℕ} (g h : Grp n) (ω : List (Fin n)) (gh : weak (csB n) g h) :
    Relation.ReflTransGen OrbitRise ((signedClock g).tri (upper ω)) ((signedClock h).tri (upper ω)) := by
  by_cases eq : g=h
  · subst h; exact .refl
  obtain ⟨i,asc,_,tail⟩ := first_simple_step (csB n) gh eq
  have rest := weak_orbit_path _ h ω tail
  rcases signed_simple_orbit g i ω asc with same|step
  · exact same ▸ rest
  · exact (Relation.ReflTransGen.single step).trans rest
termination_by (csB n).length h - (csB n).length g
decreasing_by unfold weak at tail; omega
theorem registered_weak_iff_orbit_path {n : ℕ} (ω : List (Fin n)) (hf : fullWord ω)
    {v w : Grp n} (hv : Coxeter.sortable ω v) (hw : Coxeter.sortable ω w) :
    weak (csB n) v w ↔ Relation.ReflTransGen OrbitRise
      (eta ω (signedRepresentation n v)) (eta ω (signedRepresentation n w)) := by
  constructor
  · exact weak_orbit_path v w ω
  · intro path
    apply (registered_weak_iff_up_path ω hf hv hw).mpr
    have lift {a b : Triangulation (2*n+1) (upper ω)} (p : Relation.ReflTransGen OrbitRise a b) :
        Relation.ReflTransGen UpFlip a b := by
      induction p with
      | refl => exact .refl
      | tail _ edge ih => exact ih.trans (orbit_to_path edge)
    exact lift path
end Reading

namespace Local
open Polygon
instance {M u e f} : Decidable (Crosses M u e f) := by unfold Crosses Alternates; infer_instance
def chordList (M : ℕ) : List Chord :=
  (List.range (M+1)).flatMap fun a =>
    ((List.range (M+1)).filter (fun b => decide (a<b))).map (fun b => (a,b))
theorem mem_chordList {M : ℕ} (e : Chord) : e ∈ chordList M ↔ Valid M e := by
  obtain ⟨a,b⟩ := e
  simp [chordList,Valid]
  omega
def rim (M : ℕ) (u : ℕ → Bool) : Finset Chord :=
  (chordList M).toFinset.filter (fun e => (chordList M).all fun f => !(decide (Crosses M u e f)))
theorem mem_rim {M u} (e : Chord) : e ∈ rim M u ↔ Boundary M u e := by
  simp [rim,Boundary,mem_chordList]
def reflected (M : ℕ) (e : Chord) : Chord := (M-e.2,M-e.1)
def orbit (M : ℕ) (central : Bool) (e : Chord) : Finset Chord :=
  if central then {e,reflected M e} else {e}
def real (M : ℕ) (u : ℕ → Bool) (central : Bool) (E : Finset Chord) : Prop :=
  (∀ e∈E, e∈chordList M) ∧ (∀ e∈E, ∀ f∈E, ¬Crosses M u e f) ∧
    (∀ e∈chordList M, e∈E ∨ ∃ f∈E, Crosses M u e f) ∧
    (∀ e∈E, orbit M central e ⊆ E)
instance {M u c E} : Decidable (real M u c E) := by unfold real; infer_instance
def model {M u c E} (h : real M u c E) : Triangulation M u where
  edges := E
  valid e he := (mem_chordList e).mp (h.1 _ he)
  compatible := h.2.1
  maximal e ve safe := (h.2.2.1 _ ((mem_chordList e).mpr ve)).resolve_right fun ⟨f,hf,hc⟩ => safe _ hf hc
noncomputable def code {M u} (T : Triangulation M u) : Finset Chord := by
  classical
  exact (chordList M).toFinset.filter fun e => e∈T.edges
@[simp] theorem mem_code {M u} (T : Triangulation M u) (e : Chord) : e ∈ code T ↔ e∈T.edges := by
  classical
  simp only [code,Finset.mem_filter,List.mem_toFinset,mem_chordList]
  exact ⟨And.right,fun h => ⟨T.valid _ h,h⟩⟩
def invariant {M u} (c : Bool) (T : Triangulation M u) : Prop :=
  c = true → ∀ e∈T.edges, reflected M e ∈ T.edges
theorem code_real {M u c} (T : Triangulation M u) (h : invariant c T) : real M u c (code T) := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · simpa [mem_chordList] using T.valid
  · simpa using T.compatible
  · intro e he
    by_cases hm : e∈T.edges
    · exact Or.inl ((mem_code T e).mpr hm)
    · right
      by_contra! no
      exact hm (T.maximal _ ((mem_chordList _).mp he) (fun f hf => no f ((mem_code T _).mpr hf)))
  · intro e he f hf
    cases c <;> simp [orbit] at hf
    · exact hf ▸ he
    · rcases hf with rfl|rfl
      · exact he
      · exact (mem_code T _).mpr (h rfl e ((mem_code T _).mp he))
def extend (M : ℕ) (u : ℕ → Bool) (c : Bool) : List Chord → Finset Chord → List (Finset Chord)
  | [], A => if real M u c A then [A] else []
  | e::r, A =>
      let O := orbit M c e
      if e ∈ A then extend M u c r A else
        extend M u c r A ++
          if (∀ f∈O, ∀ g∈A, ¬Crosses M u f g) ∧ (∀ f∈O, ∀ g∈O, ¬Crosses M u f g) then
            extend M u c r (O∪A) else []
def vertices (M : ℕ) (u : ℕ → Bool) (c : Bool) : List (Finset Chord) :=
  let B := rim M u
  (extend M u c ((chordList M).filter fun e => decide (e∉B)) B).eraseDups
theorem code_injective {M u} : Function.Injective (@code M u) := by
  intro a b h
  have he : a.edges=b.edges := by ext e; simp only [←mem_code,h]
  cases a; cases b; congr
end Local

namespace Local
open Polygon
def old {M} (u : ℕ → Bool) (q : Quad M) : Chord :=
  if u q.i then (q.i,q.s u) else (q.a,q.r u)
def new {M} (u : ℕ → Bool) (q : Quad M) : Chord :=
  if u q.i then (q.a,q.r u) else (q.i,q.s u)
theorem old_cross_new {M} (u : ℕ → Bool) (q : Quad M) : Crosses M u (old u q) (new u q) := by
  unfold old new
  cases u q.i <;> simp only [Bool.false_eq_true,reduceCtorEq,if_false,if_true]
  · exact q.cross u
  · exact alternates_comm (q.cross u)
theorem old_lt_new {M} (u : ℕ → Bool) (q : Quad M) :
    slope M u (old u q).1 (old u q).2 < slope M u (new u q).1 (new u q).2 := by
  have h := oriented_quad u q
  cases hi : u q.i <;> simpa [old,new,hi] using h
def ExchangeAt {M u} (central : Bool) (q : Quad M) (T U : Triangulation M u) : Prop :=
  (∀ e, (e∈T.edges ∧ e∉U.edges) ↔ e∈orbit M central (old u q)) ∧
  (∀ e, (e∈U.edges ∧ e∉T.edges) ↔ e∈orbit M central (new u q))
theorem ordinary_iff {M u} (T U : Triangulation M u) :
    UpFlip T U ↔ ∃ q : Quad M, ExchangeAt false q T U := by
  constructor
  · rintro ⟨q,f,d⟩
    refine ⟨q,?_⟩
    have cmp := old_lt_new u q
    have h : old u q ∈T.edges ∧ new u q ∈ U.edges := by
      cases hi : u q.i <;> simp [old,new,hi] at cmp ⊢ <;> rcases d with h|h
      · exact ⟨h.1,h.2.1⟩
      · exact False.elim ((not_lt_of_gt cmp) h.2.2)
      · exact False.elim ((not_lt_of_gt cmp) h.2.2)
      · exact ⟨h.1,h.2.1⟩
    have noO : old u q ∉ U.edges := fun m => U.compatible _ m _ h.2 (old_cross_new u q)
    have noN : new u q ∉ T.edges := fun m => T.compatible _ h.1 _ m (old_cross_new u q)
    have out (e) (ho : e≠old u q) (hn : e≠new u q) : e∈T.edges ↔ e∈U.edges := by
      cases hi : u q.i <;> simp [old,new,hi] at ho hn
      · exact f.outside e ho hn
      · exact f.outside e hn ho
    simp only [ExchangeAt,orbit,Bool.false_eq_true,reduceCtorEq,if_false,Finset.mem_singleton]
    refine ⟨fun e => ⟨fun ⟨mem,nmem⟩ => ?_,fun eq => eq ▸ ⟨h.1,noO⟩⟩,
      fun e => ⟨fun ⟨mem,nmem⟩ => ?_,fun eq => eq ▸ ⟨h.2,noN⟩⟩⟩
    · by_contra ne
      exact nmem ((out _ ne (fun eq => noN (eq ▸ mem))).mp mem)
    · by_contra ne
      exact nmem ((out _ (fun eq => noO (eq ▸ mem)) ne).mpr mem)
  · rintro ⟨q,o,p⟩
    have ho := (o _).mpr (by simp [orbit] : old u q ∈ orbit M false (old u q))
    have hn := (p _).mpr (by simp [orbit] : new u q ∈ orbit M false (new u q))
    have out (e) (eo : e ≠ old u q) (en : e≠new u q) : e∈T.edges ↔ e∈U.edges := by
      grind [orbit]
    have cmp := old_lt_new u q
    cases hi : u q.i <;> simp only [old,new,hi,Bool.false_eq_true,if_false,if_true] at ho hn cmp out
    · exact ⟨q,⟨Or.inl ⟨ho.1,hn.1⟩,out⟩,Or.inl ⟨ho.1,hn.1,cmp⟩⟩
    · exact ⟨q,⟨Or.inr ⟨ho.1,hn.1⟩,fun e he hf => out e hf he⟩,Or.inr ⟨ho.1,hn.1,cmp⟩⟩
def encodedAt {M} (u : ℕ → Bool) (c : Bool) (q : Quad M) (E F : Finset Chord) : Prop :=
  E \ F = orbit M c (old u q) ∧ F \ E = orbit M c (new u q)
theorem exchange_iff_code {M u} (c : Bool) (q : Quad M) (T U : Triangulation M u) :
    ExchangeAt c q T U ↔ encodedAt u c q (code T) (code U) := by
  simp only [ExchangeAt,encodedAt,Finset.ext_iff,Finset.mem_sdiff,mem_code]
def quadList (M : ℕ) : List (Quad M) := (List.range (M+1)).flatMap fun a =>
  (List.range (M+1)).flatMap fun i => (List.range (M+1)).flatMap fun j =>
    (List.range (M+1)).filterMap fun c =>
      if h : a < i ∧ i < j ∧ j < c ∧ c ≤ M then some ⟨a,i,j,c,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ else none
@[simp] theorem mem_quadList {M} (q : Quad M) : q ∈ quadList M := by
  obtain ⟨a,i,j,c,ai,ij,jc,cm⟩ := q
  simp only [quadList,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  refine ⟨a,by omega,i,by omega,j,by omega,c,by omega,?_⟩
  simp [ai,ij,jc,cm]
def pivots {M} (c : Bool) (q : Quad M) : Finset ℕ :=
  {q.i, if c then M-q.j else M+1+q.j}
end Local

namespace Reading
open Polygon Local
theorem mono_tri_eq {M u} {S T : Triangulation M u} (h : S.edges ⊆ T.edges) : S=T := by
  have back e (he : e∈T.edges) := S.maximal e (T.valid _ he) (fun f hf => T.compatible _ he _ (h hf))
  cases S; cases T; congr 1
  exact Set.Subset.antisymm h back
private theorem position_inj {M : ℕ} {u : ℕ → Bool} {x y} (hx : x≤M) (hy : y≤M)
    (eq : position M u x = position M u y) : x=y := by
  unfold position at eq; split_ifs at eq <;> omega
private theorem triangle_barrier {a b c x y : ℕ} (h : Alternates a c x y)
    (l : ¬Alternates a b x y) (r : ¬Alternates b c x y) : b=x ∨ b=y := by
  grind [Alternates]
def sidesPresent {M u} (T : Triangulation M u) (o g : Chord) :=
  ∀ x, (x=o.1 ∨ x=o.2) → ∀ y, (y=g.1 ∨ y=g.2) → orderedChord x y∈T.edges
theorem diagonal_choice {M u} (T : Triangulation M u) {o g : Chord}
    (vo : Valid M o) (vg : Valid M g) (sides : sidesPresent T o g) : o∈T.edges ∨ g∈T.edges := by
  by_cases mem : o∈T.edges
  · exact Or.inl mem
  right
  by_contra no
  obtain ⟨e,he,cross⟩ : ∃ e∈T.edges, Crosses M u o e := by
    by_contra! none; exact mem (T.maximal _ vo none)
  have ve := T.valid _ he
  have eq : orderedChord e.1 e.2 = e := Prod.ext (min_eq_left ve.1.le) (max_eq_right ve.1.le)
  have hit (y : ℕ) (hy : y=g.1 ∨ y=g.2) : y=e.1 ∨ y=e.2 := by
    have safe (x : ℕ) (hx : x=o.1 ∨ x=o.2) : ¬Crosses M u (x,y) e := by
      intro c
      exact T.compatible _ (sides x hx y hy) _ he (eq ▸ positioned_sorted.mpr c)
    have vs : y≤M := hy.elim (fun h => h ▸ vg.1.le.trans vg.2) (fun h => h ▸ vg.2)
    have h := triangle_barrier cross (safe _ (Or.inl rfl)) (fun h => safe _ (Or.inr rfl) (alternates_swap₁ h))
    exact h.imp (position_inj vs (ve.1.le.trans ve.2)) (position_inj vs ve.2)
  have h₁ := hit _ (Or.inl rfl)
  have h₂ := hit _ (Or.inr rfl)
  have ident : g=e := Prod.ext (by have := vg.1; have := ve.1; omega) (by have := vg.1; have := ve.1; omega)
  exact no (ident ▸ he)
theorem op_labels {M u} (anti : Anti M u) (q : Quad M) :
    old u q.opposite = mirror M (old u q) ∧ new u q.opposite = mirror M (new u q) := by
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have hi := anti q.i (by omega) (by omega)
  have hj := anti q.j (by omega) (by omega)
  cases ei : u q.i <;> cases ej : u q.j <;> simp [old,new,mirror,Quad.opposite,Quad.r,Quad.s,hi,hj,ei,ej]
theorem forward_change {M u} {S T : Triangulation M u} {q : Quad M}
    (f : Flip q S T) (up : UpFlip S T) : Change S T (old u q) (new u q) := by
  obtain ⟨r,ex⟩ := (ordinary_iff _ _).mp up
  have extO (e) := ex.1 e
  have extN (e) := ex.2 e
  simp only [orbit,if_false,Bool.false_eq_true,Finset.mem_singleton] at extO extN
  obtain ⟨o,g,h,labels⟩ := flip_changes f
  have oe := (extO o).mp ⟨h.old_s,h.old_t⟩
  have ge := (extN g).mp ⟨h.new_t,h.new_s⟩
  have cmp := old_lt_new u r
  rw [←oe,←ge] at cmp
  have cq := old_lt_new u q
  rcases labels with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases hi : u q.i <;>
    simp [old,new,hi] at cq ⊢ <;> first | exact h | exact False.elim (lt_asymm cmp cq)
theorem same_orbit {M} {e d : Chord} : e∈orbit M true d ↔ e=d ∨ e=mirror M d := by
  simp [orbit,mirror,Local.reflected]
theorem orbitRise_changes {M u} (anti : Anti M u) {S T : Triangulation M u} (step : OrbitRise S T) :
    ∃ q : Quad M, (∃ W, Flip q S W) ∧ ExchangeAt true q S T := by
  obtain ⟨ss,st,step⟩ := step
  rcases step with up|⟨q,W,f₁,f₂,u₁,u₂⟩
  · obtain ⟨q,f,ori⟩ := up
    have c := forward_change f ⟨q,f,ori⟩
    have lost (e) : (e∈S.edges ∧ e∉T.edges) ↔ e=old u q :=
      ⟨fun ⟨h,k⟩ => changed_only c h k,fun eq => eq ▸ ⟨c.old_s,c.old_t⟩⟩
    have gain (e) : (e∈T.edges ∧ e∉S.edges) ↔ e=new u q :=
      ⟨fun ⟨h,k⟩ => gained_only c k h,fun eq => eq ▸ ⟨c.new_t,c.new_s⟩⟩
    have vo := S.valid _ c.old_s
    have vg := T.valid _ c.new_t
    have mo := (lost _).mp ⟨(symm_mem ss vo).mpr c.old_s,(symm_mem st vo).not.mpr c.old_t⟩
    have mg := (gain _).mp ⟨(symm_mem st vg).mpr c.new_t,(symm_mem ss vg).not.mpr c.new_s⟩
    exact ⟨q,⟨_,f⟩,fun e => by rw [same_orbit,mo,or_self]; exact lost e,
      fun e => by rw [same_orbit,mg,or_self]; exact gain e⟩
  · have f := forward_change f₁ u₁
    have g := forward_change f₂ u₂
    have label := op_labels anti q
    rw [label.1,label.2] at g
    have vo := S.valid _ f.old_s
    have vg := W.valid _ f.new_t
    have cancel : mirror M (old u q) ≠ new u q :=
      fun eq => f.new_s (eq ▸ (symm_mem ss vo).mpr f.old_s)
    have other : old u q ≠ mirror M (new u q) := by
      intro eq
      exact cancel ((congrArg (mirror M) eq).trans (mirror_back vg))
    have ao : old u q∉T.edges := by
      intro h
      exact f.old_t ((g.rest (old u q) (fun eq => f.old_t (eq.symm ▸ g.old_s)) other).mpr h)
    have bn : new u q∈T.edges :=
      (g.rest (new u q) (Ne.symm cancel) (fun eq => g.new_s (eq ▸ f.new_t))).mp f.new_t
    refine ⟨q,⟨W,f₁⟩,fun e => ?_,fun e => ?_⟩
    · rw [same_orbit]
      constructor
      · rintro ⟨a,b⟩
        by_cases ew : e∈W.edges
        · exact Or.inr (changed_only g ew b)
        · exact Or.inl (changed_only f a ew)
      · rintro (rfl|rfl)
        · exact ⟨f.old_s,ao⟩
        · exact ⟨(symm_mem ss vo).mpr f.old_s,g.old_t⟩
    · rw [same_orbit]
      constructor
      · rintro ⟨a,b⟩
        by_cases ew : e∈W.edges
        · exact Or.inl (gained_only f b ew)
        · exact Or.inr (gained_only g ew a)
      · rintro (rfl|rfl)
        · exact ⟨bn,f.new_s⟩
        · exact ⟨g.new_t,(symm_mem ss vg).not.mpr f.new_s⟩
private theorem flip_sides {M u} {S T : Triangulation M u} {q : Quad M} (f : Flip q S T) :
    sidesPresent S (old u q) (new u q) := by
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have dis (x y) (hx : x=q.a ∨ x=q.r u) (hy : y=q.i ∨ y=q.s u) :
      orderedChord x y∈S.edges := by
    have b := q.bounds u
    have diff : q.r u≠q.s u := by unfold Quad.r Quad.s; split_ifs <;> omega
    have val : Valid M (orderedChord x y) := by rw [chord_valid_iff]; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega
    apply (f.commonSide val hx hy ?_).1
    rcases le_total x y with h|h
    · exact Or.inl (Prod.ext (min_eq_left h) (max_eq_right h))
    · exact Or.inr (Prod.ext (min_eq_right h) (max_eq_left h))
  intro x hx y hy
  cases hi : u q.i <;> simp only [old,new,hi,if_true,if_false,Bool.false_eq_true] at hx hy
  · exact dis x y hx hy
  · simpa only [orderedChord,min_comm,max_comm] using dis y x hy hx
private theorem side_not_mirror {n : ℕ} {o g : Chord} (vo : Valid (2*n+1) o)
    (hc : Crosses (2*n+1) u o g) {x y} (hx : x=o.1 ∨ x=o.2) (hy : y=g.1 ∨ y=g.2) :
    orderedChord x y ≠ mirror (2*n+1) o ∧ orderedChord x y ≠ o := by
  have de : o.1≠g.1 ∧ o.1≠g.2 ∧ o.2≠g.1 ∧ o.2≠g.2 := by
    grind [Crosses, Alternates]
  have h := vo.1; have z := vo.2
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    constructor <;> intro e <;> have a := congrArg Prod.fst e <;> have b := congrArg Prod.snd e <;>
      dsimp [mirror,orderedChord] at a b <;> omega
theorem orbit_face_two {n u} {S T V : Triangulation (2*n+1) u}
    (anti : Anti (2*n+1) u) (step : OrbitRise S T) (symV : Symmetric V)
    (shared : S.edges ∩ T.edges ⊆ V.edges) : V=S ∨ V=T := by
  obtain ⟨q,⟨W,flip⟩,ex⟩ := orbitRise_changes anti step
  let o := old u q
  let g := new u q
  have lo : o∈S.edges ∧ o∉T.edges := (ex.1 o).mpr (same_orbit.mpr (Or.inl rfl))
  have ga : g∈T.edges ∧ g∉S.edges := (ex.2 g).mpr (same_orbit.mpr (Or.inl rfl))
  have vo := S.valid _ lo.1
  have vg := T.valid _ ga.1
  have cover : sidesPresent V o g := by
    intro x hx y hy
    have s := flip_sides flip x hx y hy
    apply shared ⟨s,?_⟩
    by_contra missed
    have h := same_orbit.mp ((ex.1 _).mp ⟨s,missed⟩)
    have ne := side_not_mirror vo (old_cross_new u q) hx hy
    exact h.elim ne.2 ne.1
  rcases diagonal_choice V vo vg cover with ho|hg
  · left; symm; apply mono_tri_eq
    intro e es
    by_cases et : e∈T.edges
    · exact shared ⟨es,et⟩
    · rcases same_orbit.mp ((ex.1 e).mp ⟨es,et⟩) with rfl|rfl
      · exact ho
      · exact (symm_mem symV vo).mpr ho
  · right; symm; apply mono_tri_eq
    intro e et
    by_cases es : e∈S.edges
    · exact shared ⟨es,et⟩
    · rcases same_orbit.mp ((ex.2 e).mp ⟨et,es⟩) with rfl|rfl
      · exact hg
      · exact (symm_mem symV vg).mpr hg
end Reading

namespace Reading
open Polygon Local
theorem signed_diameter {h u} (arc : OppositeArcs h u) (hh : 0<h)
    (S : Triangulation (2*h-1) u) (sym : Symmetric S) :
    ∃ d∈S.edges, mirror (2*h-1) d=d := by
  let P := rankedBoundary arc
  let C := pullTri hh P S
  have hs := pull_symmetric hh P S ((symmetric_iff_horizontal S).mp sym)
  obtain ⟨x,⟨xh,dx⟩,_⟩ := unique_diameter hh C hs
  let d := imageChord P.rank (x,x+h)
  have mem : d∈S.edges := dx.2
  refine ⟨d,mem,?_⟩
  have op := P.antipodal x xh
  have bound := P.bound x (by omega)
  change mirror _ (orderedChord (P.rank x) (P.rank (x+h))) = orderedChord (P.rank x) (P.rank (x+h))
  rw [op]
  apply Prod.ext <;> dsimp [orderedChord,mirror] <;> omega
private theorem opposite_bank {M : ℕ} {u : ℕ→Bool} (anti : Anti M u) (u0 : u 0=false) (uM : u M=false)
    {a z : ℕ} (v : a < M-a) (zM : z≤M) (b : Bool) :
    bank M u (a,M-a) (!b) (M-z) ↔ bank M u (a,M-a) b z := by
  obtain ⟨em,am⟩ : a≤M ∧ M-(M-a)=a := by omega
  by_cases zero : a=0
  · subst a
    by_cases zo : z=0
    · subst z; cases b <;> simp [bank,position,u0,uM]
    by_cases zm : z=M
    · subst z; cases b <;> simp [bank,position,u0,uM]
    have uz := anti z (by omega) (by omega)
    cases b <;> cases hz : u z <;> simp [bank,position,u0,uM,uz,hz] <;> omega
  have ua := anti a (by omega) (by omega)
  by_cases zo : z=0
  · subst z; cases b <;> cases ha : u a <;> simp [bank,position,u0,uM,ua,ha] <;> omega
  by_cases zm : z=M
  · subst z; cases b <;> cases ha : u a <;> simp [bank,position,u0,uM,ua,ha] <;> omega
  have uz := anti z (by omega) (by omega)
  cases b <;> cases ha : u a <;> cases hz : u z <;>
    simp only [bank,position,ha,hz,ua,uz,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false] <;> omega
theorem mirror_bank {M : ℕ} {u : ℕ→Bool} (anti : Anti M u) (u0 : u 0=false) (uM : u M=false)
    {d e : Chord} (vd : Valid M d) (ve : Valid M e) (fixed : mirror M d=d) (b : Bool) :
    @onBank M u d (!b) (mirror M e) ↔ @onBank M u d b e := by
  obtain ⟨a,c⟩ := d
  have eq : M-a=c := congrArg Prod.snd fixed
  subst c
  have h := vd.1
  change a<M-a at h
  change (bank M u _ (!b) (M-e.2) ∧ bank M u _ (!b) (M-e.1)) ↔ _
  rw [opposite_bank anti u0 uM h ve.2, opposite_bank anti u0 uM h (ve.1.le.trans ve.2)]
  exact and_comm
private theorem mix_halves {M u} {S T : Triangulation M u} {d} (ds : d∈S.edges) (dt : d∈T.edges) (b : Bool) :
    ∃ W : Triangulation M u, d∈W.edges ∧
      (∀ e, @onBank M u d b e → (e∈W.edges ↔ e∈T.edges)) ∧
      (∀ e, @onBank M u d (!b) e → (e∈W.edges ↔ e∈S.edges)) := by
  let D := S.valid _ ds
  have aux (X Y : Triangulation M u) (dx : d∈X.edges) (dy : d∈Y.edges) :
      ∃ W : Triangulation M u, d∈W.edges ∧
        (∀ e, @onBank M u d true e → (e∈W.edges ↔ e∈X.edges)) ∧
        (∀ e, @onBank M u d false e → (e∈W.edges ↔ e∈Y.edges)) := by
    let A := restrictCell d true X dx
    let B := restrictCell d false Y dy
    refine ⟨joinCells D A B,Or.inl (cell_cut D true A),?_,?_⟩
    · intro e h
      exact (mem_join_true D h).trans (and_iff_left h)
    · intro e h
      exact (mem_join_false D h).trans (and_iff_left h)
  cases b
  · obtain ⟨w,dw,s,t⟩ := aux S T ds dt
    exact ⟨w,dw,t,s⟩
  · exact aux T S dt ds
private theorem change_up {M u} {S T : Triangulation M u} {q : Quad M}
    (ch : Change S T (old u q) (new u q)) : Flip q S T ∧ UpFlip S T := by
  have lab : Labels u q (old u q) (new u q) := by cases h : u q.i <;> simp [Labels,old,new,h]
  exact ⟨change_flip ch lab,(upFlip_iff_edgeStep _ _).mpr ⟨q,ch.old_s,ch.new_t,ch.rest⟩⟩
def NamedRise {M u} (q : Quad M) (S T : Triangulation M u) : Prop :=
  (Flip q S T ∧ UpFlip S T) ∨
  ∃ W, Flip q S W ∧ Flip q.opposite W T ∧ UpFlip S W ∧ UpFlip W T
theorem exchange_named {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {S T : Triangulation (2*h-1) u} (hs : Symmetric S) (ht : Symmetric T) {q}
    (ex : ExchangeAt true q S T) : NamedRise q S T := by
  let M := 2*h-1
  let o := old u q
  let g := new u q
  have anti : Anti M u := arc.opposite
  have lost (e) : (e∈S.edges ∧ e∉T.edges) ↔ e=o ∨ e=mirror M o := (ex.1 e).trans same_orbit
  have gain (e) : (e∈T.edges ∧ e∉S.edges) ↔ e=g ∨ e=mirror M g := (ex.2 e).trans same_orbit
  have os := (lost o).mpr (Or.inl rfl)
  have gt := (gain g).mpr (Or.inl rfl)
  have mo := (lost _).mpr (Or.inr rfl)
  have mg := (gain _).mpr (Or.inr rfl)
  have vo := S.valid _ os.1
  have vg := T.valid _ gt.1
  have mvo := S.valid _ mo.1
  have mvg := T.valid _ mg.1
  by_cases fixed : mirror M o=o
  · obtain ⟨d,dt,fd⟩ := signed_diameter arc hh T ht
    have ds : d∉S.edges := fun v => os.2 ((fixed_unique anti v os.1 fd fixed) ▸ dt)
    have fg : mirror M g=g := by
      grind [mirror, mirror_back]
    apply Or.inl; apply change_up
    exact ⟨os.1,os.2,gt.2,gt.1,fun e eo eg => by
      constructor
      · intro s; by_contra no
        exact ((lost e).mp ⟨s,no⟩).elim eo (fun z => eo (z.trans fixed))
      · intro t; by_contra no
        exact ((gain e).mp ⟨t,no⟩).elim eg (fun z => eg (z.trans fg))⟩
  · obtain ⟨d,ds,fd⟩ := signed_diameter arc hh S hs
    have dt : d∈T.edges := by
      by_contra no
      rcases (lost d).mp ⟨ds,no⟩ with e|e
      · exact fixed (e ▸ fd)
      · have k := congrArg (mirror M) e
        rw [fd,mirror_back vo] at k
        exact fixed (e.symm.trans k)
    have vd := S.valid _ ds
    have cr : Crosses M u o g := old_cross_new u q
    obtain ⟨b,bo⟩ : ∃ b, @onBank M u d b o := by
      rcases bank_split (S.compatible _ ds _ os.1) with a|a
      · exact ⟨true,a⟩
      · exact ⟨false,a⟩
    have bg := (on_some_bank dt gt.1 b).resolve_right (fun z => opp_sides b bo z cr)
    have bmo := (mirror_bank anti arc.zero arc.last vd vo fd b).mpr bo
    have bmg := (mirror_bank anti arc.zero arc.last vd vg fd b).mpr bg
    obtain ⟨W,dw,wb,wb'⟩ := mix_halves ds dt b
    have sub (e) (neO : e≠o) (neG : e≠g) : e∈S.edges ↔ e∈W.edges := by
      constructor
      · intro s
        rcases on_some_bank ds s b with a|a
        · apply (wb e a).mpr; by_contra no
          rcases (lost e).mp ⟨s,no⟩ with k|k
          · exact neO k
          · subst e
            exact opp_sides b bg ((mirror_bank anti arc.zero arc.last vd vo fd (!b)).mp (by simpa using a)) (alternates_comm cr)
        · exact (wb' e a).mpr s
      · intro w
        rcases on_some_bank dw w b with a|a
        · have et := (wb e a).mp w
          by_contra no
          rcases (gain e).mp ⟨et,no⟩ with k|k
          · exact neG k
          · subst e
            exact opp_sides b bo ((mirror_bank anti arc.zero arc.last vd vg fd (!b)).mp (by simpa using a)) cr
        · exact (wb' e a).mp w
    have sub' (e) (neO : e≠mirror M o) (neG : e≠mirror M g) : e∈W.edges ↔ e∈T.edges := by
      grind
    have p : Change S W o g := ⟨os.1,(wb _ bo).not.mpr os.2,gt.2,(wb _ bg).mpr gt.1,sub⟩
    have t : Change W T (mirror M o) (mirror M g) :=
      ⟨(wb' _ bmo).mpr mo.1,mo.2,(wb' _ bmg).not.mpr mg.2,mg.1,sub'⟩
    have tags := op_labels anti q
    rw [←tags.1,←tags.2] at t
    exact Or.inr ⟨W,(change_up p).1,(change_up t).1,(change_up p).2,(change_up t).2⟩
theorem exchange_rise {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {S T : Triangulation (2*h-1) u} (hs : Symmetric S) (ht : Symmetric T) :
    OrbitRise S T ↔ ∃ q, ExchangeAt true q S T := by
  constructor
  · intro step
    obtain ⟨q,_,ex⟩ := orbitRise_changes arc.opposite step
    exact ⟨q,ex⟩
  · rintro ⟨q,ex⟩
    refine ⟨hs,ht,?_⟩
    rcases exchange_named hh arc hs ht ex with one|two
    · exact Or.inl one.2
    · exact Or.inr ⟨q,two⟩
end Reading

namespace Polygon
open Reading Local
theorem pushed_removed {h} (hh : 0<h) (P : RankedPolygon h) {T U : Half (2*h-1)} {e} (loss : Lose T U e) :
    Removed (pushTri hh P T) (pushTri hh P U) (imageChord P.rank e) := by
  refine ⟨⟨_,loss.1,rfl⟩,?_⟩
  intro mem
  have now : e∈(pullTri hh P (pushTri hh P U)).edges := ⟨T.valid _ loss.1,mem⟩
  rw [pull_push] at now
  exact loss.2 now
theorem rank_turn_mirror {h} (hh : 0<h) (P : RankedPolygon h) {e} (v : Valid (2*h-1) e) :
    imageChord P.rank (turnChord h e) = mirror (2*h-1) (imageChord P.rank e) := by
  rw [rank_turn hh P v]
  have sorted := (image_valid_rank hh P v).1
  generalize imageChord P.rank e=c at sorted ⊢
  obtain ⟨a,b⟩ := c
  change a<b at sorted
  exact Prod.ext (min_eq_right (Nat.sub_le_sub_left sorted.le _)) (max_eq_left (Nat.sub_le_sub_left sorted.le _))
theorem pushed_removed_orbit {h} (hh : 0<h) (P : RankedPolygon h) {T U : Half (2*h-1)} (one : OneOrbit T U)
    (st : HalfTurnInvariant T) (su : HalfTurnInvariant U) {e} (loss : Lose T U e) (g : Chord) :
    Removed (pushTri hh P T) (pushTri hh P U) g ↔ g∈orbit (2*h-1) true (imageChord P.rank e) := by
  rw [same_orbit]
  constructor
  · rintro ⟨⟨f,hf,rfl⟩,no⟩
    rcases oneOrbit_pair hh one loss (show Lose T U f from ⟨hf,fun h => no ⟨_,h,rfl⟩⟩) with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (rank_turn_mirror hh P (T.valid _ loss.1))
  · rintro (rfl|rfl)
    · exact pushed_removed hh P loss
    · rw [←rank_turn_mirror hh P (T.valid _ loss.1)]
      exact pushed_removed hh P (lose_antipode hh st su loss)
theorem pathLift_symmetric {h j z} (lo : 2≤j) (hi : j<h) (zh : z≤h) :
    HalfTurnInvariant (pathLift lo hi z zh) := by
  grind [pathLift, leftLift_symmetric, rightLift_symmetric]
def HPivotStep {M} (u : ℕ→Bool) (p : ℕ) (S T : Triangulation M u) : Prop :=
  Symmetric S ∧ Symmetric T ∧ ∃ q, q.i=p ∧ ExchangeAt true q S T
theorem HPivotStep.anchored {h u p} (hh : 0<h) (arc : OppositeArcs h u) {S T : Triangulation (2*h-1) u}
    (step : HPivotStep u p S T) : Anchored p S T := by
  obtain ⟨hs,ht,q,qi,ex⟩ := step
  refine ⟨q,qi,?_⟩
  rcases exchange_named hh arc hs ht ex with one|⟨W,x,y,_,_⟩
  · exact .single one.1
  · exact .paired x y
theorem step_quad {M a p x y} (u : ℕ→Bool) (ap : a<p) (px : p<x) (py : p<y) (xm : x≤M) (ym : y≤M)
    (cross : Crosses M u (a,x) (p,y)) :
    ∃ q : Quad M, q.i=p ∧ (u p=false → old u q=(a,x) ∧ new u q=(p,y)) ∧
      (u p=true → old u q=(p,y) ∧ new u q=(a,x)) := by
  rcases lt_trichotomy x y with xy|same|yx
  · let q : Quad M := ⟨a,p,x,y,ap,px,xy,ym⟩
    have bank : u p=u x := (quadrilateral_crossings u q).2.1.mp cross
    refine ⟨q,rfl,?_,?_⟩ <;> intro flag <;> simp [old,new,Quad.r,Quad.s,q,bank,flag] <;> simp_all
  · subst y; unfold Crosses Alternates at cross; simp at cross; omega
  · let q : Quad M := ⟨a,p,y,x,ap,py,yx,xm⟩
    have bank : u p≠u y := (quadrilateral_crossings u q).2.2.mp cross
    refine ⟨q,rfl,?_,?_⟩ <;> intro flag <;> simp [old,new,Quad.r,Quad.s,q,bank,flag] <;> simp_all
theorem canonical_pivot_step {h j z} (lo : 2≤j) (hi : j<h) (zh : z<h) (P : RankedPolygon h)
    (start : P.rank 0<P.rank 1) (ax : P.rank 1<P.rank (otherEnds h j z).1)
    (ay : P.rank 1<P.rank (otherEnds h j z).2) :
    let S := pushTri (by omega) P (pathLift lo hi z (by omega))
    let T := pushTri (by omega) P (pathLift lo hi (z+1) (by omega))
    if P.upper (P.rank 1) then HPivotStep P.upper (P.rank 1) T S else HPivotStep P.upper (P.rank 1) S T := by
  dsimp only
  let a := (otherEnds h j z).1
  let b := (otherEnds h j z).2
  have bounds := other_bounds lo hi zh
  change 2≤a ∧ a<b ∧ b<2*h at bounds
  have cross := P.cyclic 0 a 1 b (by omega) (by omega) (by omega) (by omega) (Or.inl ⟨by omega,by omega,by omega⟩)
  change P.rank 1<P.rank a at ax
  change P.rank 1<P.rank b at ay
  have xM := P.bound a (by omega)
  have yM := P.bound b (by omega)
  obtain ⟨q,qi,down,up⟩ := step_quad P.upper start ax ay (by omega) (by omega) cross
  let L := pathLift lo hi z (by omega)
  let R := pathLift lo hi (z+1) (by omega)
  have sl : HalfTurnInvariant L := pathLift_symmetric _ _ _
  have sr : HalfTurnInvariant R := pathLift_symmetric _ _ _
  have hL := (symmetric_iff_horizontal _).mpr (push_symmetric (by omega) P L sl)
  have hR := (symmetric_iff_horizontal _).mpr (push_symmetric (by omega) P R sr)
  have adj : OrbitAdjacent L R := (pathLift_adjacent lo hi (by omega : z<z+1) (by omega)).mpr rfl
  have hit := path_exchanges lo hi zh
  have oldg (g) := pushed_removed_orbit (by omega) P adj.1 sl sr hit.1 g
  have newg (g) := pushed_removed_orbit (by omega) P adj.2 sr sl hit.2 g
  have e : imageChord P.rank (0,a)=(P.rank 0,P.rank a) := by
    have le := (lt_trans start ax).le
    exact Prod.ext (min_eq_left le) (max_eq_right le)
  have f : imageChord P.rank (1,b)=(P.rank 1,P.rank b) :=
    Prod.ext (min_eq_left ay.le) (max_eq_right ay.le)
  cases flag : P.upper (P.rank 1) with
  | false =>
    refine ⟨hL,hR,q,qi,?_,?_⟩
    · intro g; rw [(down flag).1,←e]; exact oldg g
    · intro g; rw [(down flag).2,←f]; exact newg g
  | true =>
    refine ⟨hR,hL,q,qi,?_,?_⟩
    · intro g; rw [(up flag).1,←f]; exact newg g
    · intro g; rw [(up flag).2,←e]; exact oldg g
theorem ord_mirror {M x} {u : ℕ→Bool} (anti : Anti M u) (xm : x≤M) :
    ordinate M u (M-x) = -ordinate M u x := by
  by_cases zero : x=0
  · subst x
    simp [ordinate]
  by_cases top : x=M
  · subst x
    simp [ordinate]
  have opp := anti x (by omega) (by omega)
  cases v : u x <;> simp [ordinate,opp,v,Nat.cast_sub xm] <;> ring
theorem slope_mirror {M u} (anti : Anti M u) {e : Chord} (v : Valid M e) :
    slope M u (mirror M e).1 (mirror M e).2 = slope M u e.1 e.2 := by
  obtain ⟨a,b⟩ := e
  have ab := v.1; have bh := v.2
  change a<b at ab; change b≤M at bh
  dsimp [mirror,slope]
  rw [ord_mirror anti (ab.le.trans bh),ord_mirror anti bh,Nat.cast_sub bh,Nat.cast_sub (ab.le.trans bh)]
  ring_nf
theorem orbit_slope {M u} (anti : Anti M u) {e f : Chord} (vf : Valid M f)
    (he : e∈orbit M true f) : slope M u e.1 e.2 = slope M u f.1 f.2 := by
  rcases same_orbit.mp he with rfl|rfl
  · rfl
  · exact slope_mirror anti vf
theorem exchange_asymmetric {M u} (anti : Anti M u) {S T : Triangulation M u} {q q' : Quad M}
    (f : ExchangeAt true q S T) (r : ExchangeAt true q' T S) : False := by
  have old_m := (f.1 _).mpr (same_orbit.mpr (Or.inl rfl))
  have new_m := (f.2 _).mpr (same_orbit.mpr (Or.inl rfl))
  have m := (r.2 _).mp old_m
  have n := (r.1 _).mp new_m
  have gv := ((r.2 _).mpr (same_orbit.mpr (Or.inl rfl))).1
  have ov := ((r.1 _).mpr (same_orbit.mpr (Or.inl rfl))).1
  have l := old_lt_new u q
  rw [orbit_slope anti (S.valid _ gv) m,orbit_slope anti (T.valid _ ov) n] at l
  exact lt_asymm (old_lt_new u q') l
end Polygon

namespace Polygon
def ordinaryState {M} (hM : 3≤M) (k : ℕ) (hk : 2≤k ∧ k≤M) : Half M :=
  branchHalf (by omega : 2≤M-1) (by omega : M-1<M) k (by unfold Index; omega)
private theorem ordinary_mem {M k a b} (hM : 3≤M) (hk : 2≤k ∧ k≤M) :
    (a,b)∈(ordinaryState hM k hk).edges ↔ a<b ∧ b≤M ∧
      ((a=0 ∧ b=1) ∨ (2≤a ∧ b=a+1) ∨ (2≤b ∧ ((a=0 ∧ k≤b) ∨ (a=1 ∧ b≤k)))) := by
  unfold ordinaryState
  rw [branch_mem]
  unfold Index
  omega
theorem ordinary_fan_fibre {M} (hM : 3≤M) (T : Half M) :
    (∀ a b, 2≤a → (a,b)∈T.edges → b=a+1) ↔ ∃ k, ∃ hk : 2≤k ∧ k≤M, ordinaryState hM k hk=T := by
  let D := doubleFan (M-1) (by omega) (by omega : M-1<M)
  constructor
  · intro far
    have same : sameContraction D T := by
      constructor
      · intro k
        rw [show splitLink D k ↔ 2≤k ∧ (k≤M-1 ∨ k=M) from doubleFan_link (by omega) (by omega)]
        constructor
        · intro z
          apply (splitLink_iff_visible (by omega) T z.1 (by omega)).mpr
          intro a b aa e
          have := far a b aa e
          omega
        · rintro ⟨lo,e|e⟩
          · have h := (T.valid _ e).2
            change k≤M at h; omega
          · have h := (T.valid _ e).2
            change k≤M at h; omega
      · intro a b aa
        change (a,b)∈fanEdges M (M-1) ↔ _
        rw [fanMembership]
        constructor
        · intro d
          have adj : b=a+1 := by omega
          exact T.maximal _ ⟨d.1,d.2.1⟩ (by
            rintro ⟨x,y⟩ e; rw [cyclic_cross d.1 (T.valid _ e).1]; omega)
        · intro e
          exact ⟨(T.valid _ e).1,(T.valid _ e).2,Or.inl (far _ _ aa e)⟩
    obtain ⟨k,lk,eq⟩ := (in_fibre_iff (by omega) _ _).mp same
    have z := (doubleFan_link (by omega : 2≤M-1) (by omega : M-1<M)).mp lk
    exact ⟨k,⟨z.1,by omega⟩,eq⟩
  · rintro ⟨k,hk,rfl⟩ a b aa e
    have z := (ordinary_mem hM hk).mp e
    omega
theorem ordinary_spanning {M k l} (hM : 3≤M) (hk : 2≤k ∧ k≤M) (hl : 2≤l ∧ l≤M) (kl : k<l) :
    Spanning (ordinaryState hM k hk) (ordinaryState hM l hl) ↔ k=2 ∧ l=M := by
  constructor
  · intro sp
    constructor
    · by_contra bad
      have z := sp (1,3) ((ordinary_mem hM hk).mpr (by omega)) ((ordinary_mem hM hl).mpr (by omega))
      rw [cyclic_boundary (by omega) (by omega)] at z
      omega
    · by_contra bad
      have z := sp (0,M-1) ((ordinary_mem hM hk).mpr (by omega)) ((ordinary_mem hM hl).mpr (by omega))
      rw [cyclic_boundary (by omega) (by omega)] at z
      omega
  · rintro ⟨left,right⟩ ⟨a,b⟩ e f
    have x := (ordinary_mem hM hk).mp e
    have y := (ordinary_mem hM hl).mp f
    apply (cyclic_boundary x.1 x.2.1).mpr
    omega
theorem ordinary_exchanges {M z} (hM : 3≤M) (lo : 2≤z) (hi : z<M) :
    Lose (ordinaryState hM z ⟨lo,by omega⟩) (ordinaryState hM (z+1) ⟨by omega,by omega⟩) (0,z) ∧
    Lose (ordinaryState hM (z+1) ⟨by omega,by omega⟩) (ordinaryState hM z ⟨lo,by omega⟩) (1,z+1) := by
  grind [Lose, ordinary_mem]
theorem ordinary_lower_pivot {M} (hM : 3≤M) (rank : ℕ→ℕ) (order : rank 0<rank 1)
    (inj : ∀ x y, x≤M → y≤M → rank x=rank y → x=y)
    (onto : ∀ r≤M, ∃ x, x≤M ∧ rank x=r) :
    (∀ z, 2≤z → z<M → rank 1 < rank z ∧ rank 1 < rank (z+1)) ↔ rank 0=0 ∧ rank 1=1 := by
  constructor
  · intro every
    have high : ∀ x, 2≤x → x≤M → rank 1<rank x := by
      intro x xl xh
      by_cases top : x=M
      · have z := (every (x-1) (by omega) (by omega)).2
        simpa [show x-1+1=x by omega] using z
      · exact (every x xl (by omega)).1
    obtain ⟨a,am,zero⟩ := onto 0 (by omega)
    obtain ⟨b,bm,one⟩ := onto 1 (by omega)
    by_contra no
    have alow : a≤1 := by by_contra bad; have := high a (by omega) am; omega
    have blow : b≤1 := by by_contra bad; have := high b (by omega) bm; omega
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
      rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> omega
  · rintro ⟨zero,one⟩ z zl zh
    have large {x} (xl : 2≤x) (xm : x≤M) : rank 1<rank x := by
      have n₀ : rank x≠rank 0 := fun eq => (show x≠0 by omega) (inj _ _ xm (by omega) eq)
      have n₁ : rank x≠rank 1 := fun eq => (show x≠1 by omega) (inj _ _ xm (by omega) eq)
      omega
    exact ⟨large zl zh.le,large (by omega) (by omega)⟩
end Polygon

namespace Polygon.Ordinary
structure Numbering (N : ℕ) where
  rank : ℕ → ℕ
  upper : ℕ → Bool
  bound : ∀ x, x<N → rank x<N
  inj : ∀ x y, x<N → y<N → rank x=rank y → x=y
  onto : ∀ r, r<N → ∃ x, x<N ∧ rank x=r
  cross_iff : ∀ {a b x y}, a<N → b<N → x<N → y<N → (Alternates a b x y ↔
    Crosses (N-1) upper (rank a,rank b) (rank x,rank y))
noncomputable def Numbering.unrank {N} (P : Numbering N) (r : ℕ) :=
  if hr : r<N then Classical.choose (P.onto r hr) else 0
theorem Numbering.unrank_spec {N} (P : Numbering N) {r} (hr : r<N) :
    P.unrank r<N ∧ P.rank (P.unrank r)=r := by
  grind [Numbering.unrank]
theorem Numbering.unrank_rank {N} (P : Numbering N) {t} (ht : t<N) : P.unrank (P.rank t)=t :=
  P.inj _ _ (P.unrank_spec (P.bound t ht)).1 ht (P.unrank_spec (P.bound t ht)).2
theorem image_valid_rank {N} (hh : 0<N) (P : Numbering N) {e : Chord} (v : Valid (N-1) e) :
    Valid (N-1) (imageChord P.rank e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤N-1 at bh
  have aa : a<N := by omega
  have bb : b<N := by omega
  have ba := P.bound a aa; have bz := P.bound b bb
  change Valid _ (orderedChord (P.rank a) (P.rank b))
  exact chord_valid_iff.mpr ⟨fun eq => ab.ne (P.inj _ _ aa bb eq),by omega,by omega⟩
theorem image_valid_unrank {N} (hh : 0<N) (P : Numbering N) {e : Chord} (v : Valid (N-1) e) :
    Valid (N-1) (imageChord P.unrank e) := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤N-1 at bh
  have t := P.unrank_spec (by omega : a<N)
  have z := P.unrank_spec (by omega : b<N)
  change Valid _ (orderedChord (P.unrank a) (P.unrank b))
  exact chord_valid_iff.mpr ⟨fun eq => ab.ne (t.2.symm.trans ((congrArg _ eq).trans z.2)),by omega,by omega⟩
theorem unrank_rank_chord {N} (hh : 0<N) (P : Numbering N) {e} (v : Valid (N-1) e) :
    imageChord P.unrank (imageChord P.rank e)=e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤N-1 at bh
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered,P.unrank_rank (by omega : a<N),P.unrank_rank (by omega : b<N)]
  exact Prod.ext (min_eq_left ab.le) (max_eq_right ab.le)
theorem rank_unrank_chord {N} (hh : 0<N) (P : Numbering N) {e} (v : Valid (N-1) e) :
    imageChord P.rank (imageChord P.unrank e)=e := by
  obtain ⟨a,b⟩ := e
  obtain ⟨ab,bh⟩ := v
  change a<b at ab; change b≤N-1 at bh
  change imageChord _ (orderedChord _ _) = _
  rw [image_ordered,(P.unrank_spec (by omega : a<N)).2,(P.unrank_spec (by omega : b<N)).2]
  exact Prod.ext (min_eq_left ab.le) (max_eq_right ab.le)
theorem rank_chord_cross {N} (hh : 0<N) (P : Numbering N) {e f} (ve : Valid (N-1) e) (vf : Valid (N-1) f) :
    Crosses (N-1) (fun _=>false) e f ↔ Crosses (N-1) P.upper (imageChord P.rank e) (imageChord P.rank f) := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  obtain ⟨ab,bh⟩ := ve; obtain ⟨xy,yh⟩ := vf
  change a<b at ab; change b≤N-1 at bh
  change x<y at xy; change y≤N-1 at yh
  exact (P.cross_iff (a:=a) (b:=b) (x:=x) (y:=y) (by omega) (by omega) (by omega) (by omega)).trans positioned_sorted.symm
noncomputable def pullTri {N} (hh : 0<N) (P : Numbering N)
    (T : Triangulation (N-1) P.upper) : Half (N-1) where
  edges := {e | Valid (N-1) e ∧ imageChord P.rank e∈T.edges}
  valid _ he := he.1
  compatible _ he _ hf := fun bad => T.compatible _ he.2 _ hf.2 ((rank_chord_cross hh P he.1 hf.1).mp bad)
  maximal := by
    intro e v ok
    refine ⟨v,T.maximal _ (image_valid_rank hh P v) ?_⟩
    intro f hf cross
    have fv := T.valid _ hf
    have uv := image_valid_unrank hh P fv
    have eq := rank_unrank_chord hh P fv
    apply ok _ ⟨uv,by rwa [eq]⟩
    apply (rank_chord_cross hh P v uv).mpr
    rwa [eq]
theorem pull_image {N} (hh : 0<N) (P : Numbering N) (T : Triangulation (N-1) P.upper) :
    (pullTri hh P T).edges = imageChord P.unrank '' T.edges := by
  ext e
  constructor
  · rintro ⟨v,he⟩
    exact ⟨_,he,unrank_rank_chord hh P v⟩
  · rintro ⟨f,hf,rfl⟩
    have v := T.valid _ hf
    exact ⟨image_valid_unrank hh P v,by rwa [rank_unrank_chord hh P v]⟩
noncomputable def pushTri {N} (hh : 0<N) (P : Numbering N) (T : Half (N-1)) :
    Triangulation (N-1) P.upper where
  edges := imageChord P.rank '' T.edges
  valid := by rintro _ ⟨_,he,rfl⟩; exact image_valid_rank hh _ (T.valid _ he)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩ bad
    exact T.compatible _ he _ hf ((rank_chord_cross hh P (T.valid _ he) (T.valid _ hf)).mpr bad)
  maximal := by
    intro e v ok
    have eq := rank_unrank_chord hh P v
    refine ⟨_,T.maximal _ (image_valid_unrank hh P v) ?_,eq⟩
    intro f hf crosses
    have hc := (rank_chord_cross hh P (image_valid_unrank hh P v) (T.valid _ hf)).mp crosses
    rw [eq] at hc
    exact ok _ ⟨_,hf,rfl⟩ hc
theorem pull_push {N} (hh : 0<N) (P : Numbering N) (T : Half (N-1)) :
    pullTri hh P (pushTri hh P T) = T := by
  apply half_ext
  rw [pull_image]
  ext e
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
    rwa [unrank_rank_chord hh P (T.valid _ hf)]
  · intro he
    exact ⟨_,⟨_,he,rfl⟩,unrank_rank_chord hh P (T.valid _ he)⟩
theorem push_pull {N} (hh : 0<N) (P : Numbering N) (T : Triangulation (N-1) P.upper) :
    pushTri hh P (pullTri hh P T) = T := by
  suffices eq : (pushTri hh P (pullTri hh P T)).edges=T.edges by
    generalize pushTri hh P (pullTri hh P T)=U at eq ⊢
    cases U; cases T; cases eq; rfl
  ext e
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact hf.2
  · intro he
    have v := T.valid _ he
    have eq := rank_unrank_chord hh P v
    exact ⟨_,⟨image_valid_unrank hh P v,by rwa [eq]⟩,eq⟩
noncomputable def polygonEquiv {N} (hh : 0<N) (P : Numbering N) :
    Triangulation (N-1) P.upper ≃ Half (N-1) where
  toFun := pullTri hh P
  invFun := pushTri hh P
  left_inv := push_pull hh P
  right_inv := pull_push hh P
theorem pull_boundary_iff {N} (hh : 0<N) (P : Numbering N) {e} (v : Valid (N-1) e) :
    Boundary (N-1) (fun _=>false) e ↔ Boundary (N-1) P.upper (imageChord P.rank e) := by
  constructor
  · intro g
    refine ⟨image_valid_rank hh P v,?_⟩
    intro f vf crosses
    have inv := image_valid_unrank hh P vf
    apply g.2 _ inv
    apply (rank_chord_cross hh P v inv).mpr
    rwa [rank_unrank_chord hh P vf]
  · intro g
    exact ⟨v,fun f vf hc => g.2 _ (image_valid_rank hh P vf) ((rank_chord_cross hh P v vf).mp hc)⟩
end Polygon.Ordinary

namespace Polygon.Ordinary
private def atPosition (N : ℕ) (u : ℕ→Bool) (i : Fin N) := position (N-1) u i
private theorem at_inj {N u} : Function.Injective (atPosition N u) := by
  intro i j eq
  have := i.isLt; have := j.isLt
  apply Fin.ext
  unfold atPosition position at eq; split_ifs at eq <;> omega
private noncomputable def sorted {N} (u : ℕ→Bool) : Fin N ≃o {z // z∈Finset.univ.image (atPosition N u)} :=
  (Finset.univ.image (atPosition N u)).orderIsoOfFin (by simp [Finset.card_image_of_injective _ at_inj])
private noncomputable def value {N} (u : ℕ→Bool) : Fin N ≃ {z // z∈Finset.univ.image (atPosition N u)} :=
  Equiv.ofBijective (fun i => ⟨atPosition N u i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ e => at_inj (congrArg Subtype.val e),by
      intro z; obtain ⟨i,_,eq⟩ := Finset.mem_image.mp z.2; exact ⟨i,Subtype.ext eq⟩⟩
private noncomputable def enumerate {N} (u : ℕ→Bool) : Fin N ≃ Fin N := (sorted u).toEquiv.trans (value u).symm
private theorem enum_order {N} (u : ℕ→Bool) (a b : Fin N) :
    a<b ↔ atPosition N u (enumerate u a)<atPosition N u (enumerate u b) := by
  have ident (x : Fin N) : atPosition N u (enumerate u x)=(sorted u x).val :=
    congrArg Subtype.val ((value u).apply_symm_apply (sorted u x))
  rw [ident,ident]
  exact (sorted u).lt_iff_lt.symm
noncomputable def numbered (N : ℕ) (u : ℕ→Bool) : Numbering N where
  rank x := if hx : x<N then (enumerate u ⟨x,hx⟩).val else 0
  upper := u
  bound x hx := by simp only [dif_pos hx]; exact Fin.isLt _
  inj x y hx hy eq := by
    simp only [dif_pos hx,dif_pos hy] at eq
    exact congrArg Fin.val ((enumerate u).injective (Fin.ext eq))
  onto r hr := by
    let i := (enumerate u).symm ⟨r,hr⟩
    exact ⟨i,i.isLt,by rw [dif_pos i.isLt]; exact congrArg Fin.val ((enumerate u).apply_symm_apply ⟨r,hr⟩)⟩
  cross_iff := by
    intro a b x y ha hb hx hy
    simp only [dif_pos ha,dif_pos hb,dif_pos hx,dif_pos hy]
    change Alternates (⟨a,ha⟩ : Fin N).val (⟨b,hb⟩ : Fin N).val (⟨x,hx⟩ : Fin N).val (⟨y,hy⟩ : Fin N).val ↔
      Alternates (atPosition _ u (enumerate u ⟨a,ha⟩)) (atPosition _ u (enumerate u ⟨b,hb⟩))
        (atPosition _ u (enumerate u ⟨x,hx⟩)) (atPosition _ u (enumerate u ⟨y,hy⟩))
    simp only [Alternates,←enum_order]; rfl
private def renumber {N} (P : Numbering N) (f : ℕ→ℕ)
    (bound : ∀ x, x<N → f x<N) (inj : ∀ a b, a<N → b<N → f a=f b → a=b)
    (onto : ∀ y, y<N → ∃ x, x<N ∧ f x=y)
    (cross : ∀ a b x y, a<N → b<N → x<N → y<N →
      (Alternates a b x y ↔ Alternates (f a) (f b) (f x) (f y))) : Numbering N where
  upper := P.upper
  rank x := P.rank (f x)
  bound x hx := P.bound _ (bound x hx)
  inj a b ha hb eq := inj _ _ ha hb (P.inj _ _ (bound a ha) (bound b hb) eq)
  onto r hr := by obtain ⟨y,hy,e⟩ := P.onto r hr; obtain ⟨x,hx,eq⟩ := onto y hy; exact ⟨x,hx,eq ▸ e⟩
  cross_iff a b x y := (cross _ _ _ _ a b x y).trans (P.cross_iff (bound _ a) (bound _ b) (bound _ x) (bound _ y))
def Numbering.shift {N} (P : Numbering N) (s) (hs : s≤N) : Numbering N :=
  renumber P (Cyclic.shift N s)
    (by intro x hx;unfold Cyclic.shift;split <;> omega)
    (by intro a b ha hb eq; unfold Cyclic.shift at eq; split_ifs at eq <;> omega)
    (by intro y hy; refine ⟨Cyclic.shift N (N-s) y,?_,?_⟩ <;> unfold Cyclic.shift <;> split_ifs <;> omega)
    (by intro a b x y ha hb hx hy; exact (Cyclic.rot_cross hs ha hb hx hy).symm.trans positioned_sorted)
def Numbering.reverse {N} (P : Numbering N) : Numbering N :=
  renumber P (fun x=>N-1-x) (by omega) (by omega)
    (by intro y hy; exact ⟨N-1-y,by omega,by omega⟩)
    (by
      intro a b x y ha hb hx hy
      have anti {v w : ℕ} (_v : v<N) (_w : w<N) : N-1-v<N-1-w ↔ w<v := by omega
      simp only [Alternates,anti ha hb,anti ha hx,anti ha hy,anti hb ha,anti hb hx,anti hb hy,anti hx ha,anti hx hb,anti hx hy,anti hy ha,anti hy hb,anti hy hx]
      constructor <;> intro z <;> rcases z with z|z|z|z|z|z|z|z
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨z.2.2,z.2.1,z.1⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))
      · exact Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))
      · exact Or.inl (⟨z.2.2,z.2.1,z.1⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨z.2.2,z.2.1,z.1⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))
      · exact Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))
      · exact Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))
      · exact Or.inl (⟨z.2.2,z.2.1,z.1⟩))
private theorem choose_forward {N a b} (P : Numbering N) (hm : 1<N) {x y}
    (hx : x<N) (hy : y<N) (ea : P.rank x=a) (eb : P.rank y=b)
    (next : y=x+1 ∨ (x=N-1 ∧ y=0)) :
    ∃ Q : Numbering N, Q.upper=P.upper ∧ Q.rank 0=a ∧ Q.rank 1=b := by
  refine ⟨P.shift x hx.le,rfl,?_,?_⟩
  · change P.rank (Cyclic.shift N x 0)=a; simpa [Cyclic.shift,hx] using ea
  · change P.rank (Cyclic.shift N x 1)=b
    rw [show Cyclic.shift N x 1=y by unfold Cyclic.shift; split <;> omega,eb]
theorem exists_at_edge {M a p} {u : ℕ→Bool} (hm : 1≤M) (bd : Boundary M u (a,p)) :
    ∃ Q : Numbering (M+1), Q.upper=u ∧ Q.rank 0=a ∧ Q.rank 1=p := by
  let P := numbered (M+1) u
  have ap := bd.1.1; have pm := bd.1.2
  change a<p at ap; change p≤M at pm
  obtain ⟨x,hx,xa⟩ := P.onto a (by omega)
  obtain ⟨y,hy,yp⟩ := P.onto p (by omega)
  have neq : x≠y := fun e => ap.ne (xa.symm.trans ((congrArg P.rank e).trans yp))
  have v : Valid M (orderedChord x y) := chord_valid_iff.mpr ⟨neq,by omega,by omega⟩
  have z : Boundary M (fun _=>false) (orderedChord x y) := by
    apply (pull_boundary_iff (by omega) P v).mpr
    rw [image_ordered,xa,yp]
    simpa [orderedChord,min_eq_left ap.le,max_eq_right ap.le,P,numbered] using bd
  have adj := (cyclic_boundary v.1 v.2).mp z
  dsimp [orderedChord] at adj
  by_cases forward : y=x+1 ∨ (x=M ∧ y=0)
  · exact choose_forward P (by omega) hx hy xa yp (by simpa using forward)
  · exact choose_forward P.reverse (x:=M-x) (y:=M-y) (by omega) (by omega) (by omega)
      (by change P.rank (M+1-1-(M-x))=a; rwa [show M+1-1-(M-x)=x by omega])
      (by change P.rank (M+1-1-(M-y))=p; rwa [show M+1-1-(M-y)=y by omega]) (by omega)
theorem first_edge {M} (hm : 1≤M) (u : ℕ→Bool) : Boundary M u (0,1) := by
  refine ⟨⟨by decide,hm⟩,?_⟩
  rintro ⟨x,y⟩ ⟨xy,ym⟩ cross
  change x<y at xy;change y≤M at ym
  by_cases s : x≤1
  · interval_cases x <;> by_cases ye : y=1 <;> simp_all [Crosses,Alternates] <;> omega
  · exact strips (by decide) xy.ne (by omega) (by omega) (by omega) (by omega) (by omega) ym cross
end Polygon.Ordinary

namespace Polygon.Ordinary
open Local
def LowerStep {M} (u : ℕ→Bool) (p : ℕ) (S T : Triangulation M u) :=
  ∃ q : Quad M, q.i=p ∧ ExchangeAt false q S T
theorem named_flip {M u} {S T : Triangulation M u} {q : Quad M} (e : ExchangeAt false q S T) :
    Flip q S T := by
  have a := (e.1 _).mpr (by simp [orbit] : old u q∈orbit M false (old u q))
  have b := (e.2 _).mpr (by simp [orbit] : new u q∈orbit M false (new u q))
  have outside (g : Chord) (n : g≠old u q) (m : g≠new u q) : g∈S.edges ↔ g∈T.edges := by
    constructor <;> intro z <;> by_contra bad
    · exact n (by simpa [orbit] using (e.1 _).mp ⟨z,bad⟩)
    · exact m (by simpa [orbit] using (e.2 _).mp ⟨z,bad⟩)
  cases f : u q.i <;> simp only [old,new,f,Bool.false_eq_true,if_false,if_true] at a b outside
  · exact ⟨Or.inl ⟨a.1,b.1⟩,outside⟩
  · exact ⟨Or.inr ⟨a.1,b.1⟩,fun g n m=>outside g m n⟩
private theorem persist {α} {F : ℕ→α} {d} (Q : α→Prop)
    (steps : ∀ i<d, Q (F i) ↔ Q (F (i+1))) (i) (hi : i≤d) : Q (F 0) ↔ Q (F i) := by
  induction i with
  | zero => rfl
  | succ i ih => exact (ih (by omega)).trans (steps _ (by omega))
theorem side_fixed {M d u p} {F : ℕ→Triangulation M u}
    (sp : Spanning (F 0) (F d)) (steps : ∀ i<d, LowerStep u p (F i) (F (i+1)))
    {z} (zd : z<d) {q} (qp : q.i=p) (ex : ExchangeAt false q (F z) (F (z+1))) :
    Boundary M u (q.a,p) := by
  have same (s) (sd : s<d) : (q.a,p)∈(F s).edges ↔ (q.a,p)∈(F (s+1)).edges := by
    obtain ⟨r,ri,re⟩ := steps s sd
    have bounds := r.bounds u
    exact (named_flip re).outside _ (fun e=>by have k := congrArg Prod.snd e; dsimp at k;omega)
      (fun e=>by have k := congrArg Prod.snd e;dsimp at k;omega)
  have limits := q.bounds u
  have side := (named_flip ex).commonSide (e:=(q.a,p)) (x:=q.a) (y:=q.i) ⟨by change q.a<p; omega,by change p≤M;omega⟩
    (Or.inl rfl) (Or.inl rfl) (Or.inl (by rw [qp]))
  have source := (persist (F:=F) (fun t=> (q.a,p)∈t.edges) same z zd.le).mpr side.1
  exact sp _ source ((persist (F:=F) (fun t=> (q.a,p)∈t.edges) same d le_rfl).mp source)
noncomputable abbrev state {M} (P : Numbering (M+1)) (hm : 3≤M) (k : ℕ) (hk : 2≤k ∧ k≤M) :=
  pushTri (by omega) P (ordinaryState hm k hk)
theorem state_mem {M k a b} (hm : 3≤M) (hk : 2≤k ∧ k≤M) :
    (a,b)∈(ordinaryState hm k hk).edges ↔ a<b ∧ b≤M ∧
      ((a=0 ∧ b=1) ∨ (2≤a ∧ b=a+1) ∨ (2≤b ∧ ((a=0 ∧ k≤b) ∨ (a=1 ∧ b≤k)))) := by
  unfold ordinaryState; rw [branch_mem];unfold Index;omega
theorem state_spanning {M} (P : Numbering (M+1)) (T U : Half M) :
    Spanning (pushTri (by omega) P T) (pushTri (by omega) P U) ↔ Spanning T U := by
  constructor
  · intro sp e he hf
    exact (pull_boundary_iff (by omega) P (T.valid _ he)).mpr (sp _ ⟨e,he,rfl⟩ ⟨e,hf,rfl⟩)
  · rintro sp _ ⟨e,he,rfl⟩ hu
    have mem : e∈(pullTri (by omega) P (pushTri (by omega) P U)).edges := ⟨T.valid _ he,hu⟩
    rw [pull_push] at mem
    exact (pull_boundary_iff (by omega) P (T.valid _ he)).mp (sp _ he mem)
theorem far_member {M p d} {P : Numbering (M+1)} (hm : 3≤M) (step : P.rank 0<P.rank 1) (piv : P.rank 1=p)
    {F : ℕ→Triangulation M P.upper}
    (sp : Spanning (F 0) (F d)) (steps : ∀ i<d, LowerStep P.upper p (F i) (F (i+1)))
    {a b} (aa : 2≤a) (ab : a<b) (bm : b≤M) {z} (zd : z<d) :
    imageChord P.rank (a,b)∈(F z).edges ↔ imageChord P.rank (a,b)∈(F (z+1)).edges := by
  obtain ⟨q,qi,e⟩ := steps z zd
  have side := side_fixed sp steps zd qi e
  have v : Valid M (0,1) := ⟨by decide,by omega⟩
  have pres := (pull_boundary_iff (by omega) P v).mp ((cyclic_boundary v.1 v.2).mpr (Or.inl rfl))
  have base : imageChord P.rank (0,1)=(P.rank 0,p) := by
    rw [←piv];exact Prod.ext (min_eq_left step.le) (max_eq_right step.le)
  rw [base] at pres
  have pM := q.bounds P.upper
  have anchor := boundary_lower_unique (by omega : p<M) side pres
  have notCentre (x) (xl : 2≤x) (xm : x≤M) (i) (small : i≤1) : P.rank x≠P.rank i :=
    fun eq=>(show x≠i by omega) (P.inj _ _ (by omega) (by omega) eq)
  apply (named_flip e).outside
  · intro eq
    have h := congrArg Prod.fst eq
    change min (P.rank a) (P.rank b)=q.a at h
    rw [anchor] at h
    rcases min_choice (P.rank a) (P.rank b) with b|b <;> rw [b] at h
    · exact notCentre a aa (by omega) 0 (by omega) h
    · exact notCentre _ (by omega) bm 0 (by omega) h
  · intro eq
    have h := congrArg Prod.fst eq
    change min (P.rank a) (P.rank b)=q.i at h
    rw [qi,←piv] at h
    rcases min_choice (P.rank a) (P.rank b) with b|b <;> rw [b] at h
    · exact notCentre a aa (by omega) 1 (by omega) h
    · exact notCentre _ (by omega) bm 1 (by omega) h
theorem actual_states {M p d} (P : Numbering (M+1)) (hm : 3≤M) (start : P.rank 0<P.rank 1) (piv : P.rank 1=p)
    {F : ℕ→Triangulation M P.upper}
    (sp : Spanning (F 0) (F d)) (steps : ∀ i<d, LowerStep P.upper p (F i) (F (i+1)))
    (z) (zd : z≤d) : ∃ k, ∃ hk : 2≤k ∧ k≤M, state P hm k hk=F z := by
  let T := pullTri (by omega) P (F z)
  obtain ⟨k,hk,eq⟩ : ∃ k, ∃ hk : 2≤k ∧ k≤M, ordinaryState hm k hk=T := by
    apply (ordinary_fan_fibre hm T).mp
    intro a b aa mem
    have v := T.valid _ mem
    have stable i id := far_member hm start piv sp steps aa v.1 v.2 (z:=i) id
    have exists0 := (persist (F:=F) (fun t=>imageChord P.rank (a,b)∈t.edges) stable z zd).mpr mem.2
    have endmem := (persist (F:=F) (fun t=>imageChord P.rank (a,b)∈t.edges) stable d le_rfl).mp exists0
    have boundary := (pull_boundary_iff (by omega) P v).mpr (sp _ exists0 endmem)
    have adj := (cyclic_boundary v.1 v.2).mp boundary
    omega
  exact ⟨k,hk,by unfold state;rw [eq];exact push_pull _ _ _⟩
end Polygon.Ordinary

namespace Polygon.Ordinary
open Local
theorem push_loss {M} {P : Numbering (M+1)} {T U : Half M} {g} :
    Removed (pushTri (by omega) P T) (pushTri (by omega) P U) g ↔
    ∃ e, Lose T U e ∧ imageChord P.rank e=g := by
  constructor
  · rintro ⟨⟨e,he,rfl⟩,absent⟩
    exact ⟨e,⟨he,fun hu=>absent ⟨e,hu,rfl⟩⟩,rfl⟩
  · rintro ⟨e,⟨he,hu⟩,rfl⟩
    refine ⟨⟨e,he,rfl⟩,?_⟩
    intro mem
    have now : e∈(pullTri (by omega) P (pushTri (by omega) P U)).edges := ⟨T.valid _ he,mem⟩
    rw [pull_push] at now
    exact hu now
private theorem loss_forward {M k l} (hm : 3≤M) (hk : 2≤k ∧ k≤M) (hl : 2≤l ∧ l≤M) (kl : k<l) (e : Chord) :
    Lose (ordinaryState hm k hk) (ordinaryState hm l hl) e ↔ e.1=0 ∧ k≤e.2 ∧ e.2<l := by
  obtain ⟨a,b⟩ := e
  dsimp [Lose]; rw [state_mem,state_mem]; omega
private theorem loss_backward {M k l} (hm : 3≤M) (hk : 2≤k ∧ k≤M) (hl : 2≤l ∧ l≤M) (kl : k<l) (e : Chord) :
    Lose (ordinaryState hm l hl) (ordinaryState hm k hk) e ↔ e.1=1 ∧ k<e.2 ∧ e.2≤l := by
  obtain ⟨a,b⟩ := e
  dsimp [Lose]; rw [state_mem,state_mem]; omega
private theorem image_ne {M} (P : Numbering (M+1)) {e f} (ve : Valid M e) (vf : Valid M f) (ne : e≠f) :
    imageChord P.rank e≠imageChord P.rank f := by
  intro same
  exact ne ((unrank_rank_chord (by omega) P ve).symm.trans
    ((congrArg (imageChord P.unrank) same).trans (unrank_rank_chord (by omega) P vf)))
theorem lowerStep_ne {M p u} {T U : Triangulation M u} (f : LowerStep u p T U) : T≠U := by
  rintro rfl
  obtain ⟨q,_,h⟩ := f
  have hit := (h.1 _).mpr (by simp [orbit] : old u q∈orbit M false (old u q))
  exact hit.2 hit.1
private theorem span_one {M k l} (P : Numbering (M+1)) (hm : 3≤M) (hk : 2≤k ∧ k≤M)
    (hl : 2≤l ∧ l≤M) (kl : k<l) {e}
    (delta : ∀ g, Removed (state P hm k hk) (state P hm l hl) g ↔ g=e) : l=k+1 := by
  by_contra bad
  have each (z) (lb : k≤z) (ub : z<l) : imageChord P.rank (0,z)=e :=
    (delta _).mp (push_loss.mpr ⟨(0,z),(loss_forward hm hk hl kl _).mpr ⟨rfl,lb,ub⟩,rfl⟩)
  have same := (each k le_rfl kl).trans (each (k+1) (by omega) (by omega)).symm
  exact image_ne P (e:=(0,k)) (f:=(0,k+1))
    ⟨by change 0<k;omega,by change k≤M;omega⟩ ⟨by change 0<k+1;omega,by change k+1≤M;omega⟩ (by simp) same
private theorem exact_changes {M k} (P : Numbering (M+1)) (hm : 3≤M) (lo : 2≤k) (hi : k<M) :
    (∀ g, Removed (state P hm k ⟨lo,hi.le⟩) (state P hm (k+1) ⟨by omega,by omega⟩) g ↔ g=imageChord P.rank (0,k)) ∧
    (∀ g, Removed (state P hm (k+1) ⟨by omega,by omega⟩) (state P hm k ⟨lo,hi.le⟩) g ↔ g=imageChord P.rank (1,k+1)) := by
  constructor <;> intro g <;> rw [push_loss]
  · constructor
    · rintro ⟨⟨a,b⟩,loss,rfl⟩
      have z := (loss_forward hm _ _ (by omega) _).mp loss
      change a=0 ∧ k≤b ∧ b<k+1 at z
      rw [z.1,show b=k by omega]
    · rintro rfl;exact ⟨_,(ordinary_exchanges hm lo hi).1,rfl⟩
  · constructor
    · rintro ⟨⟨a,b⟩,loss,rfl⟩
      have z := (loss_backward hm _ _ (by omega) _).mp loss
      change a=1 ∧ k<b ∧ b≤k+1 at z
      rw [z.1,show b=k+1 by omega]
    · rintro rfl;exact ⟨_,(ordinary_exchanges hm lo hi).2,rfl⟩
private theorem recognize {M k l} (P : Numbering (M+1)) (hm : 3≤M) (hk : 2≤k ∧ k≤M) (hl : 2≤l ∧ l≤M)
    (kl : k<l) (st : P.rank 0<P.rank 1) (q : Quad M) (qi : q.i=P.rank 1)
    (rev : Bool)
    (ed : if rev then ExchangeAt false q (state P hm l hl) (state P hm k hk)
      else ExchangeAt false q (state P hm k hk) (state P hm l hl)) :
    l=k+1 ∧ P.upper (P.rank 1)=rev ∧ P.rank 1<P.rank k ∧ P.rank 1<P.rank l := by
  have b := q.bounds P.upper
  have z : l=k+1 := by
    cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at ed
    · exact span_one P hm hk hl kl (by simpa [Removed,orbit] using ed.1)
    · exact span_one P hm hk hl kl (by simpa [Removed,orbit] using ed.2)
  refine ⟨z,?_⟩
  subst l
  obtain ⟨left,right⟩ := exact_changes P hm hk.1 (by omega : k<M)
  have hL := (left _).mpr rfl
  have hR := (right _).mpr rfl
  cases rev <;> simp only [Bool.false_eq_true,if_false,if_true] at ed
  · have e : imageChord P.rank (0,k)=old P.upper q := by simpa [orbit] using (ed.1 _).mp hL
    have f : imageChord P.rank (1,k+1)=new P.upper q := by simpa [orbit] using (ed.2 _).mp hR
    cases dec : P.upper (P.rank 1) <;>
      simp only [old,new,qi,dec,if_false,if_true,Bool.false_eq_true,imageChord,Prod.mk.injEq] at e f <;>
      rcases le_total (P.rank 0) (P.rank k) with a|a <;>
      rcases le_total (P.rank 1) (P.rank (k+1)) with b'|b' <;>
      simp only [min_eq_left a,max_eq_right a,min_eq_right a,max_eq_left a,min_eq_left b',max_eq_right b',min_eq_right b',max_eq_left b'] at e f <;> (try simp only [true_and,eq_self]) <;> omega
  · have e : imageChord P.rank (0,k)=new P.upper q := by simpa [orbit] using (ed.2 _).mp hL
    have f : imageChord P.rank (1,k+1)=old P.upper q := by simpa [orbit] using (ed.1 _).mp hR
    cases dec : P.upper (P.rank 1) <;>
      simp only [old,new,qi,dec,if_false,if_true,Bool.false_eq_true,imageChord,Prod.mk.injEq] at e f <;>
      rcases le_total (P.rank 0) (P.rank k) with a|a <;>
      rcases le_total (P.rank 1) (P.rank (k+1)) with b'|b' <;>
      simp only [min_eq_left a,max_eq_right a,min_eq_right a,max_eq_left a,min_eq_left b',max_eq_right b',min_eq_right b',max_eq_left b'] at e f <;> (try simp only [true_and,eq_self]) <;> omega
private theorem realize {M k} (P : Numbering (M+1)) (hm : 3≤M) (lo : 2≤k) (hi : k<M)
    (st : P.rank 0<P.rank 1) (ak : P.rank 1<P.rank k) (al : P.rank 1<P.rank (k+1)) :
    let S := state P hm k ⟨lo,hi.le⟩
    let T := state P hm (k+1) ⟨by omega,by omega⟩
    if P.upper (P.rank 1) then LowerStep P.upper (P.rank 1) T S else LowerStep P.upper (P.rank 1) S T := by
  dsimp only
  have cross := (P.cross_iff (a:=0) (b:=k) (x:=1) (y:=k+1) (by omega) (by omega) (by omega) (by omega)).mp (Or.inl ⟨by omega,by omega,by omega⟩)
  have bk := P.bound k (by omega);have bl := P.bound (k+1) (by omega)
  obtain ⟨q,qi,down,up⟩ := step_quad P.upper st ak al (by omega) (by omega) cross
  obtain ⟨left,right⟩ := exact_changes P hm lo hi
  have e : imageChord P.rank (0,k)=(P.rank 0,P.rank k) :=
    Prod.ext (min_eq_left (st.trans ak).le) (max_eq_right (st.trans ak).le)
  have f : imageChord P.rank (1,k+1)=(P.rank 1,P.rank (k+1)) := Prod.ext (min_eq_left al.le) (max_eq_right al.le)
  cases flag : P.upper (P.rank 1) with
  | false =>
    refine ⟨q,qi,?_,?_⟩
    · simpa [Removed,orbit,(down flag).1,e] using left
    · simpa [Removed,orbit,(down flag).2,f] using right
  | true =>
    refine ⟨q,qi,?_,?_⟩
    · simpa [Removed,orbit,(up flag).1,f] using right
    · simpa [Removed,orbit,(up flag).2,e] using left
theorem step_iff {M k l} (P : Numbering (M+1)) (hm : 3≤M) (hk : 2≤k ∧ k≤M) (hl : 2≤l ∧ l≤M)
    (st : P.rank 0<P.rank 1) :
    LowerStep P.upper (P.rank 1) (state P hm k hk) (state P hm l hl) ↔
    (P.upper (P.rank 1)=false ∧ l=k+1 ∧ P.rank 1<P.rank k ∧ P.rank 1<P.rank l) ∨
    (P.upper (P.rank 1)=true ∧ k=l+1 ∧ P.rank 1<P.rank l ∧ P.rank 1<P.rank k) := by
  constructor
  · intro move
    obtain ⟨q,qi,e⟩ := move
    rcases lt_trichotomy k l with kl|kl|lk
    · obtain ⟨n,f,a,b⟩ := recognize P hm hk hl kl st q qi false e
      exact Or.inl ⟨f,n,a,b⟩
    · subst l; exact False.elim ((lowerStep_ne ⟨q,qi,e⟩) rfl)
    · obtain ⟨n,f,a,b⟩ := recognize P hm hl hk lk st q qi true e
      exact Or.inr ⟨f,n,a,b⟩
  · rintro (⟨dec,rfl,a,b⟩|⟨dec,rfl,a,b⟩)
    · simpa [dec] using realize P hm hk.1 (by omega) st a b
    · simpa [dec] using realize P hm hl.1 (by omega) st a b
end Polygon.Ordinary

namespace Polygon.Ordinary
open Local
def LowerPath (M : ℕ) (u : ℕ→Bool) (p d : ℕ) := {F : Fin (d+1)→Triangulation M u //
  Spanning (F 0) (F (Fin.last d)) ∧ ∀ i, ∀ hi : i<d,
    LowerStep u p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
private theorem flags (b : Bool) : b=false ∨ b=true := by cases b <;> simp
def sweep (M : ℕ) (rev : Bool) (i : ℕ) := if rev then M-i else 2+i
private theorem direction {M d} (P : Numbering (M+1)) (hm : 3≤M) (hd : 0<d)
    (start : P.rank 0<P.rank 1) (F : LowerPath M P.upper (P.rank 1) d) :
    P.rank 0=0 ∧ P.rank 1=1 ∧ d=M-2 ∧ ∀ i : Fin (d+1),
      ∃ hk : 2≤ sweep M (P.upper (P.rank 1)) i ∧ sweep M (P.upper (P.rank 1)) i≤M,
        state P hm (sweep M (P.upper (P.rank 1)) i) hk=F.val i := by
  classical
  let slot (i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩
  let f (i : ℕ) := F.val (slot i)
  have move (i) (id : i<d) : LowerStep P.upper (P.rank 1) (f i) (f (i+1)) := by
    simpa [f,slot,min_eq_left id.le,min_eq_left (show i+1≤d by omega)] using F.property.2 i id
  have span : Spanning (f 0) (f d) := by simpa [f,slot,Fin.last] using F.property.1
  have existsK (i) (id : i≤d) := actual_states P hm start rfl span move i id
  let k (i : ℕ) := if id : i≤d then Classical.choose (existsK i id) else 2
  have correct (i) (id : i≤d) : ∃ hk : 2≤k i ∧ k i≤M, state P hm (k i) hk=f i := by
    simpa only [k,dif_pos id] using Classical.choose_spec (existsK i id)
  have hk (i) (id : i≤d) := (correct i id).choose
  have atI (i) (id : i≤d) := (correct i id).choose_spec
  have transit (i) (id : i<d) := (step_iff P hm (hk i id.le) (hk (i+1) (by omega)) start).mp
    (by rw [atI i id.le,atI (i+1) (by omega)];exact move i id)
  have bd := (state_spanning P (ordinaryState hm (k 0) (hk 0 (by omega))) (ordinaryState hm (k d) (hk d le_rfl))).mp
    (by change Spanning (state P hm (k 0) _) (state P hm (k d) _);rw [atI 0 (by omega),atI d le_rfl]; exact span)
  have complete (all : ∀ z, 2≤z → z<M → P.rank 1<P.rank z ∧ P.rank 1<P.rank (z+1))
      (len : d=M-2) (formula : ∀ i≤d, sweep M (P.upper (P.rank 1)) i=k i) : P.rank 0=0 ∧ P.rank 1=1 ∧ d=M-2 ∧ ∀ i : Fin (d+1),
      ∃ hk : 2≤ sweep M (P.upper (P.rank 1)) i ∧ sweep M (P.upper (P.rank 1)) i≤M,
        state P hm (sweep M (P.upper (P.rank 1)) i) hk=F.val i := by
    have base := (ordinary_lower_pivot hm P.rank start (fun _ _ a b=>P.inj _ _ (by omega) (by omega))
      (fun r rM=>by obtain ⟨x,hx,e⟩ := P.onto r (by omega);exact ⟨x,by omega,e⟩)).mp all
    refine ⟨base.1,base.2,len,?_⟩
    intro i
    have id : i.val≤d := Nat.le_of_lt_succ i.isLt
    have eq := formula i.val id
    have h := hk i.val id
    refine ⟨eq ▸ h,?_⟩
    have fix (a b) (la : 2≤a ∧ a≤M) (lb : 2≤b ∧ b≤M) (same : a=b) : state P hm a la=state P hm b lb := by subst b;rfl
    exact (fix _ _ _ _ eq).trans ((atI i id).trans (congrArg F.val (show slot i=i from Fin.ext (min_eq_left id))))
  rcases flags (P.upper (P.rank 1)) with dec|dec
  · have inc (i) (id : i<d) : k (i+1)=k i+1 ∧ P.rank 1<P.rank (k i) ∧ P.rank 1<P.rank (k (i+1)) := by
      simpa [dec] using transit i id
    have formula (i) (id : i≤d) : k i=k 0+i := by
      induction i with
      | zero => simp
      | succ i ih => rw [(inc i (by omega)).1,ih (by omega)];omega
    have diag := formula d le_rfl
    have ends := (ordinary_spanning hm _ _ (show k 0<k d by omega)).mp bd
    apply complete _ (by omega) (by intro i id;rw [sweep,dec,formula i id,ends.1];simp)
    intro z zl zm
    have id : z-2<d := by omega
    have a := (inc (z-2) id).2
    have e := formula (z-2) id.le
    have b := formula (z-2+1) (by omega)
    rwa [show k (z-2)=z by omega,show k (z-2+1)=z+1 by omega] at a
  · have decs (i) (id : i<d) : k i=k (i+1)+1 ∧ P.rank 1<P.rank (k (i+1)) ∧ P.rank 1<P.rank (k i) := by
      simpa [dec] using transit i id
    have formula (i) (id : i≤d) : k i+i=k 0 := by
      induction i with
      | zero => simp
      | succ i ih => have := (decs i (by omega)).1; have := ih (by omega);omega
    have diag := formula d le_rfl
    have ends := (ordinary_spanning hm _ _ (show k d<k 0 by omega)).mp (fun e a b=>bd e b a)
    apply complete _ (by omega) (by intro i id;simp only [sweep,dec,if_true];have := formula i id;omega)
    intro z zl zm
    have id : M-z-1<d := by omega
    have a := (decs (M-z-1) id).2
    have e := formula (M-z-1) id.le
    have b := formula (M-z-1+1) (by omega)
    rwa [show k (M-z-1)=z+1 by omega,show k (M-z-1+1)=z by omega] at a
theorem necessary {M d u p} (hm : 3≤M) (hd : 0<d) (F : LowerPath M u p d) : p=1 ∧ d=M-2 := by
  let slot (i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩
  let f (i : ℕ) := F.val (slot i)
  have move (i) (id : i<d) : LowerStep u p (f i) (f (i+1)) := by
    grind
  have span : Spanning (f 0) (f d) := by simpa [f,slot,Fin.last] using F.property.1
  obtain ⟨q,qi,ex⟩ := move 0 hd
  have bd := side_fixed span move hd qi ex
  obtain ⟨P,same,zero,one⟩ := exists_at_edge (by omega : 1≤M) bd
  subst u; subst p
  have base : P.rank 0<P.rank 1 := by rw [zero,one];exact q.ai
  rw [←one] at F ⊢
  have all := direction P hm hd base F
  exact ⟨all.2.1,all.2.2.1⟩
private noncomputable def canonical {M} (P : Numbering (M+1)) (hm : 3≤M) (zero : P.rank 0=0) (one : P.rank 1=1) :
    LowerPath M P.upper (P.rank 1) (M-2) := by
  have ok (i : Fin (M-2+1)) : 2≤ sweep M (P.upper (P.rank 1)) i ∧ sweep M (P.upper (P.rank 1)) i≤M := by
    have := i.isLt;unfold sweep;split <;> omega
  let F (i : Fin (M-2+1)) := state P hm _ (ok i)
  have st : P.rank 0<P.rank 1 := by omega
  have all := (ordinary_lower_pivot hm P.rank st (fun _ _ a b=>P.inj _ _ (by omega) (by omega))
      (fun r rM=>by obtain ⟨x,hx,e⟩ := P.onto r (by omega);exact ⟨x,by omega,e⟩)).mpr ⟨zero,one⟩
  refine ⟨F,?_,?_⟩
  · apply (state_spanning P _ _).mpr
    have full := (ordinary_spanning hm (k:=2) (l:=M) ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩ (by omega)).mpr ⟨rfl,rfl⟩
    have rev : Spanning (ordinaryState hm M _) (ordinaryState hm 2 _) := fun e a b=>full e b a
    rcases flags (P.upper (P.rank 1)) with b|b
    · simpa [sweep,b,show 2+(M-2)=M by omega] using full
    · simpa [sweep,b,show M-(M-2)=2 by omega] using rev
  · intro i id
    apply (step_iff P hm _ _ st).mpr
    rcases flags (P.upper (P.rank 1)) with b|b
    · left
      simp only [sweep,b,Bool.false_eq_true,if_false,true_and]
      exact ⟨by omega,all (2+i) (by omega) (by omega)⟩
    · right
      simp only [sweep,b,if_true,true_and]
      have each := all (M-(i+1)) (by omega) (by omega)
      rw [show M-(i+1)+1=M-i by omega] at each
      exact ⟨by omega,each⟩
theorem lower_card {M d} (hm : 3≤M) (hd : 0<d) (u : ℕ→Bool) (p : ℕ) :
    Nat.card (LowerPath M u p d)=if p=1 ∧ d=M-2 then 1 else 0 := by
  classical
  split
  · rename_i yes
    obtain ⟨rfl,rfl⟩ := yes
    obtain ⟨P,same,zero,one⟩ := exists_at_edge (by omega : 1≤M) (first_edge (by omega : 1≤M) u)
    subst u
    suffices target : Nat.card (LowerPath M P.upper (P.rank 1) (M-2))=1 by simpa only [one] using target
    let w := canonical P hm zero one
    haveI : Nonempty (LowerPath M P.upper (P.rank 1) (M-2)) := ⟨w⟩
    haveI : Subsingleton (LowerPath M P.upper (P.rank 1) (M-2)) := ⟨by
      intro f g
      have first := (direction P hm hd (by omega) f).2.2.2
      have second := (direction P hm hd (by omega) g).2.2.2
      apply Subtype.ext;funext i
      obtain ⟨_,a⟩ := first i; obtain ⟨_,b⟩ := second i;exact a.symm.trans b⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  · rename_i neg
    haveI : IsEmpty (LowerPath M u p d) := ⟨fun F=>neg (necessary hm hd F)⟩
    exact Nat.card_of_isEmpty
end Polygon.Ordinary

namespace Polygon.Ordinary
open Reading Local
def DualArcs (M : ℕ) (u v : ℕ→Bool) := ∀ x≤M, v (M-x)=!(u x)
def dualArc (M : ℕ) (u : ℕ→Bool) (x : ℕ) := !(u (M-x))
theorem dual_arcs (M) (u) : DualArcs M u (dualArc M u) := by
  intro x xm; simp [dualArc,show M-(M-x)=x by omega]
theorem DualArcs.swap {M u v} (arc : DualArcs M u v) : DualArcs M v u := by
  intro x xm
  have h := arc (M-x) (by omega)
  rw [show M-(M-x)=x by omega] at h
  rw [h,Bool.not_not]
private theorem dual_position {M u v} (arc : DualArcs M u v) {x} (xm : x≤M) :
    position M v (M-x)=Cyclic.shift (2*M+2) (M+1) (position M u x) := by
  unfold position Cyclic.shift
  rw [arc x xm]
  cases u x <;> simp <;> split <;> omega
theorem dual_cross {M u v} (arc : DualArcs M u v) {e f} (ve : Valid M e) (vf : Valid M f) :
    Crosses M v (mirror M e) (mirror M f) ↔ Crosses M u e f := by
  obtain ⟨a,b⟩ := e;obtain ⟨x,y⟩ := f
  obtain ⟨ab,bm⟩ := ve; obtain ⟨xy,ym⟩ := vf
  change a<b at ab;change b≤M at bm;change x<y at xy;change y≤M at ym
  have pos (r : ℕ) (rm : r≤M) : position M u r<2*M+2 := by unfold position;split <;> omega
  have shift := (Cyclic.rot_cross (s:=M+1) (by omega) (pos a (by omega)) (pos b bm)
    (pos x (by omega)) (pos y ym)).symm.trans positioned_sorted
  change Alternates (position M v (M-b)) (position M v (M-a)) (position M v (M-y)) (position M v (M-x)) ↔ _
  rw [dual_position arc bm,dual_position arc (by omega : a≤M),dual_position arc ym,dual_position arc (by omega : x≤M)]
  exact ⟨fun z=>shift.mpr (alternates_swap₁ (alternates_swap₂ z)),fun z=>alternates_swap₁ (alternates_swap₂ (shift.mp z))⟩
def dualTri {M u v} (arc : DualArcs M u v) (T : Triangulation M u) : Triangulation M v where
  edges := mirror M '' T.edges
  valid := by rintro _ ⟨e,he,rfl⟩; exact mirror_valid (T.valid _ he)
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩ cr
    exact T.compatible _ he _ hf ((dual_cross arc (T.valid _ he) (T.valid _ hf)).mp cr)
  maximal := by
    intro e ve safe
    refine ⟨mirror M e,T.maximal _ (mirror_valid ve) ?_,mirror_back ve⟩
    intro f hf cross
    have ch := (dual_cross arc (mirror_valid ve) (T.valid _ hf)).mpr cross
    rw [mirror_back ve] at ch
    exact safe _ ⟨f,hf,rfl⟩ ch
theorem dual_back {M u v} (arc : DualArcs M u v) (T : Triangulation M u) : dualTri arc.swap (dualTri arc T)=T := by
  apply Reading.mono_tri_eq
  rintro _ ⟨_,⟨e,he,rfl⟩,rfl⟩
  rwa [mirror_back (T.valid _ he)]
theorem dual_boundary {M u v} (arc : DualArcs M u v) {e} (b : Boundary M u e) : Boundary M v (mirror M e) := by
  refine ⟨mirror_valid b.1,?_⟩
  intro f vf cross
  exact b.2 _ (mirror_valid vf) ((dual_cross arc b.1 (mirror_valid vf)).mp (by rwa [mirror_back vf]))
theorem dual_spanning {M u v} (arc : DualArcs M u v) {T U : Triangulation M u} (sp : Spanning T U) :
    Spanning (dualTri arc T) (dualTri arc U) := by
  rintro _ ⟨e,he,rfl⟩ ⟨f,hf,eq⟩
  have back := congrArg (mirror M) eq
  rw [mirror_back (T.valid _ he),mirror_back (U.valid _ hf)] at back
  subst f;exact dual_boundary arc (sp _ he hf)
theorem dual_labels {M u v} (arc : DualArcs M u v) (q : Quad M) :
    old v q.opposite=mirror M (old u q) ∧ new v q.opposite=mirror M (new u q) := by
  have ai := q.ai;have ij := q.ij;have jc := q.jc;have cm := q.bound
  have hi := arc q.i (by omega);have hj := arc q.j (by omega)
  cases ei : u q.i <;> cases ej : u q.j <;> simp [old,new,mirror,Quad.opposite,Quad.r,Quad.s,hi,hj,ei,ej]
theorem dual_delta {M u v} (arc : DualArcs M u v) {T U : Triangulation M u} {c}
    (diff : ∀ e, Removed T U e ↔ e=c) (e) : Removed (dualTri arc T) (dualTri arc U) e ↔ e=mirror M c := by
  constructor
  · rintro ⟨⟨f,hf,rfl⟩,no⟩
    exact congrArg _ ((diff _).mp ⟨hf,fun hu=>no ⟨f,hu,rfl⟩⟩)
  · rintro rfl
    have loss := (diff c).mpr rfl
    refine ⟨⟨c,loss.1,rfl⟩,?_⟩
    rintro ⟨g,hg,eq⟩
    have back := congrArg (mirror M) eq
    rw [mirror_back (T.valid _ loss.1),mirror_back (U.valid _ hg)] at back
    exact loss.2 (back ▸ hg)
theorem dual_exchange {M u v} (arc : DualArcs M u v) {q} {T U : Triangulation M u} (ex : ExchangeAt false q T U) :
    ExchangeAt false q.opposite (dualTri arc T) (dualTri arc U) := by
  obtain ⟨a,b⟩ := dual_labels arc q
  simp only [ExchangeAt,orbit,Bool.false_eq_true,if_false,Finset.mem_singleton] at ex ⊢
  rw [a,b]
  exact ⟨dual_delta arc ex.1,dual_delta arc ex.2⟩
def UpperStep {M} (u : ℕ→Bool) (p : ℕ) (S T : Triangulation M u) :=
  ∃ q : Quad M, q.j=p ∧ ExchangeAt false q S T
def UpperPath (M : ℕ) (u : ℕ→Bool) (p d : ℕ) := {F : Fin (d+1)→Triangulation M u //
  Spanning (F 0) (F (Fin.last d)) ∧ ∀ i, ∀ hi : i<d,
    UpperStep u p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
noncomputable def upperEquiv {M u v p d} (arc : DualArcs M u v) (pm : p≤M) :
    UpperPath M u p d ≃ LowerPath M v (M-p) d where
  toFun F := ⟨fun i=>dualTri arc (F.val i),dual_spanning arc F.property.1,by
    intro i hi;obtain ⟨q,qi,ex⟩ := F.property.2 i hi;exact ⟨q.opposite,congrArg (fun x=>M-x) qi,dual_exchange arc ex⟩⟩
  invFun F := ⟨fun i=>dualTri arc.swap (F.val i),dual_spanning arc.swap F.property.1,by
    intro i hi;obtain ⟨q,qi,ex⟩ := F.property.2 i hi;refine ⟨q.opposite,?_,dual_exchange arc.swap ex⟩
    change M-q.i=p;omega⟩
  left_inv F := Subtype.ext (funext (fun i=>dual_back arc (F.val i)))
  right_inv F := Subtype.ext (funext (fun i=>dual_back arc.swap (F.val i)))
theorem upper_card {M d} (hm : 3≤M) (hd : 0<d) (u : ℕ→Bool) (p : ℕ) :
    Nat.card (UpperPath M u p d)=if p=M-1 ∧ d=M-2 then 1 else 0 := by
  by_cases pm : p≤M
  · rw [Nat.card_congr (upperEquiv (dual_arcs M u) pm),lower_card hm hd]
    split_ifs <;> omega
  · haveI : IsEmpty (UpperPath M u p d) := ⟨by
      intro F;obtain ⟨q,qi,_⟩ := F.property.2 0 hd;have := q.jc;have := q.bound;omega⟩
    rw [Nat.card_of_isEmpty,if_neg (by omega)]
end Polygon.Ordinary

namespace Local
open Polygon
def bits : List ℕ → ℕ
  | [] => 0
  | i::r => 2^i ||| bits r
@[simp] theorem bits_test (r : List ℕ) (i : ℕ) : (bits r).testBit i = true ↔ i∈r := by
  induction r with
  | nil => simp [bits]
  | cons a r ih =>
    simp only [bits,Nat.testBit_lor,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl
def number (M : ℕ) (e : Chord) := (M+1)*e.1+e.2
theorem number_inj {M} {e f : Chord} (he : Valid M e) (hf : Valid M f) (h : number M e=number M f) :
    e=f := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  have hb : b < M+1 := Nat.lt_succ_of_le he.2
  have hy : y < M+1 := Nat.lt_succ_of_le hf.2
  unfold number at h
  have h₁ := congrArg (· / (M+1)) h
  have h₂ := congrArg (· % (M+1)) h
  simp [Nat.mul_add_div,Nat.mul_add_mod,Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hy,
    Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hy] at h₁ h₂
  exact Prod.ext h₁ h₂
def pack (M : ℕ) (E : Finset Chord) := bits ((E.image (number M)).sort (· ≤ ·))
def fastPack (M : ℕ) (E : Finset Chord) :=
  bits (((chordList M).filter fun e => decide (e∈E)).map (number M))
theorem fastPack_eq {M E} (hE : ∀ e∈E, Valid M e) : fastPack M E=pack M E := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [fastPack,pack,bits_test,Finset.mem_sort,Finset.mem_image,List.mem_map,List.mem_filter,
    mem_chordList,decide_eq_true_eq]
  exact ⟨fun ⟨e,⟨_,he⟩,eq⟩ => ⟨_,he,eq⟩,fun ⟨e,he,eq⟩ => ⟨_,⟨hE _ he,he⟩,eq⟩⟩
theorem pack_test {M E} (hE : ∀ e∈E, Valid M e) {e} (he : Valid M e) :
    (pack M E).testBit (number M e) = true ↔ e∈E := by
  simp only [pack,bits_test,Finset.mem_sort,Finset.mem_image]
  exact ⟨fun ⟨f,hf,hn⟩ => number_inj (hE _ hf) he hn ▸ hf,fun h => ⟨_,h,rfl⟩⟩
theorem pack_inj {M E F} (hE : ∀ e∈E, Valid M e) (hF : ∀ e∈F, Valid M e) :
    pack M E = pack M F ↔ E=F := by
  refine ⟨fun h => Finset.Subset.antisymm ?_ ?_,congrArg _⟩
  · intro e he
    have h' := (pack_test hE (hE _ he)).mpr he
    rw [h] at h'
    exact (pack_test hF (hE _ he)).mp h'
  · intro e he
    have h' := (pack_test hF (hF _ he)).mpr he
    rw [←h] at h'
    exact (pack_test hE (hF _ he)).mp h'
def minus (a b : ℕ) := a ^^^ (a &&& b)
theorem pack_sdiff {M E F} (hE : ∀ e∈E, Valid M e) (hF : ∀ e∈F, Valid M e) :
    pack M (E \ F)=minus (pack M E) (pack M F) := by
  have any (S : Finset Chord) (i) : (pack M S).testBit i = true ↔ ∃ x∈S, number M x = i := by
    simp only [pack,bits_test,Finset.mem_sort,Finset.mem_image]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases ex : ∃ e, Valid M e ∧ number M e = i
  · obtain ⟨e,he,rfl⟩ := ex
    have t (S : Finset Chord) (hS : ∀ f∈S, Valid M f) :
        (pack M S).testBit (number M e) = decide (e∈S) :=
      Bool.eq_iff_iff.mpr ((pack_test hS he).trans (by simp))
    rw [minus,Nat.testBit_xor,Nat.testBit_land,t E hE,t F hF,t (E \ F) (fun f hf => hE f (Finset.mem_sdiff.mp hf).1)]
    by_cases x : e∈E <;> by_cases y : e∈F <;> simp [x,y]
  · have z (S : Finset Chord) (hS : ∀ f∈S, Valid M f) : (pack M S).testBit i = false := by
      grind
    rw [minus,Nat.testBit_xor,Nat.testBit_land,z E hE,z F hF,z (E \ F) (fun f hf => hE _ (Finset.mem_sdiff.mp hf).1)]
    rfl
private theorem old_valid {M} (u) (q : Quad M) : Valid M (old u q) := by
  have h := q.bounds u
  cases e : u q.i <;> simp [old,e,Valid] <;> omega
private theorem new_valid {M} (u) (q : Quad M) : Valid M (new u q) := by
  have h := q.bounds u
  cases e : u q.i <;> simp [new,e,Valid] <;> omega
private theorem orbit_valid {M c e} (h : Valid M e) : ∀ f∈orbit M c e, Valid M f := by
  grind [orbit, reflected, Valid]
structure Rule where
  lost : ℕ
  gained : ℕ
  label : ℕ
deriving DecidableEq, Repr, Inhabited
def orbitBits (M : ℕ) (c : Bool) (e : Chord) :=
  2^(number M e) ||| (if c then 2^(number M (reflected M e)) else 0)
theorem orbitBits_eq (M : ℕ) (c : Bool) (e : Chord) : orbitBits M c e=pack M (orbit M c e) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  cases c <;> simp [orbitBits,pack,bits_test,orbit,Nat.testBit_two_pow]
  · exact eq_comm
  · exact or_congr eq_comm eq_comm
def rule {M} (u : ℕ → Bool) (c : Bool) (q : Quad M) : Rule :=
  ⟨orbitBits M c (old u q),orbitBits M c (new u q),
    2^q.i ||| 2^(if c then M-q.j else M+1+q.j)⟩
def rules (M : ℕ) (u) (c) := ((quadList M).map (rule u c)).eraseDups
theorem exchange_iff_packed {M u} (c : Bool) (q : Quad M) (T U : Triangulation M u) :
    ExchangeAt c q T U ↔
      minus (pack M (code T)) (pack M (code U))=(rule u c q).lost ∧
      minus (pack M (code U)) (pack M (code T))=(rule u c q).gained := by
  have hv (V : Triangulation M u) : ∀ e∈code V, Valid M e := fun e he => V.valid e ((mem_code V _).mp he)
  have sd (V W : Triangulation M u) : ∀ e∈code V \ code W, Valid M e :=
    fun e he => hv V _ (Finset.mem_sdiff.mp he).1
  rw [exchange_iff_code]
  simp only [encodedAt,rule,orbitBits_eq,←pack_sdiff (hv T) (hv U),←pack_sdiff (hv U) (hv T)]
  rw [pack_inj (sd T U) (orbit_valid (old_valid u q)),pack_inj (sd U T) (orbit_valid (new_valid u q))]
theorem rule_label {M u c} (q : Quad M) (k : ℕ) : (rule u c q).label.testBit k = true ↔ k ∈ pivots c q := by
  grind [rule, pivots]
end Local

namespace Reading
open Polygon Local
private theorem sorted_endpoints {M} (u : ℕ→Bool) (q : Quad M) :
    (q.a,q.i,q.j,q.c) = (min (old u q).1 (new u q).1,max (old u q).1 (new u q).1,
      min (old u q).2 (new u q).2,max (old u q).2 (new u q).2) := by
  have ai := q.ai; have jc := q.jc
  cases hi : u q.i <;> cases hj : u q.j <;> simp [old,new,Quad.r,Quad.s,hi,hj] <;> omega
theorem quad_of_diagonals {M u} {q r : Quad M} (lo : old u q=old u r) (hi : new u q=new u r) : q=r := by
  have sorted := sorted_endpoints u q
  rw [lo,hi,←sorted_endpoints u r] at sorted
  cases q; cases r
  simp only [Prod.mk.injEq] at sorted
  obtain ⟨rfl,rfl,rfl,rfl⟩ := sorted
  rfl
theorem ordinary_quad_unique {M u} {S T : Triangulation M u} {q r : Quad M}
    (a : ExchangeAt false q S T) (b : ExchangeAt false r S T) : q=r := by
  apply quad_of_diagonals (u:=u)
  · have h := (b.1 _).mp ((a.1 _).mpr (by simp [orbit] : old u q∈orbit M false (old u q)))
    simpa [orbit] using h
  · have h := (b.2 _).mp ((a.2 _).mpr (by simp [orbit] : new u q∈orbit M false (new u q)))
    simpa [orbit] using h
private theorem mixed_impossible_or_fixed {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {S T : Triangulation (2*h-1) u} (ss : Symmetric S) (st : Symmetric T) {q : Quad (2*h-1)}
    (e : ExchangeAt true q S T) :
    (mirror (2*h-1) (old u q)=old u q ∧ mirror (2*h-1) (new u q)=new u q) ∨
      ¬Crosses (2*h-1) u (mirror (2*h-1) (old u q)) (new u q) := by
  rcases exchange_named hh arc ss st e with ⟨flip,up⟩|⟨W,f,g,first,second⟩
  · left
    have one := forward_change flip up
    have o := (e.1 _).mpr (same_orbit.mpr (Or.inr rfl))
    have n := (e.2 _).mpr (same_orbit.mpr (Or.inr rfl))
    exact ⟨changed_only one o.1 o.2,gained_only one n.2 n.1⟩
  · have a := forward_change f first
    have b := forward_change g second
    rw [(op_labels arc.opposite q).1,(op_labels arc.opposite q).2] at b
    exact Or.inr (W.compatible _ b.old_s _ a.new_t)
theorem signed_quad_unique {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {S T : Triangulation (2*h-1) u} (ss : Symmetric S) (st : Symmetric T) {q r : Quad (2*h-1)}
    (a : ExchangeAt true q S T) (b : ExchangeAt true r S T) : r=q ∨ r=q.opposite := by
  have o := same_orbit.mp ((a.1 _).mp ((b.1 _).mpr (same_orbit.mpr (Or.inl rfl))))
  have n := same_orbit.mp ((a.2 _).mp ((b.2 _).mpr (same_orbit.mpr (Or.inl rfl))))
  have v := T.valid _ (((a.2 _).mpr (same_orbit.mpr (Or.inl rfl))).1)
  have qo := op_labels arc.opposite q
  have ro := op_labels arc.opposite r
  rcases o with o|o <;> rcases n with n|n
  · exact Or.inl (quad_of_diagonals o n)
  · rcases mixed_impossible_or_fixed hh arc ss st a with fix|no
    · exact Or.inl (quad_of_diagonals o (n.trans fix.2))
    · have c := old_cross_new u r.opposite
      rw [ro.1,ro.2,o,n,mirror_back v] at c; exact (no c).elim
  · rcases mixed_impossible_or_fixed hh arc ss st a with fix|no
    · exact Or.inl (quad_of_diagonals (o.trans fix.1) n)
    · have c := old_cross_new u r
      rw [o,n] at c; exact (no c).elim
  · exact Or.inr (quad_of_diagonals (o.trans qo.1.symm) (n.trans qo.2.symm))
theorem signed_label_unique {h u} (hh : 0<h) (arc : OppositeArcs h u) {S T : Triangulation (2*h-1) u}
    (ss : Symmetric S) (st : Symmetric T) {q r : Quad (2*h-1)}
    (a : ExchangeAt true q S T) (b : ExchangeAt true r S T) : (rule u true q).label=(rule u true r).label := by
  rcases signed_quad_unique hh arc ss st a b with rfl|rfl
  · rfl
  · apply Nat.eq_of_testBit_eq; intro i; apply Bool.eq_iff_iff.mpr
    rw [rule_label,rule_label]
    have bound := q.bound; have ij := q.ij; have jc := q.jc
    simp [pivots,Quad.opposite,show 2*h-1-(2*h-1-q.i)=q.i by omega,or_comm]
end Reading

namespace Polygon
open Reading Local
theorem path_projection {h j i} (lo : 2≤j) (hi : j<h) (ih : i≤h) :
    projected h (pathLift lo hi i ih) = (fanCore j lo hi).edges := by
  unfold pathLift; split
  · exact leftLift_projection _ _ _
  · exact rightLift_projection _ _ _
theorem path_index_unique {h j t s} (lo : 2≤j) (hi : j<h) (th : t≤h) (sh : s≤h)
    (same : pathLift lo hi t th=pathLift lo hi s sh) : t=s := by
  unfold pathLift at same
  split at same <;> split at same
  · rename_i tj sj
    have eq := branch_apex_unique lo hi (indexAt_ok lo hi ⟨t,tj⟩) (indexAt_ok lo hi ⟨s,sj⟩) same
    have iid := (indexAt_bijective lo hi).1 (a₁:=⟨t,tj⟩) (a₂:=⟨s,sj⟩) (Subtype.ext eq)
    exact congrArg Fin.val iid
  · rename_i tj sj
    exact (branches_distinct lo hi (indexAt_ok lo hi ⟨t,tj⟩)
      (indexAt_ok (by omega : 2≤h+1-j) (by omega : h+1-j<h) ⟨h-s,by omega⟩) same).elim
  · rename_i tj sj
    exact (branches_distinct lo hi (indexAt_ok lo hi ⟨s,sj⟩)
      (indexAt_ok (by omega : 2≤h+1-j) (by omega : h+1-j<h) ⟨h-t,by omega⟩) same.symm).elim
  · rename_i tj sj
    unfold rightLift at same
    have eq := congrArg (reflected (h+1) (by omega : h+1≤2*h-1)) same
    rw [reflected_involutive,reflected_involutive] at eq
    have lk := indexAt_ok (by omega : 2≤h+1-j) (by omega : h+1-j<h) (⟨h-t,by omega⟩ : Fin (h+1-j))
    have rk := indexAt_ok (by omega : 2≤h+1-j) (by omega : h+1-j<h) (⟨h-s,by omega⟩ : Fin (h+1-j))
    have index := branch_apex_unique (by omega : 2≤h+1-j) (by omega : h+1-j<h) lk rk eq
    have id := (indexAt_bijective (by omega : 2≤h+1-j) (by omega : h+1-j<h)).1
      (a₁:=⟨h-t,by omega⟩) (a₂:=⟨h-s,by omega⟩) (Subtype.ext index)
    have val : h-t=h-s := congrArg Fin.val id
    omega
theorem core_index_unique {h j k} (lo : 2≤j) (hi : j<h) (kl : 2≤k) (kh : k<h)
    (eq : (fanCore j lo hi).edges=(fanCore k kl kh).edges) : j=k := by
  have same : fanEdges (h-1) (j-1)=fanEdges (h-1) (k-1) := by
    ext ⟨a,b⟩
    by_cases bh : b≤h-1
    · exact (mem_glue_lower (by omega : 0<h-1) (doubleFan (j-1) (by omega) (by omega : j-1<h-1)) bh).symm.trans
        ((Set.ext_iff.mp eq _).trans (mem_glue_lower (by omega : 0<h-1) (doubleFan (k-1) (by omega) (by omega : k-1<h-1)) bh))
    · rw [fanMembership,fanMembership]; omega
  have v := fan_unique_index (by constructor <;> omega : 1≤j-1 ∧ j-1<h-1)
    (by constructor <;> omega : 1≤k-1 ∧ k-1<h-1) same
  omega
theorem spanning_push {h} (hh : 0<h) (P : RankedPolygon h) (T U : Half (2*h-1)) :
    Spanning (pushTri hh P T) (pushTri hh P U) ↔ Spanning T U := by
  constructor
  · intro sp e he hf
    exact (pull_boundary_iff hh P (T.valid _ he)).mpr (sp _ ⟨e,he,rfl⟩ ⟨e,hf,rfl⟩)
  · rintro sp _ ⟨e,he,rfl⟩ hu
    have mem : e∈(pullTri hh P (pushTri hh P U)).edges := ⟨T.valid _ he,hu⟩
    rw [pull_push] at mem
    exact (pull_boundary_iff hh P (T.valid _ he)).mp (sp _ he mem)
theorem HPivotStep.asymmetric {M u p} (anti : Anti M u) {S T : Triangulation M u}
    (f : HPivotStep u p S T) (r : HPivotStep u p T S) : False := by
  obtain ⟨_,_,_,_,a⟩ := f; obtain ⟨_,_,_,_,b⟩ := r
  exact exchange_asymmetric anti a b
theorem HPivotStep.ne {M u p} {S T : Triangulation M u} (f : HPivotStep u p S T) : S≠T := by
  rintro rfl
  obtain ⟨_,_,_,_,ex⟩ := f
  have loss := (ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))
  exact loss.2 loss.1
noncomputable abbrev hState {h j} (P : RankedPolygon h) (lo : 2≤j) (hi : j<h) (i : ℕ) (ih : i≤h) :=
  pushTri (by omega) P (pathLift lo hi i ih)
def AllowedAt {h} (P : RankedPolygon h) (j i : ℕ) :=
  P.rank 1<P.rank (otherEnds h j i).1 ∧ P.rank 1<P.rank (otherEnds h j i).2
theorem step_indices_iff {h j t s} (P : RankedPolygon h) (arc : OppositeArcs h P.upper)
    (start : P.rank 0<P.rank 1) (small : P.rank 1<h) (lo : 2≤j) (hi : j<h) (th : t≤h) (sh : s≤h) :
    HPivotStep P.upper (P.rank 1) (hState P lo hi t th) (hState P lo hi s sh) ↔
      (P.upper (P.rank 1)=false ∧ s=t+1 ∧ AllowedAt P j t) ∨
      (P.upper (P.rank 1)=true ∧ t=s+1 ∧ AllowedAt P j s) := by
  constructor
  · intro real
    have anchored := real.anchored (by omega) arc
    obtain ⟨q,_,orb⟩ := anchored
    have edges := pull_actual_orbit (by omega) P orb real.ne
      ((symmetric_iff_horizontal _).mp real.1) ((symmetric_iff_horizontal _).mp real.2.1)
    change OrbitAdjacent (pullTri _ P (pushTri _ P _)) (pullTri _ P (pushTri _ P _)) at edges
    rw [pull_push,pull_push] at edges
    rcases lt_trichotomy t s with lt|eq|gt
    · have step := (pathLift_adjacent lo hi lt sh).mp edges
      subst s
      have ok := actual_step_admissible lo hi (by omega) P start small (Or.inl (real.anchored (by omega) arc))
      have can := canonical_pivot_step lo hi (by omega) P start ok.1 ok.2
      cases direction : P.upper (P.rank 1) with
      | false => exact Or.inl ⟨rfl,rfl,ok⟩
      | true => rw [direction] at can; exact (real.asymmetric arc.opposite can).elim
    · subst s; exact (real.ne rfl).elim
    · have step := (pathLift_adjacent lo hi gt th).mp ⟨edges.2,edges.1⟩
      subst t
      have ok := actual_step_admissible lo hi (by omega) P start small (Or.inr (real.anchored (by omega) arc))
      have can := canonical_pivot_step lo hi (by omega) P start ok.1 ok.2
      cases direction : P.upper (P.rank 1) with
      | false => rw [direction] at can; exact (real.asymmetric arc.opposite can).elim
      | true => exact Or.inr ⟨rfl,rfl,ok⟩
  · rintro (⟨dir,eq,ok⟩|⟨dir,eq,ok⟩)
    · subst s
      simpa only [dir,Bool.false_eq_true,if_false] using canonical_pivot_step lo hi (by omega) P start ok.1 ok.2
    · subst t
      simpa only [dir,if_true] using canonical_pivot_step lo hi (by omega) P start ok.1 ok.2
end Polygon

namespace Polygon
open Reading
structure Traversal {h} (P : RankedPolygon h) (d : ℕ) where
  j : ℕ
  t : ℕ
  s : ℕ
  jl : 2≤j
  jh : j<h
  ts : t<s
  sh : s≤h
  length_eq : s-t=d
  spanning : Spanning (pathLift jl jh t (ts.le.trans sh)) (pathLift jl jh s sh)
  allowed : Admissible P j t s
theorem traversal_ext {h d} {P : RankedPolygon h} {v w : Traversal P d}
    (j : v.j=w.j) (t : v.t=w.t) (s : v.s=w.s) : v=w := by
  cases v; cases w; cases j; cases t; cases s; rfl
noncomputable def traversalEquiv {h d} (P : RankedPolygon h) :
    Traversal P d ≃ {w // w ∈ RankedData P d} where
  toFun w := ⟨(w.j,w.t,w.s),⟨w.jl,w.jh,w.ts,w.sh,w.length_eq,w.spanning⟩,w.allowed⟩
  invFun w :=
    { j := w.1.1, t := w.1.2.1, s := w.1.2.2
      jl := by obtain ⟨z,_⟩ := w.2.1; exact z
      jh := by obtain ⟨_,z,_⟩ := w.2.1; exact z
      ts := by obtain ⟨_,_,z,_⟩ := w.2.1; exact z
      sh := by obtain ⟨_,_,_,z,_⟩ := w.2.1; exact z
      length_eq := by obtain ⟨_,_,_,_,z,_⟩ := w.2.1; exact z
      spanning := by obtain ⟨_,_,_,_,_,z⟩ := w.2.1; exact z
      allowed := w.2.2 }
  left_inv _ := traversal_ext rfl rfl rfl
  right_inv _ := Subtype.ext rfl
def GenuinePath {h} (P : RankedPolygon h) (d : ℕ) :=
  {F : Fin (d+1) → Triangulation (2*h-1) P.upper //
    Spanning (F 0) (F (Fin.last d)) ∧ ∀ i, ∀ hi : i<d,
      HPivotStep P.upper (P.rank 1) (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
def Traversal.position {h d} {P : RankedPolygon h} (w : Traversal P d) (i : ℕ) :=
  if P.upper (P.rank 1) then w.s-i else w.t+i
theorem Traversal.position_le {h d} {P : RankedPolygon h} (w : Traversal P d) {i} (id : i≤d) :
    w.position i≤h := by
  have lim := w.sh; have len := w.length_eq; have ts := w.ts
  unfold Traversal.position; split <;> omega
noncomputable def Traversal.path {h d} {P : RankedPolygon h} (arc : OppositeArcs h P.upper)
    (start : P.rank 0<P.rank 1) (low : P.rank 1<h) (w : Traversal P d) : GenuinePath P d := by
  let F (i : Fin (d+1)) := hState P w.jl w.jh (w.position i) (w.position_le (i:=i.val) (Nat.le_of_lt_succ i.isLt))
  refine ⟨F,?_,?_⟩
  · apply (spanning_push _ P _ _).mpr
    have len := w.length_eq; have ts := w.ts
    cases dir : P.upper (P.rank 1)
    · simpa [Traversal.position,dir,show w.t+d=w.s by omega] using w.spanning
    · have rev : Spanning (pathLift w.jl w.jh w.s w.sh) (pathLift w.jl w.jh w.t (w.ts.le.trans w.sh)) :=
        fun e a b => w.spanning e b a
      simpa [Traversal.position,dir,show w.s-d=w.t by omega] using rev
  · intro i id
    apply (step_indices_iff P arc start low w.jl w.jh _ _).mpr
    have len := w.length_eq; have ts := w.ts
    cases dir : P.upper (P.rank 1)
    · left
      simp only [dir,Traversal.position,Bool.false_eq_true,if_false,true_and]
      exact ⟨by omega,w.allowed (w.t+i) (by omega) (by omega)⟩
    · right
      simp only [dir,Traversal.position,if_true,true_and]
      exact ⟨by omega,w.allowed (w.s-(i+1)) (by omega) (by omega)⟩
theorem Traversal.path_injective {h d} {P : RankedPolygon h} (arc : OppositeArcs h P.upper)
    (start : P.rank 0<P.rank 1) (low : P.rank 1<h) : Function.Injective (Traversal.path (d:=d) arc start low) := by
  intro w v eq
  have index (i : Fin (d+1)) :
      pathLift w.jl w.jh (w.position i) (w.position_le (i:=i.val) (Nat.le_of_lt_succ i.isLt)) =
      pathLift v.jl v.jh (v.position i) (v.position_le (i:=i.val) (Nat.le_of_lt_succ i.isLt)) := by
    have f := congrArg (fun F : GenuinePath P d => pullTri (by have := w.jl;have := w.jh;omega) P (F.1 i)) eq
    change pullTri (by omega) P (pushTri (by omega) P _) = pullTri (by omega) P (pushTri (by omega) P _) at f
    simpa only [pull_push] using f
  have core := congrArg (projected h) (index 0)
  rw [path_projection,path_projection] at core
  have jeq := core_index_unique w.jl w.jh v.jl v.jh core
  have point (i : Fin (d+1)) : w.position i=v.position i := by
    have join (j k : ℕ) (jl : 2≤j) (jh : j<h) (kl : 2≤k) (kh : k<h) (same : j=k)
        (x y : ℕ) (xh : x≤h) (yh : y≤h) (z : pathLift jl jh x xh=pathLift kl kh y yh) : x=y := by
      subst k
      exact path_index_unique jl jh xh yh z
    exact join _ _ w.jl w.jh v.jl v.jh jeq _ _ _ _ (index i)
  have first := point 0
  have last := point (Fin.last d)
  have wl := w.length_eq; have wt := w.ts; have vl := v.length_eq; have vt := v.ts
  cases dir : P.upper (P.rank 1) <;> simp [Traversal.position,dir] at first last <;> apply traversal_ext jeq <;> omega
private theorem trace_segment {α} {R : α→α→Prop} (f : ℕ→α) {d}
    (step : ∀ k<d, R (f k) (f (k+1))) (a b) (ab : a≤b) (bd : b≤d) :
    Relation.ReflTransGen R (f a) (f b) := by
  have aux (n : ℕ) (hn : a+n≤d) : Relation.ReflTransGen R (f a) (f (a+n)) := by
    induction n with
    | zero => simp only [Nat.add_zero]; exact .refl
    | succ n ih => exact (ih (by omega)).tail (step _ (by omega))
  simpa [show a+(b-a)=b by omega] using aux (b-a) (by omega)
theorem Traversal.path_surjective {h d} (hh : 3≤h) (hd : 0<d) {P : RankedPolygon h}
    (arc : OppositeArcs h P.upper) (start : P.rank 0<P.rank 1) (low : P.rank 1<h) :
    Function.Surjective (Traversal.path (d:=d) arc start low) := by
  classical
  rintro ⟨F,span,steps⟩
  let slot (i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩
  let f i := F (slot i)
  have real (i) (hi : i<d) : HPivotStep P.upper (P.rank 1) (f i) (f (i+1)) := by
    grind
  have move (i) (hi : i<d) := (real i hi).anchored (by omega) arc
  have seg (a b : ℕ) (ab : a≤b) (bd : b≤d) := trace_segment f move a b ab bd
  have full : Relation.TransGen (Anchored (P.rank 1)) (f 0) (f d) :=
    Relation.TransGen.head' (move 0 hd) (seg 1 d (by omega) le_rfl)
  have ends : Spanning (f 0) (f d) := by simpa [f,slot,Fin.last] using span
  have sym (i) (id : i≤d) : HorizontalSymmetric (f i) := by
    apply (symmetric_iff_horizontal _).mp
    by_cases strict : i<d
    · exact (real i strict).1
    · have last := (real (i-1) (by omega)).2.1
      simpa [show i-1+1=i by omega] using last
  obtain ⟨j,jl,jh,nodes⟩ := fixed_path_positions hh P start low full ends (sym 0 (by omega))
  have has (i) (hi : i≤d) := nodes (sym i hi) (seg 0 i (by omega) hi) (seg i d hi le_rfl)
  let pos (i : ℕ) := if hi : i≤d then Classical.choose (has i hi) else 0
  have atI (i) (hi : i≤d) : ∃ p : pos i≤h, hState P jl jh (pos i) p=f i := by
    simpa only [pos,dif_pos hi] using Classical.choose_spec (has i hi)
  have bound (i) (hi : i≤d) : pos i≤h := (atI i hi).choose
  have located (i) (hi : i≤d) : hState P jl jh (pos i) (bound i hi)=f i := (atI i hi).choose_spec
  have advance (i) (hi : i<d) := (step_indices_iff P arc start low jl jh
      (bound i hi.le) (bound (i+1) (by omega))).mp (by rw [located i hi.le,located (i+1) (by omega)]; exact real i hi)
  have boundary : Spanning (pathLift jl jh (pos 0) (bound 0 (by omega))) (pathLift jl jh (pos d) (bound d le_rfl)) := by
    apply (spanning_push (by omega) P _ _).mp
    change Spanning (hState P jl jh (pos 0) _) (hState P jl jh (pos d) _)
    rw [located 0 (by omega),located d le_rfl]
    exact ends
  have finish (w : Traversal P d) (jEq : w.j=j) (coords : ∀ i≤d, w.position i=pos i) :
      ∃ v : Traversal P d, v.path arc start low=⟨F,span,steps⟩ := by
    refine ⟨w,Subtype.ext (funext fun i => ?_)⟩
    have id : (i:ℕ)≤d := by have := i.isLt; omega
    have loc := located (i:ℕ) id
    have val : f i=F i := congrArg F (show slot i=i from Fin.ext (min_eq_left id))
    have equal (k k' x y : ℕ) (a : 2≤k) (b : k<h) (a' : 2≤k') (b' : k'<h)
        (xh : x≤h) (yh : y≤h) (ek : k=k') (ex : x=y) : hState P a b x xh=hState P a' b' y yh := by subst k';subst y;rfl
    exact (equal _ _ _ _ w.jl w.jh jl jh _ _ jEq (coords i id)).trans (loc.trans val)
  cases dir : P.upper (P.rank 1)
  · have forward (i) (id : i<d) : pos (i+1)=pos i+1 ∧ AllowedAt P j (pos i) := by simpa [dir] using advance i id
    have formula (i) (id : i≤d) : pos i=pos 0+i := by
      induction i with
      | zero => simp
      | succ i ih => rw [(forward _ (by omega)).1,ih (by omega)]; omega
    let w : Traversal P d :=
      { j:=j,t:=pos 0,s:=pos d,jl:=jl,jh:=jh,ts:=by have := formula d le_rfl;omega,sh:=bound d le_rfl
        length_eq:=by have := formula d le_rfl;omega
        spanning:=boundary
        allowed:=by
          intro z lowz highz
          have lim := formula d le_rfl
          have zv := forward (z-pos 0) (by omega)
          have g := formula (z-pos 0) (by omega)
          rw [show pos (z-pos 0)=z by omega] at zv
          exact zv.2 }
    exact finish w rfl (fun i id => by simpa [w,Traversal.position,dir] using (formula i id).symm)
  · have backward (i) (id : i<d) : pos i=pos (i+1)+1 ∧ AllowedAt P j (pos (i+1)) := by simpa [dir] using advance i id
    have formula (i) (id : i≤d) : pos i+i=pos 0 := by
      induction i with
      | zero => simp
      | succ i ih => have k := (backward i (by omega)).1; have f := ih (by omega); omega
    let w : Traversal P d :=
      { j:=j,t:=pos d,s:=pos 0,jl:=jl,jh:=jh,ts:=by have := formula d le_rfl;omega,sh:=bound 0 (by omega)
        length_eq:=by have := formula d le_rfl;omega
        spanning:=fun e x y => boundary e y x
        allowed:=by
          intro z lowz highz
          have lim := formula d le_rfl
          let i := pos 0-z-1
          have id : i<d := by dsimp [i];omega
          have zv := backward i id
          have g := formula (i+1) (by omega)
          rw [show pos (i+1)=z by dsimp [i] at *;omega] at zv
          exact zv.2 }
    exact finish w rfl (fun i id => by dsimp [w,Traversal.position];rw [if_pos dir];have := formula i id;omega)
noncomputable def genuinePathEquiv {h d} (hh : 3≤h) (hd : 0<d) (P : RankedPolygon h)
    (arc : OppositeArcs h P.upper) (start : P.rank 0<P.rank 1) (low : P.rank 1<h) :
    GenuinePath P d ≃ {w // w∈RankedData P d} :=
  (Equiv.ofBijective (Traversal.path arc start low) ⟨Traversal.path_injective arc start low,
    Traversal.path_surjective hh hd arc start low⟩).symm.trans (traversalEquiv P)
end Polygon

namespace Polygon
open Reading Local
theorem exchange_opposite {M u} (anti : Anti M u) {q : Quad M} {S T : Triangulation M u}
    (ex : ExchangeAt true q S T) : ExchangeAt true q.opposite S T := by
  have orient := op_labels anti q
  have a := (ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))
  have b := (ex.2 _).mpr (same_orbit.mpr (Or.inl rfl))
  constructor <;> intro e
  · rw [ex.1,orient.1,same_orbit,same_orbit,mirror_back (S.valid _ a.1),or_comm]
  · rw [ex.2,orient.2,same_orbit,same_orbit,mirror_back (T.valid _ b.1),or_comm]
def FoldedPivotStep {M} (u : ℕ→Bool) (p : ℕ) (S T : Triangulation M u) : Prop :=
  Symmetric S ∧ Symmetric T ∧ ∃ q, p∈pivots true q ∧ ExchangeAt true q S T
theorem folded_step_iff {M u p} (anti : Anti M u) {S T : Triangulation M u} :
    FoldedPivotStep u p S T ↔ HPivotStep u p S T := by
  constructor
  · rintro ⟨hs,ht,q,pivot,ex⟩
    simp only [pivots,if_true,Finset.mem_insert,Finset.mem_singleton] at pivot
    rcases pivot with h|h
    · exact ⟨hs,ht,q,h.symm,ex⟩
    · exact ⟨hs,ht,q.opposite,h.symm,exchange_opposite anti ex⟩
  · rintro ⟨hs,ht,q,rfl,ex⟩
    exact ⟨hs,ht,q,by simp [pivots],ex⟩
def FoldedPivotPath (M : ℕ) (u : ℕ→Bool) (p d : ℕ) :=
  {F : Fin (d+1) → Triangulation M u // Spanning (F 0) (F (Fin.last d)) ∧
    ∀ i, ∀ hi : i<d, FoldedPivotStep u p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
noncomputable def foldedPathEquiv {h} (P : RankedPolygon h) (anti : Anti (2*h-1) P.upper) (d : ℕ) :
    FoldedPivotPath (2*h-1) P.upper (P.rank 1) d ≃ GenuinePath P d :=
  Equiv.subtypeEquivRight fun f => and_congr_right fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => folded_step_iff anti
theorem folded_path_card {h d} (hh : 3≤h) (hd : 0<d) (P : RankedPolygon h)
    (arc : OppositeArcs h P.upper) (st : P.rank 0<P.rank 1) (low : P.rank 1<h) :
    Nat.card (FoldedPivotPath (2*h-1) P.upper (P.rank 1) d) = (RankedData P d).ncard := by
  rw [Set.ncard_def]
  exact Nat.card_congr ((foldedPathEquiv P arc.opposite d).trans (genuinePathEquiv hh hd P arc st low))
theorem admissible_pivot_inventory {n : ℕ} (hn : 2≤n) {u : ℕ→Bool} (decor : OppositeArcs (n+1) u) :
    ∃ P : ℕ→RankedPolygon (n+1),
      (∀ p<n, (P p).upper=u ∧ (P p).rank 1=p+1 ∧ (P p).rank 0<(P p).rank 1) ∧
      ∀ d, ∑ p ∈ Finset.range n, (RankedData (P p) d).ncard =
        if d=n then n+1 else if d=n+1 then n-1 else 0 := by
  classical
  have existsP (p : ℕ) (hp : p<n) :=
    exists_ranked_pivot decor (by omega : 0<p+1) (by omega : p+1<n+1)
  let P (p : ℕ) := if hp : p<n then Classical.choose (existsP p hp) else rankedBoundary decor
  have spec (p) (hp : p<n) : (P p).upper=u ∧ (P p).rank 1=p+1 ∧ (P p).rank 0<(P p).rank 1 := by
    simpa only [P,dif_pos hp] using Classical.choose_spec (existsP p hp)
  refine ⟨P,spec,?_⟩
  intro d
  have count := all_pivot_inventory (by omega : 3≤n+1) P
    (fun p hp => (spec p (by omega)).2.1) (fun p hp => (spec p (by omega)).2.2) d
  simp only [Nat.add_sub_cancel] at count
  rw [count]
  split_ifs <;> omega
theorem opposite_genuine_paths {n d : ℕ} (hn : 2≤n) (hd : 0<d) {u : ℕ→Bool} (decor : OppositeArcs (n+1) u) :
    ∑ p ∈ Finset.range n, Nat.card (FoldedPivotPath (2*(n+1)-1) u (p+1) d) =
      if d=n then n+1 else if d=n+1 then n-1 else 0 := by
  obtain ⟨P,data,counts⟩ := admissible_pivot_inventory hn decor
  rw [←counts d]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  have spec := data p hp
  have arc : OppositeArcs (n+1) (P p).upper := by rw [spec.1]; exact decor
  have h := folded_path_card (by omega : 3≤n+1) hd (P p) arc spec.2.2 (by rw [spec.2.1];omega)
  rwa [spec.1,spec.2.1] at h
end Polygon

namespace Polygon
open Reading Local
theorem polygon_finite (M : ℕ) (u : ℕ→Bool) : Finite (Triangulation M u) := by
  let f (T : Triangulation M u) : Set (Fin (M+1) × Fin (M+1)) := {z | (z.1.val,z.2.val)∈T.edges}
  apply Finite.of_injective f
  intro S T eq
  apply mono_tri_eq
  rintro ⟨a,b⟩ he
  have v := S.valid _ he
  let x : Fin (M+1) := ⟨a,Nat.lt_succ_of_le (v.1.le.trans v.2)⟩
  let y : Fin (M+1) := ⟨b,Nat.lt_succ_of_le v.2⟩
  have h : (x,y)∈f S := he
  rwa [eq] at h
def PivotPath (M : ℕ) (u : ℕ→Bool) (d : ℕ) :=
  {F : Fin (d+1) → Triangulation M u // ∃ p, Spanning (F 0) (F (Fin.last d)) ∧
    ∀ i,∀ hi : i<d, FoldedPivotStep u p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
private theorem singleton_pivot {M u} {S T : Triangulation M u} {q : Quad M}
    (ss : Symmetric S) (st : Symmetric T) (anti : Anti M u) (step : NamedRise q S T)
    (ex : ExchangeAt true q S T) (fixed : mirror M (old u q)=old u q) : q=q.opposite := by
  apply quad_of_diagonals (u:=u)
  · rw [(op_labels anti q).1,fixed]
  · rcases step with ⟨f,up⟩|⟨W,f,g,up,up'⟩
    · have ch := forward_change f up
      have extra := (ex.2 _).mpr (same_orbit.mpr (Or.inr rfl))
      rw [(op_labels anti q).2]
      exact (gained_only ch extra.2 extra.1).symm
    · have ch := forward_change f up
      have ah := forward_change g up'
      rw [(op_labels anti q).1,fixed] at ah
      exact False.elim (ch.old_t ah.old_s)
private theorem disappears {α} (F : ℕ→α) (P : α→Prop) {d} (initial : P (F 0)) (last : ¬ P (F d)) :
    ∃ i, i<d ∧ P (F i) ∧ ¬P (F (i+1)) := by
  by_contra! neg
  have all (i) (id : i≤d) : P (F i) := by
    induction i with
    | zero => exact initial
    | succ i ih => exact neg i (by omega) (ih (by omega))
  exact last (all d le_rfl)
theorem central_anchor_unique {n d u} (hn : 2≤n) (hd : 0<d) (arc : OppositeArcs (n+1) u)
    {F : Fin (d+1)→Triangulation (2*(n+1)-1) u} {p}
    (w : Spanning (F 0) (F (Fin.last d)) ∧ ∀ i,∀ hi:i<d,
      FoldedPivotStep u p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)) :
    0<p ∧ p≤n ∧ ∀ p', (∀ i,∀ hi:i<d, FoldedPivotStep u p' (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)) → p'=p := by
  let M := 2*(n+1)-1
  let slot (i : ℕ) : Fin (d+1) := ⟨min i d,by omega⟩
  let f i := F (slot i)
  have use (p') (all : ∀ i,∀ hi:i<d, FoldedPivotStep u p' (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩))
      (i) (id : i<d) : FoldedPivotStep u p' (f i) (f (i+1)) := by
    simpa [f,slot,min_eq_left id.le,min_eq_left (show i+1≤d by omega)] using all i id
  have span : Spanning (f 0) (f d) := by simpa [f,slot,Fin.last] using w.1
  obtain ⟨e,mem,fixed⟩ := signed_diameter arc (by omega) (f 0) (use p w.2 0 hd).1
  have vn := (f 0).valid _ mem
  have absent : e∉(f d).edges := by
    intro he
    obtain ⟨a,b⟩ := e
    have eq := congrArg Prod.snd fixed
    change M-a=b at eq
    have a' := vn.1;change a<b at a'
    have bd := span _ mem he
    rw [←eq] at bd
    have anti (x) (xl : 0<x) (xm : x<M-x) : u x≠u (M-x) := by
      have flip := arc.opposite x xl (by change x<M; omega)
      change u (M-x)=!(u x) at flip
      rw [flip];cases u x <;> decide
    exact diameter_internal (by dsimp [M];omega : 3≤M) (by omega : a<M-a) anti bd
  obtain ⟨i,ih,has,gone⟩ := disappears f (fun T=>e∈T.edges) mem absent
  obtain ⟨sx,sy,q,pq,ex⟩ := use p w.2 i ih
  have oldEq : mirror M (old u q)=old u q := by
    rcases same_orbit.mp ((ex.1 _).mp ⟨has,gone⟩) with eq|eq
    · simpa only [eq] using fixed
    · rw [eq,mirror_back ((f i).valid _ ((ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))).1)] at fixed
      exact fixed.symm
  have center := singleton_pivot sx sy arc.opposite (exchange_named (by omega) arc sx sy ex) ex oldEq
  have ci := congrArg Quad.i center
  change q.i=M-q.j at ci
  have pi : p=q.i := by
    simp only [pivots,if_true,Finset.mem_insert,Finset.mem_singleton] at pq
    change p=q.i ∨ p=M-q.j at pq;omega
  have ai := q.ai;have ij := q.ij;have jc := q.jc;have cm := q.bound
  refine ⟨by omega,by dsimp [M] at ci;omega,?_⟩
  intro p' every
  obtain ⟨_,_,r,pr,re⟩ := use p' every i ih
  have pr' : p'∈pivots true q := by
    rcases signed_quad_unique (by omega) arc sx sy ex re with eq|eq
    · rwa [eq] at pr
    · rwa [eq,←center] at pr
  simp only [pivots,if_true,Finset.mem_insert,Finset.mem_singleton] at pr'
  change p'=q.i ∨ p'=M-q.j at pr'
  omega
noncomputable def unmarkEquiv {n d u} (hn : 2≤n) (hd : 0<d) (arc : OppositeArcs (n+1) u) :
    (Σ i : Fin n, FoldedPivotPath (2*(n+1)-1) u (i.val+1) d) ≃ PivotPath (2*(n+1)-1) u d := by
  let erase : (Σ i : Fin n, FoldedPivotPath (2*(n+1)-1) u (i.val+1) d) → PivotPath (2*(n+1)-1) u d :=
    fun ⟨i,F⟩=>⟨F.val,i.val+1,F.property⟩
  apply Equiv.ofBijective erase
  constructor
  · rintro ⟨i,⟨F,w⟩⟩ ⟨j,⟨G,v⟩⟩ eq
    have equals : F=G := congrArg Subtype.val eq
    subst G
    have label := (central_anchor_unique hn hd arc w).2.2 _ v.2
    obtain rfl : i=j := Fin.ext (by omega)
    rfl
  · rintro ⟨F,p,w⟩
    obtain ⟨pos,bd,_⟩ := central_anchor_unique hn hd arc w
    let i : Fin n := ⟨p-1,by omega⟩
    have eq : i.val+1=p := by dsimp [i];omega
    exact ⟨⟨i,⟨F,by rw [eq];exact w⟩⟩,rfl⟩
theorem central_path_card {n d u} (hn : 2≤n) (hd : 0<d) (arc : OppositeArcs (n+1) u) :
    Nat.card (PivotPath (2*(n+1)-1) u d)=if d=n then n+1 else if d=n+1 then n-1 else 0 := by
  classical
  haveI := polygon_finite (2*(n+1)-1) u
  haveI (i : Fin n) : Finite (FoldedPivotPath (2*(n+1)-1) u (i.val+1) d) := by unfold FoldedPivotPath;infer_instance
  rw [←Nat.card_congr (unmarkEquiv hn hd arc),Nat.card_sigma,Fin.sum_univ_eq_sum_range (fun i=>Nat.card (FoldedPivotPath (2*(n+1)-1) u (i+1) d)) n]
  exact opposite_genuine_paths hn hd arc
end Polygon

namespace Polygon.Ordinary
open Local Reading
def AnyPath (M : ℕ) (u : ℕ→Bool) (d : ℕ) := {F : Fin (d+1)→Triangulation M u //
  Spanning (F 0) (F (Fin.last d)) ∧ ∃ p, ∀ i,∀ hi : i<d, ∃ q,
    p∈pivots false q ∧ ExchangeAt false q (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
private theorem upper_necessary {M d u p} (hm : 3≤M) (hd : 0<d) (F : UpperPath M u p d) : p=M-1 ∧ d=M-2 := by
  obtain ⟨q,qp,_⟩ := F.property.2 0 hd
  have jc := q.jc;have cm := q.bound
  have g := necessary hm hd ((upperEquiv (dual_arcs M u) (by omega)) F)
  omega
private def L (M : ℕ) (u : ℕ→Bool) (d : ℕ) : Set (Fin (d+1)→Triangulation M u) := {F |
  Spanning (F 0) (F (Fin.last d)) ∧ ∀ i, ∀ hi:i<d, LowerStep u 1 (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
private def R (M : ℕ) (u : ℕ→Bool) (d : ℕ) : Set (Fin (d+1)→Triangulation M u) := {F |
  Spanning (F 0) (F (Fin.last d)) ∧ ∀ i, ∀ hi:i<d, UpperStep u (M-1) (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
private noncomputable def bothEquiv {M d} (hm : 3≤M) (hd : 0<d) (u : ℕ→Bool) :
    AnyPath M u d ≃ {F // F∈L M u d ∪ R M u d} := by
  apply Equiv.subtypeEquivRight
  intro F
  constructor
  · rintro ⟨span,p,steps⟩
    by_cases small : p≤M
    · have every (i) (ih : i<d) : LowerStep u p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩) := by
        obtain ⟨q,a,b⟩ := steps i ih
        simp only [pivots,Bool.false_eq_true,if_false,Finset.mem_insert,Finset.mem_singleton] at a
        exact ⟨q,by omega,b⟩
      have val := necessary hm hd (⟨F,span,every⟩ : LowerPath M u p d)
      exact Or.inl ⟨span,val.1 ▸ every⟩
    · have every (i) (ih : i<d) : UpperStep u (p-(M+1)) (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩) := by
        obtain ⟨q,a,b⟩ := steps i ih
        simp only [pivots,Bool.false_eq_true,if_false,Finset.mem_insert,Finset.mem_singleton] at a
        have ij := q.ij;have jc := q.jc;have cm := q.bound
        exact ⟨q,by omega,b⟩
      have val := upper_necessary hm hd (⟨F,span,every⟩ : UpperPath M u (p-(M+1)) d)
      exact Or.inr ⟨span,val.1 ▸ every⟩
  · rintro (⟨span,step⟩|⟨span,step⟩)
    · refine ⟨span,1,?_⟩;intro i ih;obtain ⟨q,h,e⟩ := step i ih;exact ⟨q,by simp [pivots,h],e⟩
    · refine ⟨span,M+1+(M-1),?_⟩;intro i ih;obtain ⟨q,h,e⟩ := step i ih;exact ⟨q,by simp [pivots,h],e⟩
private theorem determined {M} {q r : Quad M} (i : q.i=1) (j : q.j=M-1) (i' : r.i=1) (j' : r.j=M-1) : q=r := by
  obtain ⟨a,i₁,j₁,c,ai,ij,jc,cm⟩ := q
  obtain ⟨b,i₂,j₂,e,bi,ij',je,em⟩ := r
  change i₁=1 at i; change j₁=M-1 at j;change i₂=1 at i';change j₂=M-1 at j'
  congr <;> omega
private theorem apart {M d} (hd : 2≤d) (u : ℕ→Bool) : Disjoint (L M u d) (R M u d) := by
  rw [Set.disjoint_left]
  intro F l r
  have both (i) (ih : i<d) : ∃ q : Quad M, q.i=1 ∧ q.j=M-1 ∧
      ExchangeAt false q (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩) := by
    obtain ⟨q,qp,qe⟩ := l.2 i ih
    obtain ⟨t,tp,te⟩ := r.2 i ih
    obtain rfl := ordinary_quad_unique qe te
    exact ⟨q,qp,tp,qe⟩
  obtain ⟨q,qi,qj,ex⟩ := both 0 (by omega)
  obtain ⟨t,ti,tj,te⟩ := both 1 (by omega)
  obtain rfl := determined qi qj ti tj
  have old₀ := (ex.1 _).mpr (by simp [orbit] : old u q∈orbit M false (old u q))
  have old₁ := (te.1 _).mpr (by simp [orbit] : old u q∈orbit M false (old u q))
  exact old₀.2 old₁.1
private theorem square (u : ℕ→Bool) (d) : R 3 u d⊆L 3 u d := by
  rintro F ⟨span,step⟩; refine ⟨span,?_⟩
  intro i hi;obtain ⟨q,_,ex⟩ := step i hi
  have a := q.ai;have b := q.ij;have c := q.jc;have m := q.bound
  exact ⟨q,by omega,ex⟩
theorem ordinary_path_card {M d} (hm : 3≤M) (hd : 0<d) (u : ℕ→Bool) :
    Nat.card (AnyPath M u d) = if d=M-2 then (if M=3 then 1 else 2) else 0 := by
  classical
  rw [Nat.card_congr (bothEquiv hm hd u)]
  change (L M u d ∪ R M u d).ncard=_
  have lc : (L M u d).ncard=if d=M-2 then 1 else 0 := by
    change Nat.card (LowerPath M u 1 d)=_
    simpa using lower_card hm hd u 1
  have rc : (R M u d).ncard=if d=M-2 then 1 else 0 := by
    change Nat.card (UpperPath M u (M-1) d)=_
    simpa using upper_card hm hd u (M-1)
  by_cases len : d=M-2
  · simp only [len,if_true] at lc rc
    rw [if_pos len]
    by_cases tiny : M=3
    · subst M;rw [Set.union_eq_left.mpr (square u d),lc,if_pos rfl]
    · rw [if_neg tiny,Set.ncard_union_eq (apart (by omega) u) (Set.finite_of_ncard_pos (by omega)) (Set.finite_of_ncard_pos (by omega)),lc,rc]
  · rw [if_neg len]
    have left : L M u d=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun F mem=>len (necessary hm hd (⟨F,mem⟩ : LowerPath M u 1 d)).2)
    have right : R M u d=∅ := Set.eq_empty_iff_forall_notMem.mpr (fun F mem=>len (upper_necessary hm hd (⟨F,mem⟩ : UpperPath M u (M-1) d)).2)
    simp [left,right]
end Polygon.Ordinary

namespace TypeB
def descent {n} (v w : Grp n) (x y : Rnk n) := y<x ∧ (before v x y ∨ before w x y)
def merged {n} (v w : Grp n) := Relation.TransGen (descent v w)
private theorem merged_lt {n} {v w : Grp n} {x y} (m : merged v w x y) : y<x := by
  induction m with
  | single h => exact h.1
  | tail _ e ih => exact e.1.trans ih
private theorem merged_opposite {n} {v w : Grp n} {x y} (m : merged v w x y) :
    merged v w (oppositeRank y) (oppositeRank x) := by
  have step {x y} (h : descent v w x y) : descent v w (oppositeRank y) (oppositeRank x) := by
    simpa only [descent,before,rankPerm_opposite,oppositeRank_lt] using! h
  induction m with
  | single h => exact .single (step h)
  | tail _ e ih => exact (Relation.TransGen.single (step e)).trans ih
private theorem merged_split {n} {v w : Grp n} {ω : List (Fin n)} (hf : fullWord ω)
    (hv : Coxeter.sortable ω v) (hw : Coxeter.sortable ω w) {x y k}
    (m : merged v w x y) (yk : y<k) (kx : k<x) :
    (upperRank ω k → merged v w x k) ∧ (¬upperRank ω k → merged v w k y) := by
  have elem {a b : Rnk n} (e : descent v w a b) (bk : b<k) (ka : k<a) :
      (upperRank ω k → descent v w a k) ∧ (¬upperRank ω k → descent v w k b) := by
    rcases e.2 with t|t
    · have p := (sortable_iff_avoids ω hf v).mp hv _ _ _ bk ka t
      exact ⟨fun h => ⟨ka,Or.inl (p.1 h)⟩,fun h => ⟨bk,Or.inl (p.2 h)⟩⟩
    · have p := (sortable_iff_avoids ω hf w).mp hw _ _ _ bk ka t
      exact ⟨fun h => ⟨ka,Or.inr (p.1 h)⟩,fun h => ⟨bk,Or.inr (p.2 h)⟩⟩
  induction m with
  | single e =>
    exact ⟨fun h => .single ((elem e yk kx).1 h),fun h => .single ((elem e yk kx).2 h)⟩
  | @tail m y prev e ih =>
    rcases lt_trichotomy m k with lk|rfl|kl
    · obtain ⟨a,b⟩ := ih lk
      exact ⟨a,fun h => .tail (b h) e⟩
    · exact ⟨fun _ => prev,fun _ => .single e⟩
    · obtain ⟨a,b⟩ := elem e yk kl
      exact ⟨fun h => .tail prev (a h),fun h => .single (b h)⟩
theorem realize_order {N : ℕ} (R : Fin N → Fin N → Prop) (irr : ∀ x, ¬R x x)
    (tr : ∀ {a b c}, R a b → R b c → R a c) (total : ∀ x y, x≠y → R x y ∨ R y x) :
    ∃ P : Equiv.Perm (Fin N), ∀ x y, P x < P y ↔ R x y := by
  classical
  let F (x : Fin N) := Finset.univ.filter (fun z => R z x)
  have sub (x : Fin N) : F x ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _,fun eq => irr x ?_⟩
    have m : x∈F x := eq ▸ Finset.mem_univ x
    exact (Finset.mem_filter.mp m).2
  let rank (x : Fin N) : Fin N := ⟨(F x).card, by simpa using Finset.card_lt_card (sub x)⟩
  have mon {x y} (r : R x y) : rank x < rank y := by
    change (F x).card < (F y).card
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,tr (Finset.mem_filter.mp hz).2 r⟩,?_⟩
    intro eq
    have m : x∈F x := eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩
    exact irr x (Finset.mem_filter.mp m).2
  have inj : Function.Injective rank := by
    intro x y eq; by_contra ne
    exact (total x y ne).elim (fun h => (mon h).ne eq) (fun h => (mon h).ne eq.symm)
  refine ⟨Equiv.ofBijective rank ⟨inj,Finite.injective_iff_surjective.mp inj⟩,fun x y => ⟨fun h => ?_,mon⟩⟩
  change rank x < rank y at h
  have ne : x≠y := fun e => h.ne (congrArg rank e)
  exact (total x y ne).resolve_right (fun g => lt_asymm h (mon g))
private theorem group_of_rank {n} (P : Equiv.Perm (Rnk n))
    (hop : ∀ x, P (oppositeRank x)=oppositeRank (P x)) : ∃ v : Grp n, rankPerm n v⁻¹=P := by
  let sig : signedPermutations n :=
    ⟨(rankEquiv n).trans (P.trans (rankEquiv n).symm),by
      intro x; apply (rankEquiv n).injective; simp [rank_opposite,hop]⟩
  obtain ⟨w,eq⟩ := signedRepresentation_surjective n sig
  refine ⟨w⁻¹,?_⟩
  rw [inv_inv]
  ext x
  obtain ⟨x,rfl⟩ := (rankEquiv n).surjective x
  rw [rankPerm_rank]
  have ev := congrArg (fun t : signedPermutations n => t.val x) eq
  change representation n w x = (rankEquiv n).symm (P (rankEquiv n x)) at ev
  rw [ev,Equiv.apply_symm_apply]
theorem sortable_join_exact {n} {ω : List (Fin n)} (hf : fullWord ω) {v w : Grp n}
    (hv : Coxeter.sortable ω v) (hw : Coxeter.sortable ω w) :
    ∃ z, (∀ x y : Rnk n, x<y → (before z y x ↔ merged v w y x)) ∧ Coxeter.sortable ω z ∧ weak (csB n) v z ∧ weak (csB n) w z ∧
      ∀ b, weak (csB n) v b → weak (csB n) w b → weak (csB n) z b := by
  let R (x y : Rnk n) := merged v w x y ∨ x<y ∧ ¬merged v w y x
  have split {x y k} (m : merged v w x y) (yk : y<k) (kx : k<x) :
      merged v w x k ∨ merged v w k y := by
    have p := merged_split hf hv hw m yk kx
    by_cases uk : upperRank ω k
    · exact Or.inl (p.1 uk)
    · exact Or.inr (p.2 uk)
  have mt {x y z : Rnk n} : merged v w x y → merged v w y z → merged v w x z := Relation.TransGen.trans
  have irr (x : Rnk n) : ¬merged v w x x := fun k => (lt_irrefl x) (merged_lt k)
  have trans {a b c} (h : R a b) (g : R b c) : R a c := by
    grind
  have tot (a b : Rnk n) (ne : a≠b) : R a b ∨ R b a := by unfold R; rcases lt_or_gt_of_ne ne with l|l <;> tauto
  obtain ⟨P,pp⟩ := realize_order R (fun x => by simp [R,irr]) trans tot
  have pop {i j} (l : P i < P j) : P (oppositeRank j) < P (oppositeRank i) := by
    apply (pp _ _).mpr
    rcases (pp _ _).mp l with h|⟨h,nn⟩
    · exact Or.inl (merged_opposite h)
    · exact Or.inr ⟨(oppositeRank_lt ..).mpr h,fun f => nn (by simpa using merged_opposite f)⟩
  have mono : StrictMono (fun k : Rnk n => oppositeRank (P (oppositeRank (P.symm k)))) := by
    intro i j l
    apply (oppositeRank_lt ..).mpr; apply pop; simpa using l
  have op (x) : P (oppositeRank x)=oppositeRank (P x) := by
    have eq := congrFun mono.eq_id (P x)
    change oppositeRank (P (oppositeRank (P.symm (P x))))=P x at eq
    rw [P.symm_apply_apply] at eq
    rw [←eq,oppositeRank_opposite]
  obtain ⟨z,ez⟩ := group_of_rank P op
  have inv {x y} (xy : x<y) : before z y x ↔ merged v w y x := by
    change rankPerm n z⁻¹ y < rankPerm n z⁻¹ x ↔ _
    rw [ez,pp]
    exact or_iff_left (fun h => lt_asymm xy h.1)
  refine ⟨z,fun _ _ xy => inv xy,(sortable_iff_avoids ω hf z).mpr ?_,(weak_iff_oneLine v z).mpr ?_,
    (weak_iff_oneLine w z).mpr ?_,?_⟩
  · intro a k b ak kb ba
    obtain ⟨l,r⟩ := merged_split hf hv hw ((inv (ak.trans kb)).mp ba) ak kb
    exact ⟨fun uk => (inv kb).mpr (l uk),fun uk => (inv ak).mpr (r uk)⟩
  · exact fun _ _ xy b => (inv xy).mpr (.single ⟨xy,Or.inl b⟩)
  · exact fun _ _ xy b => (inv xy).mpr (.single ⟨xy,Or.inr b⟩)
  · intro b vb wb
    apply (weak_iff_oneLine z b).mpr
    intro x y xy h
    have sub {x y} (e : descent v w x y) : before b x y :=
      e.2.elim ((weak_iff_oneLine v b).mp vb _ _ e.1) ((weak_iff_oneLine w b).mp wb _ _ e.1)
    have all {x y} (m : merged v w x y) : before b x y := by
      induction m with
      | single h => exact sub h
      | tail _ h ih => exact lt_trans ih (sub h)
    exact all ((inv xy).mp h)
theorem sortable_join {n} {ω : List (Fin n)} (hf : fullWord ω) {v w : Grp n}
    (hv : Coxeter.sortable ω v) (hw : Coxeter.sortable ω w) :
    ∃ z, Coxeter.sortable ω z ∧ weak (csB n) v z ∧ weak (csB n) w z ∧
      ∀ b, weak (csB n) v b → weak (csB n) w b → weak (csB n) z b := by
  obtain ⟨z,_,spec⟩ := sortable_join_exact hf hv hw
  exact ⟨z,spec⟩
end TypeB

section
section
private theorem path_le {α : Type*} [PartialOrder α] {p : ℕ → α} {n : ℕ}
    (edges : ∀ i < n, p i ⋖ p (i+1)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    p i ≤ p j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    · exact (ih (by omega) (by omega)).trans (edges j (by omega)).le
theorem on_path_of_avoids_joins {α : Type*} [SemilatticeSup α] [IsStronglyAtomic α]
    {p : ℕ → α} {n : ℕ} (edges : ∀ i < n, p i ⋖ p (i+1))
    (avoid : ∀ i < n, ∀ b, p i ⋖ b → b ≠ p (i+1) →
      ∀ j, i < j → j ≤ n → p j ≠ p (i+1) ⊔ b)
    {z : α} (lo : p 0 ≤ z) (hi : z ≤ p n) :
    ∃ j ≤ n, p j = z := by
  induction n generalizing p z with
  | zero => exact ⟨0, le_rfl, le_antisymm lo hi⟩
  | succ n ih =>
    by_cases hz : p 0 = z
    · exact ⟨0, Nat.zero_le _, hz⟩
    have h1 : p 1 ≤ p (n+1) := path_le edges (by omega) (by omega)
    have tail : ∀ w, p 1 ≤ w → w ≤ p (n+1) → ∃ j ≤ n, p (j+1) = w := by
      intro w hw ht
      apply ih (p := fun j => p (j+1)) (z := w) _ _ hw ht
      · exact fun i h => edges (i+1) (by omega)
      · intro i h b hb hne j hij hj
        exact avoid (i+1) (by omega) b hb hne (j+1) (by omega) (by omega)
    obtain ⟨b, hb, hbz⟩ := exists_covBy_le_of_lt (lt_of_le_of_ne lo hz)
    have eq : b = p 1 := by
      by_contra ne
      obtain ⟨j,hj,he⟩ := tail (p 1 ⊔ b) le_sup_left (sup_le h1 (hbz.trans hi))
      exact avoid 0 (Nat.zero_lt_succ n) b hb ne (j+1) (Nat.zero_lt_succ j) (by omega) he
    obtain ⟨j,hj,he⟩ := tail z (eq ▸ hbz) hi
    exact ⟨j+1, by omega, he⟩
theorem linear_iff_avoids_joins {α : Type*} [SemilatticeSup α] [IsStronglyAtomic α]
    {p : ℕ → α} {n : ℕ} (edges : ∀ i < n, p i ⋖ p (i+1)) :
    (∀ x y, p 0 ≤ x → x ≤ p n → p 0 ≤ y → y ≤ p n → x ≤ y ∨ y ≤ x) ↔
    ∀ i < n, ∀ b, p i ⋖ b → b ≠ p (i+1) →
      ∀ j, i < j → j ≤ n → p j ≠ p (i+1) ⊔ b := by
  constructor
  · intro lin i hi b hb hne j _ hj eq
    have lo : p 0 ≤ p i := path_le edges (Nat.zero_le i) (by omega)
    have ub : b ≤ p j := eq ▸ le_sup_right
    rcases lin (p (i+1)) b (lo.trans (edges i hi).le) (path_le edges (by omega) le_rfl)
      (lo.trans hb.le) (ub.trans (path_le edges hj le_rfl)) with h | h
    · exact hb.2 (edges i hi).lt (lt_of_le_of_ne h (Ne.symm hne))
    · exact (edges i hi).2 hb.lt (lt_of_le_of_ne h hne)
  · intro avoid x y hx hxt hy hyt
    obtain ⟨i,hi,rfl⟩ := on_path_of_avoids_joins edges avoid hx hxt
    obtain ⟨j,hj,rfl⟩ := on_path_of_avoids_joins edges avoid hy hyt
    exact (le_total i j).elim (fun h => Or.inl (path_le edges h hj))
      (fun h => Or.inr (path_le edges h hi))
end
end

section
namespace Reading
open Polygon TypeB
section
variable {n : ℕ} (ω : List (Fin n)) (hn : ω.Nodup) (hl : ω.length=n)
theorem signedTri_finite : Finite (SignedTri ω) := Nat.finite_of_card_ne_zero
  (by rw [geometric_card]; exact (Nat.choose_pos (by omega : n≤2*n)).ne')
private noncomputable abbrev wordEquiv := sortableTriEquiv ω hn hl
private theorem transfer_le (S T : SignedTri ω) :
    geometricOrder S T ↔ weak (csB n) ((wordEquiv ω hn hl).symm S).val
      ((wordEquiv ω hn hl).symm T).val := by
  generalize ha : (wordEquiv ω hn hl).symm S=a
  generalize hb : (wordEquiv ω hn hl).symm T=b
  obtain rfl : S=wordEquiv ω hn hl a := ((wordEquiv ω hn hl).symm_apply_eq.mp ha)
  obtain rfl : T=wordEquiv ω hn hl b := (wordEquiv ω hn hl).symm_apply_eq.mp hb
  exact (registered_weak_iff_up_path ω (fullWord_of_nodup_length hn hl) a.property b.property).symm
abbrev geometryPO : PartialOrder (SignedTri ω) where
  le := geometricOrder
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm S T l r := (wordEquiv ω hn hl).symm.injective (Subtype.ext
    (weak_antisymm (csB n) ((transfer_le ω hn hl S T).mp l) ((transfer_le ω hn hl T S).mp r)))
noncomputable abbrev geometrySup : SemilatticeSup (SignedTri ω) := by
  letI := geometryPO ω hn hl
  have ex (S T : SignedTri ω) : ∃ Z : SignedTri ω, S≤Z ∧ T≤Z ∧ ∀ W, S≤W → T≤W → Z≤W := by
    let e := wordEquiv ω hn hl
    obtain ⟨z,hz,vz,wz,least⟩ := sortable_join (fullWord_of_nodup_length hn hl)
      (e.symm S).property (e.symm T).property
    let z' : {a : Grp n // Coxeter.sortable ω a} := ⟨z,hz⟩
    refine ⟨e z', (transfer_le ω hn hl S _).mpr ?_,(transfer_le ω hn hl T _).mpr ?_,?_⟩
    · change weak _ _ (e.symm (e z')).val
      rwa [e.symm_apply_apply]
    · change weak _ _ (e.symm (e z')).val
      rwa [e.symm_apply_apply]
    · intro W sv tv
      apply (transfer_le ω hn hl _ W).mpr
      change weak _ (e.symm (e z')).val _
      rw [e.symm_apply_apply]
      exact least _ ((transfer_le ω hn hl _ _).mp sv) ((transfer_le ω hn hl _ _).mp tv)
  exact { geometryPO ω hn hl with
    sup := fun S T => (ex S T).choose
    le_sup_left := fun S T => (ex S T).choose_spec.1
    le_sup_right := fun S T => (ex S T).choose_spec.2.1
    sup_le := fun S T => (ex S T).choose_spec.2.2 }
include hn hl in
theorem geometric_orbit_path (S T : SignedTri ω) :
    geometricOrder S T ↔ Relation.ReflTransGen OrbitRise S.val T.val := by
  obtain ⟨a,rfl⟩ := (wordEquiv ω hn hl).surjective S
  obtain ⟨b,rfl⟩ := (wordEquiv ω hn hl).surjective T
  have hf := fullWord_of_nodup_length hn hl
  exact (registered_weak_iff_up_path ω hf a.property b.property).symm.trans
    (registered_weak_iff_orbit_path ω hf a.property b.property)
theorem geom_cover_iff (S T : SignedTri ω) :
    letI := geometryPO ω hn hl
    S ⋖ T ↔ OrbitRise S.val T.val := by
  letI := geometryPO ω hn hl
  change S ⋖ T ↔ _
  have strict {a b : SignedTri ω} (st : OrbitRise a.val b.val) : a < b := by
    have le : a≤b := orbit_to_path st
    apply lt_of_le_of_ne le
    rintro rfl
    obtain ⟨q,_,ex⟩ := orbitRise_changes (fun k l r => upper_opposite ω ⟨l,r⟩) st
    have bad := (ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))
    exact bad.2 bad.1
  constructor
  · intro cov
    have path := (geometric_orbit_path ω hn hl S T).mp cov.le
    rcases path.cases_head with eq|⟨W,sw,wt⟩
    · exact False.elim (cov.ne (Subtype.ext eq))
    · let U : SignedTri ω := ⟨W,sw.2.1⟩
      have sut : S<U := strict sw
      have ut : U≤T := (geometric_orbit_path ω hn hl U T).mpr wt
      have eq : U=T := by
        by_contra ne
        exact cov.2 sut (lt_of_le_of_ne ut ne)
      exact (congrArg Subtype.val eq) ▸ sw
  · intro step
    refine ⟨strict step,fun U su ut => ?_⟩
    have shared : S.val.edges ∩ T.val.edges ⊆ U.val.edges :=
      fun _ e => common_chord_directed su.le ut.le e.1 e.2
    rcases orbit_face_two (fun k l r => upper_opposite ω ⟨l,r⟩) step U.property shared with eq|eq
    · exact su.ne (Subtype.ext eq.symm)
    · exact ut.ne (Subtype.ext eq)
end
end Reading
end

section
namespace Local
abbrev Step := ℕ × ℕ
abbrev Graph := ℕ → List Step
inductive Trace (g : Graph) : ℕ → List Step → ℕ → Prop
  | nil (i) : Trace g i [] i
  | cons {i j h p} (edge : h∈g i) (tail : Trace g h.1 p j) : Trace g i (h::p) j
inductive Verdict (α : Type) where
  | zero
  | single (x : α)
  | multiple
deriving DecidableEq, Repr, Inhabited
namespace Verdict
variable {α β : Type}
def Means (s : Verdict α) (P : α → Prop) : Prop :=
  match s with
  | zero => ∀ x, ¬ P x
  | single x => P x ∧ ∀ y, P y → y=x
  | multiple => ∃ x y, P x ∧ P y ∧ x≠y
theorem congr {s : Verdict α} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) (hs : s.Means P) :
    s.Means Q := by
  have eq : P=Q := funext fun x => propext (h x)
  exact eq ▸ hs
def union : Verdict α → Verdict α → Verdict α
  | zero,t => t
  | s,zero => s
  | _,_ => multiple
theorem union_correct {s t : Verdict α} {P Q : α → Prop}
    (hs : s.Means P) (ht : t.Means Q) (hd : ∀ x, P x → ¬Q x) :
    (s.union t).Means (fun x => P x ∨ Q x) := by
  cases s with
  | zero => exact congr (fun x => by simpa only [hs x,false_or]) ht
  | multiple =>
    obtain ⟨x,y,hx,hy,ne⟩ := hs
    cases t <;> exact ⟨x,y,Or.inl hx,Or.inl hy,ne⟩
  | single x =>
    cases t with
    | zero => exact congr (fun y => by simpa only [ht y,or_false]) hs
    | single y => exact ⟨x,y,Or.inl hs.1,Or.inr ht.1,fun eq => hd _ hs.1 (eq ▸ ht.1)⟩
    | multiple =>
      obtain ⟨a,b,ha,hb,ne⟩ := ht
      exact ⟨a,b,Or.inr ha,Or.inr hb,ne⟩
def map (f : α → β) : Verdict α → Verdict β
  | zero => zero
  | single x => single (f x)
  | multiple => multiple
theorem map_correct {s : Verdict α} {P : α → Prop} (hs : s.Means P) (f : α → β)
    (hf : Function.Injective f) : (s.map f).Means (fun y => ∃ x, P x ∧ f x=y) := by
  cases s with
  | zero => exact fun _ ⟨x,hx,_⟩ => hs _ hx
  | single x => exact ⟨⟨x,hs.1,rfl⟩,fun _ ⟨y,hy,eq⟩ => eq ▸ congrArg f (hs.2 y hy)⟩
  | multiple =>
    obtain ⟨x,y,hx,hy,ne⟩ := hs
    exact ⟨f x,f y,⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,fun eq => ne (hf eq)⟩
end Verdict
abbrev PathVerdict := Verdict (List Step)
def outgoing (after : Step → PathVerdict) : List Step → PathVerdict
  | [] => .zero
  | s::ss => ((after s).map (s::·)).union (outgoing after ss)
theorem outgoing_correct {after : Step → PathVerdict} {P : Step → List Step → Prop} {ss : List Step}
    (nd : ss.Nodup) (hs : ∀ s∈ss, (after s).Means (P s)) :
    (outgoing after ss).Means fun path => ∃ s∈ss, ∃ t, P s t ∧ s::t=path := by
  induction ss with
  | nil => simp [outgoing,Verdict.Means]
  | cons s ss ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have x := Verdict.map_correct (hs s (.head _)) (s::·) (fun _ _ h => (List.cons.inj h).2)
    have y := ih nd (fun k hk => hs _ (.tail _ hk))
    apply Verdict.congr _ (Verdict.union_correct x y ?_)
    · intro p
      simp only [List.mem_cons]
      constructor
      · rintro (⟨t,ht,rfl⟩|⟨k,hk,t,ht,rfl⟩)
        · exact ⟨_,.inl rfl,_,ht,rfl⟩
        · exact ⟨_,.inr hk,_,ht,rfl⟩
      · rintro ⟨k,rfl|hk,t,ht,rfl⟩
        · exact .inl ⟨_,ht,rfl⟩
        · exact .inr ⟨_,hk,_,ht,rfl⟩
    · rintro _ ⟨t,_,rfl⟩ ⟨k,hk,v,_,eq⟩
      exact no ((List.cons.inj eq).1 ▸ hk)
def column (g : Graph) (target : ℕ) : ℕ → ℕ → List PathVerdict
  | 0,_ => []
  | n+1,i =>
    let rest := column g target n (i+1)
    let start : PathVerdict := if i=target then .single [] else .zero
    let branch := outgoing (fun s => rest.getD (s.1-(i+1)) .zero) (g i)
    (start.union branch)::rest
def Ordered (g : Graph) (N : ℕ) : Prop :=
  ∀ i < N, (g i).Nodup ∧ ∀ s∈g i, i<s.1 ∧ s.1<N
theorem column_correct (g : Graph) (N : ℕ) (hg : Ordered g N) (target : ℕ) (n i j : ℕ)
    (eq : i+n=N) (hj : j<n) :
    ((column g target n i).getD j .zero).Means (fun p => Trace g (i+j) p target) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | succ j =>
      simpa [column,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (i+1) j (by omega) (by omega)
    | zero =>
      simp only [column,List.getD_cons_zero,Nat.add_zero]
      have ranges := hg i (by omega)
      have a : (if i=target then (Verdict.single [] : PathVerdict) else .zero).Means
          (fun p => p=[] ∧ i=target) := by
        split <;> simp_all [Verdict.Means]
      have b := outgoing_correct (P:=fun s t => Trace g s.1 t target) ranges.1
        (fun s mem => by
          obtain ⟨lo,hi⟩ := ranges.2 _ mem
          have h := ih (i+1) (s.1-(i+1)) (by omega) (by omega)
          rwa [show i+1+(s.1-(i+1))=s.1 by omega] at h)
      apply Verdict.congr _ (Verdict.union_correct a b ?_)
      · intro p
        constructor
        · rintro (⟨rfl,rfl⟩|⟨s,mem,t,ht,rfl⟩)
          · exact .nil _
          · exact .cons mem ht
        · intro h
          cases h with
          | nil => exact .inl ⟨rfl,rfl⟩
          | cons mem tail => exact .inr ⟨_,mem,_,tail,rfl⟩
      · rintro _ ⟨rfl,_⟩ ⟨_,_,_,_,he⟩
        cases he
theorem classifies_paths {N : ℕ} {g : Graph} (hg : Ordered g N) {i j} (hi : i<N) :
    ((column g j N 0).getD i .zero).Means (Trace g i · j) := by
  simpa using column_correct g N hg j N 0 i (by simp) hi
end Local
end

namespace Local
open Polygon
def live (E : ℕ) (q : Rule) : Bool := E &&& q.lost == q.lost
private theorem live_of_lost (E F : ℕ) (q : Rule) (h : minus E F=q.lost) : live E q = true := by
  apply beq_iff_eq.mpr
  rw [←h]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [minus,Nat.testBit_land,Nat.testBit_xor]
  cases E.testBit i <;> cases F.testBit i <;> rfl
def graphRow (R : List Rule) (V : List ℕ) (E : ℕ) : List Step :=
  let candidates := R.filter (live E)
  ((List.range V.length).flatMap fun j =>
    let F := V.getD j 0
    let d := minus E F
    let a := minus F E
    candidates.filterMap fun q =>
      if q.lost=d ∧ q.gained=a then some (j,q.label) else none).eraseDups
theorem mem_graphRow {R V E j label} : (j,label)∈graphRow R V E ↔
    j<V.length ∧ ∃ q∈R, minus E (V.getD j 0)=q.lost ∧ minus (V.getD j 0) E=q.gained ∧ q.label=label := by
  simp only [graphRow,List.mem_eraseDups,List.mem_flatMap,List.mem_range,List.mem_filterMap,
    List.mem_filter]
  constructor
  · rintro ⟨k,hk,q,⟨hq,_⟩,h⟩
    split at h
    · rename_i cond
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨hk,q,hq,cond.1.symm,cond.2.symm,rfl⟩
    · cases h
  · rintro ⟨hj,q,hq,h₁,h₂,rfl⟩
    exact ⟨j,hj,q,⟨hq,live_of_lost _ _ _ h₁⟩,by rw [if_pos ⟨h₁.symm,h₂.symm⟩]⟩
def Certified (V : List ℕ) (rows : List (List Step)) (R : List Rule) : Prop :=
  rows.length=V.length ∧ ∀ i∈List.range V.length,
    (rows.getD i []).toFinset=(graphRow R V (V.getD i 0)).toFinset
instance {V rows R} : Decidable (Certified V rows R) := by unfold Certified; infer_instance
theorem geometric_edge {M u c} (V : List ℕ) (rows : List (List Step))
    (h : Certified V rows (rules M u c)) (i j k : ℕ) (hi : i<V.length) (hj : j<V.length)
    (T U : Triangulation M u) (ti : V.getD i 0=pack M (code T)) (tj : V.getD j 0=pack M (code U)) :
    (j,k) ∈ rows.getD i [] ↔ ∃ q : Quad M, ExchangeAt c q T U ∧ (rule u c q).label=k := by
  have hm := h.2 i (List.mem_range.mpr hi)
  rw [←List.mem_toFinset,hm,List.mem_toFinset,mem_graphRow,ti,tj]
  simp only [rules,List.mem_eraseDups,List.mem_map,mem_quadList,true_and]
  constructor
  · rintro ⟨_,r,⟨q,rfl⟩,ho,hn,hk⟩
    exact ⟨q,(exchange_iff_packed c q T U).mpr ⟨ho,hn⟩,hk⟩
  · rintro ⟨q,hq,hk⟩
    obtain ⟨ho,hn⟩ := (exchange_iff_packed c q T U).mp hq
    exact ⟨hj,_,⟨q,rfl⟩,ho,hn,hk⟩
def OrderedTable (rows : List (List Step)) : Prop :=
  ∀ i∈List.range rows.length, (rows.getD i []).Nodup ∧
    ∀ s∈rows.getD i [], i<s.1 ∧ s.1<rows.length
instance {rows} : Decidable (OrderedTable rows) := by unfold OrderedTable; infer_instance
theorem orderedTable_correct {rows} (h : OrderedTable rows) : Ordered (rows.getD · []) rows.length :=
  fun i hi => h i (List.mem_range.mpr hi)
def pathPivots : List Step → ℕ
  | [] => 0
  | [s] => s.2
  | s::t::r => s.2 &&& pathPivots (t::r)
def changes (p : List Step) := (p.map Prod.snd).IsChain (·≠·)
instance {p} : Decidable (changes p) := by unfold changes; infer_instance
def pivotSize (m : ℕ) : ℕ := if m=0 then 0 else if m &&& (m-1)=0 then 1 else 2
def inventory (V : List ℕ) (rows : List (List Step)) (boundary : ℕ) : List (ℕ × ℕ × Bool) :=
  (List.range V.length).flatMap fun j =>
    let col := column (rows.getD · []) j V.length 0
    (List.range V.length).filterMap fun i =>
      if i≠j ∧ V.getD i 0 &&& V.getD j 0 = boundary then
        match col.getD i .zero with
        | .single p => some (p.length,pivotSize (pathPivots p),decide (changes p))
        | _ => none
      else none
def rankTwoSides (rows : List (List Step)) : Prop :=
  let g := (rows.getD · [])
  let N := rows.length
  let paths := fun (i : ℕ) => let rec visit : ℕ → ℕ → List (List Step)
    | 0, _ => [[]]
    | fuel+1, k => if (g k).isEmpty then [[]] else (g k).flatMap fun s => (visit fuel s.1).map (s::·)
    visit N i
  ∀ i∈List.range N, (∀ row∈rows, ∀ s∈row, s.1≠i) →
    (paths i).length=2 ∧ ∀ p∈paths i, pathPivots p=0
instance {rows} : Decidable (rankTwoSides rows) := by unfold rankTwoSides; infer_instance
end Local

namespace Local
open Polygon
def containsMask (large small : ℕ) := large &&& small = small
instance {a b} : Decidable (containsMask a b) := by unfold containsMask; infer_instance
theorem contains_iff {a b} : containsMask a b ↔ ∀ i, b.testBit i=true → a.testBit i=true := by
  constructor
  · intro h i hi
    have z := congrArg (Nat.testBit · i) h
    simpa [Nat.testBit_land,hi] using z
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_land]
    cases hi : b.testBit i <;> simp_all
theorem land_zero {a b : ℕ} : a &&& b=0 ↔ ∀ i, a.testBit i=true → b.testBit i≠true := by
  constructor
  · intro h i hi hj
    have z := congrArg (Nat.testBit · i) h
    simp [Nat.testBit_land,hi,hj] at z
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land,Nat.zero_testBit]
    cases hi : a.testBit i <;> cases hj : b.testBit i <;> simp_all
theorem minus_safe {K C D} (hc : containsMask C K) (hd : K &&& D=0) : containsMask (minus C D) K := by
  apply contains_iff.mpr
  intro i hi
  have h₁ := contains_iff.mp hc i hi
  have h₂ := land_zero.mp hd i hi
  simp [minus,Nat.testBit_xor,Nat.testBit_land,h₁,Bool.eq_false_iff.mpr h₂]
def validMask (M : ℕ) := bits ((chordList M).map (number M))
def conflict (M : ℕ) (u : ℕ → Bool) (e : Chord) :=
  bits (((chordList M).filter fun f => decide (Crosses M u e f)).map (number M))
structure Atom where
  i : ℕ
  orb : ℕ
  cross : ℕ
  danger : ℕ
deriving DecidableEq,Repr
def atom (M : ℕ) (u : ℕ → Bool) (c : Bool) (e : Chord) : Atom :=
  let x := conflict M u e
  ⟨number M e,orbitBits M c e,x,x ||| (if c then conflict M u (reflected M e) else 0)⟩
def atoms (M : ℕ) (u : ℕ → Bool) (c : Bool) := (chordList M).map (atom M u c)
theorem conflict_iff {M u e i} : (conflict M u e).testBit i=true ↔
    ∃ f, Valid M f ∧ Crosses M u e f ∧ number M f=i := by
  simp only [conflict,bits_test,List.mem_map,List.mem_filter,mem_chordList,decide_eq_true_eq]
  exact exists_congr fun x => and_assoc
theorem in_valid {M i} : (validMask M).testBit i=true ↔ ∃ f, Valid M f ∧ number M f=i := by
  simp only [validMask,bits_test,List.mem_map,mem_chordList]
theorem pack_any {M E i} : (pack M E).testBit i=true ↔ ∃ f∈E, number M f=i := by
  simp only [pack,bits_test,Finset.mem_sort,Finset.mem_image]
def admissible (a : Atom) (k : ℕ) : Prop :=
  if k.testBit a.i then containsMask k a.orb ∧ k &&& a.danger=0
  else k &&& a.orb=0 ∧ k &&& a.cross≠0
instance {a k} : Decidable (admissible a k) := by unfold admissible; split <;> infer_instance
private theorem reflected_twice {M} {e : Chord} (ve : Valid M e) : reflected M (reflected M e)=e := by
  obtain ⟨a,b⟩ := e
  have h : a<b ∧ b≤M:=ve
  unfold reflected
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)
theorem sem_admissible {M u c} (T : Triangulation M u) (h : invariant c T) {e} (ve : Valid M e) :
    admissible (atom M u c e) (pack M (code T)) := by
  let K := pack M (code T)
  have hk (i) : K.testBit i=true ↔ ∃ f∈T.edges, number M f=i := by
    simp only [K,pack_any,mem_code]
  have tox {f} (vf : Valid M f) : K.testBit (number M f)=true ↔ f∈T.edges := by
    rw [hk]
    exact ⟨fun ⟨a,ha,eq⟩ => number_inj (T.valid _ ha) vf eq ▸ ha,fun he => ⟨_,he,rfl⟩⟩
  have rev {f g} (vf : Valid M f) (hg : g∈orbit M c f) : f∈orbit M c g := by
    cases c <;> simp only [orbit,Bool.false_eq_true,if_false,if_true,Finset.mem_insert,Finset.mem_singleton] at hg ⊢
    · exact hg.symm
    · rcases hg with rfl|rfl
      · exact .inl rfl
      · exact .inr (reflected_twice vf).symm
  have orbmem {f} (hf : f∈T.edges) : ∀ g∈orbit M c f, g∈T.edges := by
    exact fun g hg => (mem_code T _).mp ((code_real T h).2.2.2 f ((mem_code T _).mpr hf) hg)
  have nocross {f} (hf : f∈T.edges) : ∀ i, K.testBit i=true → (conflict M u f).testBit i≠true := by
    intro i hi hcr
    obtain ⟨g,hg,rfl⟩ := (hk i).mp hi
    obtain ⟨x,vx,cr,eq⟩ := conflict_iff.mp hcr
    exact T.compatible f hf g hg ((number_inj vx (T.valid _ hg) eq) ▸ cr)
  change if K.testBit (number M e) then _ else _
  split
  · rename_i he
    have mem := (tox ve).mp he
    refine ⟨contains_iff.mpr ?_,land_zero.mpr ?_⟩
    · intro i hi
      rw [show (atom M u c e).orb=pack M (orbit M c e) from orbitBits_eq ..] at hi
      obtain ⟨f,hf,rfl⟩ := pack_any.mp hi
      exact (hk _).mpr ⟨_,orbmem mem _ hf,rfl⟩
    · intro i hi hc
      cases hc' : c
      · have z : (conflict M u e).testBit i=true := by simpa [atom,hc'] using hc
        exact nocross mem i hi z
      · have z : (conflict M u e).testBit i=true ∨ (conflict M u (reflected M e)).testBit i=true := by
          simpa [atom,hc',Nat.testBit_lor] using hc
        exact z.elim (nocross mem i hi) (nocross (h hc' e mem) i hi)
  · rename_i no
    have absent : e∉T.edges := fun he => no ((tox ve).mpr he)
    refine ⟨land_zero.mpr ?_,?_⟩
    · intro i hi ho
      rw [show (atom M u c e).orb=pack M (orbit M c e) from orbitBits_eq ..] at ho
      obtain ⟨f,hf,rfl⟩ := pack_any.mp ho
      obtain ⟨g,hg,eq⟩ := (hk _).mp hi
      have vf := (mem_chordList _).mp ((code_real T h).1 _ ((mem_code T _).mpr hg))
      have fvalid : Valid M f := by
        cases c <;> simp [orbit] at hf
        · exact hf ▸ ve
        · rcases hf with rfl|rfl
          · exact ve
          · unfold Valid reflected at *
            omega
      have mem : f∈T.edges := number_inj vf fvalid eq ▸ hg
      exact absent (orbmem mem _ (rev ve hf))
    · intro zero
      apply absent
      apply T.maximal e ve
      intro f hf cr
      have z := land_zero.mp zero (number M f) ((tox (T.valid _ hf)).mpr hf)
      exact z (conflict_iff.mpr ⟨_,T.valid _ hf,cr,rfl⟩)
def search (vs : List ℕ) : List Atom → ℕ → Bool
  | [], C => vs.any fun v => decide (containsMask v C)
  | a::t, C =>
    if !C.testBit a.i then (C &&& a.cross == 0) || search vs t C
    else if C &&& a.cross = 0 then search vs t (minus C a.danger)
    else search vs t (minus C a.danger) && search vs t (minus C a.orb)
theorem search_complete {V K C} {r : List Atom} (ha : ∀ a∈r, admissible a K)
    (sub : containsMask C K) (cover : search V r C=true) : ∃ v∈V, containsMask v K := by
  have trans {a b c : ℕ} (h : containsMask a b) (q : containsMask b c) : containsMask a c :=
    contains_iff.mpr (fun i hi => contains_iff.mp h i (contains_iff.mp q i hi))
  induction r generalizing C with
  | nil =>
    obtain ⟨v,hv,hs⟩ := List.any_eq_true.mp cover
    exact ⟨_,hv,trans (of_decide_eq_true hs) sub⟩
  | cons a t ih =>
    have sem := ha a (.head _)
    have go {D} (subD : containsMask D K) (pass : search V t D=true) := ih (fun x hx => ha x (.tail _ hx)) subD pass
    have liftZ (z : C &&& a.cross=0) : K &&& a.cross=0 :=
      land_zero.mpr (fun i hi => land_zero.mp z i (contains_iff.mp sub i hi))
    cases present : K.testBit a.i
    · simp [admissible,present] at sem
      rw [search] at cover
      split at cover
      · simp only [Bool.or_eq_true,beq_iff_eq] at cover
        obtain hz|pass := cover
        · exact (sem.2 (liftZ hz)).elim
        · exact go sub pass
      · split at cover
        · rename_i hz; exact (sem.2 (liftZ hz)).elim
        · simp only [Bool.and_eq_true] at cover
          exact go (minus_safe sub sem.1) cover.2
    · simp [admissible,present] at sem
      have cm := contains_iff.mp sub a.i present
      simp only [search,cm,Bool.not_true, Bool.false_eq_true,if_false] at cover
      split at cover
      · exact go (minus_safe sub sem.2) cover
      · simp only [Bool.and_eq_true] at cover
        exact go (minus_safe sub sem.2) cover.1
theorem geometric_coverage {M u c V} (test : search V (atoms M u c) (validMask M)=true)
    (T : Triangulation M u) (h : invariant c T) : ∃ v∈V, containsMask v (pack M (code T)) := by
  apply search_complete _ _ test
  · intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact sem_admissible T h ((mem_chordList _).mp he)
  · apply contains_iff.mpr
    intro i hi
    obtain ⟨f,hf,eq⟩ := pack_any.mp hi
    exact in_valid.mpr ⟨_,T.valid _ ((mem_code T _).mp hf),eq⟩
end Local

namespace Local
open Polygon
def decode (M k : ℕ) : Finset Chord :=
  (chordList M).toFinset.filter fun f => k.testBit (number M f)
@[simp] theorem mem_decode {M k e} : e∈decode M k ↔ Valid M e ∧ k.testBit (number M e)=true := by
  simp [decode,mem_chordList]
theorem pack_decode {M k} (sub : containsMask (validMask M) k) : pack M (decode M k)=k := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [pack_any]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact (mem_decode.mp he).2
  · intro hi
    obtain ⟨f,hf,rfl⟩ := in_valid.mp (contains_iff.mp sub _ hi)
    exact ⟨_,mem_decode.mpr ⟨hf,hi⟩,rfl⟩
def fits (M : ℕ) (A : List Atom) (k : ℕ) : Prop :=
  containsMask (validMask M) k ∧ ∀ a∈A, admissible a k
instance {M A k} : Decidable (fits M A k) := by unfold fits; infer_instance
theorem decode_real {M u c k} (h : fits M (atoms M u c) k) : real M u c (decode M k) := by
  have ha (e) (ve : Valid M e) := h.2 (atom M u c e) (List.mem_map.mpr ⟨_,(mem_chordList _).mpr ve,rfl⟩)
  have xrule {e} (he : e∈decode M k) := ha e (mem_decode.mp he).1
  refine ⟨fun e he => (mem_chordList _).mpr (mem_decode.mp he).1,?_,?_,?_⟩
  · intro e he f hf cr
    have a := xrule he
    obtain ⟨ve,be⟩ := mem_decode.mp he
    obtain ⟨vf,bf⟩ := mem_decode.mp hf
    have z : k &&& (atom M u c e).danger=0 := by
      simp only [admissible,atom,be,if_true] at a
      exact a.2
    have cf : (conflict M u e).testBit (number M f)=true := conflict_iff.mpr ⟨f,vf,cr,rfl⟩
    exact land_zero.mp z _ bf (by simp [atom,Nat.testBit_lor,cf])
  · intro e he
    have ve := (mem_chordList _).mp he
    by_cases b : k.testBit (number M e)=true
    · exact .inl (mem_decode.mpr ⟨ve,b⟩)
    · right
      have a := ha e ve
      simp only [admissible,atom,b,if_false] at a
      by_contra! no
      apply a.2
      apply land_zero.mpr
      intro i hi hc
      obtain ⟨f,vf,cr,rfl⟩ := conflict_iff.mp hc
      exact no f (mem_decode.mpr ⟨vf,hi⟩) cr
  · intro e he f hf
    obtain ⟨ve,be⟩ := mem_decode.mp he
    have a := ha e ve
    simp only [admissible,atom,be,if_true] at a
    have vf : Valid M f := by
      grind [orbit, Valid, reflected]
    apply mem_decode.mpr
    refine ⟨vf,contains_iff.mp a.1 _ ?_⟩
    rw [orbitBits_eq]
    exact pack_any.mpr ⟨_,hf,rfl⟩
def localModel (M : ℕ) (u : ℕ → Bool) (c : Bool) := { T : Triangulation M u // invariant c T }
def fromReal {M u c E} (h : real M u c E) : localModel M u c :=
  ⟨model h,by
    rintro rfl e he
    exact h.2.2.2 e he (by simp [orbit])⟩
@[simp] theorem code_fromReal {M u c E} (h : real M u c E) : code (fromReal h).val=E := by
  ext e
  exact mem_code (model h) e
theorem maximal_of_fits {M u c k} (T : Triangulation M u) (h : fits M (atoms M u c) k)
    (sub : containsMask k (pack M (code T))) : k=pack M (code T) := by
  have v : ∀ e∈T.edges, e∈decode M k := by
    intro e he
    refine mem_decode.mpr ⟨T.valid _ he,contains_iff.mp sub _ (pack_any.mpr ?_)⟩
    exact ⟨_,(mem_code T _).mpr he,rfl⟩
  have real := decode_real h
  have eq : code T=decode M k := by
    ext e
    rw [mem_code]
    constructor
    · exact v _
    · intro he
      exact T.maximal e (mem_decode.mp he).1 (fun f hf => real.2.1 e he f (v f hf))
  rw [eq,pack_decode h.1]
def Complete (V : List ℕ) (A : List Atom) (M : ℕ) : Prop :=
  V.Nodup ∧ (∀ v∈V,fits M A v) ∧ search V A (validMask M)=true
instance {V A M} : Decidable (Complete V A M) := by unfold Complete; infer_instance
theorem complete_iff {M u c V} (h : Complete V (atoms M u c) M) (k : ℕ) :
    k∈V ↔ ∃ T : localModel M u c, k=pack M (code T.val) := by
  constructor
  · intro hk
    let a := h.2.1 k hk
    exact ⟨fromReal (decode_real a),by rw [code_fromReal,pack_decode a.1]⟩
  · rintro ⟨T,rfl⟩
    obtain ⟨v,hv,sub⟩ := geometric_coverage h.2.2 T.val T.property
    exact (maximal_of_fits T.val (h.2.1 _ hv) sub) ▸ hv
theorem packed_model_injective {M u c} :
    Function.Injective (fun T : localModel M u c => pack M (code T.val)) := by
  intro T U eq
  have valid (S : Triangulation M u) : ∀ e∈code S, Valid M e :=
    fun e he => S.valid e ((mem_code S e).mp he)
  exact Subtype.ext (code_injective ((pack_inj (valid _) (valid _)).mp eq))
noncomputable def modelsEquiv {M u c V} (h : Complete V (atoms M u c) M) :
    localModel M u c ≃ Fin V.length := by
  classical
  let f (T : localModel M u c) := pack M (code T.val)
  have hm (T : localModel M u c) : f T∈V := (complete_iff h _).mpr ⟨T,rfl⟩
  let idx (T : localModel M u c) : Fin V.length := ⟨V.idxOf (f T),List.idxOf_lt_length_of_mem (hm T)⟩
  apply Equiv.ofBijective idx
  constructor
  · intro T U eq
    have z := congrArg (fun k : Fin V.length => V[k]) eq
    apply packed_model_injective
    change V.get ⟨V.idxOf (f T),_⟩=V.get ⟨V.idxOf (f U),_⟩ at z
    simpa only [List.idxOf_get] using z
  · intro i
    obtain ⟨T,eq⟩ := (complete_iff h _).mp (List.getElem_mem (l:=V) i.isLt)
    refine ⟨T,Fin.ext ?_⟩
    change V.idxOf (f T)=i.val
    rw [show f T=V[i] from eq.symm]
    exact h.1.idxOf_getElem i.val i.isLt
end Local

namespace Local
open Polygon
theorem index_value {M u c V} (h : Complete V (atoms M u c) M) (T : localModel M u c) :
    V.getD (modelsEquiv h T).val 0 = pack M (code T.val) := by
  let k := pack M (code T.val)
  have hk := (complete_iff h k).mpr ⟨T,rfl⟩
  change V.getD (V.idxOf k) 0=k
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hk)]
  apply List.idxOf_get
def Spans {M u} (T U : Triangulation M u) : Prop := ∀ e∈T.edges, e∈U.edges → Boundary M u e
theorem spans_iff {M u} (T U : Triangulation M u) :
    Spans T U ↔ pack M (code T) &&& pack M (code U)=fastPack M (rim M u) := by
  rw [fastPack_eq (fun e he => ((mem_rim _).mp he).1)]
  have hv (S : Triangulation M u) : ∀ e∈code S, Valid M e :=
    fun e he => S.valid e ((mem_code S e).mp he)
  have atE (S : Triangulation M u) (e) (ve : Valid M e) :
      (pack M (code S)).testBit (number M e)=true ↔ e∈S.edges := (pack_test (hv S) ve).trans (mem_code S e)
  have hb (S : Triangulation M u) {e} (he : Boundary M u e) : e∈S.edges :=
    S.maximal e he.1 (fun f hf => he.2 f (S.valid _ hf))
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_land,Bool.and_eq_true]
    constructor
    · rintro ⟨a,b⟩
      obtain ⟨f,hf,rfl⟩ := pack_any.mp a
      exact pack_any.mpr ⟨f,(mem_rim _).mpr (h _ ((mem_code _ _).mp hf) ((atE U _ (hv _ _ hf)).mp b)),rfl⟩
    · intro r
      obtain ⟨f,hf,rfl⟩ := pack_any.mp r
      have z := (mem_rim _).mp hf
      exact ⟨(atE T _ z.1).mpr (hb T z),(atE U _ z.1).mpr (hb U z)⟩
  · intro h e ht hu
    have ve := T.valid e ht
    have a := (atE T e ve).mpr ht
    have b := (atE U e ve).mpr hu
    have z := congrArg (Nat.testBit · (number M e)) h
    have r : (pack M (rim M u)).testBit (number M e)=true := by
      simpa only [Nat.testBit_land,a,b,Bool.and_self,Bool.true_eq] using z.symm
    exact (mem_rim _).mp ((pack_test (fun f hf => ((mem_rim f).mp hf).1) ve).mp r)
inductive Walk {M u c} : localModel M u c → List (localModel M u c × ℕ) → localModel M u c → Prop
  | nil (T) : Walk T [] T
  | cons {T U W p} (q : Quad M) (step : ExchangeAt c q T.val U.val) (tail : Walk U p W) :
      Walk T ((U,(rule u c q).label)::p) W
noncomputable def enc {M u c V} (h : Complete V (atoms M u c) M) (w : List (localModel M u c × ℕ)) : List Step :=
  w.map fun s => ((modelsEquiv h s.1).val,s.2)
theorem trace_of_walk {M u c V rows} (hv : Complete V (atoms M u c) M)
    (h : Certified V rows (rules M u c)) {T U w} (hw : Walk T w U) :
    Trace (rows.getD · []) (modelsEquiv hv T).val (enc hv w) (modelsEquiv hv U).val := by
  induction hw with
  | nil => exact .nil _
  | cons q step tail ih =>
    apply Trace.cons _ ih
    exact (geometric_edge V rows h _ _ _ (Fin.isLt _) (Fin.isLt _) _ _ (index_value hv _) (index_value hv _)).mpr
      ⟨q,step,rfl⟩
theorem walk_of_trace {M u c V rows} (hv : Complete V (atoms M u c) M)
    (h : Certified V rows (rules M u c)) (ord : OrderedTable rows) {i j p}
    (hp : Trace (rows.getD · []) i p j) (T U : localModel M u c)
    (ti : (modelsEquiv hv T).val=i) (uj : (modelsEquiv hv U).val=j) :
    ∃ w, Walk T w U ∧ enc hv w=p := by
  induction hp generalizing T U with
  | nil =>
    have eq : T=U := (modelsEquiv hv).injective (Fin.ext (ti.trans uj.symm))
    subst U
    exact ⟨[],.nil _,rfl⟩
  | @cons i j s p edge tail ih =>
    have bound : s.1<V.length := by
      have hi : i<rows.length := by rw [h.1,←ti]; exact Fin.isLt _
      exact ((orderedTable_correct ord i hi).2 _ edge).2.trans_le h.1.le
    let W := (modelsEquiv hv).symm ⟨s.1,bound⟩
    have hw : (modelsEquiv hv W).val=s.1 := congrArg Fin.val ((modelsEquiv hv).apply_symm_apply _)
    have ed : (s.1,s.2)∈rows.getD (modelsEquiv hv T).val [] := ti ▸ edge
    obtain ⟨q,step,z⟩ := (geometric_edge V rows h _ _ _ (Fin.isLt _) bound T.val W.val
      (index_value hv T) (hw ▸ index_value hv W)).mp ed
    obtain ⟨rest,walk,er⟩ := ih W U hw uj
    refine ⟨_,.cons q step walk,?_⟩
    simp only [enc,List.map_cons] at er ⊢
    rw [hw,z,er]
theorem enc_inj {M u c V} (hv : Complete V (atoms M u c) M) :
    Function.Injective (enc hv) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,l⟩ ⟨y,k⟩ eq
  exact Prod.ext ((modelsEquiv hv).injective (Fin.ext (Prod.mk.inj eq).1)) (Prod.mk.inj eq).2
theorem verdict_single_iff {α : Type} {s : Verdict α} {P : α → Prop} (h : s.Means P) (x) :
    s=.single x ↔ P x ∧ ∀ y, P y → y=x := by
  cases s with
  | zero => simp only [Verdict.Means] at h; simp [h x]
  | multiple =>
    obtain ⟨a,b,ha,hb,ne⟩ := h
    exact ⟨by simp,fun z => False.elim (ne ((z.2 _ ha).trans (z.2 _ hb).symm))⟩
  | single a =>
    simp only [Verdict.single.injEq]
    exact ⟨fun eq => eq ▸ h,fun z => z.2 _ h.1⟩
theorem single_walk_iff {M u c V rows} (hv : Complete V (atoms M u c) M)
    (h : Certified V rows (rules M u c)) (ord : OrderedTable rows) (T U : localModel M u c) (w) :
    ((column (rows.getD · []) (modelsEquiv hv U).val V.length 0).getD (modelsEquiv hv T).val .zero) =
        .single (enc hv w) ↔ Walk T w U ∧ ∀ z, Walk T z U → z=w := by
  have ordered : Ordered (rows.getD · []) V.length := h.1 ▸ orderedTable_correct ord
  rw [verdict_single_iff (classifies_paths ordered (Fin.isLt _))]
  constructor
  · rintro ⟨hp,unique⟩
    obtain ⟨w',hw',eq⟩ := walk_of_trace hv h ord hp T U rfl rfl
    exact ⟨enc_inj hv eq ▸ hw',fun z hz => enc_inj hv (unique _ (trace_of_walk hv h hz))⟩
  · rintro ⟨hw,uniq⟩
    refine ⟨trace_of_walk hv h hw,?_⟩
    intro p hp
    obtain ⟨v,walk,eq⟩ := walk_of_trace hv h ord hp T U rfl rfl
    exact eq.symm.trans (congrArg _ (uniq _ walk))
theorem pathPivots_iff {p : List Step} (ne : p≠[]) (i : ℕ) :
    (pathPivots p).testBit i=true ↔ ∀ s∈p,s.2.testBit i=true := by
  induction p with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [pathPivots]
    | cons y ys =>
      simp only [pathPivots,Nat.testBit_land,Bool.and_eq_true]
      rw [ih (by simp)]
      simp
theorem pivotSize_one {m} : pivotSize m=1 ↔ ∃! i, m.testBit i=true := by
  have h : pivotSize m=1 ↔ m.isPowerOfTwo := by
    rw [←Nat.ne_zero_and_sub_one_eq_zero_iff_isPowerOfTwo]
    unfold pivotSize
    split_ifs <;> simp_all
  rw [h]
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨k,by simp [Nat.testBit_two_pow],by intro j hj; exact (of_decide_eq_true (Nat.testBit_two_pow ▸ hj)).symm⟩
  · rintro ⟨k,hk,uniq⟩
    refine ⟨k,Nat.eq_of_testBit_eq fun i => ?_⟩
    rw [Nat.testBit_two_pow]
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun hi => by simp [(uniq i hi)],fun z => by simpa [of_decide_eq_true z] using hk⟩
end Local

section
section
inductive ChainTrace {α : Type*} (E : α→α→Prop) : α→List α→α→Prop
  | nil (a) : ChainTrace E a [] a
  | cons {a b c t} (ab : E a b) (rest : ChainTrace E b t c) : ChainTrace E a (b::t) c
namespace ChainTrace
variable {α : Type*} {E : α→α→Prop} {a b c : α} {t s : List α}
theorem append (p : ChainTrace E a t b) (q : ChainTrace E b s c) : ChainTrace E a (t++s) c := by
  induction p with
  | nil => exact q
  | cons ab _ ih => exact .cons ab (ih q)
theorem exists_of_reach (r : Relation.ReflTransGen E a b) : ∃ t, ChainTrace E a t b := by
  induction r with
  | refl => exact ⟨_,.nil _⟩
  | tail _ h ih =>
    obtain ⟨t,p⟩ := ih
    exact ⟨t++[_],p.append (.cons h (.nil _))⟩
section
variable [PartialOrder α] (covers : ∀ x y, E x y ↔ x ⋖ y)
include covers
theorem le (p : ChainTrace E a t b) : a≤b := by
  induction p with
  | nil => exact le_rfl
  | cons h _ ih => exact ((covers _ _).mp h).le.trans ih
theorem unique_of_chain (p : ChainTrace E a t b) (q : ChainTrace E a s b)
    (lin : (a,b)∈linearIntervalPairs (·≤·)) : t=s := by
  induction p generalizing s with
  | nil =>
    cases q with
    | nil => rfl
    | cons h path =>
      exact ((not_le_of_gt ((covers _ _).mp h).lt) (path.le covers)).elim
  | @cons a c b t ac tail ih =>
    cases q with
    | nil => exact ((not_le_of_gt ((covers _ _).mp ac).lt) (tail.le covers)).elim
    | @cons _ c' _ u ac' rest =>
      have one := (covers _ _).mp ac
      have two := (covers _ _).mp ac'
      have eq : c=c' := by
        rcases lin.2 c c' one.le (tail.le covers) two.le (rest.le covers) with l|r
        · by_contra ne; exact two.2 one.lt (lt_of_le_of_ne l ne)
        · by_contra ne; exact one.2 two.lt (lt_of_le_of_ne r (Ne.symm ne))
      subst c'
      exact congrArg (List.cons c) (ih rest ⟨tail.le covers,fun x y l r k h => lin.2 x y (one.le.trans l) r (one.le.trans k) h⟩)
variable (complete : ∀ x y, x≤y → Relation.ReflTransGen E x y)
include complete
theorem chain_of_unique (p : ChainTrace E a t b) (uniq : ∀ s, ChainTrace E a s b → s=t) :
    (a,b)∈linearIntervalPairs (·≤·) := by
  induction p with
  | nil =>
    exact ⟨le_rfl,fun x y _ xl yl _ => Or.inl (xl.trans yl)⟩
  | @cons a c b tail ac p ih =>
    have lt := (covers _ _).mp ac
    have line := ih fun s path => List.cons.inj (uniq (c::s) (.cons ac path)) |>.2
    have access (x : α) (lo : a≤x) (hi : x≤b) (ne : a≠x) : c≤x := by
      obtain ⟨s,pre⟩ := exists_of_reach (complete _ _ lo)
      obtain ⟨t,post⟩ := exists_of_reach (complete _ _ hi)
      cases pre with
      | nil => exact (ne rfl).elim
      | @cons _ f _ l h rest =>
        have eq := (List.cons.inj (uniq (f::(l++t)) (.cons h (rest.append post)))).1
        exact eq ▸ rest.le covers
    refine ⟨lt.le.trans (p.le covers),?_⟩
    intro x y ax xb ay yb
    by_cases x0 : a=x
    · exact Or.inl (x0 ▸ ay)
    by_cases y0 : a=y
    · exact Or.inr (y0 ▸ ax)
    exact line.2 x y (access _ ax xb x0) xb (access _ ay yb y0) yb
theorem chain_iff_unique :
    (a,b)∈linearIntervalPairs (·≤·) ↔ ∃! t, ChainTrace E a t b := by
  constructor
  · intro h
    obtain ⟨t,p⟩ := exists_of_reach (complete _ _ h.1)
    exact ⟨t,p,fun s q => unique_of_chain covers q p h⟩
  · rintro ⟨_,p,uq⟩
    exact chain_of_unique covers complete p uq
end
end ChainTrace
namespace Local
open Polygon
def GEdge {M u c} (T U : localModel M u c) := ∃ q, ExchangeAt c q T.val U.val
theorem erase_walk {M u c} {T U : localModel M u c} {w} (p : Walk T w U) :
    ChainTrace GEdge T (w.map Prod.fst) U := by
  induction p with
  | nil => exact .nil _
  | cons q h _ ih => exact .cons ⟨q,h⟩ ih
theorem label_walk {M u c} {T U : localModel M u c} {t} (p : ChainTrace GEdge T t U) :
    ∃ w, Walk T w U ∧ w.map Prod.fst=t := by
  induction p with
  | nil => exact ⟨[],.nil _,rfl⟩
  | @cons a b _ _ e _ ih =>
    obtain ⟨q,ex⟩ := e
    obtain ⟨v,h,rfl⟩ := ih
    exact ⟨(b,(rule u c q).label)::v,.cons q ex h,rfl⟩
theorem walk_labels_det {M u c} (det : ∀ {S T : localModel M u c} {q r},
    ExchangeAt c q S.val T.val → ExchangeAt c r S.val T.val → (rule u c q).label=(rule u c r).label)
    {T U : localModel M u c} {v w} (p : Walk T v U) (p' : Walk T w U) (eq : v.map Prod.fst=w.map Prod.fst) : v=w := by
  induction p generalizing w with
  | nil => cases p' <;> simp_all
  | cons q first _ ih =>
    cases p' with
    | nil => simp at eq
    | cons r second tail =>
      obtain ⟨eq,rest⟩ := List.cons.inj eq
      dsimp at eq; subst_vars
      exact congrArg₂ List.cons (Prod.ext rfl (det first second)) (ih tail rest)
theorem local_chain_iff_unique {M : ℕ} {u : ℕ→Bool} {c : Bool} [PartialOrder (localModel M u c)]
    (cov : ∀ x y : localModel M u c, GEdge x y ↔ x ⋖ y)
    (complete : ∀ x y : localModel M u c, x≤y → Relation.ReflTransGen GEdge x y)
    (det : ∀ {S T : localModel M u c} {q r}, ExchangeAt c q S.val T.val → ExchangeAt c r S.val T.val →
      (rule u c q).label=(rule u c r).label) (T U : localModel M u c) :
    (T,U)∈linearIntervalPairs (·≤·) ↔ ∃! w, Walk T w U := by
  rw [ChainTrace.chain_iff_unique cov complete]
  constructor
  · rintro ⟨t,path,uniq⟩
    obtain ⟨w,p,eq⟩ := label_walk path
    exact ⟨w,p,fun s h => walk_labels_det det h p ((uniq _ (erase_walk h)).trans eq.symm)⟩
  · rintro ⟨w,p,uniq⟩
    refine ⟨_,erase_walk p,fun s h => ?_⟩
    obtain ⟨v,q,eq⟩ := label_walk h
    exact eq.symm.trans (congrArg (List.map Prod.fst) (uniq _ q))
end Local
end
end

section
namespace Polygon
open Reading
private def closedSide (a b : ℕ) (s : Bool) (x : ℕ) : Prop :=
  if s then min a b ≤ x ∧ x ≤ max a b else x ≤ min a b ∨ max a b ≤ x
private theorem closedSide_swap (a b x : ℕ) (s : Bool) :
    closedSide a b s x ↔ closedSide b a s x := by simp [closedSide,min_comm,max_comm]
private theorem closedSide_turned {h a b x : ℕ} (ha : a<2*h) (hb : b<2*h) (hx : x<2*h) (s : Bool) :
    closedSide (halfTurn h a) (halfTurn h b)
      (if (a<h ↔ b<h) then s else !s) (halfTurn h x) ↔ closedSide a b s x := by
  by_cases al : a<h <;> by_cases bl : b<h <;> by_cases xl : x<h <;> cases s <;>
    simp [halfTurn,closedSide,al,bl,xl] <;> omega
private theorem bank_rank {h u} (arc : OppositeArcs h u) {a b x : ℕ}
    (ha : a<2*h) (hb : b<2*h) (hx : x<2*h) (s : Bool) :
    let B := rankedBoundary arc
    bank (2*h-1) u (B.rank a,B.rank b) s (B.rank x) ↔ closedSide a b s x := by
  let f j := position (2*h-1) u (boundaryLabel h u j)
  have leq {i j} (hi : i<2*h) (hj : j<2*h) : f i≤f j ↔ i≤j := by
    have ab {i j} (ij : i<j) (jh : j<2*h) : f i<f j := boundary_position_strict arc ij jh
    exact ⟨fun hf => le_of_not_gt (fun ji => (ab ji hi).not_ge hf),
      fun ij => (lt_or_eq_of_le ij).elim (fun v => (ab v hj).le) (fun eq => eq ▸ le_rfl)⟩
  change closedSide (f a) (f b) s (f x) ↔ closedSide a b s x
  have i := leq ha hx
  have j := leq hb hx
  have k := leq hx ha
  have l := leq hx hb
  cases s <;> simp only [closedSide,if_true,if_false,reduceCtorEq] <;> omega
noncomputable def turnSide {h u} (arc : OppositeArcs h u) (e : Chord) (s : Bool) :=
  let B := rankedBoundary arc
  if (B.unrank e.1<h ↔ B.unrank e.2<h) then s else !s
theorem bank_turn {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {e : Chord} (ve : Valid (2*h-1) e) {x : ℕ} (hx : x<2*h) (s : Bool) :
    bank (2*h-1) u (mirror (2*h-1) e) (turnSide arc e s) (2*h-1-x) ↔
      bank (2*h-1) u e s x := by
  let B := rankedBoundary arc
  have va := ve.1.le.trans ve.2
  have vb := ve.2
  have ⟨ha,ea⟩ := B.unrank_spec (by omega : e.1<2*h)
  have ⟨hb,eb⟩ := B.unrank_spec (by omega : e.2<2*h)
  have ⟨hz,ez⟩ := B.unrank_spec hx
  have hturn {i} (hi : i<2*h) : halfTurn h i<2*h := by unfold halfTurn; split <;> omega
  let a := B.unrank e.1
  let b := B.unrank e.2
  let z := B.unrank x
  have key := closedSide_turned ha hb hz s
  let t := turnSide arc e s
  have L := bank_rank arc (hturn hb) (hturn ha) (hturn hz) t
  have R := bank_rank arc ha hb hz s
  change bank _ u (B.rank (halfTurn h b),B.rank (halfTurn h a)) t (B.rank (halfTurn h z)) ↔ _ at L
  change bank _ u (B.rank a,B.rank b) s (B.rank z) ↔ _ at R
  rw [B.opposite hb,B.opposite ha,B.opposite hz,eb,ea,ez] at L
  rw [ea,eb,ez] at R
  exact L.trans ((closedSide_swap _ _ _ _).trans (key.trans R.symm))
theorem turnSide_twice {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {e : Chord} (ve : Valid (2*h-1) e) (s : Bool) :
    turnSide arc (mirror (2*h-1) e) (turnSide arc e s)=s := by
  let B := rankedBoundary arc
  have va := ve.1.le.trans ve.2
  have vb := ve.2
  have opp (x : ℕ) (hx : x<2*h) : B.unrank (2*h-1-x)=halfTurn h (B.unrank x) := by
    obtain ⟨hi,eq⟩ := B.unrank_spec hx
    have bound : halfTurn h (B.unrank x)<2*h := by unfold halfTurn; split <;> omega
    rw [←eq,B.unrank_rank hi,←B.opposite hi,B.unrank_rank bound]
  change (if B.unrank (2*h-1-e.2)<h ↔ B.unrank (2*h-1-e.1)<h then _ else _)=_
  rw [opp _ (by omega),opp _ (by omega)]
  have cmp {i : ℕ} (hi : i<2*h) : halfTurn h i<h ↔ ¬i<h := by unfold halfTurn; split <;> omega
  simp only [cmp (B.unrank_spec (by omega : e.2<2*h)).1,cmp (B.unrank_spec (by omega : e.1<2*h)).1]
  unfold turnSide
  change (if _ then (if B.unrank e.1<h ↔ B.unrank e.2<h then s else !s)
    else !(if B.unrank e.1<h ↔ B.unrank e.2<h then s else !s))=s
  split_ifs <;> simp_all
  omega
theorem mirror_cross {h u} (hh : 0<h) (arc : OppositeArcs h u) {e f : Chord}
    (ve : Valid (2*h-1) e) (vf : Valid (2*h-1) f) :
    Crosses (2*h-1) u (mirror (2*h-1) e) (mirror (2*h-1) f) ↔ Crosses (2*h-1) u e f := by
  let B := rankedBoundary arc
  have e₁ := ve.1.le.trans ve.2
  have f₁ := vf.1.le.trans vf.2
  have e₂ := ve.2
  have f₂ := vf.2
  obtain ⟨ha,ea⟩ := B.unrank_spec (by omega : e.1<2*h)
  obtain ⟨hb,eb⟩ := B.unrank_spec (by omega : e.2<2*h)
  obtain ⟨hx,ex⟩ := B.unrank_spec (by omega : f.1<2*h)
  obtain ⟨hy,ey⟩ := B.unrank_spec (by omega : f.2<2*h)
  have d {i : ℕ} (hi : i<2*h) : halfTurn h i<2*h := by unfold halfTurn; split <;> omega
  have L := B.cross_iff (d hb) (d ha) (d hy) (d hx)
  have R := B.cross_iff ha hb hx hy
  rw [B.opposite hb,B.opposite ha,B.opposite hy,B.opposite hx,ea,eb,ex,ey] at L
  rw [ea,eb,ex,ey] at R
  have eq {i} (hi : i<2*h) : Cyclic.shift (2*h) h i=halfTurn h i := by
    unfold Cyclic.shift halfTurn; split_ifs <;> omega
  have shift := Cyclic.rot_cross (s:=h) (by omega : h≤2*h) ha hb hx hy
  have swapped {a b x y} : Alternates b a y x ↔ Alternates a b x y :=
    ⟨fun c => alternates_swap₁ (alternates_swap₂ c),fun c => alternates_swap₁ (alternates_swap₂ c)⟩
  have same : Alternates (halfTurn h (B.unrank e.1)) (halfTurn h (B.unrank e.2))
      (halfTurn h (B.unrank f.1)) (halfTurn h (B.unrank f.2)) ↔
      Alternates (B.unrank e.1) (B.unrank e.2) (B.unrank f.1) (B.unrank f.2) := by
    change Crosses _ _ (orderedChord _ _) (orderedChord _ _) ↔ _ at shift
    rw [positioned_sorted,eq ha,eq hb,eq hx,eq hy] at shift
    exact shift
  exact L.symm.trans (swapped.trans (same.trans R))
structure SignedMarks {ι M u} (D : Marks ι M u) where
  conjugate : ι→ι
  invol : ∀ i, conjugate (conjugate i)=i
  chord_conj : ∀ i, D.chord (conjugate i) = mirror M (D.chord i)
namespace SignedMarks
noncomputable def sector {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D)
    (arc : OppositeArcs h u) (s : ι→Bool) (i : ι) : Bool :=
  turnSide arc (D.chord (S.conjugate i)) (s (S.conjugate i))
theorem sector_invol {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) (s : ι→Bool) : S.sector arc (S.sector arc s)=s := by
  funext i
  simp only [sector,S.invol,S.chord_conj,turnSide_twice hh arc (D.valid i)]
theorem region_iff {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) (s : ι→Bool) {x} (xh : x<2*h) :
    region (2*h-1) u D.chord (S.sector arc s) (2*h-1-x) ↔ region (2*h-1) u D.chord s x := by
  constructor
  · intro H i
    have tr := (bank_turn hh arc (D.valid i) xh (s i)).mp
    exact tr (by simpa only [sector,S.invol,S.chord_conj] using H (S.conjugate i))
  · intro H i
    have z := (bank_turn hh arc (D.valid (S.conjugate i)) xh (s (S.conjugate i))).mpr (H _)
    rw [← S.chord_conj,S.invol] at z
    exact z
def Coherent {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (arc : OppositeArcs h u)
    (X : ∀ s, D.Piece s) : Prop :=
  ∀ s e, e∈(X s).edges → mirror (2*h-1) e∈(X (S.sector arc s)).edges
theorem coherent_iff {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) (T : D.Face) : S.Coherent arc (D.equiv T) ↔ Symmetric T.val := by
  constructor
  · intro H a b edge
    have back := congrArg (fun U : D.Face => U.val.edges) (D.equiv.symm_apply_apply T)
    have inJoin : (a,b)∈(D.join (D.equiv T)).val.edges := by rw [←back] at edge; exact edge
    obtain ⟨s,he⟩ := inJoin
    exact (H s (a,b) he).1
  · intro H s e he
    have ev := T.val.valid e he.1
    have aa := ev.1.le.trans ev.2
    have bb := ev.2
    have va := (S.region_iff hh arc s (by omega : e.1<2*h)).mpr (fun i => (he.2 i).1)
    have vb := (S.region_iff hh arc s (by omega : e.2<2*h)).mpr (fun i => (he.2 i).2)
    exact ⟨H _ _ he.1,fun i => ⟨vb i,va i⟩⟩
noncomputable def fixedEquiv {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) : {T : D.Face // Symmetric T.val} ≃ {X : ∀ s, D.Piece s // S.Coherent arc X} :=
  D.equiv.subtypeEquiv (fun T => (S.coherent_iff hh arc T).symm)
def mirrorPiece {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) {s : ι→Bool} (A : D.Piece s) : D.Piece (S.sector arc s) where
  edges := mirror (2*h-1) '' A.edges
  valid := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨v,va,vb⟩ := A.valid _ he
    have a := v.1.le.trans v.2
    have b := v.2
    exact ⟨mirror_valid v,(S.region_iff hh arc s (by omega : e.2<2*h)).mpr vb,
      (S.region_iff hh arc s (by omega : e.1<2*h)).mpr va⟩
  compatible := by
    rintro _ ⟨e,he,rfl⟩ _ ⟨f,hf,rfl⟩
    exact (mirror_cross hh arc (A.valid _ he).1 (A.valid _ hf).1).not.mpr (A.compatible _ he _ hf)
  maximal e v va vb safe := by
    have a := v.1.le.trans v.2
    have b := v.2
    have back (x : ℕ) (xh : x<2*h) (inCell : region (2*h-1) u D.chord (S.sector arc s) x) :
        region (2*h-1) u D.chord s (2*h-1-x) := by
      have z := (S.region_iff hh arc (S.sector arc s) xh).mpr inCell
      rwa [S.sector_invol hh arc] at z
    refine ⟨_,A.maximal (mirror _ e) (mirror_valid v) (back _ (by omega) vb) (back _ (by omega) va) ?_,mirror_back v⟩
    intro f hf c
    have moved := (mirror_cross hh arc (mirror_valid v) (A.valid _ hf).1).mpr c
    rw [mirror_back v] at moved
    exact safe _ ⟨f,hf,rfl⟩ moved
theorem coherent_pieces {ι h u} {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) (X : ∀ s, D.Piece s) :
    S.Coherent arc X ↔ ∀ s, S.mirrorPiece hh arc (X s) = X (S.sector arc s) := by
  constructor
  · intro C s
    apply CellTri.ext
    ext e
    constructor
    · rintro ⟨f,hf,rfl⟩; exact C s f hf
    · intro he
      have v := ((X (S.sector arc s)).valid _ he).1
      have b := C (S.sector arc s) e he
      rw [S.sector_invol hh arc] at b
      exact ⟨_,b,mirror_back v⟩
  · rintro H s e he
    rw [← H s]
    exact ⟨e,he,rfl⟩
end SignedMarks
end Polygon
end

namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u}
private theorem oriented_turn (arc : OppositeArcs h u) (q : Quad (2*h-1)) :
    departing q.opposite u = mirror (2*h-1) (departing q u) ∧
      arriving q.opposite u = mirror (2*h-1) (arriving q u) := by
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have hi := arc.opposite q.i (by omega) (by omega)
  have hj := arc.opposite q.j (by omega) (by omega)
  cases ei : u q.i <;> cases ej : u q.j <;>
    simp [departing,arriving,mirror,Quad.opposite,Quad.r,Quad.s,hi,hj,ei,ej]
private theorem mirror_mem (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s : ι→Bool} (A : D.Piece s) {e : Chord} (v : Valid (2*h-1) e) :
    e∈(S.mirrorPiece hh arc A).edges ↔ mirror (2*h-1) e∈A.edges := by
  constructor
  · rintro ⟨f,hf,rfl⟩; rwa [mirror_back (A.valid _ hf).1]
  · intro he; exact ⟨_,he,mirror_back v⟩
theorem mirrorPiece_up (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s : ι→Bool} (A B : D.Piece s) (step : CellUp A B) :
    CellUp (S.mirrorPiece hh arc A) (S.mirrorPiece hh arc B) := by
  obtain ⟨q,dep,arr,out⟩ := step
  obtain ⟨de,ar⟩ := oriented_turn arc q
  refine ⟨q.opposite,by rw [de]; exact ⟨_,dep,rfl⟩,by rw [ar]; exact ⟨_,arr,rfl⟩,?_⟩
  intro e h₁ h₂
  by_cases v : Valid (2*h-1) e
  · rw [S.mirror_mem hh arc A v,S.mirror_mem hh arc B v]
    apply out
    · intro eq; exact h₁ ((mirror_back v).symm.trans ((congrArg (mirror _) eq).trans de.symm))
    · intro eq; exact h₂ ((mirror_back v).symm.trans ((congrArg (mirror _) eq).trans ar.symm))
  · exact ⟨fun he => False.elim (v ((S.mirrorPiece hh arc A).valid _ he).1),
      fun he => False.elim (v ((S.mirrorPiece hh arc B).valid _ he).1)⟩
theorem mirrorPiece_path (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s : ι→Bool} {A B : D.Piece s} (p : Relation.ReflTransGen CellUp A B) :
    Relation.ReflTransGen CellUp (S.mirrorPiece hh arc A) (S.mirrorPiece hh arc B) :=
  Relation.ReflTransGen.lift (S.mirrorPiece hh arc) (S.mirrorPiece_up hh arc) A B p
variable [Finite ι]
private noncomputable def sectorKey : (ι→Bool) ↪ ℕ := by
  classical
  let _ := Fintype.ofFinite (ι→Bool)
  exact (Fintype.equivFin (ι→Bool)).toEmbedding.trans Fin.valEmbedding
def Primary (S : SignedMarks D) (arc : OppositeArcs h u) (s : ι→Bool) : Prop :=
  sectorKey s ≤ sectorKey (S.sector arc s)
abbrev Representatives (S : SignedMarks D) (arc : OppositeArcs h u) := {s : ι→Bool // S.Primary arc s}
def Factor (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) :=
  {A : D.Piece r.val // S.sector arc r.val=r.val → ∀ e, e∈A.edges → mirror (2*h-1) e∈A.edges}
private theorem primary_other (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s} (no : ¬S.Primary arc s) : S.Primary arc (S.sector arc s) := by
  unfold Primary at *
  rw [S.sector_invol hh arc]
  omega
private theorem equal_of_primary (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s} (one : S.Primary arc s) (two : S.Primary arc (S.sector arc s)) : S.sector arc s=s := by
  grind [Primary, S.sector_invol]
private def oppositeTo (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s t : ι→Bool} (eq : S.sector arc s=t) (A : D.Piece s) : D.Piece t :=
  eq ▸ S.mirrorPiece hh arc A
omit [Finite ι] in
private theorem oppositeTo_edges (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s t : ι→Bool} (eq : S.sector arc s=t) (A : D.Piece s) :
    (S.oppositeTo hh arc eq A).edges=mirror (2*h-1) '' A.edges := by cases eq; rfl
private noncomputable def fill (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (Y : ∀ r, S.Factor arc r) (s : ι→Bool) : D.Piece s := by
  classical
  exact if hs : S.Primary arc s then (Y ⟨s,hs⟩).val else
    S.oppositeTo hh arc (S.sector_invol hh arc s) (Y ⟨_,S.primary_other hh arc hs⟩).val
private theorem fill_direct (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (Y : ∀ r, S.Factor arc r) {s : ι→Bool} (hs : S.Primary arc s) :
    S.fill hh arc Y s = (Y ⟨s,hs⟩).val := by simp [fill,hs]
private theorem fill_other (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (Y : ∀ r, S.Factor arc r) {s : ι→Bool} (hs : ¬S.Primary arc s) :
    (S.fill hh arc Y s).edges = mirror (2*h-1) '' (Y ⟨_,S.primary_other hh arc hs⟩).val.edges := by
  simp [fill,hs,oppositeTo_edges]
private theorem fill_coherent (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (Y : ∀ r, S.Factor arc r) : S.Coherent arc (S.fill hh arc Y) := by
  intro s e he
  by_cases hs : S.Primary arc s
  · rw [S.fill_direct hh arc Y hs] at he
    by_cases ht : S.Primary arc (S.sector arc s)
    · have fix := S.equal_of_primary hh arc hs ht
      rw [fix,S.fill_direct hh arc Y hs]
      exact (Y ⟨s,hs⟩).property fix _ he
    · rw [S.fill_other hh arc Y ht]
      have eq : (⟨_,S.primary_other hh arc ht⟩ : S.Representatives arc)=⟨s,hs⟩ :=
        Subtype.ext (S.sector_invol hh arc s)
      rw [eq]
      exact ⟨e,he,rfl⟩
  · rw [S.fill_other hh arc Y hs] at he
    obtain ⟨f,hf,rfl⟩ := he
    rw [S.fill_direct hh arc Y (S.primary_other hh arc hs),mirror_back ((Y _).val.valid _ hf).1]
    exact hf
private def select (S : SignedMarks D) (arc : OppositeArcs h u)
    (X : {X : ∀ s, D.Piece s // S.Coherent arc X}) (r : S.Representatives arc) : S.Factor arc r :=
  ⟨X.val r.val,fun eq e he => Eq.mp (congrArg (fun s => mirror (2*h-1) e ∈ (X.val s).edges) eq) (X.property r.val e he)⟩
noncomputable def orbitEquiv (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) :
    {T : D.Face // Symmetric T.val} ≃ (∀ r, S.Factor arc r) := by
  apply (S.fixedEquiv hh arc).trans
  refine ⟨S.select arc,fun Y => ⟨S.fill hh arc Y,S.fill_coherent hh arc Y⟩,?_,?_⟩
  · intro X
    apply Subtype.ext
    funext s
    by_cases hs : S.Primary arc s
    · exact S.fill_direct hh arc _ hs
    · apply CellTri.ext
      rw [S.fill_other hh arc _ hs]
      have eq := (S.coherent_pieces hh arc X.val).mp X.property (S.sector arc s)
      have edges := congrArg CellTri.edges eq
      change mirror (2*h-1) '' (X.val (S.sector arc s)).edges = (X.val (S.sector arc (S.sector arc s))).edges at edges
      rwa [S.sector_invol hh arc] at edges
  · intro Y
    funext r
    apply Subtype.ext
    exact S.fill_direct hh arc Y r.property
theorem orbit_path (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (T U : {T : D.Face // Symmetric T.val}) :
    Relation.ReflTransGen UpFlip T.val.val U.val.val ↔ ∀ r,
      Relation.ReflTransGen CellUp ((S.orbitEquiv hh arc T r).val) ((S.orbitEquiv hh arc U r).val) := by
  rw [D.path_iff]
  constructor
  · exact fun p r => p r.val
  · intro p s
    by_cases hs : S.Primary arc s
    · exact p ⟨s,hs⟩
    · let t := S.sector arc s
      have main : Relation.ReflTransGen CellUp (D.restrict T.val t) (D.restrict U.val t) :=
        p ⟨t,S.primary_other hh arc hs⟩
      have lifted := S.mirrorPiece_path hh arc main
      have moved (A : {T : D.Face // Symmetric T.val}) :
          S.mirrorPiece hh arc (D.restrict A.val t) = D.restrict A.val (S.sector arc t) :=
        (S.coherent_pieces hh arc (D.equiv A.val)).mp ((S.coherent_iff hh arc A.val).mpr A.property) t
      rw [moved T,moved U] at lifted
      exact Eq.mp (congrArg (fun z => Relation.ReflTransGen CellUp (D.restrict T.val z) (D.restrict U.val z))
        (S.sector_invol hh arc s)) lifted
end Polygon.SignedMarks

section
namespace Polygon
open Reading
theorem upPath_antisymm {M u} {T U : Triangulation M u}
    (a : Relation.ReflTransGen UpFlip T U) (b : Relation.ReflTransGen UpFlip U T) : T=U := by
  have down {x y : ℕ} (xy : x<y) : Forced T y x ↔ Forced U y x :=
    ⟨path_forced a xy,path_forced b xy⟩
  have asc (V : Triangulation M u) {x y : ℕ} (xy : x<y) :
      canonical V x y ↔ ¬Forced V y x := by
    unfold canonical
    exact ⟨fun h => h.elim (fun f g => forced_irrefl V x (f.trans g)) And.right,fun h => Or.inr ⟨xy,h⟩⟩
  have ord : canonical T=canonical U := by
    funext x y
    apply propext
    rcases lt_trichotomy x y with xy|rfl|yx
    · simpa only [asc T xy,asc U xy] using (down xy).not
    · simp [canonical_irrefl]
    · simpa only [canonical,not_lt.mpr yx.le,false_and,or_false] using down yx
  have clk : canonicalTime T=canonicalTime U := by
    funext k
    have same : predecessors T k=predecessors U k := by
      ext z
      simp only [predecessors,Finset.mem_filter]
      rw [ord]
    simp [canonicalTime,same]
  have eq := congrArg Triangulation.edges (canonicalTime_sweeps T)
  have eq' := congrArg Triangulation.edges (canonicalTime_sweeps U)
  change T.edges = sweepEdges M u (canonicalTime T) at eq
  change U.edges = sweepEdges M u (canonicalTime U) at eq'
  rw [clk] at eq
  have edges := eq.trans eq'.symm
  cases T; cases U; congr
theorem cellPath_antisymm {M u V} {A B : CellTri M u V}
    (p : Relation.ReflTransGen CellUp A B) (q : Relation.ReflTransGen CellUp B A) : A=B := by
  classical
  let vertices := CellCoordinates.vertices M V
  by_cases enough : 0<vertices.card
  · let C := CellCoordinates.ofVertices (M:=M) (V:=V) (m:=vertices.card-1)
        (show vertices.card=vertices.card-1+1 by omega)
    exact (C.equiv u).injective (upPath_antisymm ((C.path_iff A B).mp p) ((C.path_iff B A).mp q))
  · apply CellTri.ext
    ext e
    have no (X : CellTri M u V) (he : e∈X.edges) : False := by
      obtain ⟨v,_,vb⟩ := X.valid e he
      exact enough (Finset.card_pos.mpr ⟨e.2,CellCoordinates.mem_vertices.mpr ⟨v.2,vb⟩⟩)
    exact ⟨fun he => (no A he).elim,fun he => (no B he).elim⟩
end Polygon
section
theorem product_linear_iff {ι : Type*} {β : ι→Type*} (r : ∀ i, β i→β i→Prop)
    (refl : ∀ i x, r i x x) (anti : ∀ i {x y}, r i x y → r i y x → x=y) (X Y : ∀ i, β i) :
    (X,Y)∈linearIntervalPairs (fun A B => ∀ i, r i (A i) (B i)) ↔
      (∀ i, (X i,Y i)∈linearIntervalPairs (r i)) ∧ Set.Subsingleton {i | X i≠Y i} := by
  classical
  constructor
  · rintro ⟨xy,chain⟩
    have between {i} {v : β i} (a : r i (X i) v) (b : r i v (Y i)) :
        (∀ j, r j (X j) (Function.update X i v j)) ∧ (∀ j, r j (Function.update X i v j) (Y j)) := by
      constructor <;> intro j <;> by_cases eq : j=i
      · subst j; simpa using a
      · simpa [Function.update_of_ne eq] using refl j (X j)
      · subst j; simpa using b
      · simpa [Function.update_of_ne eq] using xy j
    constructor
    · intro i
      refine ⟨xy i,?_⟩
      intro v w xv vy xw wy
      rcases chain _ _ (between xv vy).1 (between xv vy).2 (between xw wy).1 (between xw wy).2 with h|h
      · exact Or.inl (by simpa using h i)
      · exact Or.inr (by simpa using h i)
    · intro i hi j hj
      change X i≠Y i at hi
      change X j≠Y j at hj
      by_contra diff
      have pi := between (xy i) (refl i (Y i))
      have pj := between (xy j) (refl j (Y j))
      rcases chain _ _ pi.1 pi.2 pj.1 pj.2 with a|b
      · exact hi (anti i (xy i) (by simpa [Function.update_of_ne diff] using a i))
      · exact hj (anti j (xy j) (by simpa [Function.update_of_ne (Ne.symm diff)] using b j))
  · rintro ⟨localChain,unique⟩
    refine ⟨fun i => (localChain i).1,?_⟩
    intro F G xf fy xg gy
    have const {i} (eq : X i=Y i) : F i=G i := by
      have a := anti i (xf i) (by simpa [eq] using fy i)
      have b := anti i (xg i) (by simpa [eq] using gy i)
      exact a.symm.trans b
    by_cases differs : ∃ i, X i≠Y i
    · obtain ⟨i,diff⟩ := differs
      have others {j} (ne : j≠i) : F j=G j := const (by by_contra bad; exact ne (unique bad diff))
      rcases (localChain i).2 (F i) (G i) (xf i) (fy i) (xg i) (gy i) with f|g
      · left; intro j; by_cases eq : j=i
        · subst j; exact f
        · rw [others eq]; exact refl _ _
      · right; intro j; by_cases eq : j=i
        · subst j; exact g
        · rw [others eq]; exact refl _ _
    · left; intro i
      rw [const (by by_contra bad; exact differs ⟨i,bad⟩)]
      exact refl _ _
theorem linear_interval_equiv {α β : Type*} {r : α→α→Prop} {s : β→β→Prop}
    (E : α≃β) (pres : ∀ x y, r x y ↔ s (E x) (E y)) (X Y : α) :
    (X,Y)∈linearIntervalPairs r ↔ (E X,E Y)∈linearIntervalPairs s := by
  constructor
  · rintro ⟨xy,chain⟩
    refine ⟨(pres _ _).mp xy,?_⟩
    intro x y
    obtain ⟨x,rfl⟩ := E.surjective x
    obtain ⟨y,rfl⟩ := E.surjective y
    simp only [←pres]
    exact chain x y
  · rintro ⟨xy,chain⟩
    refine ⟨(pres _ _).mpr xy,?_⟩
    intro x y ax xb ay yb
    exact (chain _ _ ((pres _ _).mp ax) ((pres _ _).mp xb) ((pres _ _).mp ay) ((pres _ _).mp yb)).imp
      (pres _ _).mpr (pres _ _).mpr
end
namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
abbrev Whole (M : ℕ) (u : ℕ→Bool) := {T : Triangulation M u // Symmetric T}
abbrev InFace (D : Marks ι (2*h-1) u) := {T : D.Face // Symmetric T.val}
def ambient {M u} (T U : Whole M u) : Prop := Relation.ReflTransGen UpFlip T.val U.val
def wholeOfFace (T : InFace D) : Whole (2*h-1) u := ⟨T.val.val,T.property⟩
omit [Finite ι] in
theorem common_face_linear (T U : InFace D) :
    (wholeOfFace T,wholeOfFace U)∈linearIntervalPairs ambient ↔
      (T,U)∈linearIntervalPairs (fun A B : InFace D => ambient (wholeOfFace A) (wholeOfFace B)) := by
  constructor
  · rintro ⟨a,chain⟩
    exact ⟨a,fun x y => chain (wholeOfFace x) (wholeOfFace y)⟩
  · rintro ⟨a,chain⟩
    refine ⟨a,?_⟩
    intro x y tx xu ty yu
    let lift (V : Whole (2*h-1) u) (p : ambient (wholeOfFace T) V) (q : ambient V (wholeOfFace U)) :
        InFace D := ⟨⟨V.val,fun i => common_chord_directed p q (T.val.property i) (U.val.property i)⟩,V.property⟩
    exact chain (lift x tx xu) (lift y ty yu) tx xu ty yu
def factorOrder (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc)
    (X Y : S.Factor arc r) := Relation.ReflTransGen CellUp X.val Y.val
theorem chain_iff (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (T U : InFace D) :
    let E := S.orbitEquiv hh arc
    (wholeOfFace T,wholeOfFace U)∈linearIntervalPairs ambient ↔
    (∀ r, (E T r,E U r)∈linearIntervalPairs (S.factorOrder arc r)) ∧
      Set.Subsingleton {r | E T r≠E U r} := by
  dsimp only
  rw [common_face_linear T U]
  exact (linear_interval_equiv (r:=fun A B : InFace D => ambient (wholeOfFace A) (wholeOfFace B))
      (s:=fun (X Y : ∀ r : S.Representatives arc, S.Factor arc r) => ∀ r, S.factorOrder arc r (X r) (Y r)) (S.orbitEquiv hh arc) (S.orbit_path hh arc) T U).trans
    (product_linear_iff (S.factorOrder arc) (fun _ _ => .refl)
      (fun _ _ _ a b => Subtype.ext (cellPath_antisymm a b)) _ _)
end Polygon.SignedMarks
end

namespace Polygon
open Reading
abbrev Common {M u} (T U : Triangulation M u) := {e : Chord // e∈T.edges ∧ e∈U.edges}
instance {M u} (T U : Triangulation M u) : Finite (Common T U) := by
  let f (e : Common T U) : Fin (M+1) × Fin (M+1) :=
    let v := T.valid _ e.property.1
    (⟨e.val.1,Nat.lt_succ_of_le (v.1.le.trans v.2)⟩,⟨e.val.2,Nat.lt_succ_of_le v.2⟩)
  apply Finite.of_injective f
  intro e d eq
  exact Subtype.ext (Prod.ext (congrArg (fun z => z.1.val) eq) (congrArg (fun z => z.2.val) eq))
def commonMarks {M u} (T U : Triangulation M u) : Marks (Common T U) M u where
  chord := Subtype.val
  valid i := T.valid i.val i.property.1
  compatible i j := T.compatible i.val i.property.1 j.val j.property.1
def commonLeft {M u} (T U : Triangulation M u) : (commonMarks T U).Face := ⟨T,fun i => i.property.1⟩
def commonRight {M u} (T U : Triangulation M u) : (commonMarks T U).Face := ⟨U,fun i => i.property.2⟩
theorem common_spanning {M u} (T U : Triangulation M u) (s : Common T U→Bool) {m : ℕ}
    (C : CellCoordinates M (region M u (commonMarks T U).chord s) m) :
    Spanning (C.restrict ((commonMarks T U).restrict (commonLeft T U) s))
      (C.restrict ((commonMarks T U).restrict (commonRight T U) s)) := by
  rintro e ⟨ve,te,_⟩ ⟨_,ue,_⟩
  let i : Common T U := ⟨CellCoordinates.mapPair C.label e,te,ue⟩
  refine ⟨ve,?_⟩
  intro d vd cross
  have both := C.valid_label vd
  have impossible := cut_safe (d:=(commonMarks T U).chord i) (s i)
    (e:=CellCoordinates.mapPair C.label d) ⟨both.2.1 i,both.2.2 i⟩
  exact impossible ((C.map_cross_iff u ve vd).mpr cross)
def commonSymmetry {M u} (T U : SignedMarks.Whole M u) : SignedMarks (commonMarks T.val U.val) where
  conjugate i := ⟨mirror M i.val,T.property _ _ i.property.1,U.property _ _ i.property.2⟩
  invol i := Subtype.ext (mirror_back (T.val.valid _ i.property.1))
  chord_conj _ := rfl
def commonSignedLeft {M u} (T U : SignedMarks.Whole M u) :
    {W : (commonMarks T.val U.val).Face // Symmetric W.val} := ⟨commonLeft T.val U.val,T.property⟩
def commonSignedRight {M u} (T U : SignedMarks.Whole M u) :
    {W : (commonMarks T.val U.val).Face // Symmetric W.val} := ⟨commonRight T.val U.val,U.property⟩
theorem common_chain_iff {h u} (hh : 0<h) (arc : OppositeArcs h u)
    (T U : SignedMarks.Whole (2*h-1) u) :
    let S := commonSymmetry T U
    let E := S.orbitEquiv hh arc
    let L := E (commonSignedLeft T U)
    let R := E (commonSignedRight T U)
    (T,U)∈linearIntervalPairs SignedMarks.ambient ↔
      (∀ r, (L r,R r)∈linearIntervalPairs (S.factorOrder arc r)) ∧
        Set.Subsingleton {r | L r≠R r} :=
  (commonSymmetry T U).chain_iff hh arc (commonSignedLeft T U) (commonSignedRight T U)
end Polygon

section
namespace Polygon
open Reading
structure ArcChange (M : ℕ) (u v : ℕ→Bool) : Prop where
  inside : ∀ i, 0 < i → i < M → u i=v i
namespace ArcChange
private theorem different {a b c d : ℕ} (h : Alternates a b c d) :
    a≠c ∧ b≠c ∧ b≠d := by
  unfold Alternates at h
  rcases h with z|z|z|z|z|z|z|z <;> omega
private theorem cross_left {M u v} (D : ArcChange M u v) {a b c d} (ab : a < b) (cd : c < d)
    (bm : b ≤ M) (dm : d ≤ M) (ac : a < c) :
    Crosses M u (a,b) (c,d) ↔ Crosses M v (a,b) (c,d) := by
  rcases lt_trichotomy b c with bc|rfl|cb
  · let q : Quad M := ⟨a,b,c,d,ab,bc,cd,dm⟩
    exact iff_of_false (quadrilateral_crossings u q).1 (quadrilateral_crossings v q).1
  · exact iff_of_false (fun h => (different h).2.1 rfl) (fun h => (different h).2.1 rfl)
  · rcases lt_trichotomy b d with bd|rfl|db
    · let q : Quad M := ⟨a,c,b,d,ac,cb,bd,dm⟩
      have iu := D.inside c (by omega) (by omega)
      have ju := D.inside b (by omega) (by omega)
      exact (quadrilateral_crossings u q).2.1.trans (by simpa [q,iu,ju] using (quadrilateral_crossings v q).2.1.symm)
    · exact iff_of_false (fun h => (different h).2.2 rfl) (fun h => (different h).2.2 rfl)
    · let q : Quad M := ⟨a,c,d,b,ac,cd,db,bm⟩
      have iu := D.inside c (by omega) (by omega)
      have ju := D.inside d (by omega) (by omega)
      exact (quadrilateral_crossings u q).2.2.trans (by simpa [q,iu,ju] using (quadrilateral_crossings v q).2.2.symm)
theorem cross_iff {M u v} (D : ArcChange M u v) {e f : Chord} (ve : Valid M e) (vf : Valid M f) :
    Crosses M u e f ↔ Crosses M v e f := by
  obtain ⟨a,b⟩ := e; obtain ⟨c,d⟩ := f
  obtain ⟨ab,bm⟩ := ve; obtain ⟨cd,dm⟩ := vf
  rcases lt_trichotomy a c with ac|rfl|ca
  · exact D.cross_left ab cd bm dm ac
  · exact iff_of_false (fun h => (different h).1 rfl) (fun h => (different h).1 rfl)
  · exact ⟨fun h => alternates_comm ((D.cross_left cd ab dm bm ca).mp (alternates_comm h)),
      fun h => alternates_comm ((D.cross_left cd ab dm bm ca).mpr (alternates_comm h))⟩
def move {M u v} (D : ArcChange M u v) (T : Triangulation M u) : Triangulation M v where
  edges := T.edges
  valid := T.valid
  compatible e he f hf := (D.cross_iff (T.valid e he) (T.valid f hf)).not.mp (T.compatible _ he _ hf)
  maximal e ve safe := T.maximal e ve (fun _ hf => (D.cross_iff ve (T.valid _ hf)).not.mpr (safe _ hf))
def equiv {M u v} (D : ArcChange M u v) : Triangulation M u ≃ Triangulation M v where
  toFun := D.move
  invFun := (⟨fun i lo hi => (D.inside i lo hi).symm⟩ : ArcChange M v u).move
  left_inv _ := rfl
  right_inv _ := rfl
theorem flip_iff {M u v} (D : ArcChange M u v) (T U : Triangulation M u) :
    UpFlip T U ↔ UpFlip (D.move T) (D.move U) := by
  rw [upFlip_iff_edgeStep,upFlip_iff_edgeStep]
  apply exists_congr
  intro q
  have a := q.ai; have i := q.ij; have j := q.jc; have c := q.bound
  have hi := D.inside q.i (by omega) (by omega)
  have hj := D.inside q.j (by omega) (by omega)
  simp only [EdgeStep,departing,arriving,Quad.r,Quad.s,hi,hj,move]
theorem path_iff {M u v} (D : ArcChange M u v) (T U : Triangulation M u) :
    Relation.ReflTransGen UpFlip T U ↔ Relation.ReflTransGen UpFlip (D.move T) (D.move U) := by
  constructor
  · exact Relation.ReflTransGen.lift D.move (fun X Y => (D.flip_iff X Y).mp) T U
  · let B : ArcChange M v u := ⟨fun i lo hi => (D.inside i lo hi).symm⟩
    exact Relation.ReflTransGen.lift B.move (fun X Y => (B.flip_iff X Y).mp) (D.move T) (D.move U)
end ArcChange
namespace CellCoordinates
theorem opposite_label {M V m} (C : CellCoordinates M V m)
    (stable : ∀ x, x ≤ M → V x → V (M-x)) {i : ℕ} (hi : i  ≤  m) :
    C.label (m-i)=M-C.label i := by
  let f (k : Fin (m+1)) : Fin (m+1) :=
    let t := C.valid (m-k.val) (Nat.sub_le ..)
    ⟨C.index (M-C.label (m-k)),Nat.lt_succ_of_le (C.bound _ (Nat.sub_le ..) (stable _ t.1 t.2))⟩
  have mono : StrictMono f := by
    intro j k jk
    have jh := j.isLt
    have kh := k.isLt
    have ord : j.val < k.val := jk
    have g := C.monotone (m-k.val) (m-j.val) (by omega) (Nat.sub_le ..)
    have h₁ := C.valid (m-k.val) (Nat.sub_le ..)
    have h₂ := C.valid (m-j.val) (Nat.sub_le ..)
    exact C.index_lt (by omega : M-C.label (m-j.val) < M-C.label (m-k.val)) (Nat.sub_le ..)
      (stable _ h₂.1 h₂.2) (stable _ h₁.1 h₁.2)
  have key := congrArg Fin.val (congrFun mono.eq_id ⟨i,Nat.lt_succ_of_le hi⟩)
  change C.index (M-C.label (m-i))=i at key
  have hv := C.valid (m-i) (Nat.sub_le ..)
  have hi' := C.valid i hi
  have restore := C.rightInv (M-C.label (m-i)) (Nat.sub_le ..) (stable _ hv.1 hv.2)
  rw [key] at restore
  omega
theorem central_size {h V m} (hh : 0 < h) (C : CellCoordinates (2*h-1) V m)
    (stable : ∀ x, x ≤ 2*h-1 → V x → V (2*h-1-x)) : ∃ k>0, m=2*k-1 := by
  have opp := C.opposite_label stable (i:=m/2) (by omega)
  have valid := (C.valid (m/2) (by omega)).1
  by_cases even : m%2=0
  · rw [show m-m/2=m/2 by omega] at opp
    omega
  · exact ⟨(m+1)/2,by omega,by omega⟩
def normalizeArc (m : ℕ) (v : ℕ→Bool) (i : ℕ) : Bool :=
  if i=0 ∨ m ≤ i then false else v i
theorem normalize_change (m : ℕ) (v : ℕ→Bool) : ArcChange m v (normalizeArc m v) :=
  ⟨fun i lo hi => by simp [normalizeArc,show ¬(i=0 ∨ m ≤ i) by omega]⟩
theorem induced_arcs {h V k u} (arc : OppositeArcs h u) (C : CellCoordinates (2*h-1) V (2*k-1))
    (stable : ∀ x, x ≤ 2*h-1 → V x → V (2*h-1-x)) :
    OppositeArcs k (normalizeArc (2*k-1) (u ∘ C.label)) := by
  refine ⟨by simp [normalizeArc],by simp [normalizeArc],?_⟩
  intro x lo hi
  have lower := C.monotone 0 x lo hi.le
  have upper := C.monotone x (2*k-1) hi le_rfl
  have bound := (C.valid (2*k-1) le_rfl).1
  have flip := arc.opposite (C.label x) (by omega) (by omega)
  have both := C.opposite_label stable hi.le
  simp only [normalizeArc,if_neg (show ¬(x=0 ∨ 2*k-1 ≤ x) by omega),
    if_neg (show ¬(2*k-1-x=0 ∨ 2*k-1 ≤ 2*k-1-x) by omega),Function.comp_apply,both,flip]
theorem mapPair_opposite {M V m} (C : CellCoordinates M V m)
    (stable : ∀ x, x ≤ M → V x → V (M-x)) {e} (ve : Valid m e) :
    mapPair C.label (mirror m e)=mirror M (mapPair C.label e) :=
  Prod.ext (C.opposite_label stable ve.2) (C.opposite_label stable (ve.1.le.trans ve.2))
theorem symmetric_iff {M V m u} (C : CellCoordinates M V m)
    (stable : ∀ x, x ≤ M → V x → V (M-x)) (A : CellTri M u V) :
    (∀ e, e∈A.edges → mirror M e∈A.edges) ↔ Symmetric (C.restrict A) := by
  constructor
  · rintro sym a b ⟨ve,he⟩
    refine ⟨mirror_valid ve,?_⟩
    change mapPair C.label (mirror m (a,b))∈A.edges
    rw [C.mapPair_opposite stable ve]
    exact sym _ he
  · intro sym e he
    obtain ⟨v,v₁,v₂⟩ := A.valid _ he
    let f := mapPair C.index e
    have vf := C.valid_index v v₁ v₂
    have back := C.remap v v₁ v₂
    have mem : f∈(C.restrict A).edges := ⟨vf,by rwa [back]⟩
    have out := (sym f.1 f.2 mem).2
    change mapPair C.label (mirror m f) ∈ A.edges at out
    rwa [C.mapPair_opposite stable vf,back] at out
end CellCoordinates
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u}
theorem sector_card (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (s : ι→Bool) :
    (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord (S.sector arc s))).card =
    (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord s)).card := by
  symm
  apply Finset.card_bij (fun x _ => 2*h-1-x)
  · intro x hx
    obtain ⟨xm,v⟩ := CellCoordinates.mem_vertices.mp hx
    exact CellCoordinates.mem_vertices.mpr ⟨Nat.sub_le ..,(S.region_iff hh arc s (by omega)).mpr v⟩
  · intro x hx y hy eq
    have xm := (CellCoordinates.mem_vertices.mp hx).1
    have ym := (CellCoordinates.mem_vertices.mp hy).1
    omega
  · intro y hy
    obtain ⟨ym,v⟩ := CellCoordinates.mem_vertices.mp hy
    have back : 2*h-1-(2*h-1-y)=y := by omega
    exact ⟨2*h-1-y,CellCoordinates.mem_vertices.mpr ⟨Nat.sub_le ..,
      (S.region_iff hh arc s (by omega : 2*h-1-y<2*h)).mp (by rwa [back])⟩,back⟩
theorem fixed_stable (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) {s : ι→Bool}
    (eq : S.sector arc s=s) {x : ℕ} (xm : x≤2*h-1) (v : region (2*h-1) u D.chord s x) :
    region (2*h-1) u D.chord s (2*h-1-x) := by
  have r := (S.region_iff hh arc s (by omega : x<2*h)).mpr v
  rwa [eq] at r
variable [Finite ι]
noncomputable def ordinaryFactorEquiv (S : SignedMarks D) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (ne : S.sector arc r.val≠r.val) {m : ℕ}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    S.Factor arc r ≃ Triangulation m (CellCoordinates.normalizeArc m (u ∘ C.label)) := by
  apply Equiv.trans _ ((C.equiv u).trans (CellCoordinates.normalize_change m (u ∘ C.label)).equiv)
  exact ⟨Subtype.val,fun A => ⟨A,fun h => (ne h).elim⟩,fun _ => rfl,fun _ => rfl⟩
theorem ordinary_factor_path (S : SignedMarks D) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (ne : S.sector arc r.val≠r.val) {m : ℕ}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ Relation.ReflTransGen UpFlip (S.ordinaryFactorEquiv arc r ne C A)
      (S.ordinaryFactorEquiv arc r ne C B) :=
  (C.path_iff A.val B.val).trans ((CellCoordinates.normalize_change m (u ∘ C.label)).path_iff _ _)
noncomputable def centralFactorEquiv (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (fix : S.sector arc r.val=r.val) {m : ℕ}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    S.Factor arc r ≃ Whole m (CellCoordinates.normalizeArc m (u ∘ C.label)) := by
  let ch := CellCoordinates.normalize_change m (u ∘ C.label)
  apply ((C.equiv u).trans ch.equiv).subtypeEquiv
  intro A
  have vert := C.symmetric_iff (fun _ => S.fixed_stable hh arc fix) A
  exact ⟨fun good => vert.mp (good fix),fun good _ => vert.mpr good⟩
theorem central_factor_path (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (fix : S.sector arc r.val=r.val) {m : ℕ}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ ambient (S.centralFactorEquiv hh arc r fix C A)
      (S.centralFactorEquiv hh arc r fix C B) :=
  (C.path_iff A.val B.val).trans ((CellCoordinates.normalize_change m (u ∘ C.label)).path_iff _ _)
end SignedMarks
end Polygon
end

namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u}
noncomputable abbrev polygonVertices {M u} (D : Marks ι M u) (s : ι→Bool) :=
  CellCoordinates.vertices M (region M u D.chord s)
variable [Finite ι]
theorem central_coordinates (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (fix : S.sector arc r.val=r.val) (nonempty : (polygonVertices D r.val).Nonempty) :
    ∃ k>0, ∃ C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (2*k-1),
      (polygonVertices D r.val).card=2*k ∧
      OppositeArcs k (CellCoordinates.normalizeArc (2*k-1) (u ∘ C.label)) := by
  let n := (polygonVertices D r.val).card
  have pos : 0<n := Finset.card_pos.mpr nonempty
  let C := CellCoordinates.ofVertices (M:=2*h-1) (V:=region (2*h-1) u D.chord r.val) (m:=n-1)
    (show n=n-1+1 by omega)
  have stable := fun x hx => S.fixed_stable hh arc fix (x:=x) hx
  obtain ⟨k,hk,side⟩ := C.central_size hh stable
  have card : (polygonVertices D r.val).card=2*k := by change n=2*k; omega
  let C' := CellCoordinates.ofVertices (M:=2*h-1) (V:=region (2*h-1) u D.chord r.val) (m:=2*k-1)
    (show (polygonVertices D r.val).card=2*k-1+1 by omega)
  exact ⟨k,hk,C',card,C'.induced_arcs arc stable⟩
end Polygon.SignedMarks

section
namespace Polygon
open Local Reading
private def addPair (j : ℕ) : Chord ↪ Chord where
  toFun e := (j+e.1,j+e.2)
  inj' := by rintro ⟨a,b⟩ ⟨x,y⟩ e; rcases Prod.mk.inj e with ⟨p,q⟩; exact Prod.ext (Nat.add_left_cancel p) (Nat.add_left_cancel q)
theorem assemble_card {n : ℕ} (p : RootParts n) :
    (code (assemble p)).card = (code p.2.1).card + (code p.2.2).card + 1 := by
  classical
  let j := p.1.val+1
  let L := code p.2.1
  let R := (code p.2.2).map (addPair j)
  have ij := p.1.isLt
  have shift (a b : ℕ) : (a,b)∈R ↔
      j≤a ∧ (a-j,b-j)∈p.2.2.edges ∧ a<b ∧ b≤n+2 := by
    constructor
    · intro e
      obtain ⟨⟨x,y⟩,h,eq⟩ := Finset.mem_map.mp e
      have k := (mem_code _ _).mp h
      obtain ⟨ab,ym⟩ := p.2.2.valid _ k
      change x<y at ab; change y≤n-p.1.val+1 at ym
      obtain ⟨rfl,rfl⟩ : j+x=a ∧ j+y=b := Prod.mk.inj eq
      exact ⟨by omega,by simpa using k,by omega,by dsimp [j]; omega⟩
    · rintro ⟨h,k,ab,_⟩
      exact Finset.mem_map.mpr ⟨(a-j,b-j),(mem_code _ _).mpr k,Prod.ext (by change j+(a-j)=a; omega) (by change j+(b-j)=b; omega)⟩
  have reps : code (assemble p)=insert (0,n+2) (L∪R) := by
    ext ⟨a,b⟩
    simp only [mem_code,Finset.mem_insert,Finset.mem_union,Prod.mk.injEq,shift,L,assemble_spec,j]
  have dj : Disjoint L R := by
    rw [Finset.disjoint_left]
    rintro ⟨a,b⟩ e f
    have eb := (p.2.1.valid _ ((mem_code _ _).mp e)).2
    change b≤j at eb
    have ff := (shift a b).mp f
    omega
  have no : (0,n+2)∉L∪R := by
    intro h
    rcases Finset.mem_union.mp h with l|r
    · have := (p.2.1.valid _ ((mem_code _ _).mp l)).2
      change n+2≤p.1.val+1 at this; omega
    · have := ((shift 0 _).mp r).1; dsimp [j] at this; omega
  rw [reps,Finset.card_insert_of_notMem no,Finset.card_union_of_disjoint dj,Finset.card_map]
theorem cyclic_edge_card (m : ℕ) (T : Half (m+1)) : (code T).card = 2*m+1 := by
  induction m using Nat.caseStrongRecOn with
  | zero =>
    have eq : code T={(0,1)} := by
      ext ⟨a,b⟩; rw [mem_code,Finset.mem_singleton,Prod.mk.injEq]
      constructor
      · intro e
        have v := T.valid _ e
        change a<b ∧ b≤1 at v; omega
      · rintro ⟨rfl,rfl⟩; exact outerEdge (by decide) T
    simp [eq]
  | ind n ih =>
    obtain ⟨p,rfl⟩ := assemble_surjective n T
    rw [assemble_card,ih p.1.val (by have := p.1.isLt; omega),ih (n-p.1.val) (Nat.sub_le ..)]
    have := p.1.isLt; omega
structure BoundaryCoordinates (M : ℕ) (u : ℕ→Bool) where
  rank : ℕ→ℕ
  unrank : ℕ→ℕ
  bound : ∀ x, x≤M → rank x≤M
  ubound : ∀ x, x≤M → unrank x≤M
  right : ∀ x, x≤M → rank (unrank x)=x
  left : ∀ x, x≤M → unrank (rank x)=x
  lt_iff : ∀ x y, x≤M → y≤M → (rank x < rank y ↔ position M u x < position M u y)
noncomputable def boundaryCoordinates (M : ℕ) (u : ℕ→Bool) : BoundaryCoordinates M u := by
  let pos (x : Fin (M+1)) := position M u x.val
  have inj : Function.Injective pos := by
    intro x y eq
    apply Fin.ext
    have := x.isLt; have := y.isLt
    dsimp [pos,position] at eq; split_ifs at eq <;> omega
  have ex := TypeB.realize_order (fun x y => pos x<pos y) (fun x => lt_irrefl _)
    (fun a b => a.trans b) (fun x y ne => lt_or_gt_of_ne (inj.ne ne))
  let p := ex.choose
  let f (q : Equiv.Perm (Fin (M+1))) (x : ℕ) := if h : x≤M then (q ⟨x,by omega⟩).val else 0
  have bd (q) (x : ℕ) (hx : x≤M) : f q x≤M := by simp only [f,dif_pos hx]; exact Nat.le_of_lt_succ (q _).isLt
  have back (q) (x : ℕ) (hx : x≤M) : f q.symm (f q x)=x := by
    dsimp only [f]; rw [dif_pos hx,dif_pos (Nat.le_of_lt_succ (q _).isLt)]; simp
  exact ⟨f p,f p.symm,bd p,bd p.symm,back p.symm,back p,fun x y hx hy => by
    simp only [f,dif_pos hx,dif_pos hy]
    exact ex.choose_spec _ _⟩
namespace BoundaryCoordinates
variable {M : ℕ} {u : ℕ→Bool} (P : BoundaryCoordinates M u)
private theorem map_valid (f g : ℕ→ℕ) (bound : ∀ x, x≤M → f x≤M)
    (inv : ∀ x, x≤M → g (f x)=x) {e : Chord} (v : Valid M e) :
    Valid M (imageChord f e) := by
  apply chord_valid_iff.mpr
  have a := v.1.le.trans v.2
  have b := v.2
  exact ⟨fun eq => v.1.ne ((inv _ a).symm.trans ((congrArg g eq).trans (inv _ b))),bound _ a,bound _ b⟩
theorem rv {e} (v : Valid M e) : Valid M (imageChord P.rank e) := map_valid _ _ P.bound P.left v
theorem uv {e} (v : Valid M e) : Valid M (imageChord P.unrank e) := map_valid _ _ P.ubound P.right v
private theorem undo (f g : ℕ→ℕ) (inv : ∀ x, x≤M → g (f x)=x) {e : Chord} (v : Valid M e) :
    imageChord g (imageChord f e)=e := by
  rw [image_image]
  change orderedChord (g (f e.1)) (g (f e.2))=e
  rw [inv _ (v.1.le.trans v.2),inv _ v.2]
  exact Prod.ext (min_eq_left v.1.le) (max_eq_right v.1.le)
theorem back {e} (v : Valid M e) : imageChord P.unrank (imageChord P.rank e)=e := undo _ _ P.left v
theorem fwd {e} (v : Valid M e) : imageChord P.rank (imageChord P.unrank e)=e := undo _ _ P.right v
theorem cross {e f} (ve : Valid M e) (vf : Valid M f) :
    Crosses M (fun _=>false) (imageChord P.rank e) (imageChord P.rank f) ↔ Crosses M u e f := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  change Alternates (min _ _) (max _ _) (min _ _) (max _ _) ↔ _
  rw [sorted_alt]
  have aM := ve.1.le.trans ve.2; have bM := ve.2
  have xM := vf.1.le.trans vf.2; have yM := vf.2
  change a≤M at aM; change b≤M at bM; change x≤M at xM; change y≤M at yM
  simp only [Crosses,Alternates,P.lt_iff _ _ aM xM,P.lt_iff _ _ aM yM,P.lt_iff _ _ bM xM,P.lt_iff _ _ bM yM,
    P.lt_iff _ _ xM aM,P.lt_iff _ _ yM aM,P.lt_iff _ _ xM bM,P.lt_iff _ _ yM bM]
def cyclic (T : Triangulation M u) : Half M where
  edges := imageChord P.rank '' T.edges
  valid := by rintro e ⟨f,h,rfl⟩; exact P.rv (T.valid f h)
  compatible := by rintro _ ⟨e,h,rfl⟩ _ ⟨f,g,rfl⟩; exact (P.cross (T.valid e h) (T.valid f g)).not.mpr (T.compatible _ h _ g)
  maximal e v safe := by
    have eq := P.fwd v
    refine ⟨_,T.maximal _ (P.uv v) ?_,eq⟩
    intro f hf c
    have hit := (P.cross (P.uv v) (T.valid f hf)).mpr c
    exact safe _ ⟨f,hf,rfl⟩ (eq ▸ hit)
theorem boundary_iff {e} (v : Valid M e) :
    Boundary M u e ↔ Boundary M (fun _=>false) (imageChord P.rank e) := by
  refine ⟨fun b => ⟨P.rv v,?_⟩,fun b => ⟨v,?_⟩⟩
  · intro f vf; rw [←P.fwd vf]
    exact (P.cross v (P.uv vf)).not.mpr (b.2 _ (P.uv vf))
  · intro f vf; exact (P.cross v vf).not.mp (b.2 _ (P.rv vf))
theorem card_eq (T : Triangulation M u) :
    (code (P.cyclic T)).card=(code T).card := by
  classical
  have e : code (P.cyclic T)=(code T).image (imageChord P.rank) := by
    ext f; simp only [mem_code,Finset.mem_image]
    rfl
  rw [e,Finset.card_image_of_injOn]
  intro a m b k eq
  have aa := P.back (T.valid a ((mem_code T _).mp m))
  have bb := P.back (T.valid b ((mem_code T _).mp k))
  exact aa.symm.trans ((congrArg _ eq).trans bb)
include P in
theorem rim_eq : (rim M (fun _=>false)).card=(rim M u).card := by
  classical
  have e : rim M (fun _=>false)=(rim M u).image (imageChord P.rank) := by
    ext f; simp only [Finset.mem_image,mem_rim]
    constructor
    · intro b; exact ⟨_,(P.boundary_iff (P.uv b.1)).mpr ((P.fwd b.1).symm ▸ b),P.fwd b.1⟩
    · rintro ⟨e,b,rfl⟩; exact (P.boundary_iff b.1).mp b
  rw [e,Finset.card_image_of_injOn]
  intro a m b k eq
  have aa := P.back ((mem_rim a).mp m).1
  have bb := P.back ((mem_rim b).mp k).1
  exact aa.symm.trans ((congrArg _ eq).trans bb)
end BoundaryCoordinates
theorem decorated_card {m u} (T : Triangulation (m+1) u) : (code T).card=2*m+1 :=
  (BoundaryCoordinates.card_eq (boundaryCoordinates _ _) T).symm.trans (cyclic_edge_card _ _)
theorem rim_card {M : ℕ} (u : ℕ→Bool) (hm : 2≤M) : (rim M u).card=M+1 := by
  classical
  rw [←BoundaryCoordinates.rim_eq (boundaryCoordinates M u)]
  let f : ℕ ↪ Chord := ⟨fun i => (i,i+1),fun _ _ eq => congrArg Prod.fst eq⟩
  have seteq : rim M (fun _ => false)=insert (0,M) ((Finset.range M).map f) := by
    ext ⟨a,b⟩
    simp only [mem_rim,Finset.mem_insert,Finset.mem_map,Finset.mem_range,Prod.mk.injEq]
    constructor
    · intro h
      rcases (cyclic_boundary h.1.1 h.1.2).mp h with eq|⟨l,r⟩
      · right; refine ⟨a,?_,Prod.ext rfl eq.symm⟩; have := h.1.2; change b≤M at this; omega
      · exact Or.inl ⟨l,r⟩
    · rintro (⟨rfl,rfl⟩|⟨i,im,eq⟩)
      · exact (cyclic_boundary (by omega) le_rfl).mpr (Or.inr ⟨rfl,rfl⟩)
      · obtain ⟨rfl,rfl⟩ : i=a ∧ i+1=b := Prod.mk.inj eq
        exact (cyclic_boundary (by omega) (by omega)).mpr (Or.inl rfl)
  have notin : (0,M)∉(Finset.range M).map f := by
    rintro e
    obtain ⟨x,_,eq⟩ := Finset.mem_map.mp e
    have h : x=0 ∧ x+1=M := Prod.mk.inj eq
    omega
  rw [seteq,Finset.card_insert_of_notMem notin,Finset.card_map,Finset.card_range]
theorem internal_card (k : ℕ) (u : ℕ→Bool) (T : Triangulation (k+2) u) :
    (code T \ rim (k+2) u).card=k := by
  have sub : rim (k+2) u ⊆ code T := by
    intro e h
    have b := (mem_rim _).mp h
    exact (mem_code _ _).mpr (T.maximal _ b.1 (fun f h => b.2 f (T.valid f h)))
  rw [Finset.card_sdiff_of_subset sub,decorated_card,rim_card _ (by omega)]
  omega
end Polygon
end

namespace Polygon
open Reading Local
theorem loss_triangle (A B C : Finset Chord) :
    (A \ C).card ≤ (A \ B).card + (B \ C).card := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro e h; rcases Finset.mem_sdiff.mp h with ⟨a,c⟩
    by_cases b : e∈B
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨b,c⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨a,b⟩)
  exact (Finset.card_le_card sub).trans (Finset.card_union_le ..)
theorem path_loss {α : Type*} (E : α→Finset Chord) (p : ℕ→α) (m cap : ℕ)
    (hs : ∀ i < m, (E (p i) \ E (p (i+1))).card≤cap) :
    (E (p 0) \ E (p m)).card ≤ cap*m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have pre := ih (fun i hi => hs i (by omega))
    exact (loss_triangle _ (E (p m)) _).trans (by rw [Nat.mul_succ]; exact Nat.add_le_add pre (hs _ (by omega)))
theorem ordinary_loss {M u} {S T : Triangulation M u} (f : UpFlip S T) :
    (code S \ code T).card=1 := by
  obtain ⟨q,ex⟩ := (ordinary_iff _ _).mp f
  have eq : code S \ code T=orbit M false (old u q) := (exchange_iff_code false q S T).mp ex |>.1
  simp [eq,orbit]
theorem signed_loss {M u} {S T : Triangulation M u} (a : Anti M u) (f : OrbitRise S T) :
    (code S \ code T).card≤2 := by
  obtain ⟨q,_,ex⟩ := orbitRise_changes a f
  have eq := ((exchange_iff_code true q S T).mp ex).1
  rw [eq]; exact Finset.card_le_two
private theorem marked_boundary {ι M u} {D : Marks ι M u} {s : ι→Bool} {m}
    (C : CellCoordinates M (region M u D.chord s) m) {e : Chord} (ve : Valid m e)
    (j : ι) (eq : CellCoordinates.mapPair C.label e=D.chord j) : Boundary m (u ∘ C.label) e := by
  refine ⟨ve,fun f vf hit => ?_⟩
  have v := C.valid_label vf
  have no := cut_safe (d:=D.chord j) (e:=CellCoordinates.mapPair C.label f) (s j) ⟨v.2.1 j,v.2.2 j⟩
  exact no (eq ▸ (C.map_cross_iff u ve vf).mpr hit)
noncomputable def InternalImages {ι M u} {D : Marks ι M u} {s : ι→Bool} {m} (C : CellCoordinates M (region M u D.chord s) m)
    (X : D.Face) := (code (C.restrict (D.restrict X s)) \ rim m (u ∘ C.label)).image (CellCoordinates.mapPair C.label)
theorem internalImages_card {ι M u} {D : Marks ι M u} {s : ι→Bool} {k} (C : CellCoordinates M (region M u D.chord s) (k+2))
    (X : D.Face) : (InternalImages C X).card=k := by
  classical
  rw [InternalImages,Finset.card_image_of_injOn,internal_card]
  intro a ha b hb eq
  have va := (C.restrict (D.restrict X s)).valid _ ((mem_code _ _).mp (Finset.mem_sdiff.mp ha).1)
  have vb := (C.restrict (D.restrict X s)).valid _ ((mem_code _ _).mp (Finset.mem_sdiff.mp hb).1)
  exact (C.unmap va).symm.trans ((congrArg (CellCoordinates.mapPair C.index) eq).trans (C.unmap vb))
theorem internalImages_nonmark {ι M u} {D : Marks ι M u} {s : ι→Bool} {m} (C : CellCoordinates M (region M u D.chord s) m)
    (X : D.Face) {f} (h : f∈InternalImages C X) :
    f∈X.val.edges ∧ (∀ i, @onBank M u (D.chord i) (s i) f) ∧ ∀ j, f≠D.chord j := by
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
  rcases Finset.mem_sdiff.mp he with ⟨p,n⟩
  have mem := (mem_code _ _).mp p
  obtain ⟨ve,v⟩ := mem
  obtain ⟨orig,banks⟩ := v
  exact ⟨orig,banks,fun i eq => n ((mem_rim _).mpr (marked_boundary C ve i eq))⟩
theorem cellImages_disjoint {ι M u} {D : Marks ι M u} {s t : ι→Bool} {m n}
    (C : CellCoordinates M (region M u D.chord s) m) (B : CellCoordinates M (region M u D.chord t) n)
    (X : D.Face) (ne : s≠t) : Disjoint (InternalImages C X) (InternalImages B X) := by
  rw [Finset.disjoint_left]
  intro e l r
  obtain ⟨es,ls,notMark⟩ := internalImages_nonmark C X l
  obtain ⟨_,rs,_⟩ := internalImages_nonmark B X r
  obtain ⟨i,neq⟩ := Function.ne_iff.mp ne
  have le := ls i; have ri := rs i
  cases a : s i <;> cases b : t i <;> simp only [a,b] at * <;>
    first | contradiction | exact notMark i (bank_both_eq (D.valid i) (X.val.valid _ es) le ri) |
      exact notMark i (bank_both_eq (D.valid i) (X.val.valid _ es) ri le)
theorem common_image_loss {M u} (S T : Triangulation M u)
    {s : Common S T→Bool} {m}
    (C : CellCoordinates M (region M u (commonMarks S T).chord s) m) :
    InternalImages C (commonLeft S T) ⊆ code S \ code T := by
  intro f h
  obtain ⟨orig,_,notMark⟩ := internalImages_nonmark C (commonLeft S T) h
  exact Finset.mem_sdiff.mpr ⟨(mem_code _ _).mpr orig,fun ft => notMark ⟨f,orig,(mem_code _ _).mp ft⟩ rfl⟩
theorem two_cell_rank_bound {ι M u} {D : Marks ι M u} {s t : ι→Bool} {m n}
    (C : CellCoordinates M (region M u D.chord s) (m+2))
    (B : CellCoordinates M (region M u D.chord t) (n+2)) (X : D.Face) (ne : s≠t)
    {E : Finset Chord} (c : InternalImages C X ⊆ E) (b : InternalImages B X ⊆ E) :
    m+n≤E.card := by
  have le := Finset.card_le_card (Finset.union_subset c b)
  rwa [Finset.card_union_of_disjoint (cellImages_disjoint C B X ne),internalImages_card,internalImages_card] at le
end Polygon

namespace Polygon
open Reading Local
theorem ordinary_window_rank {M u} {p : ℕ→Triangulation M u} {m k}
    (walk : ∀ i < m, UpFlip (p i) (p (i+1)))
    {s : Common (p 0) (p m)→Bool}
    (C : CellCoordinates M (region M u (commonMarks (p 0) (p m)).chord s) (k+2)) : k ≤ m := by
  have l := path_loss code p m 1 (fun i hi => (ordinary_loss (walk i hi)).le)
  rw [one_mul] at l
  have dec := Finset.card_le_card (common_image_loss (p 0) (p m) C)
  rw [internalImages_card] at dec; exact dec.trans l
theorem paired_window_rank {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {p : ℕ→SignedMarks.Whole (2*h-1) u} {m k}
    (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val)
    {s : Common (p 0).val (p m).val→Bool}
    (ne : (commonSymmetry (p 0) (p m)).sector arc s≠s)
    (C : CellCoordinates (2*h-1) (region (2*h-1) u (commonMarks (p 0).val (p m).val).chord s) (k+2))
    (card : (CellCoordinates.vertices (2*h-1) (region (2*h-1) u (commonMarks (p 0).val (p m).val).chord s)).card=k+3) : k ≤ m := by
  let S := commonSymmetry (p 0) (p m)
  let t := S.sector arc s
  have eq := (S.sector_card hh arc s).trans card
  let C' := CellCoordinates.ofVertices (m:=k+2) eq
  have two := two_cell_rank_bound C C' _ (Ne.symm ne) (common_image_loss _ _ C) (common_image_loss _ _ C')
  have bound := path_loss (fun x : SignedMarks.Whole (2*h-1) u => code x.val) p m 2
    (fun i hi => signed_loss arc.opposite (walk i hi))
  omega
theorem central_window_rank {h u} (arc : OppositeArcs h u) {p : ℕ→SignedMarks.Whole (2*h-1) u} {m k}
    (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val) (positive : 0<k)
    {s : Common (p 0).val (p m).val→Bool}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u (commonMarks (p 0).val (p m).val).chord s) (2*k+1)) : k ≤ m := by
  have size : 2*k+1=(2*k-1)+2 := by omega
  have C' : CellCoordinates _ _ ((2*k-1)+2) := size ▸ C
  have dec := Finset.card_le_card (common_image_loss (p 0).val (p m).val C')
  rw [internalImages_card] at dec
  have bound := path_loss (fun x : SignedMarks.Whole (2*h-1) u => code x.val) p m 2
    (fun i hi => signed_loss arc.opposite (walk i hi))
  omega
end Polygon

namespace Reading.AllArcs
open TypeB Polygon
abbrev HPoly {n : ℕ} (u : ℕ→Bool) := SignedMarks.Whole (2*n+1) u
private theorem reflected_needs {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) {T : @HPoly n u} {i j : ℕ}
    (h : Needs T.val i j) : Needs T.val (2*n+1-j) (2*n+1-i) := by
  let M := 2*n+1
  obtain ⟨⟨a,b⟩,he,h₁,h₂⟩ := h
  obtain ⟨hab,hb⟩ := T.val.valid _ he
  change a < b at hab
  change b ≤ 2*n+1 at hb
  refine ⟨_,T.property a b he,?_,?_⟩
  · rcases h₂ with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩
    · exact Or.inl ⟨Or.inr rfl,by omega,by omega,by rw [anti _ h₀ hM,hu]; rfl⟩
    · exact Or.inl ⟨Or.inl rfl,by omega,by omega,by rw [anti _ h₀ hM,hu]; rfl⟩
    · change a < j at hl
      change j < b at hr
      exact Or.inr ⟨by dsimp; omega,by dsimp; omega,
        by rw [anti j (by omega) (by omega),hu]; rfl⟩
  · rcases h₁ with ⟨rfl|rfl,h₀,hM,hu⟩|⟨hl,hr,hu⟩
    · exact Or.inl ⟨Or.inr rfl,by omega,by omega,by rw [anti _ h₀ hM,hu]; rfl⟩
    · exact Or.inl ⟨Or.inl rfl,by omega,by omega,by rw [anti _ h₀ hM,hu]; rfl⟩
    · change a < i at hl
      change i < b at hr
      exact Or.inr ⟨by dsimp; omega,by dsimp; omega,
        by rw [anti i (by omega) (by omega),hu]; rfl⟩
private theorem reflected_forced {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) {T : @HPoly n u} {i j : ℕ}
    (h : Forced T.val i j) : Forced T.val (2*n+1-j) (2*n+1-i) := by
  induction h with
  | single h => exact .single (reflected_needs anti h)
  | tail _ h ih => exact (Relation.TransGen.single (reflected_needs anti h)).trans ih
private theorem reflected_canonical {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (T : @HPoly n u)
    {x y : ℕ} (hx : x ≤ 2*n+1) (hy : y ≤ 2*n+1) (h : canonical T.val x y) :
    canonical T.val (2*n+1-y) (2*n+1-x) := by
  rcases h with hf | ⟨hh,hn⟩
  · exact Or.inl (reflected_forced anti hf)
  · refine Or.inr ⟨by omega, fun f => hn ?_⟩
    simpa only [show 2*n+1-(2*n+1-x)=x by omega, show 2*n+1-(2*n+1-y)=y by omega] using reflected_forced anti f
private noncomputable def rankMap {n : ℕ} {u : ℕ→Bool} (T : @HPoly n u) (x : Rnk n) : Rnk n :=
  ⟨canonicalTime T.val (x.val+1)-1,by
    have h := x.isLt
    have hc := canonicalTime_bounds T.val (x := x.val+1) (by omega : 0 < x.val+1 ∧ x.val+1 < 2*n+1)
    omega⟩
private theorem rankMap_lt {n : ℕ} {u : ℕ→Bool} (T : @HPoly n u) (x y : Rnk n) :
    rankMap T x < rankMap T y ↔ canonical T.val (x.val+1) (y.val+1) := by
  have hx := x.isLt
  have hy := y.isLt
  have bx := canonicalTime_bounds T.val (x := x.val+1) (by omega)
  have by' := canonicalTime_bounds T.val (x := y.val+1) (by omega)
  rw [← canonicalTime_lt_iff T.val (by omega) (by omega)]
  change canonicalTime T.val (x.val+1)-1 < canonicalTime T.val (y.val+1)-1 ↔ _
  omega
private noncomputable def rankOrder {n : ℕ} {u : ℕ→Bool} (T : @HPoly n u) :
    Equiv.Perm (Rnk n) := by
  have hi : Function.Injective (rankMap T) := by
    intro i j e
    by_contra h
    have ne : i.val+1 ≠ j.val+1 := by intro h'; apply h; exact Fin.ext (by omega)
    rcases canonical_total T.val ne with h|h
    · exact ((rankMap_lt T i j).mpr h).ne e
    · exact ((rankMap_lt T j i).mpr h).ne e.symm
  exact Equiv.ofBijective _ ⟨hi, (Finite.injective_iff_surjective).mp hi⟩
private theorem rankOrder_opposite {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (T : @HPoly n u) (x : Rnk n) :
    rankOrder T (oppositeRank x) = oppositeRank (rankOrder T x) := by
  let Q := rankOrder T
  have key (i j : Rnk n) (h : Q i < Q j) : Q (oppositeRank j) < Q (oppositeRank i) := by
    apply (rankMap_lt T _ _).mpr
    have hd := reflected_canonical anti T (x:=i.val+1) (y:=j.val+1)
      (by have := i.isLt; omega) (by have := j.isLt; omega) ((rankMap_lt T _ _).mp h)
    have off (k : Rnk n) : (oppositeRank k).val+1 = 2*n+1-(k.val+1) := by
      change (2*n-1-k.val)+1 = _
      have hk := k.isLt
      omega
    simpa only [off] using hd
  have mono : StrictMono (fun k : Rnk n => oppositeRank (Q (oppositeRank (Q.symm k)))) := by
    intro i j hij
    apply (oppositeRank_lt _ _).mpr
    apply key
    simpa using hij
  have he := congrFun mono.eq_id (Q x)
  change oppositeRank (Q (oppositeRank (Q.symm (Q x)))) = Q x at he
  rw [Q.symm_apply_apply] at he
  change Q (oppositeRank x) = oppositeRank (Q x)
  rw [← he,oppositeRank_opposite]
private theorem letterRank_offset {n : ℕ} (x : Letter n) :
    letterRank x = (rankEquiv n x).val+1 := by
  obtain ⟨⟨k,b⟩,hk⟩ := x
  change k < n at hk
  cases b <;> simp [letterRank,rankEquiv]; omega
noncomputable def readTri {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (T : @HPoly n u) : signedPermutations n :=
  (⟨(rankEquiv n).trans ((rankOrder T).trans (rankEquiv n).symm),by
    intro x
    apply (rankEquiv n).injective
    simp [rank_opposite,rankOrder_opposite anti]⟩ : signedPermutations n)⁻¹
theorem readTri_time {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (T : @HPoly n u) {k : ℕ}
    (hk : 0 < k ∧ k < 2*n+1) : sweepTime (readTri anti T) k = canonicalTime T.val k := by
  let x := rankLetter k hk.1 hk.2
  have off : (rankEquiv n x).val+1 = k :=
    (letterRank_offset x).symm.trans (rank_letterRank ..)
  have hh := sweepTime_at_letter (readTri anti T) x
  rw [rank_letterRank] at hh
  rw [hh,letterRank_offset]
  change (rankEquiv n ((rankEquiv n).symm (rankOrder T (rankEquiv n x)))).val + 1 = _
  rw [Equiv.apply_symm_apply]
  change canonicalTime T.val ((rankEquiv n x).val+1)-1+1=_
  rw [off]
  have hh' := canonicalTime_bounds T.val hk
  omega
private theorem active_opposite {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (p : signedPermutations n)
    (t k : ℕ) (hk : k ≤ 2*n+1) :
    active (2*n+1) u (sweepTime p) t k ↔
      active (2*n+1) u (sweepTime p) (2*n-t) (2*n+1-k) := by
  rcases Nat.eq_zero_or_pos k with rfl|h₀
  · simp [active]
  rcases eq_or_lt_of_le hk with rfl|hh
  · simp [active]
  have hj : 0 < 2*n+1-k ∧ 2*n+1-k < 2*n+1 := by omega
  have htime := sweepTime_bounds p k h₀ hh
  simp only [active,sweepTime_opposite p ⟨h₀,hh⟩,anti k h₀ hh]
  cases u k <;> simp <;> omega
theorem clock_symmetric {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (g : Grp n) :
    Symmetric ((signedClock g).tri u) := by
  intro a b he
  let p := coxeterSignedEquiv n g
  obtain ⟨⟨hab,hb⟩,t,hA,hB,hm⟩ := he
  change a < b at hab
  change b ≤ 2*n+1 at hb
  refine ⟨⟨by dsimp; omega,by dsimp; omega⟩,2*n-t,
    (active_opposite anti p t b hb).mp hB,(active_opposite anti p t a (by omega)).mp hA,?_⟩
  intro k hl hr hx
  have hkl : a < 2*n+1-k := by omega
  have hkr : 2*n+1-k < b := by omega
  apply hm (2*n+1-k) hkl hkr
  apply (active_opposite anti p t (2*n+1-k) (by omega)).mpr
  rwa [show 2*n+1-(2*n+1-k)=k by omega]
private theorem singleOrbit {M u} {A B : Triangulation M u} (a : Symmetric A) (b : Symmetric B) (e : UpFlip A B) : OrbitRise A B := ⟨a,b,Or.inl e⟩
theorem signed_simple_orbit {n : ℕ} (g : Grp n) (i : Fin n) {u : ℕ→Bool} (anti : Anti (2*n+1) u)
    (asc : (csB n).length (g*(csB n).simple i) = (csB n).length g + 1) :
    (signedClock g).tri u = (signedClock (g*(csB n).simple i)).tri u ∨
    OrbitRise ((signedClock g).tri u) ((signedClock (g*(csB n).simple i)).tri u) := by
  let v := signedClock g
  let a := rankPerm n g (loRank i)
  let b := rankPerm n g (hiRank i)
  let k := i.val+1
  let l := 2*n-1-i.val
  have hi := i.isLt
  have lo : a.val < b.val := pos_before_simple asc
  have int (x : Rnk n) : Inside (2*n+1) (x.val+1) := ⟨by omega,by have := x.isLt; omega⟩
  have ta : v.time (a.val+1) = k := clkValue g (loRank i)
  have tb : v.time (b.val+1) = k+1 := clkValue g (hiRank i)
  have ex := exchange_swap v (int a) (int b) (show v.time (a.val+1)+1=v.time (b.val+1) by omega)
  let mid := v.swap k (by dsimp [k]; omega)
  have ex' : Exchange v mid (a.val+1) (b.val+1) := by simpa only [ta] using ex
  have f := adjacent_swap_up (u:=u) (by omega : a.val+1 < b.val+1) ex'
  have symmetry (w : Grp n) : Symmetric ((signedClock w).tri u) :=
    clock_symmetric anti w
  have symEnd := symmetry (g*(csB n).simple i)
  rw [clock_simple] at symEnd ⊢
  by_cases cent : k=l
  · rw [if_pos cent] at symEnd ⊢
    exact f.imp_right (singleOrbit (symmetry g) symEnd)
  · rw [if_neg cent] at symEnd ⊢
    let c := oppositeRank b
    let d := oppositeRank a
    have cl : c.val < d.val := (oppositeRank_lt b a).mpr lo
    have ct : v.time (c.val+1) = l := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (hiRank i))).val+1) = l
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,hiRank]; omega
    have dt : v.time (d.val+1) = l+1 := by
      change (signedClock g).time ((oppositeRank (rankPerm n g (loRank i))).val+1) = l+1
      rw [←rankPerm_opposite,clkValue]
      dsimp [l,oppositeRank,loRank]
    have kl : k+1<l := by dsimp [k,l] at *; omega
    have cm : mid.time (c.val+1) = l := by change swapTick k _ = l; rw [ct]; unfold swapTick; split_ifs <;> omega
    have dm : mid.time (d.val+1) = l+1 := by change swapTick k _ = l+1; rw [dt]; unfold swapTick; split_ifs <;> omega
    have e := exchange_swap mid (int c) (int d) (show mid.time (c.val+1)+1=mid.time (d.val+1) by omega)
    have endex : Exchange mid (mid.swap l (by omega)) (c.val+1) (d.val+1) := by simpa only [cm] using e
    have second := adjacent_swap_up (u:=u) (by omega : c.val+1 < d.val+1) endex
    rcases f with same|f
    · rw [same]
      exact second.imp_right (singleOrbit (same ▸ symmetry g) symEnd)
    rcases second with same|gmove
    · rw [←same]
      exact Or.inr (singleOrbit (symmetry g) (same ▸ symEnd) f)
    right
    have persist := chord_convex u (ex'.ascends (by omega)) (endex.ascends (by omega))
    have cover := no_temporary v u (by dsimp [k]; omega : 0 < k)
      (by dsimp [l]; omega : 0 < l) (by omega : k≠l)
    obtain ⟨q,flip₁,_⟩ := f
    obtain ⟨r,flip₂,_⟩ := gmove
    have secondQ := pair_independent_flips anti
      (symmetry g) symEnd persist cover flip₁ flip₂
    exact ⟨symmetry g,symEnd,Or.inr ⟨q,_,flip₁,secondQ,⟨q,flip₁,by assumption⟩,⟨r,flip₂,by assumption⟩⟩⟩
theorem weak_orbit_path {n : ℕ} (g h : Grp n) {u : ℕ→Bool} (anti : Anti (2*n+1) u) (gh : weak (csB n) g h) :
    Relation.ReflTransGen OrbitRise ((signedClock g).tri u) ((signedClock h).tri u) := by
  by_cases eq : g=h
  · subst h; exact .refl
  obtain ⟨i,asc,_,tail⟩ := first_simple_step (csB n) gh eq
  have rest := weak_orbit_path _ h anti tail
  rcases signed_simple_orbit g i anti asc with same|step
  · exact same ▸ rest
  · exact (Relation.ReflTransGen.single step).trans rest
termination_by (csB n).length h - (csB n).length g
decreasing_by unfold weak at tail; omega
private theorem realize {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u) (T : @HPoly n u) :
    ∃ g : Grp n, (signedClock g).tri u=T.val ∧
      ∀ (a b : Rnk n), a<b → (before g b a ↔ Forced T.val (b.val+1) (a.val+1)) := by
  obtain ⟨g,eg⟩ := (coxeterSignedEquiv n).surjective (readTri anti T)
  have clk {k : ℕ} (hk : 0<k ∧ k<2*n+1) : (signedClock g).time k=canonicalTime T.val k := by
    change sweepTime (coxeterSignedEquiv n g) k=_
    rw [eg,readTri_time anti T hk]
  refine ⟨g,?_,?_⟩
  · symm
    apply (sweep_fiber (signedClock g).positive (signedClock g).inj T.val).mpr
    intro e he i j hi hj
    have ve := T.val.valid e he
    have bi : 0 < i ∧ i < 2*n+1 := by unfold starts at hi; unfold Valid at ve; grind
    have bj : 0 < j ∧ j<2*n+1 := by unfold stops at hj; unfold Valid at ve; grind
    rw [clk bi,clk bj]
    exact canonicalTime_lt T.val bi (Or.inl (.single ⟨e,he,hi,hj⟩))
  · intro a b ab
    have ha := a.isLt; have hb := b.isLt
    have ra := clk (k:=a.val+1) (by omega)
    have rb := clk (k:=b.val+1) (by omega)
    rw [clock_rank] at ra rb
    have less := canonicalTime_lt_iff T.val (x:=b.val+1) (y:=a.val+1) (by omega) (by omega)
    rw [←rb,←ra] at less
    have xy : a.val+1 < b.val+1 := Nat.succ_lt_succ ab
    change (rankPerm n g⁻¹ b).val < (rankPerm n g⁻¹ a).val ↔ _
    rw [←Nat.succ_lt_succ_iff,less]
    exact ⟨fun c => c.resolve_right (by omega),Or.inl⟩
theorem ofAnti {n : ℕ} {u : ℕ→Bool} (anti : Anti (2*n+1) u)
    {T U : Triangulation (2*n+1) u} (symT : Symmetric T) (symU : Symmetric U) :
    Relation.ReflTransGen UpFlip T U ↔ Relation.ReflTransGen OrbitRise T U := by
  constructor
  · intro path
    obtain ⟨g,gs,gi⟩ := realize anti ⟨T,symT⟩
    obtain ⟨w,ws,wi⟩ := realize anti ⟨U,symU⟩
    have weak : weak (csB n) g w := (weak_iff_oneLine g w).mpr (by
      intro a b ab hinv
      exact (wi a b ab).mpr (path_forced path (Nat.succ_lt_succ ab) ((gi a b ab).mp hinv)))
    simpa only [gs,ws] using weak_orbit_path g w anti weak
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ step ih => exact (ih step.1).trans (orbit_to_path step)
theorem ambient_orbit_iff {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {T U : Triangulation (2*h-1) u} (symT : Symmetric T) (symU : Symmetric U) :
    Relation.ReflTransGen UpFlip T U ↔ Relation.ReflTransGen OrbitRise T U := by
  have transfer {M : ℕ} (same : M=2*(h-1)+1) (anti : Anti M u)
      {A B : Triangulation M u} (a : Symmetric A) (b : Symmetric B) :
      Relation.ReflTransGen UpFlip A B ↔ Relation.ReflTransGen OrbitRise A B := by
    subst M; exact ofAnti anti a b
  exact transfer (by omega) arc.opposite symT symU
end Reading.AllArcs

namespace Polygon
open Reading
abbrev ordinaryPO (M : ℕ) (u : ℕ→Bool) : PartialOrder (Triangulation M u) where
  le := Relation.ReflTransGen UpFlip
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ := upPath_antisymm
abbrev symmetricPO (M : ℕ) (u : ℕ→Bool) : PartialOrder (SignedMarks.Whole M u) where
  le := SignedMarks.ambient
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ l r := Subtype.ext (upPath_antisymm l r)
theorem ordinary_face_two {M u} {S T V : Triangulation M u} {q : Quad M} (f : Flip q S T)
    (shared : S.edges∩T.edges⊆V.edges) : V=S ∨ V=T := by
  obtain ⟨o,g,change,tags⟩ := flip_changes f
  have sides (x y : ℕ) (hx : x=q.a ∨ x=q.r u) (hy : y=q.i ∨ y=q.s u) :
      orderedChord x y∈V.edges := by
    have l := q.ai; have i := q.ij; have j := q.jc; have c := q.bound
    have b := q.bounds u
    have diff : q.r u≠q.s u := by unfold Quad.r Quad.s; split_ifs <;> omega
    have val : Valid M (orderedChord x y) := by
      rw [chord_valid_iff]; rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> omega
    apply shared
    apply f.commonSide val hx hy
    rcases le_total x y with h|h
    · exact Or.inl (Prod.ext (min_eq_left h) (max_eq_right h))
    · exact Or.inr (Prod.ext (min_eq_right h) (max_eq_left h))
  have present : sidesPresent V o g := by
    intro x hx y hy
    rcases tags with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact sides x y hx hy
    · simpa only [orderedChord,min_comm,max_comm] using sides y x hy hx
  rcases diagonal_choice V (S.valid _ change.old_s) (T.valid _ change.new_t) present with old|new_
  · left; symm; apply mono_tri_eq
    intro e es
    by_cases et : e∈T.edges
    · exact shared ⟨es,et⟩
    · exact (changed_only change es et) ▸ old
  · right; symm; apply mono_tri_eq
    intro e et
    by_cases es : e∈S.edges
    · exact shared ⟨es,et⟩
    · exact (gained_only change es et) ▸ new_
theorem ordinary_cover_iff {M u} (S T : Triangulation M u) :
    letI := ordinaryPO M u
    S ⋖ T ↔ UpFlip S T := by
  letI := ordinaryPO M u
  change S ⋖ T ↔ _
  have strict {Y Z : Triangulation M u} (f : UpFlip Y Z) : Y<Z := by
    apply lt_of_le_of_ne (Relation.ReflTransGen.single f)
    rintro rfl
    obtain ⟨q,flip,_⟩ := f
    obtain ⟨_,_,ex,_⟩ := flip_changes flip
    exact ex.old_t ex.old_s
  constructor
  · intro cover
    have p : Relation.ReflTransGen UpFlip S T := cover.le
    rcases p.cases_head with eq|⟨W,step,wt⟩
    · exact False.elim (cover.ne eq)
    · have eq : W=T := by
        by_contra ne
        exact cover.2 (strict step) (lt_of_le_of_ne (show W≤T from wt) ne)
      exact eq ▸ step
  · intro step
    refine ⟨strict step,?_⟩
    intro V sv vt
    have both : S.edges∩T.edges⊆V.edges := fun _ h => common_chord_directed sv.le vt.le h.1 h.2
    obtain ⟨q,f,_⟩ := step
    rcases ordinary_face_two f both with eq|eq
    · exact sv.ne eq.symm
    · exact vt.ne eq
private theorem orbit_face_h {h u} (hh : 0<h) (arc : OppositeArcs h u)
    {S T V : Triangulation (2*h-1) u} (step : OrbitRise S T) (hs : Symmetric V)
    (shared : S.edges∩T.edges⊆V.edges) : V=S ∨ V=T := by
  have general {M : ℕ} (sz : M=2*(h-1)+1) (anti : Anti M u)
      {S T V : Triangulation M u} (p : OrbitRise S T) (sv : Symmetric V) (e : S.edges∩T.edges⊆V.edges) :
      V=S ∨ V=T := by subst M; exact orbit_face_two anti p sv e
  exact general (by omega) arc.opposite step hs shared
theorem symmetric_cover_iff {h u} (hh : 0<h) (arc : OppositeArcs h u)
    (S T : SignedMarks.Whole (2*h-1) u) :
    letI := symmetricPO (2*h-1) u
    S ⋖ T ↔ OrbitRise S.val T.val := by
  letI := symmetricPO (2*h-1) u
  change S ⋖ T ↔ _
  have strict {Y Z : SignedMarks.Whole (2*h-1) u} (p : OrbitRise Y.val Z.val) : Y<Z := by
    apply lt_of_le_of_ne (show Y≤Z from orbit_to_path p)
    rintro rfl
    obtain ⟨q,ex⟩ := (exchange_rise hh arc Y.property Y.property).mp p
    have bad := (ex.1 _).mpr (same_orbit.mpr (Or.inl rfl))
    exact bad.2 bad.1
  constructor
  · intro cover
    have p := (AllArcs.ambient_orbit_iff hh arc S.property T.property).mp cover.le
    rcases p.cases_head with eq|⟨W,step,wt⟩
    · exact False.elim (cover.ne (Subtype.ext eq))
    · let V : SignedMarks.Whole (2*h-1) u := ⟨W,step.2.1⟩
      have lt : S<V := strict step
      have le : V≤T := (AllArcs.ambient_orbit_iff hh arc V.property T.property).mpr wt
      have eq : V=T := by by_contra ne; exact cover.2 lt (lt_of_le_of_ne le ne)
      exact (congrArg Subtype.val eq) ▸ step
  · intro step
    refine ⟨strict step,?_⟩
    intro V sv vt
    have both : S.val.edges∩T.val.edges⊆V.val.edges :=
      fun _ q => common_chord_directed sv.le vt.le q.1 q.2
    rcases orbit_face_h hh arc step V.property both with eq|eq
    · exact sv.ne (Subtype.ext eq.symm)
    · exact vt.ne (Subtype.ext eq)
end Polygon

namespace Local
open Polygon
def lastRank (r : ℕ) (central : Bool) := if central then 2*r+1 else r+2
def decoration (r : ℕ) (central : Bool) (d : ℕ) (i : ℕ) :=
  let mask := if central then bits ((List.range r).map fun j =>
    if d.testBit j then j+1 else 2*r-j) else 2*d
  mask.testBit i
def expected (r : ℕ) (c : Bool) : List (ℕ × ℕ × Bool) :=
  if c then List.replicate (r+1) (r,1,true) ++ List.replicate (r-1) (r+1,1,true) ++
    (if r=2 then [(3,0,true)] else []) else List.replicate 2 (r,1,true)
structure Audit (r : ℕ) (c : Bool) (u : ℕ → Bool) where
  V : List ℕ
  rows : List (List Step)
  full : Complete V (atoms (lastRank r c) u c) (lastRank r c)
  graph : Certified V rows (rules (lastRank r c) u c)
  ord : OrderedTable rows
  uniqueLabel : ∀ row∈rows, (row.map Prod.fst).Nodup
  counts : (inventory V rows (fastPack (lastRank r c) (rim (lastRank r c) u))).Perm (expected r c)
  faces : r=2 → rankTwoSides rows
def Stat (p : List Step) : ℕ × ℕ × Bool := (p.length,pivotSize (pathPivots p),decide (changes p))
theorem mem_inventory {V rows b s} : s∈inventory V rows b ↔
    ∃ i<V.length, ∃ j<V.length, i≠j ∧ V.getD i 0 &&& V.getD j 0=b ∧
    ∃ p, (column (rows.getD · []) j V.length 0).getD i .zero=.single p ∧ Stat p=s := by
  simp only [inventory,List.mem_flatMap,List.mem_range,List.mem_filterMap]
  constructor
  · rintro ⟨j,hj,i,hi,h⟩
    split at h <;> try cases h
    rename_i cond
    split at h <;> try cases h
    rename_i p ver
    exact ⟨i,hi,j,hj,cond.1,cond.2,p,ver,rfl⟩
  · rintro ⟨i,hi,j,hj,ne,sp,p,ver,eq⟩
    exact ⟨j,hj,i,hi,by rw [if_pos ⟨ne,sp⟩,ver]; exact congrArg some eq⟩
theorem geometric_inventory {r c u} (a : Audit r c u) (s) :
    s∈expected r c ↔ ∃ T U : localModel (lastRank r c) u c, T≠U ∧ Spans T.val U.val ∧
      ∃ w, (Walk T w U ∧ ∀ z, Walk T z U → z=w) ∧ Stat (enc a.full w)=s := by
  rw [←a.counts.mem_iff,mem_inventory]
  let E := modelsEquiv a.full
  constructor
  · rintro ⟨i,hi,j,hj,ne,sp,p,v,eq⟩
    let T := E.symm ⟨i,hi⟩
    let U := E.symm ⟨j,hj⟩
    have ti : (modelsEquiv a.full T).val=i := congrArg Fin.val (E.apply_symm_apply _)
    have uj : (modelsEquiv a.full U).val=j := congrArg Fin.val (E.apply_symm_apply _)
    have ov := a.graph.1 ▸ orderedTable_correct a.ord
    have m := (verdict_single_iff (classifies_paths ov hi) p).mp v
    obtain ⟨w,hw,we⟩ := walk_of_trace a.full a.graph a.ord m.1 T U ti uj
    refine ⟨T,U,fun h => ne (ti.symm.trans ((congrArg (fun W => (E W).val) h).trans uj)),?_,w,⟨hw,?_⟩,we ▸ eq⟩
    · apply (spans_iff _ _).mpr
      rwa [←index_value a.full T,←index_value a.full U,ti,uj]
    · intro z hz
      apply enc_inj a.full
      apply Eq.trans _ we.symm
      apply m.2
      simpa [←ti,←uj] using trace_of_walk a.full a.graph hz
  · rintro ⟨T,U,ne,sp,w,unique,eq⟩
    refine ⟨(E T).val,(E T).isLt,(E U).val,(E U).isLt,fun k => ne (E.injective (Fin.ext k)),?_,
      enc a.full w,(single_walk_iff a.full a.graph a.ord T U w).mpr unique,eq⟩
    rw [index_value a.full T,index_value a.full U]
    exact (spans_iff _ _).mp sp
end Local

namespace Local
open Polygon
def geoStat {α : Type} (w : List (α × ℕ)) := Stat (w.map fun s => (0,s.2))
theorem enc_stat {M u c V} (h : Complete V (atoms M u c) M) (w : List (localModel M u c × ℕ)) :
    Stat (enc h w)=geoStat w := by
  have same {α : Type} (f g : α → ℕ) (w : List (α×ℕ)) :
      pathPivots (w.map fun s => (f s.1,s.2))=pathPivots (w.map fun s => (g s.1,s.2)) := by
    induction w with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
        simp only [List.map_cons,pathPivots] at *
        exact congrArg (x.2 &&& ·) ih
  simp only [Stat,enc,geoStat,changes,List.length_map,List.map_map]
  rw [same (fun T => (modelsEquiv h T).val) (fun _ => 0) w]
  rfl
def UniqueWith {M u c} (s : ℕ × ℕ × Bool) (p : localModel M u c × localModel M u c) : Prop :=
  p.1≠p.2 ∧ Spans p.1.val p.2.val ∧ ∃ w,
    (Walk p.1 w p.2 ∧ ∀ z, Walk p.1 z p.2 → z=w) ∧ geoStat w=s
def entry (V : List ℕ) (g : Graph) (b : ℕ) (k : ℕ × ℕ) : Option (ℕ × ℕ × Bool) :=
  let i:=k.2
  let j:=k.1
  if i≠j ∧ V.getD i 0 &&& V.getD j 0=b then
    match (column g j V.length 0).getD i .zero with
    | .single p => some (Stat p)
    | _ => none
  else none
def pairs (n : ℕ) := (List.range n).product (List.range n)
theorem inventory_as_list (V rows b) :
    inventory V rows b = (pairs V.length).filterMap (entry V (rows.getD · []) b) := by
  simp only [pairs,List.product,List.filterMap_flatMap,List.filterMap_map]
  rfl
theorem entry_iff {V g b i j s} : entry V g b (j,i)=some s ↔
    i≠j ∧ V.getD i 0 &&& V.getD j 0=b ∧
    ∃ p, (column g j V.length 0).getD i .zero=.single p ∧ Stat p=s := by
  unfold entry
  simp only
  split
  · rename_i ok
    rcases ok with ⟨ne,sp⟩
    cases z : (column g j V.length 0).getD i .zero <;> simp only [ne,ne_eq,not_false_eq_true,
      sp,true_and,reduceCtorEq,Verdict.single.injEq,Option.some.injEq,exists_eq_left',false_and,exists_false] <;> simp_all
  · rename_i no
    simp only [reduceCtorEq,false_iff]
    exact fun ⟨h,j,_⟩ => no ⟨h,j⟩
theorem entry_geometric {r c u} (a : Audit r c u) (T U : localModel (lastRank r c) u c) (s) :
    entry a.V (a.rows.getD · []) (fastPack (lastRank r c) (rim (lastRank r c) u))
      ((modelsEquiv a.full U).val,(modelsEquiv a.full T).val)=some s ↔ UniqueWith s (T,U) := by
  rw [entry_iff,index_value a.full T,index_value a.full U,←spans_iff]
  let E := modelsEquiv a.full
  have ne : (E T).val≠(E U).val ↔ T≠U := not_congr (by
    exact ⟨fun k => E.injective (Fin.ext k),fun k => k ▸ rfl⟩)
  rw [show ((modelsEquiv a.full T).val≠(modelsEquiv a.full U).val) ↔ T≠U from ne]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,v,eq⟩
    have ov := a.graph.1 ▸ orderedTable_correct a.ord
    have m := (verdict_single_iff (classifies_paths ov (E T).isLt) p).mp v
    obtain ⟨w,hw,hp⟩ := walk_of_trace a.full a.graph a.ord m.1 T U rfl rfl
    refine ⟨w,⟨hw,fun z hz => enc_inj a.full ((m.2 _ (trace_of_walk a.full a.graph hz)).trans hp.symm)⟩,?_⟩
    rw [← enc_stat a.full w,hp]; exact eq
  · rintro ⟨w,unique,eq⟩
    exact ⟨enc a.full w,(single_walk_iff a.full a.graph a.ord T U w).mpr unique,(enc_stat _ _).trans eq⟩
theorem geometric_count {r c u} (a : Audit r c u) (s : ℕ × ℕ × Bool) :
    Nat.card {p : localModel (lastRank r c) u c × localModel (lastRank r c) u c // UniqueWith s p}
      = (expected r c).count s := by
  classical
  let b := fastPack (lastRank r c) (rim (lastRank r c) u)
  let f := entry a.V (a.rows.getD · []) b
  let keep (p : ℕ × ℕ) := f p == some s
  let selected := (pairs a.V.length).filter keep
  let F := selected.toFinset
  let X := localModel (lastRank r c) u c
  let E := modelsEquiv a.full
  have hm (j i : ℕ) : (j,i)∈F ↔ (j<a.V.length ∧ i<a.V.length) ∧ f (j,i)=some s := by
    change (j,i) ∈ ((List.range a.V.length ×ˢ List.range a.V.length).filter keep).toFinset ↔ _
    simp only [keep,List.mem_toFinset,List.mem_filter,List.mem_product,List.mem_range,beq_iff_eq]
  let encode (p : X×X) := ((E p.2).val,(E p.1).val)
  have semantic (p : X×X) : encode p∈F ↔ UniqueWith s p := by
    rw [hm]
    exact ⟨fun h => (entry_geometric a _ _ _).mp h.2,
      fun h => ⟨⟨(E p.2).isLt,(E p.1).isLt⟩,(entry_geometric a _ _ _).mpr h⟩⟩
  let emb : {p : X×X // UniqueWith s p} → F := fun p => ⟨encode p.val,(semantic _).mpr p.property⟩
  have inj : Function.Injective emb := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ eq
    have z := congrArg Subtype.val eq
    obtain ⟨ey,ex⟩ := Prod.mk.inj z
    exact Subtype.ext (Prod.ext (E.injective (Fin.ext ex)) (E.injective (Fin.ext ey)))
  have sur : Function.Surjective emb := by
    rintro ⟨⟨j,i⟩,hq⟩
    obtain ⟨⟨hj,hi⟩,hpair⟩ := (hm _ _).mp hq
    let p : X×X := (E.symm ⟨i,hi⟩,E.symm ⟨j,hj⟩)
    have values : encode p=(j,i) := by simp [encode,p]
    exact ⟨⟨p,(semantic p).mp (values ▸ hq)⟩,Subtype.ext values⟩
  rw [Nat.card_congr (Equiv.ofBijective emb ⟨inj,sur⟩),Nat.card_eq_fintype_card,Fintype.card_coe,
    ←a.counts.count_eq s,inventory_as_list,List.count_filterMap,List.countP_eq_length_filter]
  change selected.toFinset.card=selected.length
  rw [List.card_toFinset,List.dedup_eq_self.mpr]
  exact (List.nodup_range.product List.nodup_range).filter _
end Local

namespace Local

/- Split at each root triangle. In a central cell each edge contributes its reflected partner. -/
private def polygonMasks (w : ℕ) (c : Bool) (verts : List ℕ) : List ℕ :=
  let edge : ℕ → ℕ → ℕ := fun a b =>
    let i := min a b
    let j := max a b
    let h := 2^(i*w+j)
    if c then h ||| 2^((w-1-j)*w + (w-1-i)) else h
  let rec tris : ℕ → List ℕ → List ℕ
    | 0, _ => [0]
    | _+1, [] => [0]
    | n+1, x::xs =>
      if xs.length < 2 then [0] else
        let y := xs.getLastD 0
        (List.range (xs.length-1)).flatMap fun k =>
          let z := xs.getD k 0
          let sides := edge x z ||| edge z y ||| edge x y
          let right := tris n (xs.drop k)
          (tris n (x::xs.take (k+1))).flatMap fun l =>
            right.map fun h => l ||| h ||| sides
  tris verts.length verts

/- In the central model, choosing the diameter leaves one ordinary half-polygon.
Sort the resulting masks by the sum of chord slopes to obtain a candidate topological order.
For these windows every horizontal distance divides 2520. The certificate separately checks the order. -/
private def auditVertices (r : ℕ) (c : Bool) (u : ℕ → Bool) : List ℕ :=
  let M := lastRank r c
  let w := M+1
  let interior := (List.range (M-1)).map (·+1)
  let circle := [0] ++ interior.filter (fun x => !u x) ++ [M] ++ (interior.filter u).reverse
  let vertices := if c then
      (List.range (r+1)).flatMap fun i => polygonMasks w c ((circle.drop i).take (r+2))
    else polygonMasks w c circle
  let y : ℕ → ℤ := fun j => if u j then (j*(M-j) : ℕ) else -((j*(M-j) : ℕ) : ℤ)
  let weights := (chordList M).map fun e =>
    (number M e, ((y e.2 - y e.1)*2520) / (e.2-e.1 : ℤ))
  let ranked := vertices.map fun k =>
    (k, (weights.filter fun p => k.testBit p.1).foldl (fun s p => s+p.2) 0)
  let rec insert (p : ℕ × ℤ) : List (ℕ × ℤ) → List (ℕ × ℤ)
    | [] => [p]
    | q::qs => if p.2 ≤ q.2 then p::q::qs else q::insert p qs
  (ranked.foldr insert []).map Prod.fst

/- A rule deletes its lost mask and inserts its gained mask. Index the result in the vertex list. -/
private def auditRows (M : ℕ) (u : ℕ → Bool) (c : Bool) (V : List ℕ) : List (List Step) :=
  let R := rules M u c
  V.map fun E => ((R.filterMap fun q =>
    if E &&& q.lost = q.lost ∧ E &&& q.gained = 0 then
      let j := V.idxOf ((E ^^^ q.lost) ||| q.gained)
      if j < V.length then some (j, q.label) else none
    else none)).eraseDups

private theorem mask_exchange (x y l g : ℕ) :
    minus x y = l ∧ minus y x = g ↔
    (x &&& l = l ∧ x &&& g = 0) ∧ y = (x ^^^ l) ||| g := by
  constructor
  · rintro ⟨rfl,rfl⟩
    refine ⟨⟨?_,?_⟩,?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [minus,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_lor,Nat.zero_testBit] <;>
      cases x.testBit i <;> cases y.testBit i <;> rfl
  · rintro ⟨⟨hl,hg⟩,rfl⟩
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      have h := congrArg (Nat.testBit · i) hl <;> have k := congrArg (Nat.testBit · i) hg <;>
      simp only [minus,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_lor,Nat.zero_testBit] at * <;>
      cases hx : x.testBit i <;> cases hl : l.testBit i <;> cases hg : g.testBit i <;> simp_all

private theorem fastCertified (M u c V) (nd : V.Nodup) :
    Certified V (auditRows M u c V) (rules M u c) := by
  refine ⟨by simp [auditRows], ?_⟩
  intro i hi
  replace hi := List.mem_range.mp hi
  let E := V.getD i 0
  change ((V.map _).getD i []).toFinset = (graphRow (rules M u c) V E).toFinset
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
  ext ⟨j,t⟩
  simp only [List.mem_toFinset,List.mem_eraseDups,List.mem_filterMap,mem_graphRow]
  constructor
  · rintro ⟨q,hq,h⟩
    split at h <;> try cases h
    rename_i hq'
    split at h <;> try cases h
    rename_i hj
    have e : E=V[i] := List.getD_eq_getElem _ _ hi
    have v := List.getElem_idxOf hj
    have h := (mask_exchange E (V.getD (V.idxOf ((V[i] ^^^ q.lost) ||| q.gained)) 0) q.lost q.gained).mpr ⟨e ▸ hq',by rw [e,List.getD_eq_getElem _ _ hj]; exact v⟩
    exact ⟨hj,q,hq,h.1,h.2,rfl⟩
  · rintro ⟨hj,q,hq,hl,hg,rfl⟩
    have ⟨h,eq⟩ := (mask_exchange E _ q.lost q.gained).mp ⟨hl,hg⟩
    have ei : E = V[i] := List.getD_eq_getElem _ _ hi
    have ej : V.getD j 0 = V[j] := List.getD_eq_getElem _ _ hj
    rw [ei] at h eq
    refine ⟨q,hq,?_⟩
    rw [if_pos h]
    rw [←eq,ej,nd.idxOf_getElem j hj,if_pos hj]

private def auditCondition (r : ℕ) (c : Bool) (d : ℕ) : Prop :=
  let M := lastRank r c
  let u := decoration r c d
  let V := auditVertices r c u
  let rows := auditRows M u c V
  Complete V (atoms M u c) M ∧ OrderedTable rows ∧
    (∀ row∈rows, (row.map Prod.fst).Nodup) ∧
    (inventory V rows (fastPack M (rim M u))).Perm (expected r c) ∧
    (r=2 → rankTwoSides rows)

private instance (r c d) : Decidable (auditCondition r c d) := by
  unfold auditCondition
  dsimp only
  infer_instance

private def buildAudit {r c d} (h : auditCondition r c d) : Audit r c (decoration r c d) :=
  ⟨_, _, h.1, fastCertified _ _ _ _ h.1.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compactTableA2 (d : Fin 8) : Audit 2 false (decoration 2 false d.val) :=
  buildAudit (by fin_cases d <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compactTableA3 (d : Fin 16) : Audit 3 false (decoration 3 false d.val) :=
  buildAudit (by fin_cases d <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compactTableA4 (d : Fin 32) : Audit 4 false (decoration 4 false d.val) :=
  buildAudit (by fin_cases d <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compactTableB2 (d : Fin 4) : Audit 2 true (decoration 2 true d.val) :=
  buildAudit (by fin_cases d <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compactTableB3 (d : Fin 8) : Audit 3 true (decoration 3 true d.val) :=
  buildAudit (by fin_cases d <;> decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_0 : auditCondition 4 true 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_1 : auditCondition 4 true 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_2 : auditCondition 4 true 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_3 : auditCondition 4 true 3 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_4 : auditCondition 4 true 4 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_5 : auditCondition 4 true 5 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_6 : auditCondition 4 true 6 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_7 : auditCondition 4 true 7 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_8 : auditCondition 4 true 8 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_9 : auditCondition 4 true 9 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_10 : auditCondition 4 true 10 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_11 : auditCondition 4 true 11 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_12 : auditCondition 4 true 12 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_13 : auditCondition 4 true 13 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_14 : auditCondition 4 true 14 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedB4_15 : auditCondition 4 true 15 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def compactTableB4 (d : Fin 16) : Audit 4 true (decoration 4 true d.val) :=
  buildAudit (by 
    fin_cases d
    · exact checkedB4_0
    · exact checkedB4_1
    · exact checkedB4_2
    · exact checkedB4_3
    · exact checkedB4_4
    · exact checkedB4_5
    · exact checkedB4_6
    · exact checkedB4_7
    · exact checkedB4_8
    · exact checkedB4_9
    · exact checkedB4_10
    · exact checkedB4_11
    · exact checkedB4_12
    · exact checkedB4_13
    · exact checkedB4_14
    · exact checkedB4_15)
end Local

namespace Local
def decorationCount (r : ℕ) (central : Bool) := if central then 2^r else 2^(r+1)
noncomputable def localAudit (r : ℕ) (hr : 2≤r ∧ r≤4) (c : Bool) (d : Fin (decorationCount r c)) :
    Audit r c (decoration r c d.val) := by
  apply Classical.choice
  rcases (show r=2 ∨ r=3 ∨ r=4 by omega) with rfl|rfl|rfl <;> cases c
  · exact ⟨compactTableA2 d⟩
  · exact ⟨compactTableB2 d⟩
  · exact ⟨compactTableA3 d⟩
  · exact ⟨compactTableB3 d⟩
  · exact ⟨compactTableA4 d⟩
  · exact ⟨compactTableB4 d⟩
end Local

namespace Local
open Polygon
def SameInterior (M : ℕ) (u v : ℕ→Bool) := ∀ k, 0<k → k<M → u k=v k
theorem crosses_same_interior {M u v} (same : SameInterior M u v) {e f : Chord}
    (ve : Valid M e) (vf : Valid M f) : Crosses M u e f ↔ Crosses M v e f := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  have ab : a<b := ve.1; have bm : b≤M := ve.2
  have xy : x<y := vf.1; have ym : y≤M := vf.2
  have shared {a b x y : ℕ} (h : a=x ∨ a=y ∨ b=x ∨ b=y) (w : ℕ→Bool) : ¬ Crosses M w (a,b) (x,y) := by
    rcases h with rfl|rfl|rfl|rfl <;> unfold Crosses Alternates <;> simp only <;> omega
  by_cases eq : a=x ∨ a=y ∨ b=x ∨ b=y
  · exact iff_of_false (shared eq _) (shared eq _)
  have four {a i j c : ℕ} (ai : a < i) (ij : i < j) (jc : j < c) (cm : c≤M) :
      (Crosses M u (a,i) (j,c) ↔ Crosses M v (a,i) (j,c)) ∧
      (Crosses M u (a,j) (i,c) ↔ Crosses M v (a,j) (i,c)) ∧
      (Crosses M u (a,c) (i,j) ↔ Crosses M v (a,c) (i,j)) := by
    let q : Quad M := ⟨a,i,j,c,ai,ij,jc,cm⟩
    obtain ⟨u₁,u₂,u₃⟩ := quadrilateral_crossings u q
    obtain ⟨v₁,v₂,v₃⟩ := quadrilateral_crossings v q
    have i' : u q.i=v q.i := same i (by omega) (by omega)
    have j' : u q.j=v q.j := same j (by omega) (by omega)
    rw [i',j'] at u₂ u₃
    exact ⟨iff_of_false u₁ v₁,u₂.trans v₂.symm,u₃.trans v₃.symm⟩
  have swap {e f : Chord} {w} : Crosses M w e f ↔ Crosses M w f e := ⟨alternates_comm,alternates_comm⟩
  by_cases ax : a<x
  · by_cases bx : b<x
    · exact (four ab bx xy ym).1
    · by_cases by' : b<y
      · exact (four ax (by omega : x<b) by' ym).2.1
      · exact (four ax xy (by omega : y<b) bm).2.2
  · apply swap.trans (Iff.trans _ swap)
    by_cases ya : y<a
    · exact (four xy ya ab bm).1
    · by_cases yb : y<b
      · exact (four (by omega : x<a) (by omega : a<y) yb bm).2.1
      · exact (four (by omega : x<a) ab (by omega : b<y) ym).2.2
theorem conflict_congr {M u v} (same : SameInterior M u v) {e} (ve : Valid M e) :
    conflict M u e=conflict M v e := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [conflict_iff,conflict_iff]
  exact exists_congr fun f => and_congr_right fun vf => and_congr_left fun _ => crosses_same_interior same ve vf
theorem atoms_congr {M u v c} (same : SameInterior M u v) : atoms M u c=atoms M v c := by
  apply List.map_congr_left
  intro e he
  have ve := (mem_chordList _).mp he
  have op : Valid M (reflected M e) := by unfold reflected Valid at *; omega
  simp [atom,conflict_congr same ve,conflict_congr same op]
theorem rules_congr {M u v c} (same : SameInterior M u v) : rules M u c=rules M v c := by
  unfold rules
  congr 1
  apply List.map_congr_left
  intro q _
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  simp [rule,old,new,Quad.r,Quad.s,same q.i (by omega) (by omega),same q.j (by omega) (by omega)]
theorem rim_congr {M u v} (same : SameInterior M u v) : rim M u=rim M v := by
  ext e
  rw [mem_rim,mem_rim]
  apply and_congr_right
  intro ve
  exact forall_congr' fun f => forall_congr' fun vf => (crosses_same_interior same ve vf).not
def Audit.congr {r c u v} (a : Audit r c u) (same : SameInterior (lastRank r c) u v) : Audit r c v where
  V := a.V
  rows := a.rows
  full := atoms_congr same ▸ a.full
  graph := rules_congr same ▸ a.graph
  ord := a.ord
  uniqueLabel := a.uniqueLabel
  counts := rim_congr same ▸ a.counts
  faces := a.faces
private def readBits (k : ℕ) (u : ℕ→Bool) : Fin (2^k) :=
  ⟨bits ((List.range k).filter fun j => u (j+1)) % 2^k,Nat.mod_lt _ (by positivity)⟩
private theorem readBits_at {k} (u : ℕ→Bool) {j} (hj : j<k) : (readBits k u).val.testBit j=u (j+1) := by
  apply Bool.eq_iff_iff.mpr
  simp [readBits,Nat.testBit_mod_two_pow,hj]
theorem arbitrary_audit (r : ℕ) (hr : 2≤r ∧ r≤4) (c : Bool) (u : ℕ→Bool)
    (hs : c=true → ∀ k, 0 < k → k < 2*r+1 → u (2*r+1-k)=!(u k)) : Nonempty (Audit r c u) := by
  cases c
  · let d := readBits (r+1) u
    refine ⟨(localAudit r hr false d).congr ?_⟩
    intro k lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    change (2*d.val).testBit (j+1)=u (j+1)
    have jr : j<r+1 := by change j+1<r+2 at hi; omega
    rw [show 2*d.val=2^1*d.val by simp]
    rw [Nat.testBit_two_pow_mul]
    simpa using readBits_at u jr
  · let d := readBits r u
    refine ⟨(localAudit r hr true d).congr ?_⟩
    intro k lo hi
    change k<2*r+1 at hi
    apply Bool.eq_iff_iff.mpr
    simp only [decoration,if_true,bits_test,List.mem_map,List.mem_range]
    have toggle (j) (hj : j<r) : d.val.testBit j=u (j+1) := readBits_at u hj
    constructor
    · rintro ⟨j,hj,eq⟩
      rw [toggle j hj] at eq
      split at eq
      · rename_i flag; exact eq ▸ flag
      · rename_i flag
        have anti := hs rfl (j+1) (by omega) (by omega)
        rw [show 2*r+1-(j+1)=k by omega] at anti
        simp [anti,Bool.eq_false_iff.mpr flag]
    · intro up
      by_cases small : k≤r
      · refine ⟨k-1,by omega,?_⟩
        rw [toggle _ (by omega),show k-1+1=k by omega,up,if_pos rfl]
      · let j := 2*r-k
        have jr : j<r := by dsimp [j]; omega
        refine ⟨j,jr,?_⟩
        have eq : j+1=2*r+1-k := by dsimp [j]; omega
        rw [toggle j jr,eq,hs rfl k lo hi,up]; simp [j]; omega
end Local

namespace Local
open Polygon Reading
def modelOrder {M u c} (x y : localModel M u c) := Relation.ReflTransGen UpFlip x.val y.val
abbrev modelPO (M : ℕ) (u : ℕ→Bool) (c : Bool) : PartialOrder (localModel M u c) := by
  letI := ordinaryPO M u
  exact PartialOrder.lift (fun x : localModel M u c => x.val) Subtype.val_injective
private theorem cover_transfer {α β : Type*} [PartialOrder α] [PartialOrder β] (e : α≃β)
    (le : ∀ x y, x≤y ↔ e x ≤ e y) (x y : α) : x ⋖ y ↔ e x ⋖ e y := by
  rw [covBy_iff_lt_and_eq_or_eq,covBy_iff_lt_and_eq_or_eq]
  rw [lt_iff_le_not_ge,lt_iff_le_not_ge,le x y,le y x]
  apply and_congr_right; intro _
  constructor
  · intro h z az zb
    obtain ⟨w,rfl⟩ := e.surjective z
    exact (h w ((le _ _).mpr az) ((le _ _).mpr zb)).imp (congrArg e) (congrArg e)
  · intro h w aw wb
    exact (h (e w) ((le _ _).mp aw) ((le _ _).mp wb)).imp (fun q => e.injective q) (fun q => e.injective q)
def ordinaryModel {M u} : localModel M u false ≃ Triangulation M u :=
  ⟨Subtype.val,fun x => ⟨x,by intro h; contradiction⟩,fun _ => rfl,fun _ => rfl⟩
def centralModel {M u} : localModel M u true ≃ SignedMarks.Whole M u :=
  Equiv.subtypeEquivRight fun T => ⟨fun h a b ab => h rfl (a,b) ab,
    fun h _ e m => h e.1 e.2 m⟩
private theorem cover_ordinary {M u} (X Y : localModel M u false) :
    letI := modelPO M u false
    GEdge X Y ↔ X ⋖ Y := by
  letI := modelPO M u false
  letI := ordinaryPO M u
  exact (ordinary_iff X.val Y.val).symm.trans ((ordinary_cover_iff X.val Y.val).symm.trans
    (cover_transfer ordinaryModel (fun _ _ => Iff.rfl) X Y).symm)
private theorem cover_central {h u} (hh : 0<h) (arc : OppositeArcs h u) (X Y : localModel (2*h-1) u true) :
    letI := modelPO (2*h-1) u true
    GEdge X Y ↔ X ⋖ Y := by
  letI := modelPO (2*h-1) u true
  letI := symmetricPO (2*h-1) u
  let E := centralModel (M:=2*h-1) (u:=u)
  exact (exchange_rise hh arc (E X).property (E Y).property).symm.trans
    ((symmetric_cover_iff hh arc (E X) (E Y)).symm.trans (cover_transfer E (fun _ _ => Iff.rfl) X Y).symm)
theorem chain_walk_finite {M u c} [Finite (localModel M u c)]
    (cov : letI := modelPO M u c; ∀ x y : localModel M u c, GEdge x y ↔ x ⋖ y)
    (labels : ∀ {X Y : localModel M u c} {q r}, ExchangeAt c q X.val Y.val → ExchangeAt c r X.val Y.val →
      (rule u c q).label=(rule u c r).label) (X Y : localModel M u c) :
    (X,Y)∈linearIntervalPairs modelOrder ↔ ∃! w, Walk X w Y := by
  classical
  letI := modelPO M u c
  letI := LocallyFiniteOrder.ofFiniteIcc (fun a b : localModel M u c => Set.toFinite (Set.Icc a b))
  apply local_chain_iff_unique cov _ labels
  intro x y xy
  have path := le_iff_reflTransGen_covBy.mp xy
  exact Relation.ReflTransGen.mono (fun a b h => (cov a b).mpr h) x y path
theorem ordinary_walk_iff {M u} [Finite (localModel M u false)] (X Y : localModel M u false) :
    (X,Y)∈linearIntervalPairs modelOrder ↔ ∃! w, Walk X w Y :=
  chain_walk_finite cover_ordinary (fun e f => congrArg (fun q => (rule u false q).label) (ordinary_quad_unique e f)) X Y
theorem central_walk_iff {h u} (hh : 0<h) (arc : OppositeArcs h u) [Finite (localModel (2*h-1) u true)]
    (X Y : localModel (2*h-1) u true) : (X,Y)∈linearIntervalPairs modelOrder ↔ ∃! w, Walk X w Y :=
  chain_walk_finite (cover_central hh arc)
    (fun {x y _ _} => signed_label_unique hh arc (centralModel x).property (centralModel y).property) X Y
theorem small_statistics {r c u} (a : Audit r c u)
    {X Y : localModel (lastRank r c) u c} {w} (ne : X≠Y) (span : Spans X.val Y.val)
    (walk : Walk X w Y) (uniq : ∀ z, Walk X z Y → z=w) : geoStat w∈expected r c := by
  apply (geometric_inventory a _).mpr
  exact ⟨_,_,ne,span,w,⟨walk,uniq⟩,enc_stat ..⟩
theorem small_unique_pivot {r c u} (a : Audit r c u) {X Y : localModel (lastRank r c) u c}
    {w} (ne : X≠Y) (span : Spans X.val Y.val) (walk : Walk X w Y)
    (uniq : ∀ z, Walk X z Y → z=w) (len : w.length=2 ∨ w.length=4) :
    ∃! i : ℕ, ∀ z∈w, z.2.testBit i=true := by
  have stat := small_statistics a ne span walk uniq
  let p := w.map (fun z => (0,z.2))
  have plen : p.length=w.length := List.length_map _
  have only {n k : ℕ} {b : Bool} (m : (n,k,b) ∈ expected r c) : k=1 ∨ n=3 := by
    cases c <;> by_cases h : r=2 <;> simp [expected,h] at m <;> grind
  have size : pivotSize (pathPivots p)=1 := (only stat).resolve_right (by
    change p.length≠3; rw [plen]; omega)
  have pne : p≠[] := by intro e; have h : p.length=0 := e ▸ rfl; omega
  have iff (i : ℕ) : (pathPivots p).testBit i=true ↔ ∀ z∈w, z.2.testBit i=true := by
    rw [pathPivots_iff pne]; constructor
    · intro h z hz; exact h _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    · intro h z hz
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp hz
      subst z; exact h a ha
  exact (existsUnique_congr iff).mp (pivotSize_one.mp size)
end Local

namespace Local
open Polygon Reading
def IndexedStep {M u c} (p : ℕ) (X Y : localModel M u c) :=
  ∃ q, p∈pivots c q ∧ ExchangeAt c q X.val Y.val
def IndexedPath (M : ℕ) (u : ℕ→Bool) (c : Bool) (d : ℕ) :=
  {F : Fin (d+1) → localModel M u c // Spanning (F 0).val (F (Fin.last d)).val ∧
    ∃ p, ∀ i,∀ hi:i<d, IndexedStep p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)}
noncomputable def indexedOrdinary (M : ℕ) (u : ℕ→Bool) (d : ℕ) :
    IndexedPath M u false d ≃ Ordinary.AnyPath M u d where
  toFun F := ⟨fun i=>(F.val i).val,F.property⟩
  invFun F := ⟨fun i=>ordinaryModel.symm (F.val i),F.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable def indexedCentral {M d} (u : ℕ→Bool) (hd : 0<d) :
    IndexedPath M u true d ≃ PivotPath M u d where
  toFun F := ⟨fun i=>(F.val i).val,by
    obtain ⟨span,p,step⟩ := F.property
    exact ⟨p,span,fun i hi=>⟨(centralModel (F.val _)).property,(centralModel (F.val _)).property,step i hi⟩⟩⟩
  invFun F := by
    have sym (i : Fin (d+1)) : Symmetric (F.val i) := by
      obtain ⟨p,span,step⟩ := F.property
      by_cases id : i.val<d
      · exact (step i id).1
      · have eq : (⟨i.val-1+1,by have := i.isLt;omega⟩ : Fin (d+1))=i := Fin.ext (by change i.val-1+1=i.val;omega)
        rw [←eq]
        exact (step (i.val-1) (by have := i.isLt;omega)).2.1
    refine ⟨fun i=>centralModel.symm ⟨F.val i,sym i⟩,?_⟩
    obtain ⟨p,span,step⟩ := F.property
    exact ⟨span,p,fun i hi=>(step i hi).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem indexed_to_walk {M u c d p} (F : Fin (d+1)→localModel M u c)
    (step : ∀ i,∀ hi:i<d, IndexedStep p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩)) :
    ∃ w, Walk (F 0) w (F (Fin.last d)) ∧ List.ofFn F=F 0::w.map Prod.fst ∧
      ∀ z∈w, z.2.testBit p=true := by
  induction d with
  | zero => exact ⟨[],.nil _,by simp,by simp⟩
  | succ d ih =>
    let G (i : Fin (d+1)) := F i.succ
    have gs (i) (hi : i<d) : IndexedStep p (G ⟨i,by omega⟩) (G ⟨i+1,by omega⟩) := step (i+1) (by omega)
    obtain ⟨w,walk,nodes,mask⟩ := ih G gs
    obtain ⟨q,hp,ex⟩ := step 0 (by omega)
    refine ⟨(G 0,(rule u c q).label)::w,.cons q ex walk,?_,?_⟩
    · rw [List.ofFn_succ]
      exact congrArg (List.cons (F 0)) nodes
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact (rule_label (u:=u) q p).mpr hp
      · exact mask z m
theorem walk_to_indexed {M u c p} {X Y : localModel M u c} {w}
    (walk : Walk X w Y) (mask : ∀ z∈w, z.2.testBit p=true) :
    ∃ F : Fin (w.length+1)→localModel M u c, F 0=X ∧ F (Fin.last w.length)=Y ∧
      List.ofFn F=X::w.map Prod.fst ∧ ∀ i,∀ hi : i<w.length, IndexedStep p (F ⟨i,by omega⟩) (F ⟨i+1,by omega⟩) := by
  induction walk with
  | nil X => exact ⟨fun _=>X,rfl,rfl,by simp,by simp⟩
  | @cons X Z Y w q ex tail ih =>
    obtain ⟨G,first,last,nodes,steps⟩ := ih (fun z hz=>mask z (List.mem_cons_of_mem _ hz))
    let F : Fin (w.length+1+1)→localModel M u c := Fin.cons (α:=fun _=>localModel M u c) X G
    refine ⟨F,rfl,last,?_,?_⟩
    · rw [List.ofFn_succ];simpa [F] using congrArg (List.cons X) nodes
    · intro i hi
      cases i with
      | zero =>
        change IndexedStep p X (G 0)
        rw [first]
        exact ⟨q,(rule_label (u:=u) q p).mp (mask _ (List.mem_cons_self ..)),ex⟩
      | succ i => exact steps i (by simpa using hi)
def AnchoredEnds (M : ℕ) (u : ℕ→Bool) (c : Bool) (d : ℕ) : Set (localModel M u c × localModel M u c) :=
  {z | Spanning z.1.val z.2.val ∧ ∃ w, Walk z.1 w z.2 ∧ w.length=d ∧ ∃ p,∀ a∈w, a.2.testBit p=true}
def pathEnds {M u c d} (F : IndexedPath M u c d) := (F.val 0,F.val (Fin.last d))
theorem indexed_ends_range (M : ℕ) (u : ℕ→Bool) (c : Bool) (d : ℕ) :
    Set.range (@pathEnds M u c d)=AnchoredEnds M u c d := by
  ext z
  constructor
  · rintro ⟨⟨F,span,p,step⟩,rfl⟩
    obtain ⟨w,path,nodes,mask⟩ := indexed_to_walk F step
    have same := congrArg List.length nodes
    simp only [List.length_ofFn,List.length_cons,List.length_map] at same
    exact ⟨span,w,path,by omega,p,mask⟩
  · rintro ⟨span,w,path,rfl,p,mask⟩
    obtain ⟨F,first,last,_,step⟩ := walk_to_indexed path mask
    exact ⟨⟨F,by rw [first,last];exact span,p,step⟩,Prod.ext first last⟩
theorem ends_injective_on_chains {M u c d}
    (unique : ∀ (X Y : localModel M u c), (X,Y)∈linearIntervalPairs modelOrder → ∃! w, Walk X w Y)
    {F G : IndexedPath M u c d} (lin : pathEnds F∈linearIntervalPairs modelOrder)
    (ends : pathEnds F=pathEnds G) : F=G := by
  obtain ⟨p,steps⟩ := F.property.2
  obtain ⟨v,next⟩ := G.property.2
  obtain ⟨a,path,nodes,_⟩ := indexed_to_walk F.val steps
  obtain ⟨b,other,verts,_⟩ := indexed_to_walk G.val next
  have same := congrArg Prod.fst ends
  have last := congrArg Prod.snd ends
  change F.val 0=G.val 0 at same
  change F.val (Fin.last d)=G.val (Fin.last d) at last
  rw [←same,←last] at other
  obtain ⟨w,_,only⟩ := unique _ _ lin
  have equal := (only a path).trans (only b other).symm
  apply Subtype.ext
  apply List.ofFn_inj.mp
  rw [nodes,verts,equal,same]
end Local

namespace Polygon
open Reading Local
private theorem square_quad (q : Quad 3) : q.a=0 ∧ q.i=1 ∧ q.j=2 ∧ q.c=3 := by
  have a := q.ai;have i := q.ij;have j := q.jc;have m := q.bound;omega
private theorem square_banks {u} (arc : OppositeArcs 2 u) : u 1≠u 2 := by
  have eq := arc.opposite 1 (by decide) (by decide)
  change u 2=!(u 1) at eq;rw [eq];cases u 1 <;> decide
private theorem square_fixed_or_boundary {u} (arc : OppositeArcs 2 u) {e} (v : Valid 3 e) :
    mirror 3 e=e ∨ Boundary 3 u e := by
  obtain ⟨a,b⟩ := e
  by_cases fixed : mirror 3 (a,b)=(a,b)
  · exact Or.inl fixed
  right;refine ⟨v,?_⟩
  rintro ⟨x,y⟩ vf cross
  have ab : a<b := v.1;have bm : b≤3 := v.2
  have xy : x<y := vf.1;have ym : y≤3 := vf.2
  have different {i j k l} (c : Crosses 3 u (i,j) (k,l)) : i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
    unfold Crosses Alternates at c
    refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> dsimp at c <;> omega
  have distinct := different cross
  let q : Quad 3 := ⟨0,1,2,3,by decide,by decide,by decide,by decide⟩
  obtain ⟨no,eq,_⟩ := quadrilateral_crossings u q
  change ¬Crosses 3 u (0,1) (2,3) at no
  change Crosses 3 u (0,2) (1,3) ↔ u 1=u 2 at eq
  have no' : ¬Crosses 3 u (0,2) (1,3) := fun h=>square_banks arc (eq.mp h)
  have cases : ((a=0 ∧ b=1 ∧ x=2 ∧ y=3) ∨ (a=2 ∧ b=3 ∧ x=0 ∧ y=1)) ∨
      ((a=0 ∧ b=2 ∧ x=1 ∧ y=3) ∨ (a=1 ∧ b=3 ∧ x=0 ∧ y=2)) ∨ ((a=0 ∧ b=3) ∨ (a=1 ∧ b=2)) := by omega
  rcases cases with (⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)|(⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact no cross
  · exact no (alternates_comm cross)
  · exact no' cross
  · exact no' (alternates_comm cross)
  · exact fixed rfl
  · exact fixed rfl
theorem square_symmetric {u} (arc : OppositeArcs 2 u) (T : Triangulation 3 u) : Symmetric T := by
  intro a b he
  change mirror 3 (a,b)∈T.edges
  have fv := mirror_valid (T.valid _ he)
  rcases square_fixed_or_boundary arc fv with f|bd
  · rw [mirror_back (T.valid _ he)] at f; rwa [←f]
  · exact T.maximal _ fv (fun f hf=>bd.2 _ (T.valid _ hf))
theorem square_exchange {u} (arc : OppositeArcs 2 u) (q : Quad 3) (S T : Triangulation 3 u) :
    ExchangeAt true q S T ↔ ExchangeAt false q S T := by
  obtain ⟨a,i,j,t⟩ := square_quad q
  have diff : u q.i≠u q.j := by rw [i,j];exact square_banks arc
  have both (e : Chord) (h : e=(0,3) ∨ e=(1,2)) : orbit 3 true e=orbit 3 false e := by
    rcases h with rfl|rfl <;> decide
  have o := both (old u q) (by unfold old Quad.r Quad.s;rw [if_neg diff,if_neg diff];split <;> simp_all)
  have n := both (new u q) (by unfold new Quad.r Quad.s;rw [if_neg diff,if_neg diff];split <;> simp_all)
  unfold ExchangeAt;rw [o,n]
noncomputable def squareEquiv {d u} (arc : OppositeArcs 2 u) :
    PivotPath 3 u d ≃ Ordinary.AnyPath 3 u d := by
  apply Equiv.subtypeEquivRight
  intro F
  constructor
  · rintro ⟨p,span,ex⟩
    refine ⟨span,1,?_⟩
    intro i hi
    obtain ⟨_,_,q,_,step⟩ := ex i hi
    exact ⟨q,by simp [pivots,(square_quad q).2.1],(square_exchange arc q _ _).mp step⟩
  · rintro ⟨span,p,ex⟩
    refine ⟨1,span,?_⟩
    intro i hi
    obtain ⟨q,_,step⟩ := ex i hi
    exact ⟨square_symmetric arc _,square_symmetric arc _,q,by simp [pivots,(square_quad q).2.1],
      (square_exchange arc q _ _).mpr step⟩
theorem central_rank_one {d u} (hd : 0<d) (arc : OppositeArcs 2 u) :
    Nat.card (PivotPath 3 u d)=if d=1 then 1 else 0 := by
  rw [Nat.card_congr (squareEquiv arc),Ordinary.ordinary_path_card (by decide) hd]
  simp
end Polygon

namespace Local
open Polygon Reading
abbrev HasLinearAnchors (M : ℕ) (u : ℕ→Bool) (c : Bool) (d : ℕ) :=
  ∀ F : IndexedPath M u c d, pathEnds F∈linearIntervalPairs modelOrder
def LinearSpans (M : ℕ) (u : ℕ→Bool) (c : Bool) (d : ℕ) : Set (localModel M u c × localModel M u c) :=
  {z | z∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val ∧
    ∃ w, Walk z.1 w z.2 ∧ w.length=d}
theorem model_finite (M : ℕ) (u : ℕ→Bool) (c : Bool) : Finite (localModel M u c) := by
  letI := polygon_finite M u
  unfold localModel;infer_instance
theorem hasLinearAnchors_of_masks {M u c d}
    (h : ∀ (X Y : localModel M u c) (w), Spanning X.val Y.val → Walk X w Y → w.length=d →
      (∃ p,∀ z∈w, z.2.testBit p=true) → (X,Y)∈linearIntervalPairs modelOrder) :
    HasLinearAnchors M u c d := by
  intro F
  have mem : pathEnds F∈AnchoredEnds M u c d := (indexed_ends_range M u c d) ▸ Set.mem_range_self F
  obtain ⟨span,w,walk,len,mask⟩ := mem
  exact h _ _ w span walk len mask
noncomputable def endpointsEquiv {M u c d}
    (unique : ∀ (X Y : localModel M u c), (X,Y)∈linearIntervalPairs modelOrder → ∃! w, Walk X w Y)
    (lin : HasLinearAnchors M u c d) : IndexedPath M u c d ≃ {z // z∈AnchoredEnds M u c d} := by
  let f (F : IndexedPath M u c d) : {z // z∈AnchoredEnds M u c d} :=
    ⟨pathEnds F,(indexed_ends_range M u c d) ▸ Set.mem_range_self F⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    exact ends_injective_on_chains unique (lin x) (congrArg Subtype.val eq)
  · intro z
    have inRange : z.val∈Set.range (@pathEnds M u c d) := by rw [indexed_ends_range];exact z.property
    obtain ⟨F,eq⟩ := inRange
    exact ⟨F,Subtype.ext eq⟩
theorem anchored_eq_linearPart {M u c d} (lin : HasLinearAnchors M u c d) :
    AnchoredEnds M u c d=LinearSpans M u c d ∩ AnchoredEnds M u c d := by
  ext z;refine ⟨fun h=>⟨?_,h⟩,fun h=>h.2⟩
  obtain ⟨F,eq⟩ := (indexed_ends_range M u c d).symm ▸ h
  obtain ⟨sp,w,walk,len,_⟩ := h
  exact ⟨eq ▸ lin F,sp,w,walk,len⟩
theorem ordinary_endpoint_card {M d u} (hm : 3≤M) (hd : 0<d) (lin : HasLinearAnchors M u false d) :
    (AnchoredEnds M u false d).ncard=if d=M-2 then (if M=3 then 1 else 2) else 0 := by
  letI := model_finite M u false
  change Nat.card {z // z∈AnchoredEnds M u false d}=_
  rw [←Nat.card_congr (endpointsEquiv (fun x y=>(ordinary_walk_iff x y).mp) lin),
    Nat.card_congr (indexedOrdinary M u d),Ordinary.ordinary_path_card hm hd]
theorem central_endpoint_card {n d u} (hn : 2≤n) (hd : 0<d) (arc : OppositeArcs (n+1) u)
    (lin : HasLinearAnchors (2*(n+1)-1) u true d) :
    (AnchoredEnds (2*(n+1)-1) u true d).ncard=if d=n then n+1 else if d=n+1 then n-1 else 0 := by
  letI := model_finite (2*(n+1)-1) u true
  change Nat.card {z // z∈AnchoredEnds (2*(n+1)-1) u true d}=_
  rw [←Nat.card_congr (endpointsEquiv (fun x y=>(central_walk_iff (by omega) arc x y).mp) lin),
    Nat.card_congr (indexedCentral u hd),central_path_card hn hd arc]
private theorem cover_linear {α} [PartialOrder α] {x y : α} (e : x ⋖ y) :
    (x,y)∈linearIntervalPairs (·≤·) := by
  refine ⟨e.le,?_⟩
  intro z w xz zy xw wy
  rcases (covBy_iff_lt_and_eq_or_eq.mp e).2 z xz zy with rfl|rfl
  · exact Or.inl xw
  · exact Or.inr wy
private theorem square_ordinary_anchored (u : ℕ→Bool) (d) (hd : 0<d) : HasLinearAnchors 3 u false d := by
  letI := modelPO 3 u false
  intro F
  have w := indexedOrdinary 3 u d F
  obtain ⟨span,p,steps⟩ := F.property
  have dn : d=1 := by
    by_contra bad
    have no := Ordinary.ordinary_path_card (M:=3) (by omega) hd u
    rw [if_neg (by omega)] at no
    letI := polygon_finite 3 u
    haveI : Finite (Ordinary.AnyPath 3 u d) := by unfold Ordinary.AnyPath;infer_instance
    haveI : Nonempty (Ordinary.AnyPath 3 u d) := ⟨w⟩
    exact (Nat.card_pos.ne' no)
  subst d
  obtain ⟨q,_,ex⟩ := steps 0 (by decide)
  have cv := (ordinary_cover_iff (F.val 0).val (F.val (Fin.last 1)).val).mpr ((ordinary_iff _ _).mpr ⟨q,ex⟩)
  letI := ordinaryPO 3 u
  exact ⟨cv.le,fun z t a b c d=>(cover_linear cv).2 z.val t.val a b c d⟩
private theorem square_central_anchored {u} (arc : OppositeArcs 2 u) (d) (hd : 0<d) : HasLinearAnchors 3 u true d := by
  intro F
  have w := indexedCentral u hd F
  have dn : d=1 := by
    by_contra bad
    have no := central_rank_one hd arc
    rw [if_neg bad] at no
    letI := polygon_finite 3 u
    haveI : Finite (PivotPath 3 u d) := by unfold PivotPath;infer_instance
    haveI : Nonempty (PivotPath 3 u d) := ⟨w⟩
    exact (Nat.card_pos.ne' no)
  subst d
  obtain ⟨_,p,steps⟩ := F.property
  obtain ⟨q,_,ex⟩ := steps 0 (by decide)
  let X := centralModel (F.val 0);let Y := centralModel (F.val (Fin.last 1))
  letI := symmetricPO 3 u
  have cv := (symmetric_cover_iff (by omega : 0<2) arc X Y).mpr
    ((exchange_rise (by omega) arc X.property Y.property).mpr ⟨q,ex⟩)
  exact ⟨cv.le,fun z t a b c d=>(cover_linear cv).2 (centralModel z) (centralModel t) a b c d⟩
private theorem square_all {u c d} : LinearSpans 3 u c d⊆AnchoredEnds 3 u c d := by
  have all {X Y : localModel 3 u c} {w} (path : Walk X w Y) : ∀ t∈w,t.2.testBit 1=true := by
    induction path with
    | nil => simp
    | cons q _ _ ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · have ai := q.ai;have ij := q.ij;have jc := q.jc;have cm := q.bound
        apply (rule_label (u:=u) q 1).mpr
        simp [pivots,show q.i=1 by omega]
      · exact ih t mem
  rintro z ⟨_,span,w,walk,len⟩
  exact ⟨span,w,walk,len,1,all walk⟩
theorem rank_one_endpoints {d u} (hd : 0<d) (c : Bool) (arc : c=true → OppositeArcs 2 u) :
    (LinearSpans 3 u c d).ncard=if d=1 then 1 else 0 := by
  have eql (lin : HasLinearAnchors 3 u c d) : LinearSpans 3 u c d=AnchoredEnds 3 u c d :=
    Set.Subset.antisymm square_all (by intro z h;exact ((anchored_eq_linearPart lin) ▸ h).1)
  cases c
  · have lin := square_ordinary_anchored u d hd
    rw [eql lin,ordinary_endpoint_card (by decide) hd lin];simp
  · have lin := square_central_anchored (arc rfl) d hd
    rw [eql lin]
    letI := model_finite 3 u true
    change Nat.card {z // z∈AnchoredEnds 3 u true d}=_
    rw [←Nat.card_congr (endpointsEquiv (fun x y=>(central_walk_iff (by decide) (arc rfl) x y).mp) lin),
      Nat.card_congr (indexedCentral u hd),central_rank_one hd (arc rfl)]
end Local

namespace Polygon
open Local Reading
theorem face_has_completion {n} (s : FaceKey n) :
    ∃ T : Cyclic.CentrallySymmetric (n+1), faceEdges s ⊆ T.val.edges := by
  have base (M : ℕ) : Half M := sweepTriangulation (fun _ => false) id (fun _ a _ => a) (fun _ _ _ _ _ _ a => a)
  rcases s with ⟨j,A|A⟩
  · by_cases ok : j.val+1<n
    · let X := unpair ok A
      change ∃ T : Cyclic.CentrallySymmetric (n+1), pairedEdges A ⊆ T.val.edges
      rw [pairedEdges,dif_pos ok]
      have sol : ∃ T : Cyclic.CentrallySymmetric (j.val+1+2+(n-(j.val+1)-1)), X.edges⊆T.val.edges :=
        ⟨X.complete (base _),X.complete_contains _⟩
      exact (show j.val+1+2+(n-(j.val+1)-1)=n+1 by omega) ▸ sol
    · exact Empty.elim (noPair ok A)
  · have sol : ∃ T : Cyclic.CentrallySymmetric (j.val+1+1+(n-(j.val+1))), A.edges⊆T.val.edges :=
      ⟨A.complete (base _),A.complete_contains _⟩
    exact (show j.val+1+1+(n-(j.val+1))=n+1 by have := j.isLt; omega) ▸ sol
theorem face_valid {n} (s : FaceKey n) : ∀ e ∈ faceEdges s, Valid (2*(n+1)-1) e := by
  obtain ⟨T,sub⟩ := face_has_completion s
  exact fun e he => T.val.valid e (sub he)
def horizontalExterior {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n) : Set Chord :=
  imageChord (rankedBoundary arc).rank '' faceEdges s
abbrev WholeRank (n) (u : ℕ→Bool) := SignedMarks.Whole (2*(n+1)-1) u
abbrev WholePair (n) (u : ℕ→Bool) := WholeRank n u × WholeRank n u
def cyclicCommon {n u} (arc : OppositeArcs (n+1) u) (p : WholePair n u) : Set Chord :=
  (pullTri (by omega) (rankedBoundary arc) p.1.val).edges ∩
    (pullTri (by omega) (rankedBoundary arc) p.2.val).edges
theorem common_relabel {n u} (arc : OppositeArcs (n+1) u) (p : WholePair n u) (s : FaceKey n) :
    cyclicCommon arc p=faceEdges s ↔ p.1.val.edges∩p.2.val.edges=horizontalExterior arc s := by
  let P := rankedBoundary arc
  have pull (e : Chord) : e∈cyclicCommon arc p ↔ Valid (2*(n+1)-1) e ∧ imageChord P.rank e∈p.1.val.edges∩p.2.val.edges :=
    ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩
  constructor
  · intro eq; ext e
    constructor
    · intro he
      have v := p.1.val.valid e he.1
      have back := rank_unrank_chord (by omega) P v
      refine ⟨_,eq ▸ (pull _).mpr ⟨image_valid_unrank (by omega) P v,?_⟩,back⟩; rwa [back]
    · rintro ⟨f,hf,rfl⟩
      exact ((pull _).mp (eq.symm ▸ hf)).2
  · intro eq; ext e
    rw [pull]
    constructor
    · rintro ⟨v,he⟩
      obtain ⟨f,hf,lab⟩ := eq ▸ he
      have z := congrArg (imageChord P.unrank) lab
      rw [unrank_rank_chord (by omega) P (face_valid s f hf),unrank_rank_chord (by omega) P v] at z
      exact z ▸ hf
    · intro he; exact ⟨face_valid s e he,eq.symm ▸ ⟨e,he,rfl⟩⟩
def FaceFiber {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n) := {p : WholePair n u //
  p.1≠p.2 ∧ p∈linearIntervalPairs SignedMarks.ambient ∧ p.1.val.edges∩p.2.val.edges=horizontalExterior arc s}
def AllIntervals (n) (u : ℕ→Bool) := {p : WholePair n u // p∈linearIntervalPairs SignedMarks.ambient}
noncomputable def partitionIntervals {n u} (arc : OppositeArcs (n+1) u)
    (cover : ∀ p : WholePair n u, p.1≠p.2 → p∈linearIntervalPairs SignedMarks.ambient →
        ∃ s : FaceKey n, cyclicCommon arc p=faceEdges s) :
    AllIntervals n u ≃ WholeRank n u ⊕ (s : FaceKey n) × FaceFiber arc s := by
  classical
  have lift {s t : FaceKey n} {a : FaceFiber arc s} {b : FaceFiber arc t} (eq : s=t) (val : a.val=b.val) : HEq a b := by
    subst t; exact heq_of_eq (Subtype.ext val)
  let I := AllIntervals n u
  have diag (T : WholeRank n u) : (T,T)∈linearIntervalPairs SignedMarks.ambient := by
    refine ⟨.refl,?_⟩
    intro a b ta at' tb bt
    exact Or.inl (Relation.ReflTransGen.trans at' tb)
  let f (p : I) : WholeRank n u ⊕ (s : FaceKey n) × FaceFiber arc s :=
    if e : p.val.1=p.val.2 then .inl p.val.1 else
      let face := cover p.val e p.property
      .inr ⟨face.choose,p.val,e,p.property,(common_relabel arc _ _).mp face.choose_spec⟩
  let g : WholeRank n u ⊕ (s : FaceKey n) × FaceFiber arc s → I
    | .inl T => ⟨(T,T),diag T⟩
    | .inr ⟨_,p⟩ => ⟨p.val,p.property.2.1⟩
  exact ⟨f,g,fun p => by
    by_cases e : p.val.1=p.val.2
    · exact Subtype.ext (by simp only [f,dif_pos e,g,Prod.mk.injEq,true_and]; exact Prod.ext rfl e)
    · apply Subtype.ext; simp only [f,dif_neg e,g],
    fun z => by
      rcases z with T|⟨s,p⟩
      · simp only [g,f,dif_pos rfl]
      · let e := p.property.1
        let chosen := cover p.val e p.property.2.1
        have same : chosen.choose=s := faceEdges_injective n
          (chosen.choose_spec.symm.trans ((common_relabel arc p.val s).mpr p.property.2.2))
        dsimp only [g,f]; rw [dif_neg e]
        apply congrArg Sum.inr
        apply Sigma.ext same
        exact lift same rfl⟩
end Polygon

namespace Polygon
open Reading
def horizontalVertices {h} (P : RankedPolygon h) (V : Finset ℕ) := V.image P.rank
theorem horizontalVertices_card {h} (P : RankedPolygon h) (V : Finset ℕ) (bounded : ∀ x∈V, x<2*h) :
    (horizontalVertices P V).card=V.card := by
  exact Finset.card_image_of_injOn (fun x hx y hy eq => P.inj _ _ (bounded x hx) (bounded y hy) eq)
theorem horizontalVertices_closed {h} (P : RankedPolygon h) (V : Finset ℕ) (bounded : ∀ x∈V, x<2*h)
    (stable : ∀ x∈V, halfTurn h x∈V) :
    ∀ k∈horizontalVertices P V, 2*h-1-k∈horizontalVertices P V := by
  rintro _ hk
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk
  rw [←P.opposite (bounded x hx)]; exact Finset.mem_image_of_mem _ (stable x hx)
theorem horizontalVertices_bound {h} (P : RankedPolygon h) (V : Finset ℕ) (bounded : ∀ x∈V, x<2*h) :
    ∀ k∈horizontalVertices P V, k<2*h := by
  rintro _ hk
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hk; exact P.bound _ (bounded x hx)
theorem horizontalVertices_safe {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n)
    (V : Finset ℕ) (bounded : ∀ x∈V, x<2*(n+1))
    (safe : ∀ x∈V, ∀ y∈V, ∀ e∈faceEdges s, ¬Crosses (2*(n+1)-1) (fun _=>false) (x,y) e) :
    ∀ x∈horizontalVertices (rankedBoundary arc) V, ∀ y∈horizontalVertices (rankedBoundary arc) V,
      ∀ e∈horizontalExterior arc s, ¬Crosses (2*(n+1)-1) u (x,y) e := by
  let P := rankedBoundary arc
  intro x hx y hy _ he cross
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨i,j⟩,hf,rfl⟩ := he
  have val := face_valid s _ hf
  obtain ⟨ij,bj⟩ := val
  change i<j at ij; change j≤2*(n+1)-1 at bj
  have c : Crosses (2*(n+1)-1) u (orderedChord (P.rank a) (P.rank b)) (orderedChord (P.rank i) (P.rank j)) :=
    by
      by_cases ab : P.rank a ≤ P.rank b
      · rw [show orderedChord (P.rank a) (P.rank b)=(P.rank a,P.rank b) by simp [orderedChord,min_eq_left ab,max_eq_right ab]]
        exact cross
      · have ba := Nat.le_of_lt (lt_of_not_ge ab)
        rw [show orderedChord (P.rank a) (P.rank b)=(P.rank b,P.rank a) by simp [orderedChord,min_eq_right ba,max_eq_left ba]]
        exact alternates_swap₁ cross
  have h' := (P.cross_iff (bounded _ ha) (bounded _ hb) (by omega : i<2*(n+1)) (by omega : j<2*(n+1))).mpr (positioned_sorted.mp c)
  exact safe a ha b hb (i,j) hf (by simpa [Crosses,position] using h')
end Polygon

namespace Polygon
open Local Reading
theorem CellCoordinates.maps_labels {M V m} (C : CellCoordinates M V m) (q : Quad m) (u : ℕ→Bool) :
    CellCoordinates.mapPair C.label (old (u ∘ C.label) q)=old u (C.mapQuad q) ∧
    CellCoordinates.mapPair C.label (new (u ∘ C.label) q)=new u (C.mapQuad q) := by
  dsimp [old,new,CellCoordinates.mapQuad,Quad.r,Quad.s,CellCoordinates.mapPair,Function.comp_def]
  split_ifs <;> exact ⟨rfl,rfl⟩
theorem restricted_removed {ι M u} {D : Marks ι M u} {s : ι→Bool} {m}
    (C : CellCoordinates M (region M u D.chord s) m) (X Y : D.Face) {e}
    (loss : Removed (C.restrict (D.restrict X s)) (C.restrict (D.restrict Y s)) e) :
    Removed X.val Y.val (CellCoordinates.mapPair C.label e) :=
  ⟨loss.1.2.1,fun present=>loss.2 ⟨loss.1.1,present,loss.1.2.2⟩⟩
private theorem changes_orbit {M u} {X Y : Triangulation M u} {e r : Chord}
    (delta : ∀ g, Removed X Y g ↔ g∈orbit M true r) (loss : Removed X Y e) (g) :
    Removed X Y g ↔ g∈orbit M true e := by
  rw [delta,same_orbit,same_orbit]
  rcases same_orbit.mp ((delta _).mp loss) with rfl|eq
  · rfl
  · have rM := X.valid r ((delta r).mpr (same_orbit.mpr (Or.inl rfl))).1
    rw [eq,mirror_back rM,or_comm]
theorem localized_exchange {ι M m u} {D : Marks ι M u} {s : ι→Bool}
    (C : CellCoordinates M (region M u D.chord s) m) {X Y : D.Face} {q : Quad m} {c : Bool}
    (anti : Anti M u) (ambient : OrbitRise X.val Y.val)
    (localEx : ExchangeAt c q (C.restrict (D.restrict X s)) (C.restrict (D.restrict Y s))) :
    ExchangeAt true (C.mapQuad q) X.val Y.val := by
  have self (e : Chord) : e∈orbit m c e := by cases c <;> simp [orbit]
  have lost := restricted_removed C X Y ((localEx.1 _).mpr (self (old (u ∘ C.label) q)))
  have gained := restricted_removed C Y X ((localEx.2 _).mpr (self (new (u ∘ C.label) q)))
  rw [(C.maps_labels q u).1] at lost
  rw [(C.maps_labels q u).2] at gained
  obtain ⟨r,_,ex⟩ := orbitRise_changes anti ambient
  exact ⟨changes_orbit ex.1 lost,changes_orbit ex.2 gained⟩
theorem localized_quad {ι h m u} {D : Marks ι (2*h-1) u} {s : ι→Bool}
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord s) m)
    (hh : 0<h) (arc : OppositeArcs h u) {X Y : D.Face} {q : Quad m} {r : Quad (2*h-1)} {c : Bool}
    (ambient : OrbitRise X.val Y.val) (ex : ExchangeAt true r X.val Y.val)
    (localEx : ExchangeAt c q (C.restrict (D.restrict X s)) (C.restrict (D.restrict Y s))) :
    r=C.mapQuad q ∨ r=(C.mapQuad q).opposite :=
  signed_quad_unique hh arc ambient.1 ambient.2.1 (localized_exchange C arc.opposite ambient localEx) ex
end Polygon

namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
abbrev factorPO (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) :
    PartialOrder (S.Factor arc r) where
  le := S.factorOrder arc r
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ l r := Subtype.ext (cellPath_antisymm l r)
abbrev facePO (D : Marks ι (2*h-1) u) : PartialOrder (InFace D) := by
  letI := symmetricPO (2*h-1) u
  exact PartialOrder.lift wholeOfFace (fun _ _ eq => Subtype.ext (Subtype.ext (congrArg (fun W : Whole (2*h-1) u => W.val) eq)))
noncomputable def faceOrderIso (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) :
    letI := facePO D
    letI := S.factorPO arc
    InFace D ≃o (∀ r, S.Factor arc r) := by
  letI := facePO D
  letI := S.factorPO arc
  exact ⟨S.orbitEquiv hh arc,by intro x y; exact (S.orbit_path hh arc x y).symm⟩
theorem cover_coordinate (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (X Y : InFace D) (edge : OrbitRise X.val.val Y.val.val) :
    letI := S.factorPO arc
    ∃ r, S.orbitEquiv hh arc X r ⋖ S.orbitEquiv hh arc Y r ∧
      ∀ t, t≠r → S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t := by
  letI := symmetricPO (2*h-1) u
  letI := facePO D
  letI := S.factorPO arc
  have main : wholeOfFace X ⋖ wholeOfFace Y := (symmetric_cover_iff hh arc _ _).mpr edge
  have face : X ⋖ Y := ⟨main.lt,fun Z xz zy => main.2 xz zy⟩
  let E := S.faceOrderIso hh arc
  apply Pi.covBy_iff.mp
  change E X ⋖ E Y
  rw [covBy_iff_lt_and_eq_or_eq]
  refine ⟨E.lt_iff_lt.mpr face.lt,fun z xz zy => ?_⟩
  have l := E.le_iff_le.mp (show E X≤E (E.symm z) by simpa using xz)
  have r := E.le_iff_le.mp (show E (E.symm z)≤E Y by simpa using zy)
  rcases (covBy_iff_lt_and_eq_or_eq.mp face).2 _ l r with eq|eq
  · exact .inl (by rw [←eq,E.apply_symm_apply])
  · exact .inr (by rw [←eq,E.apply_symm_apply])
end Polygon.SignedMarks

section
namespace Polygon
def HasTriangle {M u} (T : Triangulation M u) (a i b : ℕ) : Prop :=
  a < i ∧ i < b ∧ (a,i) ∈ T.edges ∧ (i,b) ∈ T.edges ∧ (a,b) ∈ T.edges
theorem median_unique {M u} {T : Triangulation M u} {a i b c d : ℕ}
    (h : HasTriangle T a i b) (k : HasTriangle T c i d) : (a,b)=(c,d) := by
  have left {a b c d} (h : HasTriangle T a i b) (k : HasTriangle T c i d) : ¬ a < c := by
    intro ac
    obtain ⟨ai,ib,aiE,ibE,abE⟩ := h
    obtain ⟨ci,id,ciE,idE,cdE⟩ := k
    let q : Quad M := ⟨a,c,i,b,ac,ci,ib,(T.valid _ abE).2⟩
    have same : u c = u i := by
      by_contra ne
      exact T.compatible _ abE _ ciE ((quadrilateral_crossings u q).2.2.mpr ne)
    let r : Quad M := ⟨a,c,i,d,ac,ci,id,(T.valid _ cdE).2⟩
    exact T.compatible _ aiE _ cdE ((quadrilateral_crossings u r).2.1.mpr same)
  have right {a b c d} (h : HasTriangle T a i b) (k : HasTriangle T c i d) : ¬ b < d := by
    intro bd
    obtain ⟨ai,ib,aiE,ibE,abE⟩ := h
    obtain ⟨ci,id,ciE,idE,cdE⟩ := k
    let q : Quad M := ⟨c,i,b,d,ci,ib,bd,(T.valid _ cdE).2⟩
    have same : u i = u b := by
      by_contra ne
      exact T.compatible _ cdE _ ibE ((quadrilateral_crossings u q).2.2.mpr ne)
    let r : Quad M := ⟨a,i,b,d,ai,ib,bd,(T.valid _ cdE).2⟩
    exact T.compatible _ abE _ idE ((quadrilateral_crossings u r).2.1.mpr same)
  exact Prod.ext (le_antisymm (le_of_not_gt (left k h)) (le_of_not_gt (left h k)))
    (le_antisymm (le_of_not_gt (right k h)) (le_of_not_gt (right h k)))
end Polygon
namespace Reading
open Polygon
end Reading
end

section
namespace Polygon
open Reading
def QuadIn {M} (V : ℕ→Prop) (q : Quad M) := V q.a ∧ V q.i ∧ V q.j ∧ V q.c
def TriangleIn {M u} (T : Triangulation M u) (V : ℕ→Prop) (i : ℕ) :=
  ∃ a b, HasTriangle T a i b ∧ V a ∧ V i ∧ V b
theorem Flip.medians {M u} {T U : Triangulation M u} {q : Quad M} (f : Flip q T U)
    {V : ℕ→Prop} (hq : QuadIn V q) : TriangleIn T V q.i ∧ TriangleIn T V q.j := by
  obtain ⟨va,vi,vj,vc⟩ := hq
  have ai := q.ai; have ij := q.ij; have jc := q.jc; have cm := q.bound
  have side {x y a b : ℕ} (h₁ : x=q.a ∨ x=q.r u) (h₂ : y=q.i ∨ y=q.s u)
      (ab : a<b) (bm : b≤M) (edge : (a,b)=(x,y) ∨ (a,b)=(y,x)) :
      (a,b)∈T.edges := (f.commonSide (e:=(a,b)) ⟨ab,bm⟩ h₁ h₂ edge).1
  have aiE := side (.inl rfl) (.inl rfl) ai (by omega) (.inl rfl)
  have diag := f.exchange
  by_cases same : u q.i=u q.j
  · simp only [Quad.r,Quad.s,if_pos same] at diag side
    have ijE := side (.inr rfl) (.inl rfl) ij (by omega) (.inr rfl)
    have jcE := side (.inr rfl) (.inr rfl) jc cm (.inl rfl)
    have acE := side (.inl rfl) (.inr rfl) (ai.trans (ij.trans jc)) cm (.inl rfl)
    rcases diag with ⟨ajE,_⟩|⟨icE,_⟩
    · exact ⟨⟨_,_,⟨ai,ij,aiE,ijE,ajE⟩,va,vi,vj⟩,⟨_,_,⟨ai.trans ij,jc,ajE,jcE,acE⟩,va,vj,vc⟩⟩
    · exact ⟨⟨_,_,⟨ai,ij.trans jc,aiE,icE,acE⟩,va,vi,vc⟩,⟨_,_,⟨ij,jc,ijE,jcE,icE⟩,vi,vj,vc⟩⟩
  · simp only [Quad.r,Quad.s,if_neg same] at diag side
    have ajE := side (.inl rfl) (.inr rfl) (ai.trans ij) (by omega) (.inl rfl)
    have icE := side (.inr rfl) (.inl rfl) (ij.trans jc) cm (.inr rfl)
    have jcE := side (.inr rfl) (.inr rfl) jc cm (.inr rfl)
    rcases diag with ⟨acE,_⟩|⟨ijE,_⟩
    · exact ⟨⟨_,_,⟨ai,ij.trans jc,aiE,icE,acE⟩,va,vi,vc⟩,⟨_,_,⟨ai.trans ij,jc,ajE,jcE,acE⟩,va,vj,vc⟩⟩
    · exact ⟨⟨_,_,⟨ai,ij,aiE,ijE,ajE⟩,va,vi,vj⟩,⟨_,_,⟨ij,jc,ijE,jcE,icE⟩,vi,vj,vc⟩⟩
namespace Marks
def Median {ι M u} (D : Marks ι M u) (s : ι→Bool) (i : ℕ) : Prop :=
  ∃ (X : D.Piece s) (a b : ℕ), a < i ∧ i < b ∧ (a,i)∈X.edges ∧ (i,b)∈X.edges ∧ (a,b)∈X.edges
theorem median_of_triangle {ι M u} {D : Marks ι M u} (T : D.Face) {s i}
    (h : TriangleIn T.val (region M u D.chord s) i) : D.Median s i := by
  obtain ⟨a,b,⟨ai,ib,e₁,e₂,e₃⟩,va,vi,vb⟩ := h
  refine ⟨D.restrict T s,a,b,ai,ib,⟨e₁,?_⟩,⟨e₂,?_⟩,⟨e₃,?_⟩⟩
  · exact fun z => ⟨va z,vi z⟩
  · exact fun z => ⟨vi z,vb z⟩
  · exact fun z => ⟨va z,vb z⟩
theorem flip_medians {ι M u} {D : Marks ι M u} (T : D.Face) {U : Triangulation M u} {q}
    (f : Flip q T.val U) {s} (fits : QuadIn (region M u D.chord s) q) : D.Median s q.i ∧ D.Median s q.j :=
  ⟨median_of_triangle T (f.medians fits).1,median_of_triangle T (f.medians fits).2⟩
theorem median_region_unique {ι M u} (D : Marks ι M u) (base : D.Face)
    {s t : ι→Bool} {i} (one : D.Median s i) (two : D.Median t i) : s=t := by
  classical
  by_contra ne
  obtain ⟨A,a,b,ai,ib,e₁,e₂,e₃⟩ := one
  obtain ⟨B,x,y,xi,iy,f₁,f₂,f₃⟩ := two
  let X (v : ι→Bool) : D.Piece v :=
    if h:v=s then h ▸ A else if h':v=t then h' ▸ B else D.restrict base v
  have eqA : X s=A := by simp [X]
  have eqB : X t=B := by simp [X,Ne.symm ne]
  let T := (D.join X).val
  have liftA {e} (h : e∈A.edges) : e∈T.edges := ⟨s,eqA ▸ h⟩
  have liftB {e} (h : e∈B.edges) : e∈T.edges := ⟨t,eqB ▸ h⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (median_unique (T:=T) ⟨ai,ib,liftA e₁,liftA e₂,liftA e₃⟩
    ⟨xi,iy,liftB f₁,liftB f₂,liftB f₃⟩)
  obtain ⟨z,diff⟩ := Function.ne_iff.mp ne
  have cut {e} (ha : e∈A.edges) (hb : e∈B.edges) : e=D.chord z := by
    obtain ⟨ve,va,vb⟩ := A.valid _ ha
    obtain ⟨_,vx,vy⟩ := B.valid _ hb
    have h₁ : @onBank M u (D.chord z) (s z) e := ⟨va z,vb z⟩
    have h₂ : @onBank M u (D.chord z) (t z) e := ⟨vx z,vy z⟩
    cases ss:s z <;> cases tt:t z <;> rw [ss] at h₁ <;> rw [tt] at h₂
    · exact False.elim (diff (ss.trans tt.symm))
    · exact bank_both_eq (D.valid z) ve h₂ h₁
    · exact bank_both_eq (D.valid z) ve h₁ h₂
    · exact False.elim (diff (ss.trans tt.symm))
  have eq := (cut e₁ f₁).trans (cut e₂ f₂).symm
  exact ai.ne (Prod.mk.inj eq).1
theorem median_lt_bound {ι M u} {D : Marks ι M u} {s i} (h : D.Median s i) : i<M := by
  obtain ⟨A,_,b,_,ib,_,e,_⟩ := h
  exact ib.trans_le ((A.valid _ e).1.2)
end Marks
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u}
theorem mirror_median (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) {s i}
    (med : D.Median s i) : D.Median (S.sector arc s) (2*h-1-i) := by
  obtain ⟨A,a,b,ai,ib,e₁,e₂,e₃⟩ := med
  have bound := (A.valid _ e₂).1.2
  change b≤2*h-1 at bound
  exact ⟨S.mirrorPiece hh arc A,2*h-1-b,2*h-1-a,by omega,by omega,
    ⟨_,e₂,rfl⟩,⟨_,e₁,rfl⟩,⟨_,e₃,rfl⟩⟩
def foldPivot (M : ℕ) (p : Bool×ℕ) := if p.1 then M-p.2 else p.2
theorem fold_inj (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (base : D.Face)
    {s} (noncentral : s≠S.sector arc s) {p q : Bool×ℕ}
    (pm : D.Median s p.2) (qm : D.Median s q.2)
    (same : foldPivot (2*h-1) p=foldPivot (2*h-1) q) : p=q := by
  obtain ⟨pt,x⟩ := p; obtain ⟨qt,y⟩ := q
  have xb := Marks.median_lt_bound pm; have yb := Marks.median_lt_bound qm
  change x<2*h-1 at xb; change y<2*h-1 at yb
  cases pt <;> cases qt <;> simp only [foldPivot,Bool.false_eq_true,if_false,if_true] at same
  · exact Prod.ext rfl same
  · exact False.elim (noncentral (D.median_region_unique base pm (same ▸ S.mirror_median hh arc qm)))
  · exact False.elim (noncentral (D.median_region_unique base qm (same ▸ S.mirror_median hh arc pm)))
  · exact Prod.ext rfl (by omega)
end SignedMarks
end Polygon
end

namespace Polygon
open Local Reading
def tagged {M} (q : Quad M) : Finset (Bool×ℕ) := {(false,q.i),(true,q.j)}
def ordinaryTag (M : ℕ) (p : Bool×ℕ) := if p.1 then M+1+p.2 else p.2
end Polygon

section
namespace Polygon
open Reading Local
private theorem move_cover {α β} [PartialOrder α] [PartialOrder β] (E : α ≃o β) {x y : α}
    (edge : x ⋖ y) : E x ⋖ E y := by
  refine ⟨E.lt_iff_lt.mpr edge.lt,?_⟩
  intro z xz zy
  apply edge.2 (c:=E.symm z)
  · exact E.lt_iff_lt.mp (by simpa using xz)
  · exact E.lt_iff_lt.mp (by simpa using zy)
theorem ArcChange.quad_labels {m u v} (c : ArcChange m u v) (q : Quad m) :
    old u q=old v q ∧ new u q=new v q := by
  have a := q.ai;have i := q.ij;have j := q.jc;have t := q.bound
  simp only [old,new,Quad.r,Quad.s,c.inside q.i (by omega) (by omega),c.inside q.j (by omega) (by omega),and_self]
theorem ArcChange.named_iff {m u v} (D : ArcChange m u v) {q : Quad m} {c}
    (X Y : Triangulation m u) :
    ExchangeAt c q (D.move X) (D.move Y) ↔ ExchangeAt c q X Y := by
  have z := D.quad_labels q
  unfold ExchangeAt
  rw [z.1,z.2]
  rfl
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
theorem ordinary_cover_exchange (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc)
    (ne : S.sector arc r.val≠r.val) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (A B : S.Factor arc r) :
    letI := S.factorPO arc r
    A ⋖ B → ∃ q, ExchangeAt false q (C.restrict A.val) (C.restrict B.val) := by
  letI := S.factorPO arc r
  letI := ordinaryPO m (CellCoordinates.normalizeArc m (u ∘ C.label))
  intro cov
  let E : S.Factor arc r ≃o Triangulation m (CellCoordinates.normalizeArc m (u ∘ C.label)) :=
    ⟨S.ordinaryFactorEquiv arc r ne C,fun {x y} => (S.ordinary_factor_path arc r ne C x y).symm⟩
  obtain ⟨q,ex⟩ := (ordinary_iff _ _).mp ((ordinary_cover_iff _ _).mp (move_cover E cov))
  exact ⟨q,((CellCoordinates.normalize_change m (u ∘ C.label)).named_iff _ _).mp ex⟩
theorem central_cover_exchange (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    (fix : S.sector arc r.val=r.val) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (A B : S.Factor arc r) :
    letI := S.factorPO arc r
    A ⋖ B → ∃ q, ExchangeAt true q (C.restrict A.val) (C.restrict B.val) := by
  letI := S.factorPO arc r
  intro cov
  obtain ⟨k,kh,rfl⟩ := C.central_size hh (fun _=>S.fixed_stable hh arc fix)
  let N := 2*k-1
  let v := CellCoordinates.normalizeArc N (u ∘ C.label)
  have opp := CellCoordinates.induced_arcs arc C (fun _=>S.fixed_stable hh arc fix)
  letI := symmetricPO N v
  let E : S.Factor arc r ≃o Whole N v :=
    ⟨S.centralFactorEquiv hh arc r fix C,fun {x y} => (S.central_factor_path hh arc r fix C x y).symm⟩
  have step := (symmetric_cover_iff kh opp (E A) (E B)).mp (move_cover E cov)
  obtain ⟨q,_,ex⟩ := orbitRise_changes opp.opposite step
  exact ⟨q,((CellCoordinates.normalize_change N (u ∘ C.label)).named_iff _ _).mp ex⟩
noncomputable def centralFlag (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) : Bool := by
  classical
  exact decide (S.sector arc r.val=r.val)
theorem factor_cover_exchange (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) (A B : S.Factor arc r) :
    letI := S.factorPO arc r
    A ⋖ B → ∃ q, ExchangeAt (S.centralFlag arc r) q (C.restrict A.val) (C.restrict B.val) := by
  classical
  intro cov
  by_cases fix : S.sector arc r.val=r.val
  · simpa [centralFlag,fix] using S.central_cover_exchange hh arc r fix C A B cov
  · simpa [centralFlag,fix] using S.ordinary_cover_exchange arc r fix C A B cov
private theorem has_flip {M v} {X Y : Triangulation M v} {q} (h : NamedRise q X Y) : ∃ W, Flip q X W := by
  rcases h with ⟨f,_⟩|⟨W,f,_⟩
  · exact ⟨Y,f⟩
  · exact ⟨W,f⟩
theorem mapped_pivot_median (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s : ι→Bool} {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord s) m)
    {X Y : D.Face} {q : Quad m} {p} (sx : Symmetric X.val) (sy : Symmetric Y.val)
    (ex : ExchangeAt true (C.mapQuad q) X.val Y.val) (pivot : p∈pivots true (C.mapQuad q)) :
    D.Median s p ∨ D.Median (S.sector arc s) p := by
  have fits : QuadIn (region (2*h-1) u D.chord s) (C.mapQuad q) :=
    ⟨(C.valid _ (q.ai.le.trans (q.ij.le.trans (q.jc.le.trans q.bound)))).2,
     (C.valid _ (q.ij.le.trans (q.jc.le.trans q.bound))).2,(C.valid _ (q.jc.le.trans q.bound)).2,(C.valid _ q.bound).2⟩
  let a := C.mapQuad q
  have opfit : QuadIn (region (2*h-1) u D.chord (S.sector arc s)) a.opposite := by
    have l := a.ai;have i := a.ij;have j := a.jc;have m := a.bound
    change QuadIn (region (2*h-1) u D.chord s) a at fits
    exact ⟨(S.region_iff hh arc s (by omega : a.c<2*h)).mpr fits.2.2.2,
      (S.region_iff hh arc s (by omega : a.j<2*h)).mpr fits.2.2.1,
      (S.region_iff hh arc s (by omega : a.i<2*h)).mpr fits.2.1,
      (S.region_iff hh arc s (by omega : a.a<2*h)).mpr fits.1⟩
  simp only [pivots,if_true,Finset.mem_insert,Finset.mem_singleton] at pivot
  rcases pivot with rfl|rfl
  · obtain ⟨_,f⟩ := has_flip (exchange_named hh arc sx sy ex)
    exact Or.inl ((D.flip_medians X f fits).1)
  · obtain ⟨_,f⟩ := has_flip (exchange_named hh arc sx sy (exchange_opposite arc.opposite ex))
    exact Or.inr ((D.flip_medians X f opfit).1)
theorem coordinate_pivot (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (X Y : InFace D) {a : Quad (2*h-1)} {p} (ambient : OrbitRise X.val.val Y.val.val)
    (ex : ExchangeAt true a X.val.val Y.val.val) (pivot : p∈pivots true a) :
    letI := S.factorPO arc r
    S.orbitEquiv hh arc X r ⋖ S.orbitEquiv hh arc Y r →
      ∃ q, ExchangeAt (S.centralFlag arc r) q (C.restrict (D.restrict X.val r.val)) (C.restrict (D.restrict Y.val r.val)) ∧
        (a=C.mapQuad q ∨ a=(C.mapQuad q).opposite) ∧
        (p=C.label q.i ∨ p=2*h-1-C.label q.j) ∧ (D.Median r.val p ∨ D.Median (S.sector arc r.val) p) := by
  intro cv
  obtain ⟨q,loc⟩ := S.factor_cover_exchange hh arc r C (S.orbitEquiv hh arc X r) (S.orbitEquiv hh arc Y r) cv
  change ExchangeAt _ q (C.restrict (D.restrict X.val r.val)) (C.restrict (D.restrict Y.val r.val)) at loc
  have mapped := localized_exchange C arc.opposite ambient loc
  have same := localized_quad C hh arc ambient ex loc
  have pp : p∈pivots true (C.mapQuad q) := by
    rcases same with eq|eq
    · rwa [eq] at pivot
    · rw [eq] at pivot
      simp only [pivots,if_true,Finset.mem_insert,Finset.mem_singleton,Quad.opposite] at pivot ⊢
      have qm := (C.mapQuad q).bound;have jc := (C.mapQuad q).jc;have ij := (C.mapQuad q).ij
      omega
  exact ⟨q,loc,same,by simpa [pivots,CellCoordinates.mapQuad] using pp,S.mapped_pivot_median hh arc C X.property Y.property mapped pp⟩
end SignedMarks
end Polygon
end

section
namespace Polygon
open Reading Local
theorem range_path {α : Type*} {R : α→α→Prop} {p : ℕ→α} {m} (step : ∀ i < m, R (p i) (p (i+1)))
    {i j} (ij : i ≤ j) (jm : j ≤ m) : Relation.ReflTransGen R (p i) (p j) := by
  induction j with
  | zero =>
    obtain rfl : i=0 := by omega
    exact .refl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le ij with rfl|h
    · exact .refl
    · exact (ih (by omega) (by omega)).tail (step j (by omega))
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
theorem window_coordinate (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u)
    {m} (nonempty : 0 < m) (p : ℕ→InFace D)
    (walk : ∀ i < m, OrbitRise (p i).val.val (p (i+1)).val.val)
    (lin : (wholeOfFace (p 0),wholeOfFace (p m))∈linearIntervalPairs ambient) :
    letI := S.factorPO arc
    let E := S.orbitEquiv hh arc
    ∃ r, (E (p 0) r,E (p m) r)∈linearIntervalPairs (S.factorOrder arc r) ∧
      ∀ i < m, E (p i) r ⋖ E (p (i+1)) r := by
  letI := S.factorPO arc
  let E := S.orbitEquiv hh arc
  have cmp (i j : ℕ) (ij : i ≤ j) (jm : j ≤ m) (r) : E (p i) r ≤ E (p j) r := by
    have lift {A B : Triangulation (2*h-1) u} (p : Relation.ReflTransGen OrbitRise A B) :
        Relation.ReflTransGen UpFlip A B := by
      induction p with
      | refl => exact .refl
      | tail _ e ih => exact ih.trans (orbit_to_path e)
    have all := lift (range_path (p:=fun i => (p i).val.val) (R:=OrbitRise) walk ij jm)
    exact (S.orbit_path hh arc _ _).mp all r
  obtain ⟨lines,unique⟩ := (S.chain_iff hh arc _ _).mp lin
  have active {i} (hi : i < m) {r} (cov : E (p i) r ⋖ E (p (i+1)) r) : E (p 0) r≠E (p m) r := by
    intro eq
    have hi' := cmp 0 i (by omega) (by omega) r
    have tail := cmp (i+1) m (by omega) le_rfl r
    rw [←eq] at tail
    exact cov.lt.not_ge (tail.trans hi')
  obtain ⟨r,first,_⟩ := S.cover_coordinate hh arc (p 0) (p 1) (walk 0 nonempty)
  have a := active nonempty first
  refine ⟨r,lines r,?_⟩
  intro i hi
  obtain ⟨t,cov,_⟩ := S.cover_coordinate hh arc _ _ (walk i hi)
  have eq : t=r := unique (active hi cov) a
  exact eq ▸ cov
end SignedMarks
noncomputable def windowFace {h u} {p : ℕ→SignedMarks.Whole (2*h-1) u} {m}
    (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val) (i : ℕ) :
    SignedMarks.InFace (commonMarks (p 0).val (p m).val) := by
  let j := min i m
  have lift {x y : SignedMarks.Whole (2*h-1) u}
      (z : Relation.ReflTransGen (fun a b : SignedMarks.Whole (2*h-1) u => OrbitRise a.val b.val) x y) :
      Relation.ReflTransGen UpFlip x.val y.val := by
    induction z with
    | refl => exact .refl
    | tail _ step ih => exact ih.trans (orbit_to_path step)
  have left := lift (range_path walk (show 0 ≤ j by omega) (show j ≤ m by exact Nat.min_le_right ..))
  have right := lift (range_path walk (show j ≤ m by exact Nat.min_le_right ..) le_rfl)
  exact ⟨⟨(p j).val,fun c => common_chord_directed left right c.property.1 c.property.2⟩,(p j).property⟩
theorem windowFace_val {h u} {p : ℕ→SignedMarks.Whole (2*h-1) u} {m}
    (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val) {i} (im : i ≤ m) :
    (windowFace walk i).val.val=(p i).val := by
  change (p (min i m)).val=(p i).val; rw [min_eq_left im]
theorem active_window {h u} (hh : 0 < h) (arc : OppositeArcs h u) {m} (hm : 0 < m)
    {p : ℕ→SignedMarks.Whole (2*h-1) u} (walk : ∀ i < m, OrbitRise (p i).val (p (i+1)).val)
    (lin : (p 0,p m)∈linearIntervalPairs SignedMarks.ambient) :
    let S := commonSymmetry (p 0) (p m)
    letI := S.factorPO arc
    let E := S.orbitEquiv hh arc
    ∃ r, (E (windowFace walk 0) r,E (windowFace walk m) r)∈linearIntervalPairs (S.factorOrder arc r) ∧
      ∀ i < m, E (windowFace walk i) r ⋖ E (windowFace walk (i+1)) r := by
  let S := commonSymmetry (p 0) (p m)
  apply S.window_coordinate hh arc hm (windowFace walk)
  · intro i hi; rw [windowFace_val walk (by omega : i ≤ m),windowFace_val walk (by omega : i+1 ≤ m)]; exact walk i hi
  · have l : SignedMarks.wholeOfFace (windowFace walk 0)=p 0 := Subtype.ext (windowFace_val walk (by omega))
    have r : SignedMarks.wholeOfFace (windowFace walk m)=p m := Subtype.ext (windowFace_val walk le_rfl)
    rwa [l,r]
end Polygon
end

section
namespace Local
open Polygon Reading
def trail {α : Type*} (F : ℕ→α) (lab : ℕ→ℕ) (a n : ℕ) :=
  (List.range' a n).map (fun i => (F (i+1),lab i))
theorem trail_walk {M u c} (F : ℕ→localModel M u c) (Q : ℕ→Quad M) {m}
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val) :
    ∀ a n, a+n ≤ m → Walk (F a) (trail F (fun i => (rule u c (Q i)).label) a n) (F (a+n)) := by
  intro a n; induction n generalizing a with
  | zero => intro _; exact .nil _
  | succ n ih =>
    intro h
    have endEq : a+(n+1)=(a+1)+n := by omega
    rw [endEq]
    simp only [trail,List.range'_succ,List.map_cons]
    exact .cons _ (ex a (by omega)) (ih _ (by omega))
theorem trail_common {α : Type*} (F : ℕ→α) (lab : ℕ→ℕ) (n k) :
    (∀ z∈trail F lab 0 n, z.2.testBit k=true) ↔ ∀ i < n, (lab i).testBit k=true := by
  constructor
  · intro h i hi; apply h (F (i+1),lab i)
    exact List.mem_map.mpr ⟨i,by simp [List.mem_range',hi],rfl⟩
  · intro h z hz; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    apply h i; simpa [List.mem_range'] using hi
private theorem at_least_four {M u c} {F : ℕ→localModel M u c} {Q : ℕ→Quad M}
    (e : ∀ i < 2, ExchangeAt c (Q i) (F i).val (F (i+1)).val) : 3 < M := by
  by_contra! small
  have eq : Q 0=Q 1 := by
    let x := Q 0; let y := Q 1
    have a := x.ai; have b := x.ij; have d := x.jc; have f := x.bound
    have g := y.ai; have j := y.ij; have l := y.jc; have z := y.bound
    have ext {q r : Quad M} (a : q.a=r.a) (i : q.i=r.i) (j : q.j=r.j) (c : q.c=r.c) : q=r := by
      cases q; cases r; dsimp at *; congr
    exact ext (q:=x) (r:=y) (by omega) (by omega) (by omega) (by omega)
  have first := e 0 (by decide)
  have second := e 1 (by decide)
  rw [←eq] at second
  have mem : old u (Q 0)∈orbit M c (old u (Q 0)) := by cases c <;> simp [orbit]
  exact ((first.1 _).mpr mem).2 ((second.1 _).mpr mem).1
theorem size_of_two_steps {M u c} {F : ℕ→localModel M u c} {Q : ℕ→Quad M} {m} (hm : 2 ≤ m)
    (e : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val) : 4 ≤ M :=
  at_least_four (fun i hi => e i (by omega))
theorem short_common {r c u} (a : Audit r c u) {m} (len : m=2 ∨ m=4)
    (F : ℕ→localModel (lastRank r c) u c) (Q : ℕ→Quad (lastRank r c))
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (ne : F 0≠F m) (sp : Spans (F 0).val (F m).val) (uniq : ∃! w, Walk (F 0) w (F m)) :
    ∃! p : ℕ, ∀ i < m, p∈pivots c (Q i) := by
  let L (i : ℕ) := (rule u c (Q i)).label
  let w := trail F L 0 m
  have h : Walk (F 0) w (F m) := by simpa using trail_walk F Q ex 0 m (by omega)
  obtain ⟨v,_,uv⟩ := uniq
  have l : w.length=m := by simp [w,trail]
  have only := small_unique_pivot a ne sp h (fun z hz => (uv _ hz).trans (uv _ h).symm) (l ▸ len)
  apply (existsUnique_congr (fun p => ?_)).mp only
  rw [trail_common]
  exact forall_congr' fun i => forall_congr' fun _ => rule_label (Q i) p
end Local
namespace Polygon.SignedMarks
open Local Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
noncomputable def factorView (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {m c} (fc : c=true ↔ S.sector arc r.val=r.val)
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    S.Factor arc r ≃ localModel m (CellCoordinates.normalizeArc m (u ∘ C.label)) c := by
  cases c with
  | false => exact (S.ordinaryFactorEquiv arc r (fun eq => Bool.noConfusion (fc.mpr eq)) C).trans ordinaryModel.symm
  | true => exact (S.centralFactorEquiv hh arc r (fc.mp rfl) C).trans centralModel.symm
theorem factorView_edges (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {m c} (fc : c=true ↔ S.sector arc r.val=r.val)
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) (A : S.Factor arc r) :
    (S.factorView hh arc r fc C A).val.edges=(C.restrict A.val).edges := by cases c <;> rfl
theorem factorView_path (S : SignedMarks D) (hh : 0 < h) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {m c} (fc : c=true ↔ S.sector arc r.val=r.val)
    (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ modelOrder (S.factorView hh arc r fc C A) (S.factorView hh arc r fc C B) := by
  cases c
  · exact S.ordinary_factor_path arc r (fun eq => Bool.noConfusion (fc.mpr eq)) C A B
  · exact S.central_factor_path hh arc r (fc.mp rfl) C A B
end Polygon.SignedMarks
end

namespace Local
open Polygon
theorem arbitrary_pivot_count (r : ℕ) (hr : 2≤r ∧ r≤4) (c : Bool) (u : ℕ→Bool)
    (hs : c=true → ∀ k, 0 < k → k < 2*r+1 → u (2*r+1-k)=!(u k)) (s : ℕ × ℕ × Bool) :
    let X := localModel (lastRank r c) u c
    Nat.card {p : X×X // UniqueWith s p}=(expected r c).count s := by
  obtain ⟨a⟩ := arbitrary_audit r hr c u hs
  exact geometric_count a s
end Local

namespace Polygon.Fork
open Local Reading Polygon.SignedMarks
abbrev Index {M u} (X A B : Whole M u) :=
  {i : Common X.val A.val // i.val∈B.val.edges}
def marks {M u} (X A B : Whole M u) : Marks (Index X A B) M u where
  chord i := i.val.val
  valid i := X.val.valid _ i.val.property.1
  compatible i j := X.val.compatible _ i.val.property.1 _ j.val.property.1
def symmetry {M u} (X A B : Whole M u) : SignedMarks (marks X A B) where
  conjugate i := ⟨⟨mirror M i.val.val,X.property _ _ i.val.property.1,A.property _ _ i.val.property.2⟩,
    B.property _ _ i.property⟩
  invol i := Subtype.ext (Subtype.ext (mirror_back (X.val.valid _ i.val.property.1)))
  chord_conj _ := rfl
def initial {M u} (X A B : Whole M u) : {T : (marks X A B).Face // Symmetric T.val} :=
  ⟨⟨X.val,fun i => i.val.property.1⟩,X.property⟩
def left {M u} (X A B : Whole M u) : {T : (marks X A B).Face // Symmetric T.val} :=
  ⟨⟨A.val,fun i => i.val.property.2⟩,A.property⟩
def right {M u} (X A B : Whole M u) : {T : (marks X A B).Face // Symmetric T.val} :=
  ⟨⟨B.val,fun i => i.property⟩,B.property⟩
noncomputable def missing {M u} (X A B : Whole M u) := (code X.val \ code A.val) ∪ (code X.val \ code B.val)
theorem missing_le_four {M u} (X A B : Whole M u) (anti : Anti M u)
    (ha : OrbitRise X.val A.val) (hb : OrbitRise X.val B.val) : (missing X A B).card≤4 :=
  Finset.card_union_le _ _ |>.trans (Nat.add_le_add (signed_loss anti ha) (signed_loss anti hb))
theorem images_missing {M u} (X A B : Whole M u) {s : Index X A B→Bool} {m}
    (C : CellCoordinates M (region M u (marks X A B).chord s) m) :
    InternalImages C (initial X A B).val ⊆ missing X A B := by
  intro e he
  obtain ⟨mem,_,nm⟩ := internalImages_nonmark C (initial X A B).val he
  have xe := (mem_code X.val e).mpr mem
  by_cases ae : e∈A.val.edges
  · apply Finset.mem_union_right
    apply Finset.mem_sdiff.mpr
    exact ⟨xe,fun be => nm ⟨⟨e,mem,ae⟩,(mem_code B.val _).mp be⟩ rfl⟩
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨xe,fun h => ae ((mem_code _ _).mp h)⟩)
theorem region_size {h u} (hh : 0<h) (arc : OppositeArcs h u) (X A B : Whole (2*h-1) u)
    (ha : OrbitRise X.val A.val) (hb : OrbitRise X.val B.val) (s : Index X A B→Bool) :
    let D := marks X A B
    let S := symmetry X A B
    let N := (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord s)).card
    N≤6 ∧ (S.sector arc s≠s → N≤5) := by
  classical
  let M := 2*h-1
  let D := marks X A B
  let S := symmetry X A B
  let N (s) := (CellCoordinates.vertices M (region M u D.chord s)).card
  change N s≤6 ∧ (S.sector arc s≠s → N s≤5)
  have cap := missing_le_four X A B (fun i l r => arc.opposite i l r) ha hb
  by_cases small : N s<3
  · omega
  let k := N s-3
  have eq : N s=(k+2)+1 := by dsimp [k]; omega
  let C : CellCoordinates M (region M u D.chord s) (k+2) := CellCoordinates.ofVertices eq
  have le := (internalImages_card C (initial X A B).val).symm.le.trans
    (Finset.card_le_card (images_missing X A B C))
  have sep (ne : S.sector arc s≠s) : N s≤5 := by
    let t := S.sector arc s
    have eqt : N t=(k+2)+1 := (S.sector_card hh arc s).trans eq
    let C' : CellCoordinates M (region M u D.chord t) (k+2) := CellCoordinates.ofVertices eqt
    have both := two_cell_rank_bound C C' (initial X A B).val (Ne.symm ne)
      (images_missing X A B C) (images_missing X A B C')
    omega
  refine ⟨?_,sep⟩
  by_cases fix : S.sector arc s=s
  · obtain ⟨j,hj,jm⟩ := C.central_size hh (fun _ => S.fixed_stable hh arc fix)
    omega
  · exact (sep fix).trans (by decide)
end Polygon.Fork

namespace Local
open Polygon
def prefixes (g : Graph) : ℕ → ℕ → List (ℕ × List Step)
  | 0,i => [(i,[])]
  | n+1,i => (i,[]) :: (g i).flatMap fun s => (prefixes g n s.1).map fun t => (t.1,s::t.2)
theorem prefixes_complete {g : Graph} {i j p} (hp : Trace g i p j) {n} (hn : p.length≤n) :
    (j,p)∈prefixes g n i := by
  induction hp generalizing n with
  | nil => cases n <;> simp [prefixes]
  | @cons i j s p h tail ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      apply List.mem_cons_of_mem
      exact List.mem_flatMap.mpr ⟨s,h,List.mem_map.mpr ⟨(j,p),ih (by simpa using hn),rfl⟩⟩
theorem trace_bound {N g} (ord : Ordered g N) {i j p} (hp : Trace g i p j) (hi : i<N) :
    i+p.length≤N := by
  induction hp with
  | nil => simp; omega
  | @cons i j s p e t ih =>
    have ⟨lo,lt⟩ := (ord i hi).2 s e
    have tail := ih lt
    simp only [List.length_cons]; omega
def AllAnchors (rows : List (List Step)) : Prop :=
  let N := rows.length
  let g := (rows.getD · [])
  ∀ i∈List.range N, ∀ t∈prefixes g N i, pathPivots t.2≠0 →
    (column g t.1 N 0).getD i .zero=.single t.2
instance {rows} : Decidable (AllAnchors rows) := by unfold AllAnchors; infer_instance
structure Small (M : ℕ) (u : ℕ→Bool) (c : Bool) where
  vertices : List ℕ
  rows : List (List Step)
  complete : Complete vertices (atoms M u c) M
  cert : Certified vertices rows (rules M u c)
  ordered : OrderedTable rows
  anchors : AllAnchors rows
def Small.congr {M u v c} (S : Small M u c) (eq : SameInterior M u v) : Small M v c :=
  ⟨S.vertices,S.rows,atoms_congr eq ▸ S.complete,rules_congr eq ▸ S.cert,S.ordered,S.anchors⟩
theorem Small.unique {M u c} (S : Small M u c) {X Y : localModel M u c} {w}
    (walk : Walk X w Y) (anchor : pathPivots (enc S.complete w)≠0) :
    ∀ z, Walk X z Y → z=w := by
  let E := modelsEquiv S.complete
  let N := S.vertices.length
  let g : Graph := (S.rows.getD · [])
  have ord : Ordered g N := by change Ordered (S.rows.getD · []) S.vertices.length; rw [←S.cert.1]; exact orderedTable_correct S.ordered
  have tr := trace_of_walk S.complete S.cert walk
  have bound := trace_bound ord tr (E X).isLt
  have mem := prefixes_complete tr (n:=N) (by omega)
  have checked := S.anchors
  dsimp only [AllAnchors] at checked
  rw [S.cert.1] at checked
  have single := checked _ (List.mem_range.mpr (E X).isLt) ((E Y).val,enc S.complete w) mem anchor
  exact ((single_walk_iff _ S.cert S.ordered _ _ _).mp single).2
theorem exchange_from_single_quad {M u c} {T U V : Triangulation M u} {q : Quad M}
    (a : ExchangeAt c q T U) (b : ExchangeAt c q T V) : U=V := by
  apply code_injective
  ext e
  simp only [mem_code]
  by_cases he : e∈T.edges
  · have hu := a.1 e; have hv := b.1 e
    exact not_iff_not.mp (by simpa [he] using hu.trans hv.symm)
  · simpa [he] using (a.2 e).trans (b.2 e).symm
theorem small_no_fork {M u c} (bound : M≤3) {X A B : Triangulation M u} {q t : Quad M}
    (a : ExchangeAt c q X A) (b : ExchangeAt c t X B) : A=B := by
  obtain ⟨a₀,i,j,k,ai,ij,jk,km⟩ := q
  obtain ⟨b₀,x,y,z,bx,xy,yz,zm⟩ := t
  obtain rfl : b₀=a₀ := by omega
  obtain rfl : x=i := by omega
  obtain rfl : y=j := by omega
  obtain rfl : z=k := by omega
  exact exchange_from_single_quad a b
end Local

namespace Local
open Polygon
private theorem smallA (d : Fin 8) :
    Nonempty (Small 4 (decoration 2 false d.val) false) := by
  let a := compactTableA2 d
  refine ⟨⟨a.V, a.rows, a.full, a.graph, a.ord, ?_⟩⟩
  fin_cases d <;> decide +kernel

private theorem smallB (d : Fin 4) :
    Nonempty (Small 5 (decoration 2 true d.val) true) := by
  let a := compactTableB2 d
  refine ⟨⟨a.V, a.rows, a.full, a.graph, a.ord, ?_⟩⟩
  fin_cases d <;> decide +kernel

private def rkBits (k : ℕ) (u : ℕ→Bool) : Fin (2^k) :=
  ⟨bits ((List.range k).filter fun j => u (j+1)) % 2^k,Nat.mod_lt _ (by positivity)⟩
private theorem rkBits_at {k} (u : ℕ→Bool) {j} (hj : j<k) : (rkBits k u).val.testBit j=u (j+1) := by
  apply Bool.eq_iff_iff.mpr
  simp [rkBits,Nat.testBit_mod_two_pow,hj]
theorem rank_two_small (c : Bool) (u : ℕ→Bool)
    (hs : c=true → ∀ k, 0<k → k<5 → u (5-k)=!(u k)) : Nonempty (Small (lastRank 2 c) u c) := by
  let r := 2
  cases c
  · let d := rkBits (r+1) u
    refine ⟨(smallA d).some.congr ?_⟩
    intro k lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    change (2*d.val).testBit (j+1)=u (j+1)
    have jr : j<r+1 := by change j+1<r+2 at hi; omega
    rw [show 2*d.val=2^1*d.val by simp]
    rw [Nat.testBit_two_pow_mul]
    simpa using rkBits_at u jr
  · let d := rkBits r u
    refine ⟨(smallB d).some.congr ?_⟩
    intro k lo hi
    change k<2*r+1 at hi
    apply Bool.eq_iff_iff.mpr
    simp only [decoration,if_true,bits_test,List.mem_map,List.mem_range]
    have toggle (j) (hj : j<r) : d.val.testBit j=u (j+1) := rkBits_at u hj
    constructor
    · rintro ⟨j,hj,eq⟩
      rw [toggle j hj] at eq
      split at eq
      · rename_i flag; exact eq ▸ flag
      · rename_i flag
        have anti := hs rfl (j+1) (by omega) (by omega)
        rw [show 5-(j+1)=k by omega] at anti
        simp [anti,Bool.eq_false_iff.mpr flag]
    · intro up
      by_cases small : k≤r
      · refine ⟨k-1,by omega,?_⟩
        rw [toggle _ (by omega),show k-1+1=k by omega,up,if_pos rfl]
      · let j := 2*r-k
        have jr : j<r := by dsimp [j]; omega
        refine ⟨j,jr,?_⟩
        have eq : j+1=2*r+1-k := by dsimp [j]; omega
        rw [toggle j jr,eq,show 2*r+1=5 by rfl,hs rfl k lo hi,up]; simp [j]; omega
end Local

namespace Polygon.SignedMarks
open Reading Local
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
theorem factor_finite (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) :
    Finite (S.Factor arc r) := by
  classical
  let H := {e : Chord // e∈(chordList (2*h-1)).toFinset}
  letI : Fintype H := (chordList (2*h-1)).toFinset.fintypeCoeSort
  let f (A : S.Factor arc r) (e : H) := decide (e.val∈A.val.edges)
  apply Finite.of_injective f
  intro X Y eq
  apply Subtype.ext
  apply CellTri.ext
  ext e
  by_cases ve : Valid (2*h-1) e
  · have z := congrFun eq (⟨e,List.mem_toFinset.mpr ((mem_chordList _).mpr ve)⟩ : H)
    simpa [f] using z
  · exact iff_of_false (fun he => ve (X.val.valid _ he).1) (fun he => ve (Y.val.valid _ he).1)
theorem coordinates_of_change (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc)
    {A B : S.Factor arc r} (ne : A≠B) :
    ∃ m, (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card=m+1 := by
  classical
  let N := (CellCoordinates.vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card
  suffices N≠0 from ⟨N-1,by omega⟩
  intro empty
  have none (T : S.Factor arc r) (e) (mem : e∈T.val.edges) : False := by
    obtain ⟨ve,v₁,v₂⟩ := T.val.valid e mem
    have z := Finset.card_pos.mpr ⟨e.2,CellCoordinates.mem_vertices.mpr ⟨ve.2,v₂⟩⟩
    exact (Nat.ne_of_gt z) empty
  exact ne (Subtype.ext (CellTri.ext (by ext e; exact iff_of_false (none A e) (none B e))))
abbrev MedianOrbit (S : SignedMarks D) (arc : OppositeArcs h u) (r : S.Representatives arc) (k : ℕ) :=
  D.Median r.val k ∨ D.Median (S.sector arc r.val) k
theorem median_orbit_unique (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (base : D.Face)
    {r t : S.Representatives arc} {p} (a : S.MedianOrbit arc r p) (b : S.MedianOrbit arc t p) : r=t := by
  have pair {s v : S.Representatives arc} (e : s.val=S.sector arc v.val) : s=v := by
    have sr := s.property
    have vr := v.property
    unfold Primary at sr vr
    rw [e,S.sector_invol hh arc] at sr
    apply Subtype.ext
    rw [e]
    exact Function.Embedding.injective _ (le_antisymm sr vr)
  rcases a with a|a <;> rcases b with b|b
  · exact Subtype.ext (D.median_region_unique base a b)
  · exact pair (D.median_region_unique base a b)
  · exact (pair (D.median_region_unique base a b).symm).symm
  · have e := congrArg (S.sector arc) (D.median_region_unique base a b)
    exact Subtype.ext (by simpa only [S.sector_invol hh arc] using e)
abbrev Named {M u} (p : ℕ) (X Y : Whole M u) :=
  ∃ q : Quad M, ExchangeAt true q X.val Y.val ∧ p∈pivots true q
theorem anchored_coordinate (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (X Y : InFace D) {p} (step : Named p (wholeOfFace X) (wholeOfFace Y)) :
    letI := S.factorPO arc
    ∃ r : S.Representatives arc, S.MedianOrbit arc r p ∧
      S.orbitEquiv hh arc X r ⋖ S.orbitEquiv hh arc Y r ∧
      ∀ t, t≠r → S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t := by
  letI := S.factorPO arc
  obtain ⟨q,ex,piv⟩ := step
  have orbit := (exchange_rise hh arc X.property Y.property).mpr ⟨q,ex⟩
  obtain ⟨r,cov,fixed⟩ := S.cover_coordinate hh arc X Y orbit
  obtain ⟨m,card⟩ := S.coordinates_of_change arc r cov.ne
  let C := CellCoordinates.ofVertices card
  obtain ⟨_,_,_,_,med⟩ := S.coordinate_pivot hh arc r C X Y orbit ex piv cov
  exact ⟨r,med,cov,fixed⟩
theorem anchored_factor (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (f : ℕ→InFace D) {p m} (pos : 0 < m) (moves : ∀ i < m, Named p (wholeOfFace (f i)) (wholeOfFace (f (i+1)))) :
    letI := S.factorPO arc
    ∃ r, S.MedianOrbit arc r p ∧
      (∀ i < m, S.orbitEquiv hh arc (f i) r ⋖ S.orbitEquiv hh arc (f (i+1)) r) ∧
      ∀ t, t≠r → ∀ j ≤ m, S.orbitEquiv hh arc (f 0) t=S.orbitEquiv hh arc (f j) t := by
  letI := S.factorPO arc
  obtain ⟨r,med,_,_⟩ := S.anchored_coordinate hh arc _ _ (moves 0 pos)
  have same (i) (hi : i < m) := S.anchored_coordinate hh arc _ _ (moves i hi)
  refine ⟨r,med,?_,?_⟩
  · intro i hi
    obtain ⟨t,hm,cov,_⟩ := same i hi
    exact S.median_orbit_unique hh arc (f 0).val hm med ▸ cov
  · intro t ne j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨b,mb,_,fixed⟩ := same j (by omega)
      obtain rfl : b=r := S.median_orbit_unique hh arc (f 0).val mb med
      exact (ih (by omega)).trans (fixed t ne)
end Polygon.SignedMarks

section
namespace Local
open Polygon
theorem Walk.append {M u c} {X Y Z : localModel M u c} {v w} (a : Walk X v Y) (b : Walk Y w Z) :
    Walk X (v++w) Z := by
  induction a with
  | nil => exact b
  | cons q ex _ ih => exact .cons q ex (ih b)
theorem walk_of_anchored_steps {M u c} (k p : ℕ) (f : ℕ→localModel M u c)
    (st : ∀ i < k, ∃ q : Quad M, ExchangeAt c q (f i).val (f (i+1)).val ∧ p∈pivots c q) :
    ∃ w, Walk (f 0) w (f k) ∧ w.length=k ∧ ∀ e∈w,e.2.testBit p=true := by
  induction k generalizing f with
  | zero => exact ⟨[],.nil _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨w,walk,len,all⟩ := ih (fun i => f (i+1)) (fun i hi => st (i+1) (by omega))
    obtain ⟨q,ex,mem⟩ := st 0 (by omega)
    exact ⟨_,.cons q ex walk,by simp [len],fun e he => (List.mem_cons.mp he).elim
      (fun eq => eq ▸ (rule_label (u:=u) q p).mpr mem) (all e)⟩
theorem pivot_nonzero {M u c V} (cert : Complete V (atoms M u c) M) {w : List (localModel M u c × ℕ)} {p}
    (ne : w≠[]) (hi : ∀ e∈w,e.2.testBit p=true) : pathPivots (enc cert w)≠0 := by
  have test := (pathPivots_iff (p:=enc cert w) (by simpa [enc] using ne) p).mpr
    (by rintro _ h; obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h; exact hi s hs)
  intro z
  simp [z] at test
end Local
namespace Polygon.SignedMarks
open Local Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
noncomputable def projected (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (A : S.Factor arc r) : localModel m (u ∘ C.label) (S.centralFlag arc r) := by
  classical
  refine ⟨C.restrict A.val,?_⟩
  intro flag
  have eq : S.sector arc r.val=r.val := by simpa [centralFlag] using flag
  have sym := (C.symmetric_iff (fun _ => S.fixed_stable hh arc eq) A.val).mp (A.property eq)
  exact fun e he => sym e.1 e.2 he
theorem projected_inj (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    Function.Injective (S.projected hh arc r C) := by
  intro A B eq
  exact Subtype.ext ((C.equiv u).injective (congrArg Subtype.val eq))
theorem factor_walk (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    {X Y : S.Factor arc r} (le : S.factorOrder arc r X Y) :
    ∃ w, Walk (S.projected hh arc r C X) w (S.projected hh arc r C Y) := by
  classical
  letI := S.factorPO arc r
  letI := S.factor_finite arc r
  letI := Fintype.ofFinite (S.Factor arc r)
  letI := Fintype.toLocallyFiniteOrder (α:=S.Factor arc r)
  have path := le_iff_reflTransGen_covBy.mp (show X≤Y from le)
  clear le
  induction path with
  | refl => exact ⟨[],.nil _⟩
  | @tail Y Z _ edge ih =>
    obtain ⟨_,w⟩ := ih
    obtain ⟨q,ex⟩ := S.factor_cover_exchange hh arc r C _ _ edge
    exact ⟨_,w.append (.cons (U:=S.projected hh arc r C Z) q ex (.nil _))⟩
theorem projected_anchor (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (f : ℕ→InFace D) {p k} (st : ∀ i < k, Named p (wholeOfFace (f i)) (wholeOfFace (f (i+1))))
    (cv : letI := S.factorPO arc r
          ∀ i < k, S.orbitEquiv hh arc (f i) r ⋖ S.orbitEquiv hh arc (f (i+1)) r) :
    let z := fun i => S.projected hh arc r C (S.orbitEquiv hh arc (f i) r)
    ∃ v w, Walk (z 0) w (z k) ∧ w.length=k ∧ ∀ e∈w,e.2.testBit v=true := by
  classical
  letI := S.factorPO arc r
  let z := fun i => S.projected hh arc r C (S.orbitEquiv hh arc (f i) r)
  change ∃ v w, Walk (z 0) w (z k) ∧ w.length=k ∧ ∀ e∈w,e.2.testBit v=true
  have get (i) (hi : i < k) : ∃ q : Quad m, ExchangeAt (S.centralFlag arc r) q (z i).val (z (i+1)).val ∧
        (p=C.label q.i ∨ p=2*h-1-C.label q.j) ∧
        D.Median r.val (C.label q.i) ∧ D.Median r.val (C.label q.j) := by
    obtain ⟨b,ex,tag⟩ := st i hi
    have step := (exchange_rise hh arc (f i).property (f (i+1)).property).mpr ⟨b,ex⟩
    obtain ⟨q,loc,_,piv,_⟩ := S.coordinate_pivot hh arc r C (f i) (f (i+1)) step ex tag (cv _ hi)
    have mapped := localized_exchange C arc.opposite step loc
    obtain ⟨W,fl⟩ : ∃ W, Flip (C.mapQuad q) (f i).val.val W := by
      rcases exchange_named hh arc (f i).property (f (i+1)).property mapped with ⟨fl,_⟩|⟨W,fl,_⟩
      · exact ⟨_,fl⟩
      · exact ⟨_,fl⟩
    have fit : QuadIn (region (2*h-1) u D.chord r.val) (C.mapQuad q) :=
      ⟨(C.valid _ (q.ai.le.trans (q.ij.le.trans (q.jc.le.trans q.bound)))).2,
        (C.valid _ (q.ij.le.trans (q.jc.le.trans q.bound))).2,(C.valid _ (q.jc.le.trans q.bound)).2,
        (C.valid _ q.bound).2⟩
    exact ⟨q,loc,piv,D.flip_medians (f i).val fl fit⟩
  by_cases fix : S.sector arc r.val=r.val
  · refine ⟨C.index p,walk_of_anchored_steps k _ z ?_⟩
    intro i hi
    obtain ⟨q,ex,piv,_,_⟩ := get i hi
    refine ⟨q,ex,?_⟩
    simp only [centralFlag,decide_eq_true fix,pivots,if_true,Finset.mem_insert,Finset.mem_singleton]
    rcases piv with eq|eq
    · exact .inl (eq ▸ C.leftInv _ (q.ij.le.trans (q.jc.le.trans q.bound)))
    · have opp := C.opposite_label (fun _ => S.fixed_stable hh arc fix) (q.jc.le.trans q.bound)
      exact .inr ((eq.trans opp.symm) ▸ C.leftInv _ (Nat.sub_le ..))
  · by_cases med : D.Median r.val p
    · refine ⟨C.index p,walk_of_anchored_steps k _ z ?_⟩
      intro i hi
      obtain ⟨q,ex,piv,xm,ym⟩ := get i hi
      have eq := piv.resolve_right (fun e => fix (D.median_region_unique (f i).val
        (e ▸ S.mirror_median hh arc ym) med))
      exact ⟨q,ex,by simp [pivots,centralFlag,fix,eq,C.leftInv _ (q.ij.le.trans (q.jc.le.trans q.bound))]⟩
    · refine ⟨m+1+C.index (2*h-1-p),walk_of_anchored_steps k _ z ?_⟩
      intro i hi
      obtain ⟨q,ex,piv,xm,_⟩ := get i hi
      have eq := piv.resolve_left (fun e => med (e ▸ xm))
      have jb := q.jc.le.trans q.bound
      have bound := (C.valid _ jb).1
      have jval : 2*h-1-p=C.label q.j := by omega
      exact ⟨q,ex,by simp [pivots,centralFlag,fix,jval,C.leftInv _ jb]⟩
end Polygon.SignedMarks
end

namespace Local
open Polygon Reading
theorem glue_windows {α : Type*} (P : ℕ→α→Prop) {n : ℕ} (hn : 4≤n)
    (short : ∀ a b, a+b≤n → (b=2 ∨ b=4) → ∃! p, ∀ i < b, P (a+i) p) :
    ∃! p, ∀ i < n, P i p := by
  have grow (k) (hk : 4≤k) (kn : k≤n) : ∃! p, ∀ i < k, P i p := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases first : k+1=4
      · simpa [first] using short 0 4 (by omega) (Or.inr rfl)
      obtain ⟨p,hp,up⟩ := ih (by omega) (by omega)
      let a := k-3
      have lim : a+4=k+1 := by dsimp [a]; omega
      obtain ⟨q,hq,_⟩ := short a 4 (by omega) (Or.inr rfl)
      obtain ⟨v,_,uv⟩ := short a 2 (by omega) (Or.inl rfl)
      have pv := uv p (fun i hi => hp (a+i) (by omega))
      have qv := uv q (fun i hi => hq i (by omega))
      have qp : q=p := qv.trans pv.symm
      refine ⟨p,?_,fun z hz => up z (fun i hi => hz i (by omega))⟩
      intro i hi
      by_cases ik : i<k
      · exact hp i ik
      · have z := hq 3 (by decide)
        rw [qp,show a+3=i by omega] at z
        exact z
  exact grow n hn le_rfl
theorem unique_subwalk {M u c} {X A B Y : localModel M u c} {before sub after_}
    (wp : Walk X before A) (mid : Walk A sub B) (ws : Walk B after_ Y)
    (uq : ∃! w, Walk X w Y) : ∃! w, Walk A w B := by
  obtain ⟨w,_,only⟩ := uq
  refine ⟨sub,mid,fun z wz => ?_⟩
  have eq := (only _ ((wp.append wz).append ws)).trans (only _ ((wp.append mid).append ws)).symm
  exact List.append_cancel_left (List.append_cancel_right eq)
abbrev ShortWindow (M : ℕ) (u : ℕ→Bool) (c : Bool) : Prop :=
  ∀ {b : ℕ}, b=2 ∨ b=4 → ∀ F : ℕ→localModel M u c, ∀ Q : ℕ→Quad M,
    (∀ i < b, ExchangeAt c (Q i) (F i).val (F (i+1)).val) → (∃! w,Walk (F 0) w (F b)) →
      ∃! p, ∀ i < b, p∈pivots c (Q i)
theorem long_unique_pivot {M u c m} (short : ShortWindow M u c) (len : 4 ≤ m)
    (F : ℕ→localModel M u c) (Q : ℕ→Quad M) (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (uniq : ∃! w, Walk (F 0) w (F m)) : ∃! p,∀ i < m,p∈pivots c (Q i) := by
  apply glue_windows _ len
  intro a b ab size
  let segF := fun i => F (a+i)
  let segQ := fun i => Q (a+i)
  have step (i) (hi : i < b) : ExchangeAt c (segQ i) (segF i).val (segF (i+1)).val :=
    ex (a+i) (by omega)
  have first := trail_walk F Q ex 0 a (by omega)
  have sec := trail_walk F Q ex a b ab
  have last := trail_walk F Q ex (a+b) (m-(a+b)) (by omega)
  rw [show a+b+(m-(a+b))=m by omega] at last
  simp only [Nat.zero_add] at first
  exact short size segF segQ step (unique_subwalk first sec last uniq)
theorem spanning_loss {M u} (T U : Triangulation M u) (sp : Spans T U) : code T \ code U=code T \ rim M u := by
  ext e
  simp only [Finset.mem_sdiff,mem_code,mem_rim]
  apply and_congr_right
  intro te
  apply not_congr
  exact ⟨sp e te,fun b => U.maximal e b.1 (fun f hf => b.2 _ (U.valid _ hf))⟩
theorem spanning_rank_bound {r c u m} (F : ℕ→localModel (lastRank r c) u c) (Q : ℕ→Quad (lastRank r c))
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val) (sp : Spans (F 0).val (F m).val) : r ≤ m := by
  have loss (i) (hi : i < m) := ((exchange_iff_code c (Q i) (F i).val (F (i+1)).val).mp (ex i hi)).1
  cases c
  · have h := path_loss (fun X => code X.val) F m 1 (fun i hi => by rw [loss i hi]; simp [orbit])
    rw [spanning_loss _ _ sp,one_mul] at h
    exact (internal_card r u (F 0).val).symm.le.trans h
  · by_cases z : r=0
    · omega
    have h := path_loss (fun X => code X.val) F m 2 (fun i hi => by rw [loss i hi]; exact Finset.card_le_two)
    rw [spanning_loss _ _ sp] at h
    have card {n v} (T : Triangulation n v) (hn : 2≤n) : (code T \ rim n v).card=n-2 := by
      generalize eq : n-2=k
      have nk : n=k+2 := by omega
      subst n
      exact internal_card k v T
    have M : lastRank r true=2*r+1 := rfl
    rw [card _ (by rw [M]; omega),M] at h
    omega
theorem endpoint_ne {M u c m} (pos : 0 < m) (F : ℕ→localModel M u c) (Q : ℕ→Quad M)
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (uniq : ∃! w, Walk (F 0) w (F m)) : F 0≠F m := by
  intro eq
  obtain ⟨w,_,only⟩ := uniq
  have p := trail_walk F Q ex 0 m (by omega)
  simp only [Nat.zero_add] at p
  have nilp : Walk (F 0) [] (F m) := eq ▸ Walk.nil _
  have z := congrArg List.length ((only _ p).trans (only _ nilp).symm)
  simp [trail] at z
  omega
theorem spanning_pivot_or_B2 {r c u m} (short : ShortWindow (lastRank r c) u c)
    (sym : c=true → ∀ j, 0 < j → j < 2*r+1 → u (2*r+1-j)=!(u j))
    (F : ℕ→localModel (lastRank r c) u c) (Q : ℕ→Quad (lastRank r c))
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val) (sp : Spans (F 0).val (F m).val)
    (uq : ∃! w,Walk (F 0) w (F m)) :
    (∃ p,∀ i < m,p∈pivots c (Q i)) ∨
      (c=true ∧ r=2 ∧ m=3 ∧ ¬∃ p,∀ i < m,p∈pivots c (Q i)) := by
  classical
  by_cases anchored : ∃ p,∀ i < m,p∈pivots c (Q i)
  · exact .inl anchored
  by_cases long : 4 ≤ m
  · exact False.elim (anchored (long_unique_pivot short long F Q ex uq).exists)
  by_cases two : m=2
  · exact False.elim (anchored (short (Or.inl two) F Q ex uq).exists)
  have three : m=3 := by
    by_contra no
    apply anchored
    refine ⟨(Q 0).i,fun i hi => ?_⟩
    obtain rfl : i=0 := by omega
    simp [pivots]
  subst m
  have rank := spanning_rank_bound F Q ex sp
  have size := size_of_two_steps (by decide : 2≤3) ex
  have lower : 2≤r := by cases c <;> simp [lastRank] at size <;> omega
  obtain ⟨a⟩ := arbitrary_audit r ⟨lower,by omega⟩ c u sym
  let L (i) := (rule u c (Q i)).label
  let w := trail F L 0 3
  have walk : Walk (F 0) w (F 3) := trail_walk F Q ex 0 3 (by decide)
  obtain ⟨_,_,only⟩ := uq
  have stats := small_statistics a (endpoint_ne (by decide : 0<3) F Q ex ⟨w,walk,fun z hz => (only _ hz).trans (only _ walk).symm⟩)
    sp walk (fun z hz => (only _ hz).trans (only _ walk).symm)
  let p := w.map (fun z => (0,z.2))
  have plen : p.length=3 := by simp [p,w,trail]
  have noBit (i : ℕ) : (pathPivots p).testBit i≠true := by
    intro bit
    apply anchored
    refine ⟨i,?_⟩
    have all := (pathPivots_iff (p:=p) (by intro z; rw [z] at plen; contradiction) i).mp bit
    have on : ∀ z∈w,z.2.testBit i=true := fun z hz => all _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    have indexed := (trail_common F L 3 i).mp on
    exact fun j hj => (rule_label (u:=u) (Q j) i).mp (indexed j hj)
  have zero : pathPivots p=0 := Nat.eq_of_testBit_eq (fun i => (Bool.eq_false_iff.mpr (noBit i)).trans (Nat.zero_testBit i).symm)
  change (p.length,pivotSize (pathPivots p),decide (changes p))∈expected r c at stats
  rw [plen,zero] at stats
  have onlyB : c=true ∧ r=2 := by
    cases c <;> by_cases z : r=2 <;> simp [expected,pivotSize,z] at stats ⊢ <;> grind
  exact .inr ⟨onlyB.1,onlyB.2,rfl,anchored⟩
end Local

namespace Polygon
open Reading Local
theorem image_unique {ι α β : Type*} [Nonempty ι] [DecidableEq β] (A : ι→Finset α)
    (f : α→β) (valid : α→Prop) (good : ∀ i x, x∈A i → valid x)
    (inj : ∀ x, valid x → ∀ y, valid y → f x=f y → x=y) :
    (∃! b, ∀ i, b∈(A i).image f) ↔ ∃! a, ∀ i, a∈A i := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have forward (a) (all : ∀ i, a∈A i) : ∀ i, f a∈(A i).image f := fun i => Finset.mem_image_of_mem _ (all i)
  have pull (b) (all : ∀ i, b∈(A i).image f) : ∃ a, (∀ i, a∈A i) ∧ f a=b := by
    obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp (all i₀)
    refine ⟨a,fun i => ?_,eq⟩
    obtain ⟨c,hc,u⟩ := Finset.mem_image.mp (all i)
    exact (inj c (good _ _ hc) a (good _ _ ha) (u.trans eq.symm)) ▸ hc
  constructor
  · rintro ⟨b,hb,only⟩
    obtain ⟨a,ha,eq⟩ := pull b hb
    exact ⟨a,ha,fun a' h' => inj a' (good _ _ (h' i₀)) a (good _ _ (ha i₀)) ((only _ (forward _ h')).trans eq.symm)⟩
  · rintro ⟨a,ha,only⟩
    refine ⟨f a,forward _ ha,?_⟩
    intro b hb; obtain ⟨a',h',eq⟩ := pull b hb
    exact eq.symm.trans (congrArg f (only _ h'))
theorem paired_pivot_unique {ι : Type*} {τ : Type} {h u m} [Nonempty τ] {D : Marks ι (2*h-1) u}
    (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (base : D.Face)
    {s} (free : s≠S.sector arc s) (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord s) m)
    (Q : τ→Quad m) (support : ∀ i, D.Median s (C.label (Q i).i) ∧ D.Median s (C.label (Q i).j)) :
    (∃! p, ∀ i, p∈pivots true (C.mapQuad (Q i))) ↔ ∃! p, ∀ i, p∈pivots false (Q i) := by
  let A (i) := tagged (Q i)
  let valid (p : Bool×ℕ) := p.2 ≤ m ∧ D.Median s (C.label p.2)
  let f (p : Bool×ℕ) := SignedMarks.foldPivot (2*h-1) (p.1,C.label p.2)
  have good (i) (p) (hp : p∈A i) : valid p := by
    simp only [A,tagged,Finset.mem_insert,Finset.mem_singleton] at hp
    obtain rfl|rfl := hp
    · exact ⟨(Q i).ij.le.trans ((Q i).jc.le.trans (Q i).bound),(support i).1⟩
    · exact ⟨(Q i).jc.le.trans (Q i).bound,(support i).2⟩
  have left (i) : pivots true (C.mapQuad (Q i))=(A i).image f := by
    simp [pivots,A,tagged,f,SignedMarks.foldPivot,CellCoordinates.mapQuad]
  have right (i) : pivots false (Q i)=(A i).image (ordinaryTag m) := by simp [pivots,A,tagged,ordinaryTag]
  simp_rw [left,right]
  refine (image_unique A f valid good ?_).trans (image_unique A (ordinaryTag m) valid good ?_).symm
  · intro p hp b hb eq
    have he := S.fold_inj hh arc base free hp.2 hb.2 eq
    have k := congrArg C.index (Prod.mk.inj he).2
    rw [C.leftInv _ hp.1,C.leftInv _ hb.1] at k
    exact Prod.ext (Prod.mk.inj he).1 k
  · rintro ⟨pt,x⟩ hx ⟨bt,y⟩ hy eq
    have xx : x ≤ m := hx.1; have yy : y ≤ m := hy.1
    cases pt <;> cases bt <;> simp [ordinaryTag] at eq ⊢ <;> omega
theorem central_pivot_unique {ι : Type*} {τ : Type} {h u m} [Nonempty τ] {D : Marks ι (2*h-1) u}
    (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    {s} (fix : S.sector arc s=s) (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord s) m)
    (Q : τ→Quad m) :
    (∃! p, ∀ i, p∈pivots true (C.mapQuad (Q i))) ↔ ∃! p, ∀ i, p∈pivots true (Q i) := by
  have stable := fun x hx => S.fixed_stable hh arc fix (x:=x) hx
  have labels (i) : pivots true (C.mapQuad (Q i))=(pivots true (Q i)).image C.label := by
    have eq := C.opposite_label stable ((Q i).jc.le.trans (Q i).bound)
    simp [pivots,CellCoordinates.mapQuad,eq]
  simp_rw [labels]
  apply image_unique _ _ (fun x => x ≤ m)
  · intro i x hx
    simp [pivots] at hx; rcases hx with rfl|rfl
    · exact (Q i).ij.le.trans ((Q i).jc.le.trans (Q i).bound)
    · exact Nat.sub_le ..
  · intro a ha b hb eq
    exact (C.leftInv a ha).symm.trans ((congrArg C.index eq).trans (C.leftInv b hb))
end Polygon

namespace Local
open Reading Polygon
theorem arc_spans {M u v} (a : ArcChange M u v) (T U : Triangulation M u) :
    Spans T U → Spans (a.move T) (a.move U) := by
  intro sp e he fe
  obtain ⟨ve,b⟩ := sp e he fe
  exact ⟨ve,fun d vd => ((a.cross_iff ve vd).not).mp (b d vd)⟩
theorem check_short {M k c u m} (size : M=lastRank k c) (rank : 2≤k ∧ k≤4)
    (anti : c=true → OppositeArcs (k+1) u) (len : m=2 ∨ m=4)
    (F : ℕ→localModel M u c) (Q : ℕ→Quad M)
    (ex : ∀ i < m, ExchangeAt c (Q i) (F i).val (F (i+1)).val)
    (ne : F 0≠F m) (sp : Spans (F 0).val (F m).val)
    (lin : (F 0,F m)∈linearIntervalPairs modelOrder) : ∃! p, ∀ i < m, p∈pivots c (Q i) := by
  subst M
  have opposite : 2*(k+1)-1=2*k+1 := by omega
  have ⟨audit⟩ := arbitrary_audit k rank c u (fun flag => by simpa only [←opposite] using (anti flag).opposite)
  letI := Finite.of_injective (modelsEquiv audit.full) (modelsEquiv audit.full).injective
  apply short_common audit len F Q ex ne sp
  cases c with
  | false => exact (ordinary_walk_iff _ _).mp lin
  | true =>
    have wk {k' : ℕ} (eq : k'=2*(k+1)-1) [Finite (localModel k' u true)] (X Y : localModel k' u true) :
        (X,Y)∈linearIntervalPairs modelOrder → ∃! w, Walk X w Y := by
      subst k'
      exact (central_walk_iff (by omega) (anti rfl) X Y).mp
    exact wk (by simpa [lastRank] using opposite.symm) _ _ lin
theorem fin_unique {m} (P : ℕ→ℕ→Prop) :
    (∃! p, ∀ i : Fin m, P p i) ↔ ∃! p, ∀ i < m, P p i := by
  exact existsUnique_congr (fun p => ⟨fun a i hi => a ⟨i,hi⟩,fun a i => a i i.isLt⟩)
end Local

namespace Polygon
open Reading Local
private theorem quadr_op {M} (q : Quad M) : pivots true q.opposite=pivots true q := by
  ext p
  have a := q.ij; have b := q.jc; have d := q.bound
  simp [pivots,Quad.opposite,show M-(M-q.i)=q.i by omega,or_comm]
theorem signed_window {h u m} (hh : 0<h) (arc : OppositeArcs h u) (len : m=2 ∨ m=4)
    (p : ℕ→SignedMarks.Whole (2*h-1) u) (b : ℕ→Quad (2*h-1))
    (ex : ∀ i < m, ExchangeAt true (b i) (p i).val (p (i+1)).val)
    (lin : (p 0,p m)∈linearIntervalPairs SignedMarks.ambient) : ∃! v, ∀ i < m, v∈pivots true (b i) := by
  classical
  have pos : 0 < m := by omega
  have two : 2 ≤ m := by omega
  let D := commonMarks (p 0).val (p m).val
  let S := commonSymmetry (p 0) (p m)
  letI := S.factorPO arc
  have walk i (hi : i < m) := (exchange_rise hh arc (p i).property (p (i+1)).property).mpr ⟨b i,ex i hi⟩
  let w := windowFace walk
  let E := S.orbitEquiv hh arc
  obtain ⟨r,line,steps⟩ := active_window hh arc pos walk lin
  let f i := E (w i) r
  change (f 0,f m)∈linearIntervalPairs (S.factorOrder arc r) at line
  change ∀ i < m, f i ⋖ f (i+1) at steps
  obtain ⟨M,card⟩ := S.coordinates_of_change arc r (steps 0 pos).ne
  let C := CellCoordinates.ofVertices (m:=M) card
  let c := S.centralFlag arc r
  have fc : c=true ↔ S.sector arc r.val=r.val := by simp [c,SignedMarks.centralFlag]
  let v := CellCoordinates.normalizeArc M (u ∘ C.label)
  let F (i) : localModel M v c := S.factorView hh arc r fc C (f i)
  let V := CellCoordinates.normalize_change M (u ∘ C.label)
  have val (i) : (F i).val=V.move (C.restrict (f i).val) :=
    mono_tri_eq (le_of_eq (S.factorView_edges hh arc r fc C (f i)))
  have loc (i : ℕ) (hi : i < m) := S.factor_cover_exchange hh arc r C (f i) (f (i+1)) (steps i hi)
  let Q (i : ℕ) := if hi : i < m then (loc i hi).choose else (loc 0 pos).choose
  have spec (i : ℕ) (hi : i < m) : ExchangeAt c (Q i) (C.restrict (f i).val) (C.restrict (f (i+1)).val) := by
    simpa [Q,hi] using (loc i hi).choose_spec
  have ex' (i : ℕ) (hi : i < m) : ExchangeAt c (Q i) (F i).val (F (i+1)).val := by
    rw [val,val]; exact (V.named_iff _ _).mpr (spec i hi)
  have big := size_of_two_steps two ex'
  have first : w 0=commonSignedLeft (p 0) (p m) := Subtype.ext (Subtype.ext (windowFace_val walk (by omega)))
  have last : w m=commonSignedRight (p 0) (p m) := Subtype.ext (Subtype.ext (windowFace_val walk le_rfl))
  have sp : Spans (F 0).val (F m).val := by
    rw [val,val]; apply arc_spans V
    dsimp only [f]; rw [first,last]; exact common_spanning _ _ _ C
  have l' : (F 0,F m)∈linearIntervalPairs modelOrder :=
    (linear_interval_equiv _ (S.factorView_path hh arc r fc C) _ _).mp line
  have ne : F 0≠F m := by
    intro eq
    have eq' := (S.factorView hh arc r fc C).injective eq
    have rest := range_path (R:=fun x y : S.Factor arc r => x≤y) (fun i hi => (steps i hi).le) (i:=1) (j:=m) (by omega) le_rfl
    have accum {a b : S.Factor arc r} (z : Relation.ReflTransGen (·≤·) a b) : a≤b := by
      induction z with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans e
    have rev : f 1≤f m := accum rest
    exact (steps 0 pos).lt.not_ge (eq' ▸ rev)
  have avail : ∃ k, M=lastRank k c ∧ (2≤k ∧ k≤4) ∧ (c=true → OppositeArcs (k+1) v) := by
    by_cases fixed : S.sector arc r.val=r.val
    · have flag := fc.mpr fixed
      obtain ⟨z,zp,size⟩ := C.central_size hh (fun _ => S.fixed_stable hh arc fixed)
      let k := z-1
      have ks : M=2*k+1 := by dsimp [k]; omega
      have kz : k+1=z := by dsimp [k]; omega
      have lo : 2≤k := by omega
      have hi := central_window_rank arc walk (by omega : 0<k) (ks ▸ C)
      refine ⟨k,by simp [flag,lastRank,ks],⟨lo,by omega⟩,fun _ => ?_⟩
      rw [kz]
      exact (show ∀ (m') (C' : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m'),
          m'=2*z-1 → OppositeArcs z (CellCoordinates.normalizeArc m' (u ∘ C'.label)) from
        fun m' C' e => by subst m'; exact C'.induced_arcs arc (fun _ => S.fixed_stable hh arc fixed)) M C size
    · have flag : c=false := Bool.eq_false_iff.mpr (fun e => fixed (fc.mp e))
      let k := M-2
      have ks : M=k+2 := by dsimp [k]; omega
      have hi := paired_window_rank hh arc walk fixed (ks ▸ C) (by omega)
      exact ⟨k,by simp [lastRank,flag,ks],⟨by dsimp [k]; omega,by omega⟩,by simp [flag]⟩
  obtain ⟨k,size,ranks,anti⟩ := avail
  have localOnly := (fin_unique _).mpr (check_short size ranks anti len F Q ex' ne sp l')
  letI : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  have ambient (i : Fin m) : OrbitRise (w i).val.val (w (i+1 : ℕ)).val.val := by
    rw [windowFace_val walk i.isLt.le,windowFace_val walk (by omega : (i:ℕ)+1 ≤ m)]
    exact walk i i.isLt
  have eqp (i : Fin m) : pivots true (b i)=pivots true (C.mapQuad (Q i)) := by
    have exw : ExchangeAt true (b i) (w i).val.val (w ((i:ℕ)+1)).val.val := by
      rw [windowFace_val walk i.isLt.le,windowFace_val walk (by omega : (i:ℕ)+1 ≤ m)]; exact ex i i.isLt
    rcases localized_quad C hh arc (ambient i) exw (spec i i.isLt) with e|e
    · rw [e]
    · rw [e,quadr_op]
  apply (fin_unique _).mp
  change ∃! p, ∀ i : Fin m, p∈pivots true (b i)
  simp_rw [eqp]
  by_cases fixed : S.sector arc r.val=r.val
  · apply (central_pivot_unique S hh arc fixed C (fun i : Fin m => Q i)).mpr
    simpa only [fc.mpr fixed] using localOnly
  · have flag : c=false := Bool.eq_false_iff.mpr (fun e => fixed (fc.mp e))
    apply (paired_pivot_unique S hh arc (w 0).val (Ne.symm fixed) C (fun i : Fin m => Q i) ?_).mpr
    · simpa only [flag] using localOnly
    · intro i
      let q := Q i
      have mapped := localized_exchange C arc.opposite (ambient i) (spec i i.isLt)
      obtain ⟨W,flip⟩ : ∃ W, Flip (C.mapQuad q) (w i).val.val W := by
        rcases exchange_named hh arc (w i).property (w ((i:ℕ)+1)).property mapped with ⟨fl,_⟩|⟨W,fl,_⟩
        · exact ⟨_,fl⟩
        · exact ⟨_,fl⟩
      exact D.flip_medians (w i).val flip ⟨(C.valid _ (q.ai.le.trans (q.ij.le.trans (q.jc.le.trans q.bound)))).2,
        (C.valid _ (q.ij.le.trans (q.jc.le.trans q.bound))).2,(C.valid _ (q.jc.le.trans q.bound)).2,(C.valid _ q.bound).2⟩
end Polygon

namespace Polygon
open Local Reading
theorem ordinary_window {M u m} (len : m=2 ∨ m=4) (p : ℕ→Triangulation M u) (b : ℕ→Quad M)
    (ex : ∀ i < m, ExchangeAt false (b i) (p i) (p (i+1)))
    (lin : (p 0,p m)∈linearIntervalPairs (Relation.ReflTransGen UpFlip)) : ∃! v, ∀ i < m, v∈pivots false (b i) := by
  classical
  have pos : 0 < m := by omega
  have walk i (hi : i < m) := (ordinary_iff _ _).mpr ⟨b i,ex i hi⟩
  let D := commonMarks (p 0) (p m)
  let w (i : ℕ) : D.Face := ⟨p (min i m),fun j => common_chord_directed
    (range_path walk (show 0 ≤ min i m by omega) (Nat.min_le_right ..))
    (range_path walk (Nat.min_le_right ..) le_rfl) j.property.1 j.property.2⟩
  have val i (hi : i ≤ m) : (w i).val=p i := congrArg p (min_eq_left hi)
  have first : w 0=commonLeft (p 0) (p m) := Subtype.ext (val _ (by omega))
  have last : w m=commonRight (p 0) (p m) := Subtype.ext (val _ le_rfl)
  let f i := D.equiv (w i)
  have lface : (w 0,w m)∈linearIntervalPairs (fun x y : D.Face => Relation.ReflTransGen UpFlip x.val y.val) := by
    refine ⟨?_,?_⟩
    · dsimp only; rw [val 0 (by omega),val m le_rfl]; exact lin.1
    · intro x y; dsimp only; rw [val 0 (by omega),val m le_rfl]; exact lin.2 x.val y.val
  have ll := (linear_interval_equiv (s:=fun a b : ∀ t, D.Piece t => ∀ t, Relation.ReflTransGen CellUp (a t) (b t)) D.equiv (D.path_iff) _ _).mp lface
  have lines := (product_linear_iff (fun s (A B : D.Piece s) => Relation.ReflTransGen CellUp A B)
    (fun _ _ => .refl) (fun _ _ _ a b => cellPath_antisymm a b) (f 0) (f m)).mp ll
  have ambient i (hi : i < m) : UpFlip (w i).val (w (i+1)).val := by rw [val _ hi.le,val _ (by omega)]; exact walk i hi
  have step i (hi : i < m) := (D.flip_iff (w i) (w (i+1))).mp (ambient i hi)
  have sub i j (ij : i≤j) (jm : j ≤ m) := (D.path_iff (w i) (w j)).mp
    (show Relation.ReflTransGen UpFlip (w i).val (w j).val by rw [val _ (ij.trans jm),val _ jm]; exact range_path walk ij jm)
  have active i (hi : i < m) : ∃ s, CellUp (f i s) (f (i+1) s) ∧ f 0 s≠f m s := by
    obtain ⟨s,st,rest⟩ := step i hi
    refine ⟨s,st,fun ends => ?_⟩
    have rev := sub (i+1) m (by omega) le_rfl s
    change Relation.ReflTransGen CellUp (f (i+1) s) (f m s) at rev
    rw [←ends] at rev
    have eq := cellPath_antisymm (.single st) (rev.trans (sub 0 i (by omega) hi.le s))
    have same := D.equiv.injective (funext (fun t => by
      by_cases ts : t=s
      · subst t; exact eq
      · exact rest t ts))
    letI := ordinaryPO M u
    exact ((ordinary_cover_iff _ _).mpr (ambient i hi)).ne (congrArg Subtype.val same)
  obtain ⟨s,_,diff⟩ := active 0 pos
  have move i (hi : i < m) : CellUp (f i s) (f (i+1) s) := by
    obtain ⟨t,st,ne⟩ := active i hi
    obtain rfl : t=s := lines.2 ne diff
    exact st
  obtain ⟨N,card⟩ : ∃ z, (CellCoordinates.vertices M (region M u D.chord s)).card=z+1 := by
    let t := (CellCoordinates.vertices M (region M u D.chord s)).card
    suffices t≠0 from ⟨t-1,by omega⟩
    intro empty
    have none (T : D.Piece s) (e) (mem : e∈T.edges) : False := by
      obtain ⟨ve,_,v₂⟩ := T.valid e mem
      exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨e.2,CellCoordinates.mem_vertices.mpr ⟨ve.2,v₂⟩⟩)) empty
    exact diff (CellTri.ext (by ext e; exact iff_of_false (none _ e) (none _ e)))
  let C := CellCoordinates.ofVertices (m:=N) card
  let v := u ∘ C.label
  let E := (C.equiv u).trans ordinaryModel.symm
  let F (i) := E (f i s)
  have loc i (hi : i < m) := (ordinary_iff _ _).mp ((C.cellUp_iff _ _).mp (move i hi))
  let Q (i : ℕ) := if hi : i < m then (loc i hi).choose else (loc 0 pos).choose
  have spec (i) (hi : i < m) : ExchangeAt false (Q i) (F i).val (F (i+1)).val := by
    change ExchangeAt false (Q i) (C.restrict (f i s)) (C.restrict (f (i+1) s))
    simpa only [Q,dif_pos hi] using (loc i hi).choose_spec
  have ne : F 0≠F m := fun e => diff (E.injective e)
  have sp : Spans (F 0).val (F m).val := by
    dsimp only [F,E,f,Equiv.trans_apply]; rw [first,last]; exact common_spanning _ _ _ C
  have line : (F 0,F m)∈linearIntervalPairs modelOrder :=
    (linear_interval_equiv E (fun A B => C.path_iff A B) _ _).mp (lines.1 s)
  have big := size_of_two_steps (by omega : 2 ≤ m) spec
  let k := N-2
  have ks : N=k+2 := by dsimp [k]; omega
  have rank := ordinary_window_rank walk (ks ▸ C)
  have only := check_short (k:=k) (by simpa [lastRank] using ks : N=lastRank k false)
    ⟨by dsimp [k]; omega,by omega⟩ (by simp) len F Q spec ne sp line
  have quadr (i) (hi : i < m) : b i=C.mapQuad (Q i) := by
    have self (d : Chord) : d∈orbit N false d := by simp [orbit]
    have l := restricted_removed C (w i) (w (i+1)) (((spec i hi).1 _).mpr (self (old v (Q i))))
    have g := restricted_removed C (w (i+1)) (w i) (((spec i hi).2 _).mpr (self (new v (Q i))))
    rw [(C.maps_labels (Q i) u).1,val _ hi.le,val _ (by omega)] at l
    rw [(C.maps_labels (Q i) u).2,val _ (by omega : i+1 ≤ m),val _ hi.le] at g
    apply quad_of_diagonals
    · simpa [orbit,eq_comm] using ((ex i hi).1 _).mp l
    · simpa [orbit,eq_comm] using ((ex i hi).2 _).mp g
  letI : Nonempty (Fin m) := ⟨⟨0,pos⟩⟩
  let B (i : Fin m) := tagged (Q i)
  let lab (d : Bool×ℕ) := ordinaryTag M (d.1,C.label d.2)
  have small (i : Fin m) (x) (hx : x∈B i) : x.2≤N := by
    have z := (Q i).ij; have y := (Q i).jc; have a := (Q i).bound
    simp only [B,tagged,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> dsimp <;> omega
  have inj {L : ℕ} {a b : Bool×ℕ} (ha : a.2≤L) (hb : b.2≤L) (eq : ordinaryTag L a=ordinaryTag L b) : a=b := by
    rcases a with ⟨t,x⟩; rcases b with ⟨t',y⟩
    cases t <;> cases t' <;> simp [ordinaryTag] at * <;> omega
  have right (i : Fin m) : pivots false (Q i)=(B i).image (ordinaryTag N) := by simp [B,pivots,tagged,ordinaryTag]
  have left (i : Fin m) : pivots false (b i)=(B i).image lab := by rw [quadr i i.isLt]; simp [B,pivots,tagged,ordinaryTag,lab,CellCoordinates.mapQuad]
  apply (fin_unique _).mp
  change ∃! p, ∀ i : Fin m, p∈pivots false (b i)
  simp_rw [left]
  apply (image_unique B lab (fun x => x.2≤N) small ?_).mpr
  · apply (image_unique B (ordinaryTag N) (fun x => x.2≤N) small (fun _ ha _ hb => inj ha hb)).mp
    simp_rw [←right]
    exact (fin_unique _).mpr only
  · intro a ha b hb eq
    have z := inj (a:=(a.1,C.label a.2)) (b:=(b.1,C.label b.2)) (C.valid _ ha).1 (C.valid _ hb).1 eq
    have v := congrArg C.index (Prod.mk.inj z).2
    rw [C.leftInv _ ha,C.leftInv _ hb] at v
    exact Prod.ext (Prod.mk.inj z).1 v
end Polygon

namespace Local
open Polygon Reading
theorem central_short_window {h u} (hh : 0<h) (arc : OppositeArcs h u) : ShortWindow (2*h-1) u true := by
  letI := model_finite (2*h-1) u true
  intro m len F Q ex uniq
  apply signed_window hh arc len (fun i => centralModel (F i)) Q ex
  exact (linear_interval_equiv (r:=modelOrder) (s:=SignedMarks.ambient) centralModel
    (fun _ _ => Iff.rfl) _ _).mp ((central_walk_iff hh arc _ _).mpr uniq)
theorem named_walk {M u c} (defaultQ : Quad M) {X Y : localModel M u c} {w} (walk : Walk X w Y) :
    ∃ (F : ℕ→localModel M u c) (Q : ℕ→Quad M), F 0=X ∧ F w.length=Y ∧
      (∀ i < w.length, ExchangeAt c (Q i) (F i).val (F (i+1)).val) ∧
      ∀ p, (∀ i < w.length, p∈pivots c (Q i)) ↔ ∀ z∈w, z.2.testBit p=true := by
  induction walk with
  | nil X => exact ⟨fun _=>X,fun _=>defaultQ,rfl,rfl,by simp,by simp⟩
  | @cons X Z Y w q ex tail ih =>
    obtain ⟨G,R,g0,gn,steps,masks⟩ := ih
    let F : ℕ→localModel M u c | 0=>X | i+1=>G i
    let Q : ℕ→Quad M | 0=>q | i+1=>R i
    refine ⟨F,Q,rfl,gn,?_,?_⟩
    · intro i hi; cases i with
      | zero => change ExchangeAt c q X.val (G 0).val; simpa only [g0] using ex
      | succ i => exact steps i (by simpa using hi)
    · intro p; constructor
      · intro h z hz; rcases List.mem_cons.mp hz with rfl|hz
        · exact (rule_label (u:=u) q p).mpr (h 0 (by simp))
        · exact (masks p).mp (fun i hi => h (i+1) (by simp;omega)) z hz
      · intro h i hi; cases i with
        | zero => exact (rule_label (u:=u) q p).mp (h _ (.head _))
        | succ i => exact (masks p).mpr (fun z hz => h _ (.tail _ hz)) i (by simpa using hi)
theorem walk_pivot_or_B2 {r c u} (short : ShortWindow (lastRank r c) u c)
    (sym : c=true → ∀ j, 0 < j → j < 2*r+1 → u (2*r+1-j)=!(u j))
    {X Y : localModel (lastRank r c) u c} {w} (walk : Walk X w Y)
    (sp : Spanning X.val Y.val) (uq : ∃! z,Walk X z Y) :
    (∃ p,∀ e∈w,e.2.testBit p=true) ∨
      (c=true ∧ r=2 ∧ w.length=3 ∧ ¬∃ p,∀ e∈w,e.2.testBit p=true) := by
  by_cases nilw : w=[]
  · simp [nilw]
  have non : Nonempty (Quad (lastRank r c)) := by cases walk with
    | nil => contradiction
    | cons q _ _ => exact ⟨q⟩
  obtain ⟨F,Q,f0,fn,steps,mask⟩ := named_walk non.some walk
  have alt := spanning_pivot_or_B2 short sym F Q steps (by rw [f0,fn];exact sp)
    (by simpa only [f0,fn] using uq)
  simpa only [mask] using alt
theorem geoStat_unanchored {α : Type} {w : List (α×ℕ)} (non : w≠[]) :
    (geoStat w).2.1=0 ↔ ¬∃ p,∀ e∈w,e.2.testBit p=true := by
  let t := w.map (fun z => (0,z.2))
  have iff (p) : (pathPivots t).testBit p=true ↔ ∀ e∈w,e.2.testBit p=true := by
    have tn : t≠[] := by simpa [t] using non
    rw [pathPivots_iff tn]; constructor
    · intro h z hz; exact h _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
    · intro h e he; obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he; exact h z hz
  change pivotSize (pathPivots t)=0 ↔ _
  have zer {a : ℕ} : pivotSize a=0 ↔ a=0 := by by_cases h : a=0 <;> simp [pivotSize,h];split <;> decide
  rw [zer]
  constructor
  · rintro z ⟨p,hp⟩; have b := (iff p).mpr hp; simp [z] at b
  · intro no
    apply Nat.eq_of_testBit_eq; intro i
    exact (Bool.eq_false_iff.mpr (fun bit => no ⟨i,(iff i).mp bit⟩)).trans (Nat.zero_testBit i).symm
theorem B2_exception_card {u} (arc : OppositeArcs 3 u) :
    (LinearSpans 5 u true 3 \ AnchoredEnds 5 u true 3).ncard=1 := by
  classical
  letI := model_finite 5 u true
  have anti : true=true → ∀ j, 0<j → j<2*2+1 → u (2*2+1-j)=!(u j) := fun _ => arc.opposite
  obtain ⟨a⟩ := arbitrary_audit 2 (by decide) true u anti
  have same (z : localModel 5 u true × localModel 5 u true) :
      z∈LinearSpans 5 u true 3 \ AnchoredEnds 5 u true 3 ↔ UniqueWith (3,0,true) z := by
    constructor
    · rintro ⟨⟨lin,span,w,walk,len⟩,no⟩
      obtain ⟨v,_,only⟩ := (central_walk_iff (by decide : 0<3) arc _ _).mp lin
      have unq (k) (hk : Walk z.1 k z.2) := (only k hk).trans (only w walk).symm
      have non : w≠[] := by intro h; simp [h] at len
      have ne : z.1≠z.2 := by
        intro e; have wn := unq [] (e ▸ .nil _); exact non wn.symm
      have zero := (geoStat_unanchored non).mpr (fun hp => no ⟨span,w,walk,len,hp⟩)
      have stats := small_statistics a ne span walk unq
      refine ⟨ne,span,w,⟨walk,unq⟩,?_⟩
      have len' : (geoStat w).1=3 := by simpa [geoStat,Stat] using len
      simp [expected] at stats
      change geoStat w=(2,1,true) ∨ geoStat w=(3,1,true) ∨ geoStat w=(3,0,true) at stats
      rcases stats with h|h|h
      · simp [h] at zero
      · simp [h] at zero
      · exact h
    · rintro ⟨ne,span,w,⟨walk,unq⟩,stat⟩
      have len := congrArg Prod.fst stat
      change (w.map (fun z => (0,z.2))).length=3 at len
      simp only [List.length_map] at len
      have non : w≠[] := by intro h; simp [h] at len
      have no := (geoStat_unanchored non).mp (congrArg (fun s => s.2.1) stat)
      refine ⟨⟨(central_walk_iff (by decide : 0<3) arc _ _).mpr ⟨w,walk,unq⟩,span,w,walk,len⟩,?_⟩
      rintro ⟨_,k,hk,_,pk⟩; exact no (unq _ hk ▸ pk)
  change Nat.card {z // z∈LinearSpans 5 u true 3 \ AnchoredEnds 5 u true 3}=1
  rw [Nat.card_congr (Equiv.subtypeEquivRight same)]
  exact arbitrary_pivot_count 2 (by decide) true u anti (3,0,true)
end Local

namespace Polygon.Ordinary
open Local
def edgeWeight (u : ℕ→Bool) (i : ℕ) : ℤ := if i≤1 then 0 else if u i then -(i:ℤ) else (i:ℤ)
noncomputable def energy {M u} (T : Triangulation M u) : ℤ := ∑ e∈code T, edgeWeight u e.1
theorem energy_exchange {M u} {S T : Triangulation M u} {q : Quad M} (ex : ExchangeAt false q S T) :
    energy T-energy S=edgeWeight u (new u q).1-edgeWeight u (old u q).1 := by
  let common := code S ∩ code T
  have left (e) : e∈code S ∧ e∉code T ↔ e=old u q := by simpa [orbit] using ex.1 e
  have right (e) : e∈code T ∧ e∉code S ↔ e=new u q := by simpa [orbit] using ex.2 e
  have rebuild {A B : Finset Chord} {o} (delta : ∀ e, e∈A ∧ e∉B ↔ e=o) :
      A=insert o (A∩B) ∧ o∉A∩B := by
    have old := (delta o).mpr rfl
    constructor
    · ext e
      simp only [Finset.mem_insert,Finset.mem_inter]
      constructor
      · intro he;by_cases q : e∈B
        · exact Or.inr ⟨he,q⟩
        · exact Or.inl ((delta e).mp ⟨he,q⟩)
      · rintro (rfl|⟨he,_⟩)
        · exact old.1
        · exact he
    · exact fun e=>old.2 (Finset.mem_inter.mp e).2
  obtain ⟨a,na⟩ := rebuild left
  obtain ⟨b,nb⟩ := rebuild right
  rw [Finset.inter_comm] at b nb
  change code S=insert _ common at a
  change code T=insert _ common at b
  change old u q∉common at na;change new u q∉common at nb
  unfold energy;rw [a,b,Finset.sum_insert na,Finset.sum_insert nb];omega
theorem energy_criteria {M u} {S T : Triangulation M u} {q : Quad M} (ex : ExchangeAt false q S T) :
    energy S≤energy T ∧ (energy S=energy T ↔ q.i=1) := by
  have ai := q.ai
  have delta := energy_exchange ex
  have bound (a : ℕ) : -(a:ℤ)≤edgeWeight u a ∧ edgeWeight u a≤(a:ℤ) := by
    unfold edgeWeight;split_ifs <;> omega
  have mag := bound q.a
  by_cases special : q.i=1
  · have a0 : q.a=0 := by omega
    cases flag : u 1 <;> simp [old,new,special,flag,edgeWeight,a0] at delta <;> omega
  · have big : ¬q.i≤1 := by omega
    cases flag : u q.i <;>
      simp only [old,new,flag,Bool.false_eq_true,if_false,if_true] at delta <;>
      rw [show edgeWeight u q.i=(if u q.i then -(q.i:ℤ) else (q.i:ℤ)) from if_neg big,flag] at delta <;>
      simp at delta <;> omega
theorem walk_energy {M u c} (hc : c=false) {X Y : localModel M u c} {w} (path : Walk X w Y) :
    energy X.val≤energy Y.val := by
  subst c;induction path with
  | nil => rfl
  | cons q ex _ ih => exact (energy_criteria ex).1.trans ih
theorem walk_energy_eq {M u} {X Y : localModel M u false} {w} (path : Walk X w Y) :
    energy X.val=energy Y.val ↔ ∀ z∈w,z.2.testBit 1=true := by
  induction path with
  | nil => simp
  | @cons A B C w q ex rest ih =>
    have mon := (energy_criteria ex).1;have later := walk_energy rfl rest
    have first : (rule u false q).label.testBit 1=true ↔ q.i=1 := by
      rw [rule_label]
      have ai := q.ai;have ij := q.ij;have jc := q.jc;have cm := q.bound
      simp [pivots];omega
    simp only [List.mem_cons,forall_eq_or_imp,first,←ih]
    have equiv := (energy_criteria ex).2
    omega
end Polygon.Ordinary

namespace Polygon.Ordinary
open Local Reading
theorem not_self_spanning {M u} (hm : 3≤M) (S : Triangulation M u) : ¬Spanning S S := by
  intro span
  let q : Quad M := ⟨0,1,2,3,by decide,by decide,by decide,hm⟩
  have all (e) (v : Valid M e) := S.maximal e v (fun f hf cross => (span _ hf hf).2 _ v (alternates_comm cross))
  have b := q.bounds u
  exact S.compatible _ (all (q.a,q.r u) ⟨b.1.trans b.2.1,b.2.2.2.1⟩)
    _ (all (q.i,q.s u) ⟨b.2.2.1,b.2.2.2.2⟩) (q.cross u)
private theorem lower_of_walk {M u} {X Y : localModel M u false} {w} (span : Spanning X.val Y.val)
    (path : Walk X w Y) (mask : ∀ z∈w, z.2.testBit 1=true) :
    ∃ F : LowerPath M u 1 w.length, List.ofFn F.val=X.val::w.map (fun z=>z.1.val) := by
  obtain ⟨G,first,last,nodes,transit⟩ := walk_to_indexed path mask
  let f (i : Fin (w.length+1)) := (G i).val
  have sp : Spanning (f 0) (f (Fin.last w.length)) := by simpa only [f,first,last] using span
  refine ⟨⟨f,sp,?_⟩,?_⟩
  · intro i hi
    obtain ⟨q,piv,ex⟩ := transit i hi
    have ai := q.ai;have ij := q.ij;have jc := q.jc;have cm := q.bound
    simp only [pivots,Bool.false_eq_true,if_false,Finset.mem_insert,Finset.mem_singleton] at piv
    exact ⟨q,by omega,ex⟩
  · have eq := congrArg (List.map (fun v : localModel M u false=>v.val)) nodes
    change List.ofFn f=_;simpa only [f,List.map_ofFn,List.map_cons,List.map_map,Function.comp_def] using eq
private theorem positive_walk {M u} (hm : 3≤M) {X Y : localModel M u false}
    (sp : Spanning X.val Y.val) {w} (walk : Walk X w Y) : 0<w.length := by
  cases walk with
  | nil => exact (not_self_spanning hm _ sp).elim
  | cons => simp
theorem lower_walk_linear {M u} (hm : 3≤M) {X Y : localModel M u false} {w}
    (span : Spanning X.val Y.val) (path : Walk X w Y) (mask : ∀ z∈w,z.2.testBit 1=true) :
    (X,Y)∈linearIntervalPairs modelOrder := by
  letI := model_finite M u false
  apply (ordinary_walk_iff _ _).mpr
  refine ⟨w,path,?_⟩
  intro z walk
  have other := (walk_energy_eq walk).mp ((walk_energy_eq path).mpr mask)
  obtain ⟨F,nodes⟩ := lower_of_walk span path mask
  obtain ⟨G,verts⟩ := lower_of_walk span walk other
  have pos := positive_walk hm span path
  have poz := positive_walk hm span walk
  have fl := (necessary hm pos F).2
  have gl := (necessary hm poz G).2
  have eqv (d : ℕ) (lim : d=w.length) (H : LowerPath M u 1 d) :
      List.ofFn H.val=List.ofFn F.val := by
    subst d
    have card := lower_card hm pos u 1
    simp only [fl,eq_self,true_and,if_true] at card
    rw [←fl] at card
    have one := (Nat.card_eq_one_iff_unique.mp card).1
    rw [@Subsingleton.elim _ one H F]
  have same := (eqv z.length (gl.trans fl.symm) G)
  rw [verts,nodes] at same
  have dest := (List.cons.inj same).2
  apply walk_labels_det (fun {S T q r} e f=>congrArg (fun x=> (rule u false x).label) (ordinary_quad_unique e f)) walk path
  have inj : Function.Injective (List.map (fun a : localModel M u false=>a.val)) := List.map_injective_iff.mpr Subtype.val_injective
  apply inj
  simpa [List.map_map,Function.comp_def] using dest
theorem lower_linear {M u p d} (hm : 3≤M) (hd : 0<d) (F : LowerPath M u p d) :
    (F.val 0,F.val (Fin.last d))∈linearIntervalPairs (Relation.ReflTransGen UpFlip) := by
  obtain ⟨rfl,_⟩ := necessary hm hd F
  let G (i : Fin (d+1)) := ordinaryModel.symm (F.val i)
  have step (i) (hi : i<d) : IndexedStep 1 (G ⟨i,by omega⟩) (G ⟨i+1,by omega⟩) := by
    obtain ⟨q,eq,ex⟩ := F.property.2 i hi
    exact ⟨q,by simp [pivots,eq],ex⟩
  obtain ⟨w,walk,_,mask⟩ := indexed_to_walk G step
  obtain ⟨le,lin⟩ := lower_walk_linear hm F.property.1 walk mask
  exact ⟨le,fun a b=>lin (ordinaryModel.symm a) (ordinaryModel.symm b)⟩
theorem dual_order {M u v} (arc : DualArcs M u v) {A B : Triangulation M u} :
    Relation.ReflTransGen UpFlip A B ↔ Relation.ReflTransGen UpFlip (dualTri arc A) (dualTri arc B) := by
  have toOther {u v} (a : DualArcs M u v) {S T : Triangulation M u} (p : Relation.ReflTransGen UpFlip S T) :
      Relation.ReflTransGen UpFlip (dualTri a S) (dualTri a T) := by
    induction p with
    | refl => exact .refl
    | tail _ mv ih =>
      obtain ⟨q,ex⟩ := (ordinary_iff _ _).mp mv
      exact ih.tail ((ordinary_iff _ _).mpr ⟨q.opposite,dual_exchange a ex⟩)
  exact ⟨toOther arc,fun p=>by simpa only [dual_back] using toOther arc.swap p⟩
theorem upper_linear {M u p d} (hm : 3≤M) (hd : 0<d) (F : UpperPath M u p d) :
    (F.val 0,F.val (Fin.last d))∈linearIntervalPairs (Relation.ReflTransGen UpFlip) := by
  obtain ⟨q,eq,_⟩ := F.property.2 0 hd
  have jc := q.jc;have cm := q.bound
  let arc := dual_arcs M u
  have lin := lower_linear hm hd ((upperEquiv arc (by omega)) F)
  refine ⟨(dual_order arc).mpr lin.1,?_⟩
  intro a b xa ay xb by'
  exact (lin.2 (dualTri arc a) (dualTri arc b) ((dual_order arc).mp xa) ((dual_order arc).mp ay)
    ((dual_order arc).mp xb) ((dual_order arc).mp by')).imp (dual_order arc).mpr (dual_order arc).mpr
theorem ordinary_linear_anchors {M d u} (hm : 3≤M) (hd : 0<d) : HasLinearAnchors M u false d := by
  intro F
  obtain ⟨span,p,st⟩ := F.property
  let f (i : Fin (d+1)) := (F.val i).val
  suffices lin : (f 0,f (Fin.last d))∈linearIntervalPairs (Relation.ReflTransGen UpFlip) from
    ⟨lin.1,fun a b=>lin.2 a.val b.val⟩
  by_cases low : p≤M
  · apply lower_linear hm hd (⟨f,span,?_⟩ : LowerPath M u p d)
    intro i hi
    obtain ⟨q,m,ex⟩ := st i hi
    simp only [pivots,Bool.false_eq_true,if_false,Finset.mem_insert,Finset.mem_singleton] at m
    exact ⟨q,by omega,ex⟩
  · apply upper_linear hm hd (⟨f,span,?_⟩ : UpperPath M u (p-(M+1)) d)
    intro i hi
    obtain ⟨q,m,ex⟩ := st i hi
    simp only [pivots,Bool.false_eq_true,if_false,Finset.mem_insert,Finset.mem_singleton] at m
    have ij := q.ij;have jc := q.jc;have cm := q.bound
    exact ⟨q,by omega,ex⟩
theorem ordinary_anchored_endpoints {M d u} (hm : 3≤M) (hd : 0<d) :
    (LinearSpans M u false d ∩ AnchoredEnds M u false d).ncard=
      if d=M-2 then (if M=3 then 1 else 2) else 0 := by
  have lin := ordinary_linear_anchors (u:=u) hm hd
  rw [←anchored_eq_linearPart lin,ordinary_endpoint_card hm hd lin]
end Polygon.Ordinary

namespace Local
open Polygon Reading
theorem ordinary_short_window (M : ℕ) (u : ℕ→Bool) : ShortWindow M u false := by
  haveI := model_finite M u false
  intro m len F Q ex uniq
  apply ordinary_window len (fun i => (F i).val) Q ex
  exact (linear_interval_equiv (r:=modelOrder) (s:=Relation.ReflTransGen UpFlip) ordinaryModel
    (fun _ _ => Iff.rfl) _ _).mp ((ordinary_walk_iff _ _).mpr uniq)
theorem unanchored_rank {r c u d} (arc : c=true → OppositeArcs (r+1) u)
    {z : localModel (lastRank r c) u c × localModel (lastRank r c) u c}
    (hz : z∈LinearSpans (lastRank r c) u c d \ AnchoredEnds (lastRank r c) u c d) :
    c=true ∧ r=2 ∧ d=3 := by
  obtain ⟨⟨lin,sp,w,walk,len⟩,no⟩ := hz
  haveI := model_finite (lastRank r c) u c
  have uq : ∃! w,Walk z.1 w z.2 := by
    cases c
    · exact (ordinary_walk_iff _ _).mp lin
    · haveI := model_finite (2*(r+1)-1) u true
      exact (central_walk_iff (by omega : 0<r+1) (arc rfl) _ _).mp lin
  have short : ShortWindow (lastRank r c) u c := by
    cases c
    · exact ordinary_short_window _ _
    · exact central_short_window (by omega : 0<r+1) (arc rfl)
  have alt := walk_pivot_or_B2 short (fun cp => (arc cp).opposite) walk sp uq
  rcases alt with mask|⟨ct,rk,m,_⟩
  · exact False.elim (no ⟨sp,w,walk,len,mask⟩)
  · exact ⟨ct,rk,len.symm.trans m⟩
theorem unanchored_endpoint_card (r : ℕ) (c : Bool) (u : ℕ→Bool) (d : ℕ)
    (arc : c=true → OppositeArcs (r+1) u) :
    (LinearSpans (lastRank r c) u c d \ AnchoredEnds (lastRank r c) u c d).ncard=
      if c=true ∧ r=2 ∧ d=3 then 1 else 0 := by
  by_cases h : c=true ∧ r=2 ∧ d=3
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact B2_exception_card (arc rfl)
  · rw [if_neg h]
    have empty : LinearSpans (lastRank r c) u c d \ AnchoredEnds (lastRank r c) u c d=∅ := by
      ext z; simp only [Set.mem_empty_iff_false,iff_false]
      intro hz; exact h (unanchored_rank arc hz)
    rw [empty,Set.ncard_empty]
theorem linearSpans_card {r c u d} (arc : c=true → OppositeArcs (r+1) u) :
    (LinearSpans (lastRank r c) u c d).ncard=
      (if c=true ∧ r=2 ∧ d=3 then 1 else 0) +
      (LinearSpans (lastRank r c) u c d ∩ AnchoredEnds (lastRank r c) u c d).ncard := by
  haveI := model_finite (lastRank r c) u c
  let S := LinearSpans (lastRank r c) u c d
  let A := AnchoredEnds (lastRank r c) u c d
  have dis : Disjoint (S \ A) (S ∩ A) := Set.disjoint_left.mpr fun _ h a => h.2 a.2
  rw [←unanchored_endpoint_card _ _ _ _ arc]
  change S.ncard=(S \ A).ncard + (S ∩ A).ncard
  rw [←Set.ncard_union_eq dis,Set.sdiff_union_inter]
theorem ordinary_linear_spanning {M d u} (hm : 3≤M) (hd : 0<d) :
    (LinearSpans M u false d).ncard=if d=M-2 then (if M=3 then 1 else 2) else 0 := by
  have shape : M=(M-2)+2 := by omega
  generalize kdef : M-2=k at shape
  subst M
  have h := linearSpans_card (r:=k) (c:=false) (u:=u) (d:=d) (by simp)
  rw [if_neg (by simp),zero_add] at h
  exact h.trans (Ordinary.ordinary_anchored_endpoints hm hd)
end Local

namespace Polygon
open Local Reading
def OpposingBanks (M : ℕ) (u v : ℕ→Bool) := ∀ i≤M, v i=!(u i)
theorem OpposingBanks.swap {M u v} (b : OpposingBanks M u v) : OpposingBanks M v u := by
  intro i im;rw [b i im,Bool.not_not]
private theorem opposite_position {M u v} (b : OpposingBanks M u v) {i} (im : i≤M) :
    position M v i=2*M+1-position M u i := by
  unfold position;rw [b i im];cases u i <;> simp <;> omega
theorem OpposingBanks.cross_iff {M u v} (b : OpposingBanks M u v) {e f} (ve : Valid M e) (vf : Valid M f) :
    Crosses M u e f ↔ Crosses M v e f := by
  obtain ⟨a,z⟩ := e;obtain ⟨x,y⟩ := f
  have am := ve.1.le.trans ve.2;have xm := vf.1.le.trans vf.2
  have rev {j k} (jm : j≤M) (km : k≤M) : position M v j<position M v k ↔ position M u k<position M u j := by
    rw [opposite_position b jm,opposite_position b km];unfold position;split_ifs <;> omega
  unfold Crosses Alternates
  simp only [rev am xm,rev am vf.2,rev ve.2 xm,rev ve.2 vf.2,rev xm am,rev xm ve.2,rev vf.2 am,rev vf.2 ve.2]
  constructor <;> intro z <;> rcases z with z|z|z|z|z|z|z|z
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨z.2.2,z.2.1,z.1⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))
  · exact Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))
  · exact Or.inl (⟨z.2.2,z.2.1,z.1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨z.2.2,z.2.1,z.1⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))))
  · exact Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩))
  · exact Or.inr (Or.inr (Or.inl (⟨z.2.2,z.2.1,z.1⟩)))
  · exact Or.inl (⟨z.2.2,z.2.1,z.1⟩)
def OpposingBanks.move {M u v} (b : OpposingBanks M u v) (T : Triangulation M u) : Triangulation M v where
  edges := T.edges
  valid := T.valid
  compatible e he f hf := (b.cross_iff (T.valid _ he) (T.valid _ hf)).not.mp (T.compatible _ he _ hf)
  maximal e ve safe := T.maximal _ ve (fun f hf=> (b.cross_iff ve (T.valid _ hf)).not.mpr (safe f hf))
theorem OpposingBanks.labels {M u v} (b : OpposingBanks M u v) (q : Quad M) :
    old v q=new u q ∧ new v q=old u q := by
  have i := q.ij;have j := q.jc;have m := q.bound
  cases a : u q.i <;> cases t : u q.j <;> simp [old,new,Quad.r,Quad.s,b _ (by omega : q.i≤M),b _ (by omega : q.j≤M),a,t]
theorem OpposingBanks.exchange {M u v} (b : OpposingBanks M u v) {q : Quad M} {c} {S T : Triangulation M u} :
    ExchangeAt c q (b.move T) (b.move S) ↔ ExchangeAt c q S T := by
  unfold ExchangeAt
  rw [(b.labels q).1,(b.labels q).2];exact and_comm
theorem OpposingBanks.order {M u v} (b : OpposingBanks M u v) {S T : Triangulation M u} :
    Relation.ReflTransGen UpFlip (b.move T) (b.move S) ↔ Relation.ReflTransGen UpFlip S T := by
  have rev {u v} (a : OpposingBanks M u v) {A B : Triangulation M u} (p : Relation.ReflTransGen UpFlip A B) :
      Relation.ReflTransGen UpFlip (a.move B) (a.move A) := by
    induction p with
    | refl => exact .refl
    | tail _ mv ih =>
      obtain ⟨q,ex⟩ := (ordinary_iff _ _).mp mv
      exact ih.head ((ordinary_iff _ _).mpr ⟨q,a.exchange.mpr ex⟩)
  exact ⟨rev b.swap,rev b⟩
theorem changed_spanning {M u v} {X Y : Triangulation M u} {A B : Triangulation M v} (x : X.edges=A.edges) (y : Y.edges=B.edges)
    (cross : ∀ {e f}, Valid M e → Valid M f → (Crosses M u e f ↔ Crosses M v e f)) (span : Spanning X Y) : Spanning A B := by
  intro e h k
  rw [←x] at h;rw [←y] at k
  have bd := span _ h k
  exact ⟨bd.1,fun f vf =>(cross bd.1 vf).not.mp (bd.2 f vf)⟩
theorem ArcChange.linear_anchors {M u v c d} (b : ArcChange M u v) (known : HasLinearAnchors M v c d) :
    HasLinearAnchors M u c d := by
  intro F
  let E (x : localModel M u c) : localModel M v c := ⟨b.move x.val,x.property⟩
  have eq (x y : localModel M u c) : modelOrder x y ↔ modelOrder (E x) (E y) := b.path_iff _ _
  obtain ⟨span,p,steps⟩ := F.property
  let J : IndexedPath M v c d := ⟨fun i=>E (F.val i),changed_spanning (X:=(F.val 0).val) (Y:=(F.val (Fin.last d)).val) rfl rfl (fun ve vf=>b.cross_iff ve vf) span,p,by
    intro i hi;obtain ⟨q,hp,ex⟩ := steps i hi;exact ⟨q,hp,(b.named_iff _ _).mpr ex⟩⟩
  have lin := known J
  exact ⟨(eq _ _).mpr lin.1,fun a z l r s t=>(lin.2 (E a) (E z) ((eq _ _).mp l) ((eq _ _).mp r)
    ((eq _ _).mp s) ((eq _ _).mp t)).imp (eq _ _).mpr (eq _ _).mpr⟩
theorem OpposingBanks.linear_anchors {M u v c d} (b : OpposingBanks M u v) (known : HasLinearAnchors M v c d) :
    HasLinearAnchors M u c d := by
  intro F
  let E (x : localModel M u c) : localModel M v c := ⟨b.move x.val,x.property⟩
  have eq (x y : localModel M u c) : modelOrder x y ↔ modelOrder (E y) (E x) := b.order.symm
  obtain ⟨span,p,steps⟩ := F.property
  let f (i : Fin (d+1)) := E (F.val ⟨d-i.val,by omega⟩)
  have zero : f 0=E (F.val (Fin.last d)) := rfl
  have last : f (Fin.last d)=E (F.val 0) := by dsimp [f,Fin.last];simp
  let J : IndexedPath M v c d := ⟨f,by rw [zero,last];exact changed_spanning (Y:=(F.val 0).val) (X:=(F.val (Fin.last d)).val) rfl rfl (fun ve vf=>b.cross_iff ve vf) (fun e a z=>span e z a),p,by
    intro i hi
    obtain ⟨q,hp,ex⟩ := steps (d-i-1) (by omega)
    refine ⟨q,hp,?_⟩
    change ExchangeAt c q (b.move (F.val ⟨d-i,by omega⟩).val) (b.move (F.val ⟨d-(i+1),by omega⟩).val)
    apply b.exchange.mpr
    have a : (⟨d-(i+1),by omega⟩ : Fin (d+1))=⟨d-i-1,by omega⟩ := Fin.ext (by dsimp;omega)
    have a' : (⟨d-i,by omega⟩ : Fin (d+1))=⟨d-i-1+1,by omega⟩ := Fin.ext (by dsimp;omega)
    rwa [a,a']⟩
  have line := known J
  change (f 0,f (Fin.last d))∈linearIntervalPairs modelOrder at line
  rw [zero,last] at line
  exact ⟨(eq _ _).mpr line.1,fun a z l r s t=>(line.2 (E z) (E a) ((eq _ _).mp t) ((eq _ _).mp s)
    ((eq _ _).mp r) ((eq _ _).mp l)).imp (eq _ _).mpr (eq _ _).mpr⟩
end Polygon

namespace Polygon
open Reading
private def orientList (u : ℕ→Bool) : ℕ→List ℕ
  | 0=>[]
  | n+1=>if u (n+1) then n::orientList u n else orientList u n++[n]
private theorem orient_mem (u : ℕ→Bool) (n x : ℕ) : x∈orientList u n ↔ x<n := by
  induction n with
  | zero=>simp [orientList]
  | succ n ih=>rw [orientList];split <;> simp [ih] <;> omega
private theorem orient_nodup (u : ℕ→Bool) (n : ℕ) : (orientList u n).Nodup := by
  induction n with
  | zero=>simp [orientList]
  | succ n ih=>rw [orientList];split <;> simp [ih,orient_mem,List.nodup_append] <;> omega
private theorem orient_length (u : ℕ→Bool) (n : ℕ) : (orientList u n).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [orientList];split <;> simp [ih]
private theorem orient_comparison (u : ℕ→Bool) {n k : ℕ} (kl : 1<k) (kn : k≤n) :
    ((orientList u n).idxOf (k-1)<(orientList u n).idxOf (k-2)) ↔ u k=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases last : k=n+1
    · subst k
      have pos : 0<n := by omega
      have mem := (orient_mem u n (n-1)).mpr (by omega)
      have div : n+1-2=n-1 := by omega
      rw [orientList,div,show n+1-1=n by omega]
      cases flag : u (n+1)
      · simp only [Bool.false_eq_true,if_false]
        rw [List.idxOf_append_of_notMem ((orient_mem u n n).not.mpr (Nat.lt_irrefl _)),List.idxOf_append_of_mem mem]
        have lt := List.idxOf_lt_length_iff.mpr mem
        simp <;> omega
      · simp only [if_true,List.idxOf_cons_self,List.idxOf_cons_ne _ (by omega : n≠n-1)]
        simp
    · have up : k≤n := by omega
      have a := (orient_mem u n (k-1)).mpr (by omega)
      have b := (orient_mem u n (k-2)).mpr (by omega)
      rw [orientList];split
      · rw [List.idxOf_cons_ne _ (by omega : n≠k-1),List.idxOf_cons_ne _ (by omega : n≠k-2),Nat.succ_lt_succ_iff]
        exact ih up
      · rw [List.idxOf_append_of_mem a,List.idxOf_append_of_mem b]
        exact ih up
private def wordOfArcs (n : ℕ) (u : ℕ→Bool) : List (Fin n) :=
  (orientList u n).attach.map (fun a=>⟨a.val,(orient_mem u n _).mp a.property⟩)
private theorem word_map (n) (u) : (wordOfArcs n u).map Fin.val=orientList u n := by simp [wordOfArcs,List.map_map,Function.comp_def]
private theorem word_nodup (n) (u) : (wordOfArcs n u).Nodup :=
  (word_map n u ▸ orient_nodup u n : ((wordOfArcs n u).map Fin.val).Nodup).of_map _
private theorem word_length (n) (u) : (wordOfArcs n u).length=n := by
  simpa [wordOfArcs,orient_length]
theorem realizes_arcs {n u} (arc : OppositeArcs (n+1) u) (first : u 1=false) :
    ∃ ω : List (Fin n), ω.Nodup ∧ ω.length=n ∧
      ∀ x, x≤2*n+1 → upper ω x=u x := by
  let w := wordOfArcs n u
  have lower {x} (pos : 0<x) (le : x≤n) : upper w x=u x := by
    rw [upper,if_neg (by omega : ¬(x=0 ∨ 2*n+1≤x)),if_pos le,negUpper,word_map]
    by_cases small : x=1
    · simp [small,first]
    · have iff := orient_comparison u (by omega : 1<x) le
      cases hx : u x
      · have no : ¬(orientList u n).idxOf (x-1)<(orientList u n).idxOf (x-2) := by rw [iff,hx];decide
        simp [no]
      · simp [iff,(by omega : 1<x),hx]
  refine ⟨w,word_nodup n u,word_length n u,?_⟩
  intro x xm
  have size : 2*(n+1)-1=2*n+1 := by omega
  by_cases zero : x=0
  · subst x;simp [upper,arc.zero]
  by_cases last : x=2*n+1
  · subst x;have e := arc.last;rw [size] at e;simp [upper,e]
  by_cases low : x≤n
  · exact lower (by omega) low
  · have inv : 2*n+1-(2*n+1-x)=x := by omega
    have hi := upper_opposite w (i:=2*n+1-x) ⟨by omega,by omega⟩
    have eq := arc.opposite (2*n+1-x) (by omega) (by omega)
    rw [size,inv] at eq
    rw [inv,lower (x:=2*n+1-x) (by omega) (by omega),←eq] at hi
    exact hi
end Polygon

namespace Polygon.Fork
open Local Reading Polygon.SignedMarks
theorem no_rejoin {h u} (hh : 0<h) (arc : OppositeArcs h u) (X A B : Whole (2*h-1) u)
    (ha : OrbitRise X.val A.val) (hb : OrbitRise X.val B.val)
    (f : ℕ→InFace (marks X A B)) {k p : ℕ} (pos : 0 < k)
    (at0 : f 0=initial X A B) (at1 : f 1=left X A B)
    (moves : ∀ i < k, Named p (wholeOfFace (f i)) (wholeOfFace (f (i+1))))
    (bj : ambient B (wholeOfFace (f k))) : A=B := by
  classical
  let D := marks X A B
  let S := symmetry X A B
  let E := S.orbitEquiv hh arc
  letI := S.factorPO arc
  let x := initial X A B
  let a := left X A B
  let b := right X A B
  obtain ⟨r,_,cov,fixed⟩ := S.anchored_factor hh arc f pos moves
  have ax : E x r ⋖ E a r := by simpa only [at0,at1] using cov 0 pos
  have xb : ∀ t, E x t≤E b t := (S.orbit_path hh arc x b).mp (orbit_to_path hb)
  have by' : ∀ t, E b t≤E (f k) t := (S.orbit_path hh arc b (f k)).mp bj
  have bx (t) (ne : t≠r) : E x t=E b t := by
    have same := fixed t ne k le_rfl
    rw [at0] at same
    exact le_antisymm (xb t) ((by' t).trans same.ge)
  obtain ⟨t,cb,_⟩ := S.cover_coordinate hh arc x b hb
  have te : t=r := by
    by_contra ne
    exact cb.ne (bx t ne)
  subst t
  suffices eq : E a r=E b r by
    have e : E a=E b := by
      funext t
      by_cases same : t=r
      · exact same ▸ eq
      · have start := fixed t same 1 (by omega)
        rw [at0,at1] at start
        exact start.symm.trans (bx t same)
    exact congrArg wholeOfFace (E.injective e)
  obtain ⟨m,card⟩ := S.coordinates_of_change arc r ax.ne
  let C := CellCoordinates.ofVertices card
  let c := S.centralFlag arc r
  let v := u ∘ C.label
  let P := S.projected hh arc r C
  obtain ⟨q,eA⟩ := S.factor_cover_exchange hh arc r C (E x r) (E a r) ax
  obtain ⟨t,eB⟩ := S.factor_cover_exchange hh arc r C (E x r) (E b r) cb
  by_cases low : m≤3
  · apply S.projected_inj hh arc r C
    apply Subtype.ext
    exact small_no_fork low eA eB
  have sz := region_size hh arc X A B ha hb r.val
  dsimp only at sz
  have cap : m+1≤6 ∧ (S.sector arc r.val≠r.val → m+1≤5) := by rwa [card] at sz
  have shape : m=lastRank 2 c := by
    by_cases fix : S.sector arc r.val=r.val
    · obtain ⟨n,_,nm⟩ := C.central_size hh (fun _ => S.fixed_stable hh arc fix)
      simp [c,centralFlag,fix,lastRank]; omega
    · have small := cap.2 fix
      simp [c,centralFlag,fix,lastRank]; omega
  have sym (flag : c=true) (j : ℕ) (lo : 0 < j) (hi : j < 5) : v (5-j)=!v j := by
    have fix : S.sector arc r.val=r.val := by simpa [c,centralFlag] using flag
    have m5 : m=5 := by simpa [flag,lastRank] using shape
    have jm : j < m := by omega
    have op := C.opposite_label (fun _ => S.fixed_stable hh arc fix) (i:=j) jm.le
    have l := C.monotone 0 j lo jm.le
    have r' := C.monotone j m jm le_rfl
    have bm := (C.valid m le_rfl).1
    change u (C.label (5-j))=!(u (C.label j))
    rw [←m5,op,arc.opposite _ (by omega) (by omega)]
  have audited : Nonempty (Small m v c) := by rw [shape]; exact rank_two_small c v sym
  obtain ⟨sm⟩ := audited
  obtain ⟨localPivot,w,walk,len,common⟩ := S.projected_anchor hh arc r C f moves cov
  have nonempty : w≠[] := by intro no; simp [no] at len; omega
  have all := sm.unique walk (pivot_nonzero sm.complete nonempty common)
  have above_a : E a r≤E (f k) r := by
    have up (j) (le : j≤k) (positive : 0 < j) : E (f 1) r≤E (f j) r := by
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases zero : j=0
        · subst j; exact le_rfl
        · exact (ih (by omega) (by omega)).trans (cov j (by omega)).le
    simpa only [at1] using up k le_rfl pos
  obtain ⟨wA,tailA⟩ := S.factor_walk hh arc r C above_a
  obtain ⟨wB,tailB⟩ := S.factor_walk hh arc r C (by' r)
  change ∀ z, Walk (P (E (f 0) r)) z (P (E (f k) r)) → z=w at all
  rw [at0] at all
  have leftWalk := all _ (Walk.cons (T:=P (E x r)) (U:=P (E a r)) q eA tailA)
  have rightWalk := all _ (Walk.cons (T:=P (E x r)) (U:=P (E b r)) t eB tailB)
  apply S.projected_inj hh arc r C
  exact (Prod.mk.inj (List.cons.inj (leftWalk.trans rightWalk.symm)).1).1
end Polygon.Fork

namespace Reading
open Polygon TypeB
theorem forced_cuts {M u} {T : Triangulation M u} {d} (hd : d∈T.edges) {x y} (f : Forced T x y)
    (low : belowCut u d x=false) : belowCut u d y=false := by
  induction f with
  | single e =>
    obtain ⟨a,ha,b,c⟩ := e
    exact cut_mono (T.valid _ ha).1 (T.valid _ ha).2 (T.valid _ hd).1 (T.valid _ hd).2
      (T.compatible _ ha _ hd) b c low
  | tail _ e ih =>
    obtain ⟨a,ha,b,c⟩ := e
    exact cut_mono (T.valid _ ha).1 (T.valid _ ha).2 (T.valid _ hd).1 (T.valid _ hd).2
      (T.compatible _ ha _ hd) b c ih
theorem merged_chords {n} {ω : List (Fin n)} (hf : fullWord ω) {x y z : Grp n}
    (hx : Coxeter.sortable ω x) (hy : Coxeter.sortable ω y)
    (upperBound : weak (csB n) x z)
    (desc : ∀ i j : Rnk n, i<j → (before z j i ↔ merged x y j i)) :
    ((signedClock x).tri (upper ω)).edges ∩ ((signedClock y).tri (upper ω)).edges ⊆
      ((signedClock z).tri (upper ω)).edges := by
  rintro ⟨a,b⟩ ⟨dx,dy⟩
  have cuts {i j} (h : merged x y i j) (low : belowCut (upper ω) (a,b) (i.val+1)=false) :
      belowCut (upper ω) (a,b) (j.val+1)=false := by
    have step {l k} (s : descent x y l k) (l0 : belowCut (upper ω) (a,b) (l.val+1)=false) :
        belowCut (upper ω) (a,b) (k.val+1)=false := by
      rcases s.2 with H|H
      · exact forced_cuts dx ((before_iff_forced ω hf hx s.1).mp H) l0
      · exact forced_cuts dy ((before_iff_forced ω hf hy s.1).mp H) l0
    induction h with
    | single e => exact step e low
    | tail _ e ih => exact step e ih
  obtain ⟨ab,bm⟩ := ((signedClock x).tri (upper ω)).valid _ dx
  have prec (t : Grp n) := sweepEdges_iff_precedence (u:=upper ω) (signedClock t).positive (signedClock t).inj ab bm
  apply (prec z).mpr
  intro p q hp hq
  have pi : Inside (2*n+1) p := by unfold starts at hp; unfold Inside; omega
  have qi : Inside (2*n+1) q := by unfold stops at hq; unfold Inside; omega
  let i : Rnk n := ⟨p-1,by obtain ⟨_,_⟩ := pi; omega⟩
  let j : Rnk n := ⟨q-1,by obtain ⟨_,_⟩ := qi; omega⟩
  have ip : i.val+1=p := by dsimp [i]; obtain ⟨_,_⟩ := pi; omega
  have jq : j.val+1=q := by dsimp [j]; obtain ⟨_,_⟩ := qi; omega
  have before' (t : Grp n) : (signedClock t).time p < (signedClock t).time q ↔ before t i j := by
    rw [←ip,←jq,clock_rank,clock_rank]; exact Nat.succ_lt_succ_iff
  have pre := (before' x).mp ((prec x).mp dx p q hp hq)
  apply (before' z).mpr
  rcases lt_trichotomy i j with ij|eq|ji
  · by_contra nle
    have neq := (rankPerm n z⁻¹).injective.ne ij.ne
    have inv : before z j i := lt_of_le_of_ne (not_lt.mp nle) (Ne.symm neq)
    have low := cut_stops ab hq
    rw [←jq] at low
    have fail := cuts ((desc i j ij).mp inv) low
    rw [ip,cut_starts ab hp] at fail; contradiction
  · exact (lt_irrefl _ (eq ▸ pre)).elim
  · exact (weak_iff_oneLine x z).mp upperBound j i ji pre
theorem common_chord_join {n : ℕ} (ω : List (Fin n)) (hn : ω.Nodup) (hl : ω.length=n)
    (S T : SignedTri ω) :
    letI := geometrySup ω hn hl
    S.val.edges ∩ T.val.edges ⊆ (S ⊔ T).val.edges := by
  letI := geometrySup ω hn hl
  let E := sortableTriEquiv ω hn hl
  obtain ⟨x,rfl⟩ := E.surjective S
  obtain ⟨y,rfl⟩ := E.surjective T
  have hf := fullWord_of_nodup_length hn hl
  obtain ⟨z,exactInv,hz,xz,yz,lub⟩ := sortable_join_exact hf x.property y.property
  let t : {v // Coxeter.sortable ω v} := ⟨z,hz⟩
  have weak (a b : {v // Coxeter.sortable ω v}) : weak (csB n) a.val b.val ↔ E a≤E b :=
    registered_weak_iff_up_path ω hf a.property b.property
  have eq : E x ⊔ E y=E t := by
    apply le_antisymm (sup_le ((weak x t).mp xz) ((weak y t).mp yz))
    obtain ⟨w,e⟩ := E.surjective (E x⊔E y)
    rw [←e]
    exact (weak t w).mp (lub _ ((weak x w).mpr (e ▸ le_sup_left)) ((weak y w).mpr (e ▸ le_sup_right)))
  rw [eq]
  exact merged_chords hf x.property y.property xz exactInv
end Reading

namespace Reading
open Polygon Local Polygon.SignedMarks
theorem anchored_linear {n : ℕ} (ω : List (Fin n)) (hn : ω.Nodup) (hl : ω.length=n)
    (p : ℕ→SignedTri ω) (m pivot : ℕ)
    (step : ∀ i < m, Named pivot (p i) (p (i+1))) :
    (p 0,p m)∈linearIntervalPairs geometricOrder := by
  classical
  letI := geometrySup ω hn hl
  letI := signedTri_finite ω
  letI := Fintype.ofFinite (SignedTri ω)
  letI := Fintype.toLocallyFiniteOrder (α:=SignedTri ω)
  have cover (i) (hi : i < m) : p i ⋖ p (i+1) := by
    obtain ⟨q,ex,_⟩ := step i hi
    exact (geom_cover_iff ω hn hl _ _).mpr
      ((exchange_rise (Nat.zero_lt_succ n) (reading_arcs ω) (p i).property (p (i+1)).property).mpr ⟨q,ex⟩)
  have along (i j) (ij : i≤j) (jm : j ≤ m) : p i≤p j := by
    induction j with
    | zero => rw [show i=0 by omega]
    | succ j ih =>
      rcases lt_or_eq_of_le ij with less|rfl
      · exact (ih (by omega) (by omega)).trans (cover j (by omega)).le
      · exact le_rfl
  refine ⟨along 0 m (by omega) le_rfl,(linear_iff_avoids_joins cover).mpr ?_⟩
  intro i im B cov other j ij jm joinEq
  let X := p i
  let A := p (i+1)
  let k := j-i
  have pos : 0 < k := by dsimp [k]; omega
  have ha := (geom_cover_iff ω hn hl _ _).mp (cover i im)
  have hb := (geom_cover_iff ω hn hl _ _).mp cov
  have endMark (d : Fork.Index X A B) : d.val.val∈(p j).val.edges := by
    rw [joinEq]
    exact common_chord_join ω hn hl A B ⟨d.val.property.2,d.property⟩
  let f (t : ℕ) : InFace (h:=n+1) (Fork.marks X A B) := by
    let ix := i+min t k
    have l : i ≤ ix := Nat.le_add_right i _
    have r : ix ≤ j := by dsimp [ix,k]; omega
    refine ⟨⟨(p ix).val,fun d => ?_⟩,(p ix).property⟩
    exact common_chord_directed (along i ix l (r.trans jm)) (along ix j r jm)
      d.val.property.1 (endMark d)
  have at0 : f 0=Fork.initial X A B := by
    apply Subtype.ext; apply Subtype.ext
    change (p (i+min 0 k)).val=(p i).val
    simp
  have at1 : f 1=Fork.left X A B := by
    apply Subtype.ext; apply Subtype.ext
    change (p (i+min 1 k)).val=(p (i+1)).val
    rw [min_eq_left (by omega)]
  have named (t) (ht : t < k) : Named pivot (wholeOfFace (f t)) (wholeOfFace (f (t+1))) := by
    change Named pivot (p (i+min t k)) (p (i+min (t+1) k))
    rw [min_eq_left ht.le,min_eq_left (by omega)]
    exact step (i+t) (by dsimp [k] at ht; omega)
  have compare : ambient B (wholeOfFace (f k)) := by
    change B≤p (i+min k k)
    rw [min_self,show i+k=j by dsimp [k]; omega,joinEq]
    exact le_sup_right
  exact other (Fork.no_rejoin (Nat.zero_lt_succ n) (reading_arcs ω) X A B ha hb f pos at0 at1 named compare).symm
end Reading

namespace Reading
open Polygon Local Polygon.SignedMarks
def signedOfModel {n} {ω : List (Fin n)} (T : localModel (2*n+1) (upper ω) true) : SignedTri ω :=
  ⟨T.val,fun a b h => T.property rfl (a,b) h⟩
theorem anchored_walk_linear {n : ℕ} (ω : List (Fin n)) (hn : ω.Nodup) (hl : ω.length=n)
    {X Y : localModel (2*n+1) (upper ω) true} {w pivot} (walk : Walk X w Y)
    (shared : ∀ e∈w,e.2.testBit pivot=true) :
    (signedOfModel X,signedOfModel Y)∈linearIntervalPairs geometricOrder := by
  have seq {S T : localModel (2*n+1) (upper ω) true} {path} (wp : Walk S path T)
      (co : ∀ e∈path,e.2.testBit pivot=true) :
      ∃ f : ℕ→SignedTri ω, f 0=signedOfModel S ∧ f path.length=signedOfModel T ∧
      ∀ i < path.length, Named pivot (f i) (f (i+1)) := by
    induction wp with
    | nil A => exact ⟨fun _ => signedOfModel A,rfl,rfl,by simp⟩
    | @cons S T U tail q ex wt ih =>
      obtain ⟨g,g₀,gn,ge⟩ := ih (fun e he => co _ (List.mem_cons_of_mem _ he))
      let f : ℕ→SignedTri ω
        | 0 => signedOfModel S
        | i+1 => g i
      refine ⟨f,rfl,gn,?_⟩
      intro i hi
      cases i with
      | zero =>
        change Named pivot (signedOfModel S) (g 0)
        rw [g₀]
        exact ⟨q,ex,(rule_label (u:=upper ω) q pivot).mp (co _ (.head _))⟩
      | succ i =>
        exact ge i (by simpa using hi)
  obtain ⟨f,f₀,fn,moves⟩ := seq walk shared
  simpa only [f₀,fn] using anchored_linear ω hn hl f w.length pivot moves
end Reading

namespace Polygon
open Local Reading
theorem reading_linear_anchors {n d} (ω : List (Fin n)) (nd : ω.Nodup) (len : ω.length=n) :
    HasLinearAnchors (2*n+1) (upper ω) true d := by
  apply hasLinearAnchors_of_masks
  intro X Y w _ path _ h
  obtain ⟨p,mask⟩ := h
  have line := anchored_walk_linear ω nd len path mask
  exact ⟨line.1,fun a b=>line.2 (signedOfModel a) (signedOfModel b)⟩
private theorem down_linear {n d u} (arc : OppositeArcs (n+1) u) (first : u 1=false) :
    HasLinearAnchors (2*n+1) u true d := by
  obtain ⟨ω,nd,len,values⟩ := realizes_arcs arc first
  let adjust : ArcChange (2*n+1) u (upper ω) := ⟨fun k _ hi=>(values k hi.le).symm⟩
  exact adjust.linear_anchors (reading_linear_anchors ω nd len)
theorem central_linear_anchors {n d u} (hn : 0<n) (arc : OppositeArcs (n+1) u) :
    HasLinearAnchors (2*(n+1)-1) u true d := by
  have size : 2*(n+1)-1=2*n+1 := by omega
  rw [size]
  by_cases bot : u 1=false
  · exact down_linear arc bot
  · have top : u 1=true := by cases k : u 1 <;> simp_all
    let v (x : ℕ) := !(u x)
    let z := CellCoordinates.normalizeArc (2*n+1) v
    have sh : OppositeArcs (n+1) z := by
      refine ⟨by simp [z,CellCoordinates.normalizeArc],by simp [z,size,CellCoordinates.normalizeArc],?_⟩
      intro x xl xm
      have a := arc.opposite x xl xm
      rw [size] at a xm ⊢
      simp only [z,CellCoordinates.normalizeArc,if_neg (by omega : ¬(x=0 ∨ 2*n+1≤x)),
        if_neg (by omega : ¬(2*n+1-x=0 ∨ 2*n+1≤2*n+1-x)),v,a,Bool.not_not]
    have z1 : z 1=false := by simp [z,CellCoordinates.normalizeArc,v,top,show ¬2*n+1≤1 by omega]
    have lin := down_linear (d:=d) sh z1
    have raw := (CellCoordinates.normalize_change (2*n+1) v).linear_anchors lin
    have turn : OpposingBanks (2*n+1) u v := fun _ _=>rfl
    exact turn.linear_anchors raw
end Polygon

namespace Local
open Polygon Reading
def ProperSpans (M : ℕ) (u : ℕ→Bool) (c : Bool) : Set (localModel M u c × localModel M u c) :=
  {z | z.1≠z.2 ∧ z∈linearIntervalPairs modelOrder ∧ Spanning z.1.val z.2.val}
theorem total_two_lengths {M u c r} (pos : 0<r)
    (chain : ∀ X Y : localModel M u c, (X,Y)∈linearIntervalPairs modelOrder → ∃! w,Walk X w Y)
    (outside : ∀ d, 0<d → d≠r → d≠r+1 → (LinearSpans M u c d).ncard=0) :
    (ProperSpans M u c).ncard=(LinearSpans M u c r).ncard+(LinearSpans M u c (r+1)).ncard := by
  haveI := model_finite M u c
  have ne {d} (hd : 0<d) {z} (h : z∈LinearSpans M u c d) : z∈ProperSpans M u c := by
    obtain ⟨l,s,w,path,len⟩ := h
    refine ⟨?_,l,s⟩
    intro e
    obtain ⟨_,_,only⟩ := chain _ _ l
    have nil : Walk z.1 [] z.2 := e ▸ .nil _
    have same := (only _ path).trans (only _ nil).symm
    simp [same] at len
    omega
  have eq : ProperSpans M u c=LinearSpans M u c r ∪ LinearSpans M u c (r+1) := by
    ext z; constructor
    · rintro ⟨neq,lin,sp⟩
      obtain ⟨w,path,_⟩ := chain _ _ lin
      have hd : 0<w.length := by
        apply List.length_pos_iff.mpr; intro e; subst w
        have nil_eq {X Y : localModel M u c} (w : Walk X [] Y) : X=Y := by cases w; rfl
        exact neq (nil_eq path)
      have mem : z∈LinearSpans M u c w.length := ⟨lin,sp,w,path,rfl⟩
      by_cases first : w.length=r
      · exact .inl (first ▸ mem)
      by_cases second : w.length=r+1
      · exact .inr (second ▸ mem)
      exact False.elim (((Set.ncard_pos (Set.toFinite _)).mpr ⟨z,mem⟩).ne' (outside _ hd first second))
    · intro hz; exact hz.elim (ne pos) (ne (by omega))
  have dis : Disjoint (LinearSpans M u c r) (LinearSpans M u c (r+1)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨lin,_,w,hw,lw⟩ ⟨_,_,v,hv,lv⟩
    obtain ⟨_,_,only⟩ := chain _ _ lin
    have eq := congrArg List.length ((only _ hw).trans (only _ hv).symm)
    omega
  exact eq ▸ Set.ncard_union_eq dis
theorem ordinary_total_spanning {r u} (hr : 0<r) :
    (ProperSpans (r+2) u false).ncard=if r=1 then 1 else 2 := by
  haveI := model_finite (r+2) u false
  have counted (d) (hd : 0<d) : (LinearSpans (r+2) u false d).ncard=
      if d=r then (if r=1 then 1 else 2) else 0 := by
    simpa using (ordinary_linear_spanning (u:=u) (M:=r+2) (by omega) hd)
  rw [total_two_lengths hr (fun X Y => (ordinary_walk_iff X Y).mp)
    (fun d hd ne _ => by rw [counted d hd,if_neg ne]),
    counted r hr,counted (r+1) (by omega)]
  simp
theorem central_linear_spanning {r d u} (hr : 2≤r) (hd : 0<d) (arc : OppositeArcs (r+1) u) :
    (LinearSpans (2*r+1) u true d).ncard=(if r=2 ∧ d=3 then 1 else 0) +
      (if d=r then r+1 else if d=r+1 then r-1 else 0) := by
  have lin := central_linear_anchors (d:=d) (by omega : 0<r) arc
  have out := linearSpans_card (c:=true) (r:=r) (d:=d) (fun _ => arc)
  change (LinearSpans (2*r+1) u true d).ncard=
    (if true=true ∧ r=2 ∧ d=3 then 1 else 0) +
    (LinearSpans (2*(r+1)-1) u true d ∩ AnchoredEnds (2*(r+1)-1) u true d).ncard at out
  rw [←anchored_eq_linearPart lin, central_endpoint_card hr hd arc lin] at out
  simpa only [true_and] using out
theorem central_total_spanning {r u} (hr : 0<r) (arc : OppositeArcs (r+1) u) :
    (ProperSpans (2*r+1) u true).ncard=if r=1 then 1 else 2*r + (if r=2 then 1 else 0) := by
  haveI := model_finite (2*(r+1)-1) u true
  have chain (X Y : localModel (2*r+1) u true) := (central_walk_iff (by omega : 0<r+1) arc X Y).mp
  by_cases one : r=1
  · subst r
    have count (d) (hd : 0<d) : (LinearSpans 3 u true d).ncard=if d=1 then 1 else 0 :=
      rank_one_endpoints hd true (fun _ => arc)
    rw [total_two_lengths hr chain (fun d hd ne _ => by apply (count d hd).trans;rw [if_neg ne])]
    exact congrArg₂ (·+·) (count 1 (by decide)) (count 2 (by decide))
  have high : 2≤r := by omega
  have count (d) (hd : 0<d) := central_linear_spanning high hd arc
  rw [total_two_lengths hr chain (fun d hd ne next => by
    rw [count d hd,if_neg (show ¬(r=2 ∧ d=3) by omega),if_neg ne,if_neg next]),
    count r hr,count (r+1) (by omega)]
  split_ifs <;> omega
end Local

namespace Polygon.SignedMarks
open Reading Local
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
def ExactMarks (D : Marks ι (2*h-1) u) (X Y : Whole (2*h-1) u) :=
  X.val.edges ∩ Y.val.edges=Set.range D.chord
def ExteriorPairs (D : Marks ι (2*h-1) u) : Set (Whole (2*h-1) u × Whole (2*h-1) u) :=
  {z | z.1≠z.2 ∧ z∈linearIntervalPairs ambient ∧ ExactMarks D z.1 z.2}
private theorem factor_coord_mem (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (X : InFace D)
    (r : S.Representatives arc) {e} : e∈(S.orbitEquiv hh arc X r).val.edges ↔
    e∈X.val.val.edges ∧ ∀ i, @onBank (2*h-1) u (D.chord i) (r.val i) e := Iff.rfl
noncomputable def onlyFactorEquiv (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (base : InFace D)
    (fixed : ∀ t, t≠r → Subsingleton (S.Factor arc t)) : InFace D ≃ S.Factor arc r := by
  classical
  let E := S.orbitEquiv hh arc
  apply E.trans
  apply Equiv.ofBijective (fun g=>g r)
  constructor
  · intro g k same;funext t
    by_cases eq : t=r
    · subst t;exact same
    · exact (fixed t eq).elim _ _
  · intro b;exact ⟨Function.update (E base) r b,Function.update_self ..⟩
private theorem representative_edge (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (X : InFace D) {e} (mem : e∈X.val.val.edges) :
    ∃ r : S.Representatives arc, ∃ g, g∈(S.orbitEquiv hh arc X r).val.edges ∧
      (g=e ∨ g=mirror (2*h-1) e) := by
  classical
  let s (i : ι) := decide (@onBank (2*h-1) u (D.chord i) true e)
  have banks (i : ι) : @onBank (2*h-1) u (D.chord i) (s i) e := by
    by_cases z : @onBank (2*h-1) u (D.chord i) true e
    · simpa [s,z] using z
    · have b := (bank_split (X.val.val.compatible _ (X.val.property i) _ mem)).resolve_left z
      simpa [s,z] using b
  by_cases direct : S.Primary arc s
  · exact ⟨⟨s,direct⟩,e,⟨mem,banks⟩,Or.inl rfl⟩
  · have other : S.Primary arc (S.sector arc s) := by unfold Primary at *;rw [S.sector_invol hh arc];omega
    have v := X.val.val.valid _ mem
    have a := (S.region_iff hh arc s (by have := v.1;have := v.2;omega : e.1<2*h)).mpr (fun i=>(banks i).1)
    have b := (S.region_iff hh arc s (by have := v.2;omega : e.2<2*h)).mpr (fun i=>(banks i).2)
    exact ⟨⟨_,other⟩,mirror _ e,⟨X.property e.1 e.2 mem,fun i=>⟨b i,a i⟩⟩,Or.inr rfl⟩
private theorem common_inside_all (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (X Y Z : InFace D)
    (all : ∀ r : S.Representatives arc, (S.orbitEquiv hh arc X r).val.edges ∩
      (S.orbitEquiv hh arc Y r).val.edges ⊆ (S.orbitEquiv hh arc Z r).val.edges) :
    X.val.val.edges ∩ Y.val.val.edges ⊆ Z.val.val.edges := by
  rintro e ⟨hx,hy⟩
  obtain ⟨r,g,mem,which⟩ := S.representative_edge hh arc X hx
  have source := (S.factor_coord_mem hh arc X r).mp mem
  have y : g∈Y.val.val.edges := by rcases which with rfl|rfl;exact hy;exact Y.property e.1 e.2 hy
  have z := all r ⟨mem,(S.factor_coord_mem hh arc Y r).mpr ⟨y,source.2⟩⟩
  have there := ((S.factor_coord_mem hh arc Z r).mp z).1
  rcases which with rfl|rfl
  · exact there
  · have copy := Z.property (2*h-1-e.2) (2*h-1-e.1) there
    change mirror _ (mirror _ e)∈Z.val.val.edges at copy
    rwa [mirror_back (X.val.val.valid _ hx)] at copy
private theorem compressed_common {M v V m} (C : CellCoordinates M V m) (X Y Z : CellTri M v V)
    (span : Spanning (C.restrict X) (C.restrict Y)) : X.edges ∩ Y.edges ⊆ Z.edges := by
  rintro e ⟨hx,hy⟩
  obtain ⟨ve,a,b⟩ := X.valid _ hx
  have valid := C.valid_index ve a b
  have back := C.remap ve a b
  have lx : CellCoordinates.mapPair C.index e∈(C.restrict X).edges := ⟨valid,by rwa [back]⟩
  have ly : CellCoordinates.mapPair C.index e∈(C.restrict Y).edges := ⟨valid,by rwa [back]⟩
  have bd := span _ lx ly
  have z := (C.restrict Z).maximal _ valid (fun f hf=>bd.2 _ ((C.restrict Z).valid _ hf))
  simpa only [back] using z.2
theorem exact_iff_compressed (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (L R : InFace D) (orig : ExactMarks D (wholeOfFace L) (wholeOfFace R))
    (r : S.Representatives arc) (fixed : ∀ t, t≠r → Subsingleton (S.Factor arc t))
    {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) (X Y : InFace D) :
    ExactMarks D (wholeOfFace X) (wholeOfFace Y) ↔
      Spanning (C.restrict (D.restrict X.val r.val)) (C.restrict (D.restrict Y.val r.val)) := by
  constructor
  · intro ex e hx hy
    let g := CellCoordinates.mapPair C.label e
    obtain ⟨j,eq⟩ : g∈Set.range D.chord := ex ▸ (show g∈(wholeOfFace X).val.edges∩(wholeOfFace Y).val.edges from ⟨hx.2.1,hy.2.1⟩)
    refine ⟨hx.1,?_⟩
    intro f vf cr
    have valid := C.valid_label vf
    have avoid := cut_safe (d:=D.chord j) (r.val j) (e:=CellCoordinates.mapPair C.label f) ⟨valid.2.1 j,valid.2.2 j⟩
    rw [eq] at avoid
    exact avoid ((C.map_cross_iff u hx.1 vf).mpr cr)
  · intro span
    have covers (Z : InFace D) : X.val.val.edges∩Y.val.val.edges⊆Z.val.val.edges := by
      apply S.common_inside_all hh arc X Y Z
      intro t
      by_cases hit : t=r
      · subst t
        exact compressed_common C (D.restrict X.val r.val) (D.restrict Y.val r.val) (D.restrict Z.val r.val) span
      · have sides := (fixed t hit).elim (S.orbitEquiv hh arc X t) (S.orbitEquiv hh arc Z t)
        rw [←sides];exact Set.inter_subset_left
    apply Set.Subset.antisymm
    · intro e mem;exact orig ▸ (show e∈(wholeOfFace L).val.edges∩(wholeOfFace R).val.edges from ⟨covers L mem,covers R mem⟩)
    · rintro e ⟨j,rfl⟩;exact ⟨X.val.property j,Y.val.property j⟩
end Polygon.SignedMarks

namespace Polygon.SignedMarks
open Reading Local
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
noncomputable def normalizedFactor (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    S.Factor arc r ≃ localModel m (CellCoordinates.normalizeArc m (u ∘ C.label)) (S.centralFlag arc r) := by
  classical
  let adj := CellCoordinates.normalize_change m (u ∘ C.label)
  apply ((C.equiv u).trans adj.equiv).subtypeEquiv
  intro A
  by_cases fix : S.sector arc r.val=r.val
  · have equiv := C.symmetric_iff (fun _=>S.fixed_stable hh arc fix) A
    simp only [centralFlag,decide_eq_true_eq.mpr fix,invariant,forall_true_left]
    exact ⟨fun good e mem => (equiv.mp (good fix)) e.1 e.2 mem,
      fun good _ => equiv.mpr (fun a b mem=>good (a,b) mem)⟩
  · simp only [centralFlag,decide_eq_false_iff_not.mpr fix,invariant,reduceCtorEq,IsEmpty.forall_iff]
    exact ⟨fun _=>trivial,fun _ nh=>False.elim (fix nh)⟩
theorem normalized_order (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m)
    (A B : S.Factor arc r) :
    S.factorOrder arc r A B ↔ modelOrder (S.normalizedFactor hh arc r C A) (S.normalizedFactor hh arc r C B) :=
  (C.path_iff A.val B.val).trans ((CellCoordinates.normalize_change m (u ∘ C.label)).path_iff _ _)
private theorem reg_spans {m u v} (change : ArcChange m u v) (A B : Triangulation m u) :
    Spanning (change.move A) (change.move B) ↔ Spanning A B := by
  let back : ArcChange m v u := ⟨fun a b c=>(change.inside a b c).symm⟩
  exact ⟨fun span=>changed_spanning (X:=change.move A) (Y:=change.move B) rfl rfl (fun a b=>back.cross_iff a b) span,
    fun span=>changed_spanning (X:=A) (Y:=B) rfl rfl (fun a b=>change.cross_iff a b) span⟩
private theorem only_order (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (r : S.Representatives arc) (fixed : ∀ t, t≠r → Subsingleton (S.Factor arc t)) (X Y : InFace D) :
    ambient (wholeOfFace X) (wholeOfFace Y) ↔ S.factorOrder arc r (S.orbitEquiv hh arc X r) (S.orbitEquiv hh arc Y r) := by
  change Relation.ReflTransGen UpFlip X.val.val Y.val.val ↔ _
  rw [S.orbit_path hh arc X Y]
  constructor
  · intro all;exact all r
  · intro hr t
    by_cases eq : t=r
    · subst t;exact hr
    · rw [(fixed t eq).elim (S.orbitEquiv hh arc X t) (S.orbitEquiv hh arc Y t)]
private theorem whole_injective : Function.Injective (@wholeOfFace ι h u D) := by
  intro x y eq;exact Subtype.ext (Subtype.ext (congrArg (fun T : Whole (2*h-1) u=>T.val) eq))
private def inFaceOfEdges {A : Whole (2*h-1) u} (edges : Set.range D.chord⊆A.val.edges) : InFace D :=
  ⟨⟨A.val,fun i=>edges ⟨i,rfl⟩⟩,A.property⟩
private noncomputable def facePairEquiv :
    {z // z∈ExteriorPairs D} ≃ {w : InFace D × InFace D // (wholeOfFace w.1,wholeOfFace w.2)∈ExteriorPairs D} where
  toFun z := by
    have g := z.property.2.2
    let X := inFaceOfEdges (A:=z.val.1) (D:=D) (fun e he=>(show e∈z.val.1.val.edges∩z.val.2.val.edges from g.symm ▸ he).1)
    let Y := inFaceOfEdges (A:=z.val.2) (D:=D) (fun e he=>(show e∈z.val.1.val.edges∩z.val.2.val.edges from g.symm ▸ he).2)
    exact ⟨(X,Y),z.property⟩
  invFun w := ⟨(wholeOfFace w.val.1,wholeOfFace w.val.2),w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
noncomputable def exteriorOrderEquiv (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (L R : InFace D) (orig : ExactMarks D (wholeOfFace L) (wholeOfFace R))
    (r : S.Representatives arc) (fixed : ∀ t, t≠r → Subsingleton (S.Factor arc t))
    {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    {z // z∈ExteriorPairs D} ≃ {z // z∈ProperSpans m (CellCoordinates.normalizeArc m (u ∘ C.label)) (S.centralFlag arc r)} := by
  let E := (S.onlyFactorEquiv hh arc r L fixed).trans (S.normalizedFactor hh arc r C)
  have ne (x y : InFace D) : wholeOfFace x≠wholeOfFace y ↔ E x≠E y := by
    rw [Function.Injective.ne_iff whole_injective,E.injective.ne_iff]
  have ord (x y : InFace D) : ambient (wholeOfFace x) (wholeOfFace y) ↔ modelOrder (E x) (E y) :=
    (S.only_order hh arc r fixed x y).trans (S.normalized_order hh arc r C _ _)
  apply facePairEquiv.trans
  apply (E.prodCongr E).subtypeEquiv
  rintro ⟨x,y⟩
  have line := (common_face_linear x y).trans (linear_interval_equiv E ord x y)
  have sp := (S.exact_iff_compressed hh arc L R orig r fixed C x y).trans
    (reg_spans (CellCoordinates.normalize_change m (u ∘ C.label)) _ _).symm
  exact and_congr (ne x y) (and_congr line sp)
noncomputable def exteriorOrderOfReference (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (A B : Whole (2*h-1) u) (orig : ExactMarks D A B)
    (r : S.Representatives arc) (fixed : ∀ t, t≠r → Subsingleton (S.Factor arc t))
    {m} (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) m) :
    {z // z∈ExteriorPairs D} ≃ {z // z∈ProperSpans m (CellCoordinates.normalizeArc m (u ∘ C.label)) (S.centralFlag arc r)} :=
  S.exteriorOrderEquiv hh arc
    (inFaceOfEdges (A:=A) (D:=D) (fun e he=>(show e∈A.val.edges∩B.val.edges from orig.symm ▸ he).1))
    (inFaceOfEdges (A:=B) (D:=D) (fun e he=>(show e∈A.val.edges∩B.val.edges from orig.symm ▸ he).2))
    orig r fixed C
end Polygon.SignedMarks

namespace Polygon
open Reading
variable {h : ℕ} {u : ℕ→Bool}
theorem SignedMarks.primary_or {ι} [Finite ι] {D : Marks ι (2*h-1) u} (S : SignedMarks D) (hh : 0<h)
    (arc : OppositeArcs h u) (s : ι→Bool) : S.Primary arc s ∨ S.Primary arc (S.sector arc s) := by
  unfold SignedMarks.Primary; rw [S.sector_invol hh arc]; exact le_total ..
def supported {M u} (X Y : Triangulation M u) (V W : ℕ→Prop) :=
  ∀ e∈X.edges, e∉Y.edges → (V e.1 ∧ V e.2) ∨ (W e.1 ∧ W e.2)
theorem one_active_orbit (hh : 0<h) (arc : OppositeArcs h u) (T U : SignedMarks.Whole (2*h-1) u)
    (diff : T≠U) (lin : (T,U)∈linearIntervalPairs SignedMarks.ambient) :
    let D := commonMarks T.val U.val
    let S := commonSymmetry T U
    let R := fun s => region (2*h-1) u D.chord s
    ∃ r : S.Representatives arc, D.restrict (commonLeft T.val U.val) r.val≠D.restrict (commonRight T.val U.val) r.val ∧
      (∀ t, t≠r.val → t≠S.sector arc r.val → D.restrict (commonLeft T.val U.val) t=D.restrict (commonRight T.val U.val) t) ∧
      supported T.val U.val (R r.val) (R (S.sector arc r.val)) ∧ supported U.val T.val (R r.val) (R (S.sector arc r.val)) := by
  classical
  let D := commonMarks T.val U.val
  let S := commonSymmetry T U
  let L := commonSignedLeft T U; let R := commonSignedRight T U
  let E := S.orbitEquiv hh arc
  have ex : ∃ r, E L r≠E R r := by
    by_contra! no
    exact diff (Subtype.ext (congrArg (fun x : SignedMarks.InFace D => x.val.val) (E.injective (funext no))))
  obtain ⟨r,changed⟩ := ex
  have only := ((common_chain_iff hh arc T U).mp lin).2
  have outside (t) (tr : t≠r.val) (op : t≠S.sector arc r.val) : D.restrict L.val t=D.restrict R.val t := by
    have byrepr (q : S.Representatives arc) (ne : q.val≠r.val) : D.restrict L.val q.val=D.restrict R.val q.val := by
      apply congrArg Subtype.val (a₁:=E L q) (a₂:=E R q)
      by_contra no
      exact ne (congrArg Subtype.val (only no changed))
    rcases S.primary_or hh arc t with a|b
    · exact byrepr ⟨t,a⟩ tr
    · have eq : S.sector arc t≠r.val := by
        intro e; apply op; simpa [S.sector_invol hh arc] using congrArg (S.sector arc) e
      have other := byrepr ⟨_,b⟩ eq
      have sym (Z : SignedMarks.InFace D) :=
        (S.coherent_pieces hh arc (D.equiv Z.val)).mp ((S.coherent_iff hh arc Z.val).mpr Z.property) (S.sector arc t)
      have both := (sym L).symm.trans ((congrArg (S.mirrorPiece hh arc) other).trans (sym R))
      change D.restrict L.val (S.sector arc (S.sector arc t))=D.restrict R.val (S.sector arc (S.sector arc t)) at both
      exact (congrArg (fun z => D.restrict L.val z=D.restrict R.val z) (S.sector_invol hh arc t)) ▸ both
  have confinement (X Y : SignedMarks.InFace D) (same : ∀ t, t≠r.val → t≠S.sector arc r.val →
      D.restrict X.val t=D.restrict Y.val t) :
      supported X.val.val Y.val.val (region (2*h-1) u D.chord r.val) (region (2*h-1) u D.chord (S.sector arc r.val)) := by
    intro e he ne
    let t (i) := decide (@onBank (2*h-1) u (D.chord i) true e)
    have ok (i) : @onBank (2*h-1) u (D.chord i) (t i) e := by
      by_cases ht : @onBank (2*h-1) u (D.chord i) true e
      · simpa [t,ht] using ht
      · simpa [t,ht] using (bank_split (X.val.val.compatible _ (X.val.property i) e he)).resolve_left ht
    have both : region (2*h-1) u D.chord t e.1 ∧ region (2*h-1) u D.chord t e.2 :=
      ⟨fun i => (ok i).1,fun i => (ok i).2⟩
    by_cases a : t=r.val
    · exact .inl (a ▸ both)
    by_cases b : t=S.sector arc r.val
    · exact .inr (b ▸ both)
    have mem : e∈(D.restrict X.val t).edges := ⟨he,ok⟩
    rw [same t a b] at mem; exact (ne mem.1).elim
  exact ⟨r,fun eq => changed (Subtype.ext eq),outside,confinement L R outside,
    confinement R L (fun t a b => (outside t a b).symm)⟩
end Polygon

namespace Polygon
open Reading
noncomputable def cyclicEquiv {h u} (hh : 0<h) (arc : OppositeArcs h u) :
    SignedMarks.Whole (2*h-1) u ≃ Cyclic.CentrallySymmetric h :=
  (Equiv.subtypeEquivRight (fun _ => symmetric_iff_horizontal _)).trans (symmetricPolygonEquiv hh (rankedBoundary arc))
theorem pull_contains {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n) (T : WholeRank n u) :
    horizontalExterior arc s ⊆ T.val.edges ↔ faceEdges s ⊆ (cyclicEquiv (by omega) arc T).val.edges := by
  constructor
  · intro sub e he; exact ⟨face_valid s e he,sub ⟨e,he,rfl⟩⟩
  · rintro sub _ ⟨e,he,rfl⟩; exact (sub he).2
noncomputable def exteriorCompletionEquiv {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n)
    {ι : Type*} (D : Marks ι (2*(n+1)-1) u) (eq : Set.range D.chord=horizontalExterior arc s) :
    SignedMarks.InFace D ≃ {T : Cyclic.CentrallySymmetric (n+1) // faceEdges s ⊆ T.val.edges} := by
  let L := {T : WholeRank n u // horizontalExterior arc s ⊆ T.val.edges}
  let g : SignedMarks.InFace D ≃ L :=
    ⟨fun X => ⟨SignedMarks.wholeOfFace X,by rw [←eq]; rintro _ ⟨i,rfl⟩; exact X.val.property i⟩,
      fun X => ⟨⟨X.val.val,fun i => X.property (eq ▸ Set.mem_range_self i)⟩,X.val.property⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact g.trans (Equiv.subtypeEquiv (cyclicEquiv (by omega) arc) (pull_contains arc s))
theorem horizontal_reference_pair {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n)
    (T U : Cyclic.CentrallySymmetric (n+1)) (common : T.val.edges∩U.val.edges=faceEdges s) :
    ∃ (X Y : WholeRank n u), X.val.edges∩Y.val.edges=horizontalExterior arc s ∧
      cyclicEquiv (by omega) arc X=T ∧ cyclicEquiv (by omega) arc Y=U := by
  let E := cyclicEquiv (by omega) arc
  refine ⟨E.symm T,E.symm U,(common_relabel arc (E.symm T,E.symm U) s).mp ?_,E.apply_symm_apply T,E.apply_symm_apply U⟩
  change (E (E.symm T)).val.edges∩(E (E.symm U)).val.edges=_
  rwa [E.apply_symm_apply,E.apply_symm_apply]
end Polygon

namespace Polygon
open Reading
noncomputable def cyclicVertices {h} (P : RankedPolygon h) (V : ℕ→Prop) : Finset ℕ := by
  classical
  exact (Finset.range (2*h)).filter (fun x => V (P.rank x))
theorem mem_cyclicVertices {h} (P : RankedPolygon h) (V : ℕ→Prop) (x : ℕ) :
    x∈cyclicVertices P V ↔ x<2*h ∧ V (P.rank x) := by simp [cyclicVertices]
theorem cyclicVertices_card {h} (hh : 0<h) (P : RankedPolygon h) (V : ℕ→Prop) :
    (cyclicVertices P V).card=(CellCoordinates.vertices (2*h-1) V).card := by
  have same : horizontalVertices P (cyclicVertices P V)=CellCoordinates.vertices (2*h-1) V := by
    ext x
    rw [CellCoordinates.mem_vertices]; constructor
    · intro hx; obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨lim,inV⟩ := (mem_cyclicVertices P V y).mp hy
      exact ⟨by have := P.bound y lim; omega,inV⟩
    · rintro ⟨lim,inV⟩
      obtain ⟨y,yh,eq⟩ := P.onto x (by omega)
      exact Finset.mem_image.mpr ⟨y,(mem_cyclicVertices _ _ _).mpr ⟨yh,eq.symm ▸ inV⟩,eq⟩
  rw [←same,horizontalVertices_card _ _ (fun _ hx => ((mem_cyclicVertices _ _ _).mp hx).1)]
private theorem small_cell_eq {M u V} (A B : CellTri M u V) (small : (CellCoordinates.vertices M V).card≤3) : A=B := by
  classical
  have within (e : Chord) (a) (m : e∈(a : CellTri M u V).edges) :=
    let z := a.valid e m
    And.intro (CellCoordinates.mem_vertices.mpr ⟨z.1.1.le.trans z.1.2,z.2.1⟩)
      (CellCoordinates.mem_vertices.mpr ⟨z.1.2,z.2.2⟩)
  have no (e f : Chord) (he : e∈A.edges) (hf : f∈B.edges) : ¬Crosses M u e f := by
    intro cross
    let S := CellCoordinates.vertices M V
    obtain ⟨ab,_⟩ := (A.valid e he).1; obtain ⟨cd,_⟩ := (B.valid f hf).1
    have diff : e.1≠f.1 ∧ e.1≠f.2 ∧ e.2≠f.1 ∧ e.2≠f.2 := by
      unfold Crosses Alternates at cross
      refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> rw [eq] at cross <;> omega
    have sub : ({e.1,e.2,f.1,f.2} : Finset ℕ)⊆S := by
      intro v hv; simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact (within _ A he).1
      · exact (within _ A he).2
      · exact (within _ B hf).1
      · exact (within _ B hf).2
    have size := Finset.card_le_card sub
    have dd : ({e.1,e.2,f.1,f.2} : Finset ℕ).card=4 := by simp [ab.ne,cd.ne,diff.1,diff.2.1,diff.2.2.1,diff.2.2.2]
    rw [dd] at size; exact (by omega : ¬4≤(CellCoordinates.vertices M V).card) size
  apply CellTri.ext
  ext e
  constructor
  · intro he
    obtain ⟨v,h₁,h₂⟩ := A.valid e he
    exact B.maximal e v h₁ h₂ (fun f hf => no e f he hf)
  · intro he
    obtain ⟨v,h₁,h₂⟩ := B.valid e he
    exact A.maximal e v h₁ h₂ (fun f hf cr => no f e hf he (alternates_comm cr))
theorem cyclicVertices_large {ι h u} (hh : 0<h) (arc : OppositeArcs h u) {D : Marks ι (2*h-1) u}
    {s} {A B : D.Piece s} (ne : A≠B) :
    4≤(cyclicVertices (rankedBoundary arc) (region (2*h-1) u D.chord s)).card := by
  rw [cyclicVertices_card hh]; by_contra! small; exact ne (small_cell_eq A B (by omega))
theorem supported_cyclic {h u} (hh : 0<h) (arc : OppositeArcs h u) {T U : SignedMarks.Whole (2*h-1) u}
    {V W : ℕ→Prop} (support : supported T.val U.val V W) :
    let P := rankedBoundary arc
    supported (cyclicEquiv hh arc T).val (cyclicEquiv hh arc U).val (fun x => x∈cyclicVertices P V) (fun x => x∈cyclicVertices P W) := by
  dsimp only
  let P := rankedBoundary arc
  rintro ⟨a,b⟩ ⟨ve,present⟩ gone
  have missing : imageChord P.rank (a,b)∉U.val.edges := fun h => gone ⟨ve,h⟩
  obtain ⟨ab,bm⟩ := ve; change a<b at ab; change b≤2*h-1 at bm
  have bound : a<2*h ∧ b<2*h := by omega
  have unwrap (Z : ℕ→Prop)
      (H : Z (imageChord P.rank (a,b)).1 ∧ Z (imageChord P.rank (a,b)).2) :
      a∈cyclicVertices P Z ∧ b∈cyclicVertices P Z := by
    rw [mem_cyclicVertices,mem_cyclicVertices]
    change Z (min (P.rank a) (P.rank b)) ∧ Z (max (P.rank a) (P.rank b)) at H
    rcases le_total (P.rank a) (P.rank b) with ha|hb
    · rw [min_eq_left ha,max_eq_right ha] at H; exact ⟨⟨bound.1,H.1⟩,bound.2,H.2⟩
    · rw [min_eq_right hb,max_eq_left hb] at H; exact ⟨⟨bound.1,H.2⟩,bound.2,H.1⟩
  exact (support _ present missing).imp (unwrap V) (unwrap W)
theorem cyclic_region_safe {n u} (arc : OppositeArcs (n+1) u) (p : WholePair n u)
    (s : Common p.1.val p.2.val→Bool) :
    let P := rankedBoundary arc
    let V := cyclicVertices P (region (2*(n+1)-1) u (commonMarks p.1.val p.2.val).chord s)
    ∀ x∈V, ∀ y∈V, ∀ e∈cyclicCommon arc p, ¬Crosses (2*(n+1)-1) (fun _=>false) (x,y) e := by
  dsimp only
  let P := rankedBoundary arc
  intro x hx y hy e he cr
  obtain ⟨i,j⟩ := e
  obtain ⟨xb,xs⟩ := (mem_cyclicVertices _ _ _).mp hx
  obtain ⟨yb,ys⟩ := (mem_cyclicVertices _ _ _).mp hy
  have v := he.1.1
  obtain ⟨ij,bj⟩ := v
  change i<j at ij; change j≤2*(n+1)-1 at bj
  let e : Common p.1.val p.2.val := ⟨imageChord P.rank (i,j),he.1.2,he.2.2⟩
  have rel := (P.cross_iff xb yb (by omega : i<2*(n+1)) (by omega : j<2*(n+1))).mp
    (show Alternates x y i j by simpa [Crosses,position] using cr)
  have no := cut_safe (d:=e.val) (e:=(P.rank x,P.rank y)) (s e) ⟨xs e,ys e⟩
  by_cases ab : P.rank i ≤ P.rank j
  · rw [show e.val=(P.rank i,P.rank j) by simp [e,imageChord,orderedChord,min_eq_left ab,max_eq_right ab]] at no
    exact no (alternates_comm rel)
  · have ba := Nat.le_of_lt (lt_of_not_ge ab)
    rw [show e.val=(P.rank j,P.rank i) by simp [e,imageChord,orderedChord,min_eq_right ba,max_eq_left ba]] at no
    exact no (alternates_swap₁ (alternates_comm rel))
theorem cyclic_region_turn {h u ι} (hh : 0<h) (arc : OppositeArcs h u) {D : Marks ι (2*h-1) u} (S : SignedMarks D) (s) {x}
    (xh : x<2*h) : halfTurn h x∈cyclicVertices (rankedBoundary arc) (region (2*h-1) u D.chord (S.sector arc s)) ↔
      x∈cyclicVertices (rankedBoundary arc) (region (2*h-1) u D.chord s) := by
  let P := rankedBoundary arc
  have turnB : halfTurn h x<2*h := by unfold halfTurn; split <;> omega
  rw [mem_cyclicVertices,mem_cyclicVertices]
  exact and_congr ⟨fun _=>xh,fun _=>turnB⟩ (by rw [P.opposite xh]; exact S.region_iff hh arc s (P.bound _ xh))
end Polygon

namespace Polygon.SignedMarks
open Reading
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
private theorem nested_diameters {a c} (arc : OppositeArcs h u) (ac : a<c) (ch : c<h) :
    Crosses (2*h-1) u (a,2*h-1-a) (c,2*h-1-c) := by
  let q : Quad (2*h-1) := ⟨a,c,2*h-1-c,2*h-1-a,ac,by omega,by omega,by omega⟩
  apply (quadrilateral_crossings u q).2.2.mpr
  change u c ≠ u (2*h-1-c)
  rw [arc.opposite c (by omega) (by omega)]
  cases u c <;> decide
theorem diameters_cross (arc : OppositeArcs h u) {d e : Chord} (vd : Valid (2*h-1) d)
    (ve : Valid (2*h-1) e) (fd : mirror (2*h-1) d=d) (fe : mirror (2*h-1) e=e)
    (ne : d≠e) : Crosses (2*h-1) u d e := by
  obtain ⟨a,b⟩ := d; obtain ⟨c,z⟩ := e
  have eb : 2*h-1-a=b := congrArg Prod.snd fd
  have ez : 2*h-1-c=z := congrArg Prod.snd fe
  subst b; subst z
  obtain ⟨ab,_⟩ := vd; obtain ⟨cz,_⟩ := ve
  change a<2*h-1-a at ab;change c<2*h-1-c at cz
  rcases lt_trichotomy a c with ac|ac|ac
  · exact nested_diameters arc ac (by omega)
  · subst c;exact (ne rfl).elim
  · exact alternates_comm (nested_diameters arc ac (by omega))
omit [Finite ι] in
private theorem edges_sector (X : InFace D) {e} (mem : e∈X.val.val.edges) :
    ∃ s : ι→Bool, ∀ i, @onBank (2*h-1) u (D.chord i) (s i) e := by
  classical
  refine ⟨fun i=>if @onBank (2*h-1) u (D.chord i) true e then true else false,fun i=>?_⟩
  dsimp only
  split
  · assumption
  · exact (bank_split (X.val.val.compatible _ (X.val.property i) _ mem)).resolve_left (by assumption)
theorem nonfixed_preserves_diameter (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (X Y : InFace D) (r : S.Representatives arc) (nf : S.sector arc r.val≠r.val)
    (same : ∀ t, t≠r → S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t)
    {d} (dx : d∈X.val.val.edges) (fd : mirror (2*h-1) d=d) : d∈Y.val.val.edges := by
  classical
  by_contra dy
  obtain ⟨e,ey,fe⟩ := signed_diameter arc hh Y.val.val Y.property
  have vd := X.val.val.valid _ dx
  have cross := diameters_cross arc vd (Y.val.val.valid _ ey) fd fe (fun eq=>dy (eq ▸ ey))
  obtain ⟨s,ds⟩ := edges_sector X dx
  obtain ⟨t,et⟩ := edges_sector Y ey
  have eq : t=s := by by_contra ne; exact D.separate (Ne.symm ne) ds et cross
  subst t
  have a := (S.region_iff hh arc s (by have := vd.1;have := vd.2;omega : d.1<2*h)).mpr (fun i=>(ds i).1)
  have b := (S.region_iff hh arc s (by have := vd.2;omega : d.2<2*h)).mpr (fun i=>(ds i).2)
  have mirrored : ∀ i, @onBank (2*h-1) u (D.chord i) (S.sector arc s i) (mirror (2*h-1) d) :=
    fun i=>⟨b i,a i⟩
  rw [fd] at mirrored
  have fixed : S.sector arc s=s := by by_contra ne; exact D.separate ne mirrored et cross
  let k : S.Representatives arc := ⟨s,by unfold Primary;rw [fixed]⟩
  have ne : k≠r := by
    intro eq
    have vv : s=r.val := congrArg Subtype.val eq
    exact nf (vv ▸ fixed)
  have mem : d∈(S.orbitEquiv hh arc X k).val.edges := ⟨dx,ds⟩
  rw [same k ne] at mem
  exact dy mem.1
theorem nonfixed_cyclic_half (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (X Y : InFace D) (exactly : ExactMarks D (wholeOfFace X) (wholeOfFace Y))
    (r : S.Representatives arc) (nf : S.sector arc r.val≠r.val)
    (same : ∀ t, t≠r → S.orbitEquiv hh arc X t=S.orbitEquiv hh arc Y t) :
    ∃ i<h, diameterAt h i ∈
      (pullTri hh (rankedBoundary arc) X.val.val).edges ∩
      (pullTri hh (rankedBoundary arc) Y.val.val).edges ∧
      ((∀ x<2*h, region (2*h-1) u D.chord r.val ((rankedBoundary arc).rank x) → i ≤ x ∧ x ≤ i + h) ∨
       (∀ x<2*h, region (2*h-1) u D.chord r.val ((rankedBoundary arc).rank x) → x ≤ i ∨ i + h ≤ x)) := by
  classical
  let P := rankedBoundary arc
  have sx := pull_symmetric hh P X.val.val ((symmetric_iff_horizontal X.val.val).mp X.property)
  obtain ⟨i,⟨ih,di⟩,_⟩ := unique_diameter hh _ sx
  let d := imageChord P.rank (diameterAt h i)
  have dx : d∈X.val.val.edges := di.2
  have fd : mirror (2*h-1) d=d := by
    have op := P.antipodal i ih
    have bound := P.bound i (by omega)
    change mirror _ (orderedChord (P.rank i) (P.rank (i+h))) = orderedChord (P.rank i) (P.rank (i+h))
    rw [op]
    apply Prod.ext <;> dsimp [orderedChord,mirror] <;> omega
  have dy := S.nonfixed_preserves_diameter hh arc X Y r nf same dx fd
  have mark : d∈Set.range D.chord := exactly ▸ (show d∈(wholeOfFace X).val.edges ∩ (wholeOfFace Y).val.edges from ⟨dx,dy⟩)
  obtain ⟨j,mark⟩ := mark
  refine ⟨i,ih,⟨di,di.1,dy⟩,?_⟩
  let V x := x<2*h ∧ region (2*h-1) u D.chord r.val (P.rank x)
  have safe {x y} (vx : V x) (vy : V y) : ¬Alternates i (i+h) x y := by
    intro cross
    have raw := (P.cross_iff (a:=i) (b:=i+h) (x:=x) (y:=y) (by omega) (by omega) vx.1 vy.1).mp cross
    have sorted := positioned_sorted.mpr raw
    have banks : @onBank (2*h-1) u (D.chord j) (r.val j) (orderedChord (P.rank x) (P.rank y)) := by
      rcases le_total (P.rank x) (P.rank y) with xy|yx
      · simpa [onBank,orderedChord,min_eq_left xy,max_eq_right xy] using And.intro (vx.2 j) (vy.2 j)
      · simpa [onBank,orderedChord,min_eq_right yx,max_eq_left yx] using And.intro (vy.2 j) (vx.2 j)
    exact cut_safe (r.val j) banks (mark.symm ▸ (show Crosses (2*h-1) u d _ from sorted))
  by_cases inside : ∃ x, V x ∧ i < x ∧ x < i + h
  · obtain ⟨x,vx,ix,xh⟩ := inside
    left
    intro y yh yr
    have no := safe vx (show V y from ⟨yh,yr⟩)
    unfold Alternates at no
    omega
  · right
    intro x xh xr
    have no : ¬(i < x ∧ x < i + h) := fun b=>inside ⟨x,⟨xh,xr⟩,b⟩
    omega
end Polygon.SignedMarks

namespace Polygon
open Reading
def confinedTo {M} (T U : Half M) (V : Finset ℕ) :=
  ∀ e∈T.edges, e∉U.edges → e.1∈V ∧ e.2∈V
def orbitConfined {h} (T U : Half (2*h-1)) (V : Finset ℕ) :=
  supported T U (fun x => x∈V) (fun x => halfTurn h x∈V)
def safeCommon {M} (T U : Half M) (V : Finset ℕ) :=
  ∀ x∈V, ∀ y∈V, ∀ e∈T.edges∩U.edges, ¬Crosses M (fun _=>false) (x,y) e
def fixedSupport {h} (T U : Half (2*h-1)) (V : Finset ℕ) :=
  (∀ x∈V, halfTurn h x∈V) ∧ confinedTo T U V ∧ confinedTo U T V
def pairedSupport {h} (T U : Half (2*h-1)) (V : Finset ℕ) :=
  orbitConfined T U V ∧ orbitConfined U T V ∧
  ∃ i<h, diameterAt h i∈T.edges∩U.edges ∧
    ((∀ x∈V, i≤x ∧ x ≤ i+h) ∨ (∀ x∈V, x ≤ i ∨ i+h≤x))
theorem exists_cyclic_support {n u} (arc : OppositeArcs (n+1) u) (p : WholePair n u)
    (diff : p.1≠p.2) (lin : p∈linearIntervalPairs SignedMarks.ambient) :
    let T := (cyclicEquiv (by omega) arc p.1).val; let U := (cyclicEquiv (by omega) arc p.2).val
    ∃ V : Finset ℕ, 4≤V.card ∧ (∀ x∈V, x<2*(n+1)) ∧ safeCommon T U V ∧ (fixedSupport T U V ∨ pairedSupport T U V) := by
  classical
  dsimp only
  let h := n+1
  have hh : 0<h := by dsimp [h]; omega
  let P := rankedBoundary arc
  let S := commonSymmetry p.1 p.2
  let D := commonMarks p.1.val p.2.val
  let L := commonSignedLeft p.1 p.2; let R := commonSignedRight p.1 p.2
  let E := S.orbitEquiv hh arc
  let T := (cyclicEquiv hh arc p.1).val; let U := (cyclicEquiv hh arc p.2).val
  obtain ⟨r,change,rest,ab,ba⟩ := one_active_orbit hh arc p.1 p.2 diff lin
  let V (t) := cyclicVertices P (region (2*h-1) u D.chord t)
  let opp := S.sector arc r.val
  have positive : 4≤(V r.val).card := cyclicVertices_large hh arc change
  have bounded (t) {x} (mem : x∈V t) : x<2*h := ((mem_cyclicVertices _ _ _).mp mem).1
  refine ⟨V r.val,positive,fun x hx => bounded _ hx,cyclic_region_safe arc p r.val,?_⟩
  have left : supported T U (fun x => x∈V r.val) (fun x => x∈V opp) := supported_cyclic hh arc ab
  have right : supported U T (fun x => x∈V r.val) (fun x => x∈V opp) := supported_cyclic hh arc ba
  by_cases f : opp=r.val
  · left; rw [f] at left right
    exact ⟨fun x hx => (f ▸ (cyclic_region_turn hh arc S r.val (bounded _ hx)).mpr hx),
      fun e he ne => (left _ he ne).elim id id,fun e he ne => (right _ he ne).elim id id⟩
  · right
    have conv {x} (hx : x∈V opp) : halfTurn h x∈V r.val := by
      have h' := (cyclic_region_turn hh arc S opp (bounded _ hx)).mpr hx
      dsimp only [opp] at h'; rwa [S.sector_invol hh arc] at h'
    have lift {A B : Half (2*h-1)} (s : supported A B (fun x => x∈V r.val) (fun x => x∈V opp)) :
        orbitConfined A B (V r.val) := by
      intro e he ne
      exact (s _ he ne).imp_right (fun z => ⟨conv z.1,conv z.2⟩)
    refine ⟨lift left,lift right,?_⟩
    have exactM : SignedMarks.ExactMarks D (SignedMarks.wholeOfFace L) (SignedMarks.wholeOfFace R) := by
      ext e; exact ⟨fun he => ⟨⟨e,he⟩,rfl⟩,fun ⟨i,eq⟩ => eq ▸ i.property⟩
    have others (t) (tr : t≠r) : E L t=E R t := by
      by_contra ne
      exact tr (((common_chain_iff hh arc p.1 p.2).mp lin).2 ne (fun eq => change (congrArg Subtype.val eq)))
    obtain ⟨i,lim,ed,sides⟩ := S.nonfixed_cyclic_half hh arc L R exactM r f others
    exact ⟨i,lim,ed,sides.imp (fun a x hx => a x (bounded _ hx) ((mem_cyclicVertices _ _ _).mp hx).2)
      (fun b x hx => b x (bounded _ hx) ((mem_cyclicVertices _ _ _).mp hx).2)⟩
end Polygon

namespace Polygon.BoundaryHull
open CellCoordinates
variable {p m : ℕ} (A : BoundaryHull p m) (hp : 0<p)
abbrev Fibre (E : A.Exterior hp) := {T : Half (p+m) // E.val ⊆ T.edges}
def toFace (E : A.Exterior hp) (T : A.Fibre hp E) : (A.marks hp).Face :=
  ⟨T.val,fun i => T.property (E.property.choose_spec ▸ A.sides_outside hp E.property.choose i)⟩
theorem outside_toFace (E : A.Exterior hp) (T : A.Fibre hp E) :
    A.outsideEdges hp (A.toFace hp E T)=E.val := by
  let S := E.property.choose
  have eq : E.val=A.outsideEdges hp S := E.property.choose_spec
  change A.outsideEdges hp (A.toFace hp E T)=_
  refine Set.Subset.antisymm ?_ ?_
  · rintro e ⟨j,mem⟩
    rw [eq]
    have v := ((A.marks hp).restrict (A.toFace hp E T) (code (some j))).valid _ mem
    refine ⟨j,((A.marks hp).restrict S (code (some j))).maximal e v.1 v.2.1 v.2.2 ?_⟩
    intro f hf
    exact T.val.compatible _ mem.1 _ (T.property (eq ▸ (show f∈A.outsideEdges hp S from ⟨j,hf⟩)))
  · intro e mem
    obtain ⟨j,hj⟩ := eq ▸ mem
    exact ⟨j,T.property mem,hj.2⟩
noncomputable def fibreEquiv (E : A.Exterior hp) : A.Fibre hp E ≃ Half p where
  toFun T := (A.completions hp (A.toFace hp E T)).1
  invFun I := ⟨(A.fill hp E I).1,A.fill_contains hp E I⟩
  left_inv T := by
    apply Subtype.ext
    apply congrArg Subtype.val (a₁:=(A.fill hp E ((A.completions hp (A.toFace hp E T)).1))) (a₂:=A.toFace hp E T)
    apply (A.completions hp).injective
    apply Prod.ext
    · exact A.fill_inside hp E _
    · exact (A.outside_equal_iff hp _ _).mp ((A.fill_exterior hp E _).trans (A.outside_toFace hp E T).symm)
  right_inv I := A.fill_inside hp E I
theorem hub_labels {j : ℕ} (jp : j≤p) : (A.insideCoordinates hp).label j=A.vertex j := by
  let C := A.insideCoordinates hp
  have ord (i : Fin (p+1)) : C.label i∈A.vertexSet := (A.mem_vertexSet _).mpr
    ((A.hub_region hp _).mp (C.valid i (Nat.le_of_lt_succ i.isLt)).2)
  have mono : StrictMono (fun i : Fin (p+1) => C.label i) := fun a b lt =>
    C.monotone a b lt (Nat.le_of_lt_succ b.isLt)
  have eq := (Finset.orderEmbOfFin_unique A.vertexSet_card ord mono).trans
    (Finset.orderEmbOfFin_unique A.vertexSet_card (fun i : Fin (p+1) => (A.mem_vertexSet _).mpr ⟨i,rfl⟩) A.monotone_fin).symm
  exact congrFun eq ⟨j,by omega⟩
theorem side_iff_local_boundary (E : A.Exterior hp) {d : Chord} (vd : Valid p d) :
    mapPair (A.insideCoordinates hp).label d ∈ E.val ↔ Boundary p (fun _=>false) d := by
  let C := A.insideCoordinates hp
  constructor
  · intro he
    refine ⟨vd,?_⟩
    intro e ve cr
    obtain ⟨S,T,eq⟩ := E
    change mapPair C.label d∈S at he
    rw [eq] at he
    obtain ⟨j,mj⟩ := he
    have v := C.valid_label ve
    have inn : @onBank (p+m) (fun _=>false) (A.side j) (!(outward j)) (mapPair C.label e) :=
      ⟨v.2.1 j,v.2.2 j⟩
    exact opp_sides (outward j) (by simpa [marks,code] using mj.2 j) inn ((C.map_cross_iff _ vd ve).mpr cr)
  · intro bd
    obtain ⟨a,b⟩ := d
    obtain ⟨ab,bp⟩ := vd
    change a<b at ab; change b≤p at bp
    have al := A.hub_labels hp (show a≤p by omega); have bl := A.hub_labels hp bp
    simp only [mapPair,al,bl]
    rw [E.property.choose_spec]
    rcases (cyclic_boundary ab bp).mp bd with succ|⟨rfl,rfl⟩
    · let j : Fin (p+1) := ⟨a,by omega⟩
      exact (show A.side j=(A.vertex a,A.vertex b) by
        simp only [side,j,if_pos (show a<p by omega)]; rw [succ]) ▸ A.sides_outside hp E.property.choose j
    · simpa [side] using A.sides_outside hp E.property.choose (Fin.last b)
theorem fibre_mem (E : A.Exterior hp) (T : A.Fibre hp E) {d : Chord} (vd : Valid p d) :
    d∈(A.fibreEquiv hp E T).edges ↔ mapPair (A.insideCoordinates hp).label d∈T.val.edges := by
  let C := A.insideCoordinates hp
  have v := C.valid_label vd
  exact ⟨fun h => h.2.1,fun h => ⟨vd,h,fun j => ⟨v.2.1 j,v.2.2 j⟩⟩⟩
theorem common_iff_spanning (E : A.Exterior hp) (T U : A.Fibre hp E) :
    T.val.edges ∩ U.val.edges=E.val ↔ Spanning (A.fibreEquiv hp E T) (A.fibreEquiv hp E U) := by
  let C := A.insideCoordinates hp
  constructor
  · intro eq d ht hu
    have v := (A.fibreEquiv hp E T).valid _ ht
    exact (A.side_iff_local_boundary hp E v).mp (eq ▸ (show mapPair C.label d∈T.val.edges ∩ U.val.edges from
      ⟨(A.fibre_mem hp E T v).mp ht,(A.fibre_mem hp E U v).mp hu⟩))
  · intro span
    refine Set.Subset.antisymm ?_ (fun e he => ⟨T.property he,U.property he⟩)
    rintro e ⟨ht,hu⟩
    by_contra ne
    have v := T.val.valid e ht
    have endpoints := A.free_in_hub hp E (e:=e) ⟨v,ne,fun f hf => T.val.compatible _ ht _ (T.property hf)⟩
    have a := (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp endpoints.1)
    have b := (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp endpoints.2)
    have back := C.remap v a b
    have valid := C.valid_index v a b
    have bd := span (mapPair C.index e) ((A.fibre_mem hp E T valid).mpr (by change mapPair C.label (mapPair C.index e)∈T.val.edges; rwa [back]))
      ((A.fibre_mem hp E U valid).mpr (by change mapPair C.label (mapPair C.index e)∈U.val.edges; rwa [back]))
    exact ne (back ▸ (A.side_iff_local_boundary hp E valid).mpr bd)
noncomputable def spanningPairEquiv (E : A.Exterior hp) :
    {z : Half (p+m) × Half (p+m) // z.1.edges ∩ z.2.edges=E.val} ≃
    {z : Half p × Half p // Spanning z.1 z.2} := by
  let D := A.fibreEquiv hp E
  let f (z : {z : Half (p+m) × Half (p+m) // z.1.edges ∩ z.2.edges=E.val}) : A.Fibre hp E × A.Fibre hp E :=
    (⟨z.val.1,fun e h => (show e∈z.val.1.edges ∩ z.val.2.edges by rwa [z.property]).1⟩,
     ⟨z.val.2,fun e h => (show e∈z.val.1.edges ∩ z.val.2.edges by rwa [z.property]).2⟩)
  refine ⟨fun z => ⟨(D (f z).1,D (f z).2),(A.common_iff_spanning hp E _ _).mp z.property⟩,
    fun z => ⟨((D.symm z.val.1).val,(D.symm z.val.2).val),(A.common_iff_spanning hp E _ _).mpr ?_⟩,?_,?_⟩
  · simpa only [←show D=A.fibreEquiv hp E from rfl,D.apply_symm_apply] using z.property
  · intro z; apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val (D.symm_apply_apply (f z).1)
    · exact congrArg Subtype.val (D.symm_apply_apply (f z).2)
  · intro z; apply Subtype.ext; exact Prod.ext (D.apply_symm_apply z.val.1) (D.apply_symm_apply z.val.2)
end Polygon.BoundaryHull

section
namespace Polygon
open Reading
namespace Cyclic
noncomputable def diameterEquiv {h : ℕ} (hh : 0<h) : Fin h × Half h ≃ CentrallySymmetric h :=
  Equiv.ofBijective (build hh) ⟨build_injective hh,build_surjective hh⟩
theorem diameter_in_build {h : ℕ} (hh : 0<h) (i : Fin h) (A : Half h) :
    diameterAt h i ∈ (build hh (i,A)).1.edges := by
  refine ⟨(0,h),Or.inl (outer_edge hh A),?_⟩
  have hi := i.isLt
  simp [chordMap,orderedChord,shift,diameterAt,show i.val<2*h by omega,show i.val+h<2*h by omega,
      Nat.add_comm h i.val]
theorem continued_diameter {h : ℕ} (hh : 0<h) (T : CentrallySymmetric h) (i : Fin h)
    (mem : diameterAt h i∈T.val.edges) : ((diameterEquiv hh).symm T).1 = i := by
  let D := diameterEquiv hh
  obtain ⟨x,_,only⟩ := unique_diameter hh T.1 T.2
  have anchor := diameter_in_build hh (D.symm T).1 (D.symm T).2
  have back : build hh ((D.symm T).1,(D.symm T).2)=T := D.apply_symm_apply T
  rw [back] at anchor
  exact Fin.ext ((only _ ⟨(D.symm T).1.isLt,anchor⟩).trans (only _ ⟨i.isLt,mem⟩).symm)
theorem rotate_chord_inj {N r} (pos : 0<N) (hr : r≤N) {e f : Chord} (ve : Valid (N-1) e) (vf : Valid (N-1) f)
    (eq : chordMap (shift N r) e=chordMap (shift N r) f) : e=f := by
  have back {d : Chord} (v : Valid (N-1) d) : chordMap (shift N (N-r)) (chordMap (shift N r) d)=d := by
    simpa only [show N-(N-r)=r by omega] using rotateChord_back (N:=N) (s:=N-r) (by omega)
      (a:=d.1) (b:=d.2) v.1 (by have := v.2; omega)
  have e := congrArg (chordMap (shift N (N-r))) eq
  rwa [back ve,back vf] at e
end Cyclic
theorem build_edges_inter {h : ℕ} (hh : 0<h) (i : Fin h) (L R : Half h) :
    (Cyclic.build hh (i,L)).1.edges ∩ (Cyclic.build hh (i,R)).1.edges = liftHalfEdges i (L.edges ∩ R.edges) := by
  have incl (f : Chord) (hf : f∈(glueHalf hh L).edges) (hr : f∈(glueHalf hh R).edges) :
      f∈(L.edges ∩ R.edges) ∪ oppHalf h '' (L.edges ∩ R.edges) := by
    rcases hf with mem|⟨⟨a,b⟩,mem,rfl⟩
    · exact Or.inl ⟨mem,(mem_glue_lower hh R (L.valid f mem).2).mp hr⟩
    · have opp := glue_symmetric hh R _ hr
      obtain ⟨ab,bh⟩ := L.valid _ mem
      rw [oppHalf_twice ab bh] at opp
      exact Or.inr ⟨(a,b),⟨mem,(mem_glue_lower hh R bh).mp opp⟩,rfl⟩
  refine Set.Subset.antisymm ?_ (fun e he => ⟨liftHalfEdges_mono i Set.inter_subset_left he,
    liftHalfEdges_mono i Set.inter_subset_right he⟩)
  rintro e ⟨⟨f,hf,rfl⟩,⟨g,hg,eq⟩⟩
  have same := Cyclic.rotate_chord_inj (show 0<2*h by omega) (show i.val≤2*h by have := i.isLt; omega)
    ((glueHalf hh R).valid g hg) ((glueHalf hh L).valid f hf) eq
  exact ⟨f,incl f hf (same ▸ hg),rfl⟩
namespace OrdinaryHole
variable {p m : ℕ} {hp : 0<p} (X : OrdinaryHole p m hp)
abbrev Fibre := {T : Cyclic.CentrallySymmetric (p+m) // X.edges ⊆ T.1.edges}
noncomputable def halfFibre : X.Fibre ≃ X.hull.Fibre hp X.exterior.choose := by
  let D := Cyclic.diameterEquiv (show 0<p+m by omega)
  let L (T : X.Fibre) := (D.symm T.val).2
  have recover (T : X.Fibre) : Cyclic.build (by omega) (X.diameter,L T)=T.val := by
    have i := Cyclic.continued_diameter (show 0<p+m by omega) T.val X.diameter (T.property X.diameter_mem)
    exact ((congrArg (fun j => Cyclic.build (show 0<p+m by omega) (j,L T)) i.symm).trans (D.apply_symm_apply T.val))
  have keep (T : X.Fibre) : X.exterior.choose.val ⊆ (L T).edges := by
    intro e he
    have valid := X.hull.outside_valid hp X.exterior.choose e he
    apply (liftHalfEdges_mem X.diameter (L T).valid valid).mp
    rw [liftHalfEdges_tri (by omega),recover T]
    apply T.property
    rw [X.exterior.choose_spec]
    exact ⟨e,Or.inl he,rfl⟩
  refine ⟨fun T => ⟨L T,keep T⟩,
    fun Y => ⟨Cyclic.build (by omega) (X.diameter,Y.val),?_⟩,
    fun T => Subtype.ext (recover T),fun Y => Subtype.ext (congrArg Prod.snd (D.symm_apply_apply (X.diameter,Y.val)))⟩
  intro e he; exact liftHalfEdges_mono X.diameter Y.property (X.exterior.choose_spec ▸ he)
noncomputable def fibreEquiv : X.Fibre ≃ Half p := X.halfFibre.trans (X.hull.fibreEquiv hp X.exterior.choose)
theorem halfFibre_build (T : X.Fibre) :
    Cyclic.build (show 0<p+m by omega) (X.diameter,(X.halfFibre T).val)=T.val :=
  congrArg Subtype.val (X.halfFibre.symm_apply_apply T)
theorem common_iff_spanning (T U : X.Fibre) :
    T.val.val.edges ∩ U.val.val.edges=X.edges ↔ Spanning (X.fibreEquiv T) (X.fibreEquiv U) := by
  rw [←X.halfFibre_build T,←X.halfFibre_build U,build_edges_inter]
  change _ ↔ Spanning (X.hull.fibreEquiv hp X.exterior.choose (X.halfFibre T))
    (X.hull.fibreEquiv hp X.exterior.choose (X.halfFibre U))
  rw [←X.hull.common_iff_spanning]
  exact ⟨fun eq => liftHalfEdges_injective X.diameter (fun e he => (X.halfFibre T).val.valid e he.1)
    (X.hull.outside_valid hp X.exterior.choose) (eq.trans X.exterior.choose_spec),fun eq => (congrArg (liftHalfEdges X.diameter) eq).trans X.exterior.choose_spec.symm⟩
noncomputable def spanningPairEquiv :
    {z : Cyclic.CentrallySymmetric (p+m) × Cyclic.CentrallySymmetric (p+m) // z.1.val.edges ∩ z.2.val.edges=X.edges} ≃
    {z : Half p × Half p // Spanning z.1 z.2} := by
  let D := X.fibreEquiv
  let f (z : {z : Cyclic.CentrallySymmetric (p+m) × Cyclic.CentrallySymmetric (p+m) //
      z.1.val.edges ∩ z.2.val.edges=X.edges}) : X.Fibre × X.Fibre :=
    (⟨z.val.1,fun e h => (show e∈z.val.1.val.edges ∩ z.val.2.val.edges by rwa [z.property]).1⟩,
     ⟨z.val.2,fun e h => (show e∈z.val.1.val.edges ∩ z.val.2.val.edges by rwa [z.property]).2⟩)
  refine ⟨fun z => ⟨(D (f z).1,D (f z).2),(X.common_iff_spanning _ _).mp z.property⟩,
    fun z => ⟨((D.symm z.val.1).val,(D.symm z.val.2).val),(X.common_iff_spanning _ _).mpr ?_⟩,?_,?_⟩
  · simpa only [←show D=X.fibreEquiv from rfl,D.apply_symm_apply] using z.property
  · intro z; apply Subtype.ext; exact Prod.ext (congrArg Subtype.val (D.symm_apply_apply (f z).1)) (congrArg Subtype.val (D.symm_apply_apply (f z).2))
  · intro z; apply Subtype.ext; exact Prod.ext (D.apply_symm_apply z.val.1) (D.apply_symm_apply z.val.2)
end OrdinaryHole
end Polygon
end

section
namespace Polygon
def poleOf (h x : ℕ) := if x<h then x else x-h
theorem one_diameter_crosses {h a b x y : ℕ} (ab : a<b) (bh : b<2*h) (xy : x<y) (yh : y<2*h)
    (cross : Crosses (2*h-1) (fun _=>false) (a,b) (x,y)) :
    Crosses (2*h-1) (fun _=>false) (diameterAt h (poleOf h a)) (x,y) ∨
    Crosses (2*h-1) (fun _=>false) (diameterAt h (poleOf h b)) (x,y) := by
  rw [cyclic_cross ab xy] at cross
  dsimp [diameterAt,poleOf]
  split_ifs <;> rw [cyclic_cross (by omega) xy,cyclic_cross (by omega) xy] <;> omega
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
noncomputable def fullVertices : Finset ℕ :=
  A.vertexSet ∪ A.vertexSet.image (fun x => p+1+m+x)
theorem mem_fullVertices {x : ℕ} : x∈A.fullVertices ↔ x<2*(p+1+m) ∧ poleOf (p+1+m) x∈A.vertexSet := by
  let h := p+1+m
  have low {y : ℕ} (mem : y∈A.vertexSet) : y<h := by
    obtain ⟨i,rfl⟩ := (A.mem_vertexSet _).mp mem
    have := A.upper i; have := A.bound; dsimp [h]; omega
  simp only [fullVertices,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (small|⟨y,small,rfl⟩)
    · have hx : x<p+1+m := low small
      exact ⟨by omega,by simpa only [poleOf,if_pos hx] using small⟩
    · have hy := low small
      refine ⟨by dsimp [h] at hy; omega,?_⟩
      simpa [poleOf] using small
  · rintro ⟨_,mem⟩
    by_cases hx : x<p+1+m
    · left; simpa [poleOf,hx] using mem
    · right; exact ⟨x-(p+1+m),by simpa [poleOf,hx] using mem,by omega⟩
theorem fullVertices_card : A.fullVertices.card=2*(p+1) := by
  have disjoint : Disjoint A.vertexSet (A.vertexSet.image (fun x => p+1+m+x)) := by
    apply Finset.disjoint_left.mpr; intro x hx hy
    obtain ⟨i,rfl⟩ := (A.mem_vertexSet x).mp hx
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hy
    have := A.upper i; have := A.bound; omega
  have inj : Function.Injective (fun x => p+1+m+x) := fun _ _ => Nat.add_left_cancel
  rw [fullVertices,Finset.card_union_of_disjoint disjoint,Finset.card_image_of_injective _ inj,A.vertexSet_card]
  omega
theorem fullVertices_turn {x : ℕ} (hx : x∈A.fullVertices) : halfTurn (p+1+m) x∈A.fullVertices := by
  rw [A.mem_fullVertices] at hx ⊢
  have bound := hx.1
  have eq : poleOf (p+1+m) (halfTurn (p+1+m) x)=poleOf (p+1+m) x := by dsimp [poleOf,halfTurn]; split_ifs <;> omega
  exact ⟨by dsimp [halfTurn]; split <;> omega,eq ▸ hx.2⟩
theorem fullVertices_safe (hp : 0<p) (E : A.cutHull.Exterior (by omega)) {e : Chord}
    (ve : Valid (2*(p+1+m)-1) e) (a : e.1∈A.fullVertices) (b : e.2∈A.fullVertices) :
    ∀ f∈A.centralEdges E, ¬Crosses (2*(p+1+m)-1) (fun _=>false) e f := by
  have aa := A.mem_fullVertices.mp a
  have bb := A.mem_fullVertices.mp b
  have lim {x : ℕ} (hx : x<2*(p+1+m)) : poleOf (p+1+m) x<p+1+m := by dsimp [poleOf]; split <;> omega
  have sa := (A.diameter_safe_iff hp E (lim aa.1)).mpr aa.2
  have sb := (A.diameter_safe_iff hp E (lim bb.1)).mpr bb.2
  let X : CentralHole p m := ⟨A,A.centralEdges E,⟨E,rfl⟩⟩
  let I : Half (p+1) := Reading.sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  rintro ⟨x,y⟩ hf cross
  have v := (X.complete I).val.valid _ (X.complete_contains I hf)
  have xy := v.1; have yh := v.2
  change x<y at xy; change y≤2*(p+1+m)-1 at yh
  exact (one_diameter_crosses ve.1 bb.1 xy (by omega) cross).elim (sa _ hf) (sb _ hf)
end BoundaryHull
end Polygon
end

namespace Polygon
theorem index_fixed_vertices {n} (V : Finset ℕ) (big : 4≤V.card) (bound : ∀ x∈V, x<2*(n+1))
    (turn : ∀ x∈V, halfTurn (n+1) x∈V) :
    ∃ (j : Fin n) (A : BoundaryHull (j.val+1) (n-(j.val+1))), A.fullVertices=V := by
  classical
  let h := n+1
  let W := V.filter (fun x => x<h)
  have mem {x} : x∈W ↔ x∈V ∧ x<h := Finset.mem_filter
  have seteq : W ∪ W.image (fun x => h+x)=V := by
    ext x; rw [Finset.mem_union]; constructor
    · rintro (hx|hx)
      · exact (mem.mp hx).1
      · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
        have yes := turn a (mem.mp ha).1; simpa [halfTurn,show a<n+1 from (mem.mp ha).2,Nat.add_comm] using yes
    · intro hx; by_cases lo : x<h
      · exact .inl (mem.mpr ⟨hx,lo⟩)
      · right; have v := turn x hx
        have low : x-h∈V := by change halfTurn h x∈V at v; simpa only [halfTurn,if_neg lo] using v
        exact Finset.mem_image.mpr ⟨x-h,mem.mpr ⟨low,by have b : x<2*h := bound x hx; omega⟩,by omega⟩
  have dis : Disjoint W (W.image (fun x => h+x)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy; have := (mem.mp hx).2; omega
  have tw : V.card=2*W.card := by
    have e := congrArg Finset.card seteq
    rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)] at e; omega
  have cnt : W.card≤h := (Finset.card_le_card (s:=W) (t:=Finset.range h) (fun _ hx => Finset.mem_range.mpr (mem.mp hx).2)).trans_eq (Finset.card_range h)
  let j : Fin n := ⟨W.card-2,by dsimp [h] at cnt; omega⟩
  have dim : j.val+1+1+(n-(j.val+1))=h := by have := j.isLt; dsimp [h]; omega
  have amt : W.card=j.val+1+1 := by dsimp [j]; omega
  let A := BoundaryHull.ofSet (p:=j.val+1) (m:=n-(j.val+1)) W amt
    (fun x hx => by have z := (mem.mp hx).2; omega)
  refine ⟨j,A,?_⟩
  have keys : A.vertexSet=W := BoundaryHull.ofSet_vertexSet ..
  rw [BoundaryHull.fullVertices,keys,dim,seteq]
end Polygon

namespace Polygon
open Reading Local
def CoversAll {n u} (arc : OppositeArcs (n+1) u) : Prop :=
  ∀ p : WholePair n u, p.1≠p.2 → p∈linearIntervalPairs SignedMarks.ambient →
    ∃ s : FaceKey n, cyclicCommon arc p=faceEdges s
theorem registered_total_of_faces {n} (ω : List (Fin n)) (hn : 1≤n)
    (cover : CoversAll (reading_arcs ω))
    (size : ∀ s : FaceKey n, Nat.card (FaceFiber (reading_arcs ω) s)=faceWeight s) :
    geometricCount ω=(2*n).choose n*(2*n+1)/2+n*(2*n-2).choose n+(n-1)*(2*n-2).choose (n+1) := by
  classical
  let u := upper ω
  let arc := reading_arcs ω
  have dim : 2*(n+1)-1=2*n+1 := by omega
  have card : Nat.card (WholeRank n u)=(2*n).choose n := by
    change Nat.card (SignedMarks.Whole (2*(n+1)-1) u)=_; rw [dim]; exact geometric_card ω
  have original : geometricCount ω=Nat.card (AllIntervals n u) := by
    change _=Nat.card {p : SignedMarks.Whole (2*(n+1)-1) u × SignedMarks.Whole (2*(n+1)-1) u //
      p∈linearIntervalPairs SignedMarks.ambient}
    rw [dim]; rfl
  haveI := polygon_finite (2*(n+1)-1) u
  letI : Finite (WholeRank n u) := Subtype.finite
  letI := Fintype.ofFinite (WholeRank n u)
  haveI (s : FaceKey n) : Finite (FaceFiber arc s) := by unfold FaceFiber; infer_instance
  let E := (partitionIntervals arc cover).trans (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (by simpa only [Nat.card_eq_fintype_card] using card)) (Equiv.refl _))
  exact original.trans (face_total hn _ _ E size)
end Polygon

namespace Polygon.OrdinaryHole
open Reading
variable {p m : ℕ} {hp : 0<p} (X : OrdinaryHole p m hp)
noncomputable def hubVertices : Finset ℕ := X.hull.vertexSet.image (fun x => x+X.diameter.val)
theorem hubVertices_card : X.hubVertices.card=p+1 := by
  rw [hubVertices,Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),X.hull.vertexSet_card]
private theorem hub_bound (x) (hx : x∈X.hull.vertexSet) : x≤p+m := by
  obtain ⟨j,rfl⟩ := (X.hull.mem_vertexSet _).mp hx
  exact (X.hull.upper j).trans (Nat.lt_succ_iff.mp X.hull.bound)
theorem hubVertices_bound {x} (hx : x∈X.hubVertices) : x<2*(p+m) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  have := X.hub_bound a ha; have := X.diameter.isLt; omega
theorem hubVertices_safe {e : Chord} (v : Valid (2*(p+m)-1) e)
    (va : e.1∈X.hubVertices) (vb : e.2∈X.hubVertices) :
    ∀ f∈X.edges, ¬Crosses (2*(p+m)-1) (fun _=>false) e f := by
  obtain ⟨a₀,b₀⟩ := e
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp va
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp vb
  have ah := X.hub_bound a ha; have bh := X.hub_bound b hb; have il := X.diameter.isLt
  have ab : a<b := by have t := v.1; change a+X.diameter.val<b+X.diameter.val at t; omega
  let f := Cyclic.shift (2*(p+m)) X.diameter.val
  have rot : Cyclic.chordMap f (a,b)=(a+X.diameter.val,b+X.diameter.val) := by
    simp [Cyclic.chordMap,f,Cyclic.shift,orderedChord,show a+X.diameter.val<2*(p+m) by omega,
      show b+X.diameter.val<2*(p+m) by omega,min_eq_left ab.le,max_eq_right ab.le,ab.le]
  intro g hg; rw [X.exterior.choose_spec] at hg
  obtain ⟨f₀,hf,rfl⟩ := hg
  rw [←rot]
  have valid : Valid (2*(p+m)-1) f₀ := by
    rcases hf with ed|⟨⟨x,y⟩,ed,rfl⟩
    · have sv := X.hull.outside_valid hp X.exterior.choose _ ed
      exact ⟨sv.1,sv.2.trans (by omega)⟩
    · have sv := X.hull.outside_valid hp X.exterior.choose _ ed
      exact oppHalf_valid sv.1 sv.2
  have lim₂ : f₀.2<2*(p+m) := by have := valid.2; omega
  have rotback := Cyclic.rot_cross (s:=X.diameter.val) (by omega) (by omega : a<2*(p+m))
    (by omega : b<2*(p+m)) (valid.1.trans lim₂) lim₂
  intro cross; have before := rotback.mp cross
  rcases hf with ed|⟨⟨x,y⟩,ed,rfl⟩
  · exact X.hull.hub_safe hp X.exterior.choose ha hb f₀ ed before
  · have sv := X.hull.outside_valid hp X.exterior.choose _ ed
    exact cross_halves ab bh sv.1 sv.2 before
theorem hubVertices_separated (hp' : 3≤p) : ∃ x∈X.hubVertices, ∃ e∈X.edges,
    Crosses (2*(p+m)-1) (fun _=>false) (x,halfTurn (p+m) x) e := by
  let a := X.hull.vertex 1
  have a0 : 0<a := by have := X.hull.spread (i:=0) (j:=1) (by omega) (by omega); change 0<X.hull.vertex 1; omega
  have ah : a<p+m := by have := X.hull.spread (i:=1) (j:=p) (by omega) (by omega); have := X.hull.bound; change X.hull.vertex 1<p+m; omega
  have mem : a∈X.hull.vertexSet := (X.hull.mem_vertexSet _).mpr ⟨⟨1,by omega⟩,rfl⟩
  have il := X.diameter.isLt
  refine ⟨a+X.diameter.val,Finset.mem_image.mpr ⟨a,mem,rfl⟩,_,X.diameter_mem,?_⟩
  unfold Crosses Alternates position halfTurn diameterAt
  simp only [Bool.false_eq_true,if_false,reduceCtorEq]
  split_ifs <;> omega
end Polygon.OrdinaryHole

section
namespace Polygon
open Reading CellCoordinates
namespace Marks
variable {ι : Type*} {M : ℕ} {u : ℕ→Bool} (D : Marks ι M u)
theorem enclosing_sector (V : Finset ℕ) (large : 3≤V.card) (bound : ∀ x∈V,x≤M)
    (safe : ∀ e, Valid M e → e.1∈V → e.2∈V → ∀ i, ¬Crosses M u e (D.chord i)) :
    ∃! s : ι→Bool, ∀ x∈V,region M u D.chord s x := by
  classical
  have one (i : ι) : ∃! b, ∀ x∈V,bank M u (D.chord i) b x := by
    have both {x} (hx : x∈V) (a : bank M u (D.chord i) true x) (b : bank M u (D.chord i) false x) :
        x=(D.chord i).1 ∨ x=(D.chord i).2 := by
      have d := D.valid i
      have hm := bound x hx
      have pos {y z : ℕ} (hy : y≤M) (hz : z≤M) (eq : position M u y=position M u z) : y=z := by
        unfold position at eq; split_ifs at eq <;> omega
      have eq : position M u x=position M u (D.chord i).1 ∨ position M u x=position M u (D.chord i).2 := by
        unfold bank at a b; simp only [if_true,if_false,reduceCtorEq] at a b; omega
      exact eq.imp (pos hm (d.1.le.trans d.2)) (pos hm d.2)
    have oneSide : ¬((∀ x∈V,bank M u (D.chord i) true x) ∧ (∀ x∈V,bank M u (D.chord i) false x)) := by
      rintro ⟨a,b⟩
      have sub : V⊆{(D.chord i).1,(D.chord i).2} := by
        intro x hx; simpa only [Finset.mem_insert,Finset.mem_singleton] using both hx (a x hx) (b x hx)
      have le := Finset.card_le_card sub
      have two : ({(D.chord i).1,(D.chord i).2} : Finset ℕ).card≤2 := Finset.card_le_two
      omega
    by_cases all : ∀ x∈V,bank M u (D.chord i) true x
    · refine ⟨true,all,fun z h => ?_⟩
      cases z <;> simp_all
    · push_neg at all
      obtain ⟨x,hx,no⟩ := all
      have bx {y} (hy : y∈V) : bank M u (D.chord i) false y := by
        rcases lt_trichotomy x y with lt|rfl|lt
        · have o := bank_split (fun c => safe (x,y) ⟨lt,bound _ hy⟩ hx hy i (alternates_comm c))
          exact (o.resolve_left (fun h => no h.1)).2
        · unfold bank at no ⊢; simp only [if_true,if_false,reduceCtorEq] at no ⊢; omega
        · have o := bank_split (fun c => safe (y,x) ⟨lt,bound _ hx⟩ hy hx i (alternates_comm c))
          exact (o.resolve_left (fun h => no h.2)).1
      refine ⟨false,fun _ hy => bx hy,fun z h => ?_⟩
      cases z
      · rfl
      · exact (no (h x hx)).elim
  let s : ι→Bool := fun i => (one i).exists.choose
  refine ⟨s,fun x hx i => (one i).exists.choose_spec x hx,?_⟩
  intro t ht; funext i
  exact (one i).unique (fun x hx => ht x hx i) (one i).exists.choose_spec
end Marks
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
theorem cloud_sector (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u) (V : Finset ℕ) (c : Bool)
    (large : 3≤V.card) (bound : ∀ x∈V,x≤2*h-1)
    (safe : ∀ e, Valid (2*h-1) e → e.1∈V → e.2∈V → ∀ i, ¬Crosses (2*h-1) u e (D.chord i))
    (closed : c=true → ∀ x∈V,2*h-1-x∈V)
    (sep : c=false → ∃ x∈V, ∃ i, Crosses (2*h-1) u (x,2*h-1-x) (D.chord i)) :
    ∃ r : S.Representatives arc, (S.sector arc r.val=r.val ↔ c=true) ∧
      V.card≤(vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card := by
  classical
  obtain ⟨s,inside,only⟩ := D.enclosing_sector V large bound safe
  have size : V.card≤(vertices (2*h-1) (region (2*h-1) u D.chord s)).card :=
    Finset.card_le_card (fun x hx => mem_vertices.mpr ⟨bound x hx,inside x hx⟩)
  have iff : S.sector arc s=s ↔ c=true := by
    constructor
    · intro same; by_contra no
      obtain ⟨x,hx,i,cross⟩ := sep (Bool.eq_false_iff.mpr no)
      have other := S.fixed_stable hh arc same (bound x hx) (inside x hx)
      exact cut_safe (s i) ⟨inside x hx i,other i⟩ (alternates_comm cross)
    · intro pos; apply only; intro x hx
      have xm := bound _ hx
      have y := inside _ (closed pos x hx)
      have mir := (S.region_iff hh arc s (x:=2*h-1-x) (by omega)).mpr y
      simpa only [show 2*h-1-(2*h-1-x)=x by omega] using mir
  by_cases choose : S.Primary arc s
  · exact ⟨⟨s,choose⟩,iff,size⟩
  · have other : S.Primary arc (S.sector arc s) := by
      unfold Primary at *; rw [S.sector_invol hh arc]; omega
    refine ⟨⟨_,other⟩,?_,?_⟩
    · change S.sector arc (S.sector arc s)=S.sector arc s ↔ c=true
      rw [S.sector_invol hh arc,eq_comm]; exact iff
    · exact size.trans_eq (S.sector_card hh arc s).symm
end SignedMarks
end Polygon
end

section
namespace Polygon
open Reading Local CellCoordinates
theorem catalan_shift_strict : StrictMono (fun k : ℕ => catalan (k+1)) := by
  apply strictMono_nat_of_lt_succ; intro k
  let n := k+1
  have eq := Nat.succ_mul_centralBinom_succ n
  rw [←succ_mul_catalan_eq_centralBinom (n+1),←succ_mul_catalan_eq_centralBinom n] at eq
  have fac : (n+2)*catalan (n+1)=(2*(2*n+1))*catalan n := by
    apply Nat.eq_of_mul_eq_mul_left (n:=n+1) (by omega)
    linear_combination eq
  have pos : 0<catalan n := by
    have hp := Nat.centralBinom_pos n; rw [←succ_mul_catalan_eq_centralBinom] at hp
    exact Nat.pos_of_mul_pos_left hp
  have lt : n+2 < 2*(2*n+1) := by dsimp [n]; omega
  by_contra! bad
  have bad' : catalan (n+1)≤catalan n := bad
  have upper := Nat.mul_le_mul_left (n+2) bad'
  rw [fac] at upper
  exact (Nat.mul_lt_mul_of_pos_right lt pos).not_ge upper
theorem ordinary_completions (d : ℕ) (v : ℕ→Bool) : Nat.card (Triangulation (d+2) v)=catalan (d+1) := by
  let P := Ordinary.numbered (d+3) v
  exact (Nat.card_congr (Ordinary.polygonEquiv (by omega : 0<d+3) P)).trans (half_count (d+1)).2
theorem central_completions {d v} (arc : OppositeArcs (d+1) v) :
    Nat.card (SignedMarks.Whole (2*(d+1)-1) v)=Nat.centralBinom d := by
  let E := (Equiv.subtypeEquivRight (fun T : Triangulation (2*(d+1)-1) v => symmetric_iff_horizontal T)).trans
    (symmetricPolygonEquiv (by omega : 0<d+1) (rankedBoundary arc))
  exact (Nat.card_congr E).trans (Cyclic.central_count d)
private theorem product_capacity {ι : Type*} {A : ι→Type*} [Finite (∀ i,A i)] (base : ∀ i,A i) (r : ι) :
    Nat.card (A r)≤Nat.card (∀ i,A i) ∧
    (Nat.card (∀ i,A i)=Nat.card (A r) → ∀ j, j≠r → Subsingleton (A j)) := by
  classical
  let f (a : ∀ i,A i) := a r
  have sur : Function.Surjective f := fun a => ⟨Function.update base r a,Function.update_self ..⟩
  refine ⟨Nat.card_le_card_of_surjective f sur,?_⟩
  intro eq j ne
  have inj := ((Nat.bijective_iff_surjective_and_card f).mpr ⟨sur,eq⟩).1
  constructor; intro x y
  have same : Function.update base j x=Function.update base j y := inj (by simp [f,Function.update_of_ne (Ne.symm ne)])
  simpa using congrFun same j
namespace SignedMarks
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
private theorem factor_capacity (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (base : InFace D) (r : S.Representatives arc) :
    Nat.card (S.Factor arc r)≤Nat.card (InFace D) ∧
    (Nat.card (InFace D)=Nat.card (S.Factor arc r) → ∀ t, t≠r → Subsingleton (S.Factor arc t)) := by
  classical
  let E := S.orbitEquiv hh arc
  haveI : ∀ t, Finite (S.Factor arc t) := S.factor_finite arc
  have eq := Nat.card_congr E
  rw [eq]
  exact product_capacity (E base) r
theorem paired_hub_rank (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (base : InFace D) (r : S.Representatives arc) (free : S.sector arc r.val≠r.val)
    (k : ℕ) (room : k+3≤(vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card)
    (size : Nat.card (InFace D)=catalan (k+1)) :
    Nonempty (CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (k+2)) ∧
      ∀ t, t≠r → Subsingleton (S.Factor arc t) := by
  let N := (vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card
  let d := N-3
  have big : k+3≤N := room
  have eq : N=(d+2)+1 := by dsimp [d]; omega
  let C := ofVertices eq
  have fac := (Nat.card_congr (S.ordinaryFactorEquiv arc r free C)).trans (ordinary_completions d _)
  have ⟨le,rigid⟩ := S.factor_capacity hh arc base r
  have stable : d=k := by
    have up := catalan_shift_strict.le_iff_le.mp (fac.symm.le.trans (le.trans size.le))
    dsimp [d] at up ⊢; omega
  rw [stable] at fac eq
  exact ⟨⟨ofVertices eq⟩,rigid (size.trans fac.symm)⟩
theorem central_hub_rank (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (base : InFace D) (r : S.Representatives arc) (fixed : S.sector arc r.val=r.val)
    (k : ℕ) (room : 2*(k+1)≤(vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card)
    (size : Nat.card (InFace D)=Nat.centralBinom k) :
    Nonempty (CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (2*k+1)) ∧
      ∀ t, t≠r → Subsingleton (S.Factor arc t) := by
  obtain ⟨j,jp,C,card,cArc⟩ := S.central_coordinates hh arc r fixed
    (Finset.card_pos.mp (by change 0<(vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card;omega))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp.ne'
  have fac := (Nat.card_congr (S.centralFactorEquiv hh arc r fixed C)).trans (central_completions cArc)
  have ⟨le,rigid⟩ := S.factor_capacity hh arc base r
  have dk := Nat.centralBinom_strictMono.le_iff_le.mp (fac.symm.le.trans (le.trans size.le))
  change (vertices (2*h-1) (region (2*h-1) u D.chord r.val)).card=2*(d+1) at card
  obtain rfl : d=k := by omega
  exact ⟨⟨C⟩,rigid (size.trans fac.symm)⟩
end SignedMarks
end Polygon
end

namespace Polygon
open Reading Local CellCoordinates
def keyCentral {n} (s : FaceKey n) : Bool := match s.2 with | .inl _ => false | .inr _ => true
structure HubWitness (h k : ℕ) (c : Bool) (E : Set Chord) where
  vertices : Finset ℕ
  size : vertices.card = (if c then 2*(k+1) else k+3)
  bounded : ∀ x∈vertices,x<2*h
  safe : ∀ e, Valid (2*h-1) e → e.1∈vertices → e.2∈vertices → ∀ f∈E,
    ¬Crosses (2*h-1) (fun _=>false) e f
  stable : c=true → ∀ x∈vertices, halfTurn h x∈vertices
  separated : c=false → ∃ x∈vertices, ∃ e∈E, Crosses (2*h-1) (fun _=>false) (x,halfTurn h x) e
theorem key_hub {n} (s : FaceKey n) : Nonempty (HubWitness (n+1) (s.1.val+1) (keyCentral s) (faceEdges s)) := by
  rcases s with ⟨j,A|A⟩
  · by_cases ok : j.val+1<n
    · let X := unpair ok A
      let p := j.val+1+2
      let m := n-(j.val+1)-1
      have hm : p+m=n+1 := by dsimp [p,m]; omega
      have sol : HubWitness (p+m) (j.val+1) false X.edges :=
        ⟨X.hubVertices,X.hubVertices_card,fun _ => X.hubVertices_bound,fun _ => X.hubVertices_safe,
          by simp,fun _ => X.hubVertices_separated (by omega)⟩
      change Nonempty (HubWitness (n+1) (j.val+1) false (pairedEdges A))
      rw [pairedEdges,dif_pos ok]
      exact ⟨hm ▸ sol⟩
    · exact Empty.elim (noPair ok A)
  · let p := j.val+1
    let m := n-p
    have hm : p+1+m=n+1 := by dsimp [p,m]; have := j.isLt; omega
    have sol : HubWitness (p+1+m) p true A.edges := by
      refine ⟨A.hull.fullVertices,A.hull.fullVertices_card,fun _ hx => (A.hull.mem_fullVertices.mp hx).1,?_,
        fun _ _ => A.hull.fullVertices_turn,by simp⟩
      intro e ve x y
      rw [A.exterior.choose_spec]
      exact A.hull.fullVertices_safe (by omega) A.exterior.choose ve x y
    exact ⟨hm ▸ sol⟩
theorem HubWitness.all_safe {h k c E} (W : HubWitness h k c E) :
    ∀ x∈W.vertices, ∀ y∈W.vertices, ∀ f∈E, ¬Crosses (2*h-1) (fun _=>false) (x,y) f := by
  intro x hx y hy f hf cross
  rcases lt_trichotomy x y with lt|rfl|lt
  · exact W.safe (x,y) ⟨lt,Nat.le_sub_one_of_lt (W.bounded _ hy)⟩ hx hy f hf cross
  · simp [Crosses,Alternates] at cross <;> omega
  · exact W.safe (y,x) ⟨lt,Nat.le_sub_one_of_lt (W.bounded _ hx)⟩ hy hx f hf (alternates_swap₁ cross)
theorem horizontal_separated {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n) (V : Finset ℕ)
    (bounded : ∀ x∈V,x<2*(n+1))
    (sep : ∃ x∈V, ∃ d∈faceEdges s, Crosses (2*(n+1)-1) (fun _=>false) (x,halfTurn (n+1) x) d) :
    ∃ x∈horizontalVertices (rankedBoundary arc) V, ∃ e∈horizontalExterior arc s,
      Crosses (2*(n+1)-1) u (x,2*(n+1)-1-x) e := by
  let P := rankedBoundary arc
  obtain ⟨x,hx,⟨a,b⟩,ed,cross⟩ := sep
  have bx := bounded _ hx
  have turn : halfTurn (n+1) x<2*(n+1) := by unfold halfTurn; split <;> omega
  obtain ⟨ab,bm⟩ := face_valid s (a,b) ed
  change a<b at ab; change b≤2*(n+1)-1 at bm
  refine ⟨P.rank x,Finset.mem_image_of_mem _ hx,imageChord P.rank (a,b),⟨_,ed,rfl⟩,?_⟩
  rw [←P.opposite bx]
  have cr := (P.cross_iff bx turn (by omega : a<2*(n+1)) (by omega : b<2*(n+1))).mp
    (show Alternates x (halfTurn (n+1) x) a b by simpa [Crosses,position] using cross)
  change Crosses _ _ _ (orderedChord (P.rank a) (P.rank b))
  change Crosses _ u (P.rank x,P.rank (halfTurn (n+1) x)) (P.rank a,P.rank b) at cr
  by_cases le : P.rank a≤P.rank b
  · simpa only [orderedChord,min_eq_left le,max_eq_right le] using cr
  · have ge : P.rank b≤P.rank a := by omega
    rw [show orderedChord (P.rank a) (P.rank b)=(P.rank b,P.rank a) by simp only [orderedChord,min_eq_right ge,max_eq_left ge]]
    exact alternates_swap₂ cr
theorem key_cloud_sector {n u ι} (arc : OppositeArcs (n+1) u) (s : FaceKey n)
    {D : Marks ι (2*(n+1)-1) u} [Finite ι] (S : SignedMarks D)
    (drawing : Set.range D.chord=horizontalExterior arc s) :
    ∃ r : S.Representatives arc, (S.sector arc r.val=r.val ↔ keyCentral s=true) ∧
      (if keyCentral s then 2*(s.1.val+1+1) else s.1.val+1+3)≤
      (vertices (2*(n+1)-1) (region (2*(n+1)-1) u D.chord r.val)).card := by
  obtain ⟨W⟩ := key_hub s
  let P := rankedBoundary arc
  let V := horizontalVertices P W.vertices
  have sz : V.card=(if keyCentral s then 2*(s.1.val+1+1) else s.1.val+1+3) :=
    (horizontalVertices_card P _ W.bounded).trans W.size
  have larg : 3≤V.card := by rw [sz]; split <;> omega
  have bnd (x) (hx : x∈V) : x≤2*(n+1)-1 := Nat.le_sub_one_of_lt (horizontalVertices_bound P _ W.bounded x hx)
  have safe := horizontalVertices_safe arc s W.vertices W.bounded W.all_safe
  obtain ⟨r,fix,room⟩ := S.cloud_sector (by omega) arc V (keyCentral s) larg bnd
    (fun e _ a b i => safe _ a _ b _ (drawing ▸ Set.mem_range_self i))
    (fun h => horizontalVertices_closed P _ W.bounded (W.stable h)) (fun h => by
      obtain ⟨x,hx,e,he,cr⟩ := horizontal_separated arc s _ W.bounded (W.separated h)
      obtain ⟨i,rfl⟩ := drawing.symm ▸ he
      exact ⟨x,hx,i,cr⟩)
  exact ⟨r,fix,sz ▸ room⟩
end Polygon

namespace Polygon.SignedMarks
open Reading Local
variable {ι : Type*} {h : ℕ} {u : ℕ→Bool} {D : Marks ι (2*h-1) u} [Finite ι]
theorem paired_exterior_card (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (A B : Whole (2*h-1) u) (exactly : ExactMarks D A B) (r : S.Representatives arc)
    (others : ∀ t, t≠r → Subsingleton (S.Factor arc t)) (pair : S.sector arc r.val≠r.val)
    {k} (hk : 0<k) (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (k+2)) :
    (ExteriorPairs D).ncard=if k=1 then 1 else 2 := by
  classical
  change Nat.card {z // z∈ExteriorPairs D}=_
  rw [Nat.card_congr (S.exteriorOrderOfReference hh arc A B exactly r others C)]
  have flag : S.centralFlag arc r=false := by simp [centralFlag,pair]
  rw [flag]
  exact ordinary_total_spanning hk
theorem central_exterior_card (S : SignedMarks D) (hh : 0<h) (arc : OppositeArcs h u)
    (A B : Whole (2*h-1) u) (exactly : ExactMarks D A B) (r : S.Representatives arc)
    (others : ∀ t, t≠r → Subsingleton (S.Factor arc t)) (center : S.sector arc r.val=r.val)
    {k} (hk : 0<k) (C : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (2*k+1)) :
    (ExteriorPairs D).ncard=if k=1 then 1 else 2*k+(if k=2 then 1 else 0) := by
  classical
  change Nat.card {z // z∈ExteriorPairs D}=_
  rw [Nat.card_congr (S.exteriorOrderOfReference hh arc A B exactly r others C)]
  have flag : S.centralFlag arc r=true := by simp [centralFlag,center]
  rw [flag]
  have aux {n} (C' : CellCoordinates (2*h-1) (region (2*h-1) u D.chord r.val) (2*n-1)) :=
    CellCoordinates.induced_arcs arc C' (fun _=>S.fixed_stable hh arc center)
  have normalized : OppositeArcs (k+1) (CellCoordinates.normalizeArc (2*k+1) (u ∘ C.label)) :=
    aux (n:=k+1) C
  exact central_total_spanning hk normalized
end Polygon.SignedMarks

namespace Polygon.BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
private abbrev halfSize (p m : ℕ) := p+1+m
private def rootExterior (E : A.cutHull.Exterior (by omega)) : Set Chord :=
  (E.val \ {(0,halfSize p m)}) ∪ oppHalf (halfSize p m) '' (E.val \ {(0,halfSize p m)})
private theorem ends : 0∈A.cutHull.vertexSet ∧ (halfSize p m)∈A.cutHull.vertexSet :=
  ⟨(A.cutHull.mem_vertexSet _).mpr ⟨0,A.cut_first⟩,
   (A.cutHull.mem_vertexSet _).mpr ⟨Fin.last (p+1),A.cut_last⟩⟩
private theorem root_closed (hp : 0<p) (E : A.cutHull.Exterior (by omega)) {a b : ℕ}
    (ab : a<b) (bh : b<2*(halfSize p m)) (absent : (a,b)∉A.rootExterior E)
    (safe : ∀ f∈A.rootExterior E, ¬Crosses (2*halfSize p m-1) (fun _=>false) (a,b) f) :
    poleOf (halfSize p m) a∈A.cutHull.vertexSet ∧ poleOf (halfSize p m) b∈A.cutHull.vertexSet := by
  let h := halfSize p m
  let V := A.cutHull.vertexSet
  have hh : 0<h := by dsimp [h,halfSize]; omega
  have ends := A.ends
  have low {x y : ℕ} (xy : x<y) (yh : y≤h) (abs : (x,y)∉E.val \ {(0,h)})
      (cmp : ∀ f∈E.val \ {(0,h)}, ¬Crosses h (fun _=>false) (x,y) f) : x∈V ∧ y∈V := by
    by_cases d : (x,y)=(0,h)
    · have dx := congrArg Prod.fst d; have dy := congrArg Prod.snd d
      change x=0 at dx; change y=h at dy; rw [dx,dy]; exact ends
    · apply A.cutHull.free_in_hub (by omega) E (e:=(x,y))
      refine ⟨⟨xy,yh⟩,fun he => abs ⟨he,d⟩,?_⟩
      rintro f hf
      by_cases eq : f=(0,h)
      · subst f; rw [cyclic_cross xy hh]; omega
      · exact cmp f ⟨hf,eq⟩
  have lowPole {x : ℕ} (xh : x≤h) (mem : x∈V) : poleOf h x∈V := by
    by_cases lt : x<h
    · simpa [poleOf,lt] using mem
    · obtain rfl : x=h := by omega
      simpa [poleOf] using ends.1
  have lower {x y : ℕ} (xy : x<y) (yh : y≤h) (eq : (a,b)=oppHalf h (x,y)) : x∈V ∧ y∈V := by
    apply low xy yh (fun he => absent (eq ▸ (show oppHalf h (x,y)∈A.rootExterior E from Or.inr ⟨(x,y),he,rfl⟩)))
    rintro ⟨s,t⟩ hf cross
    have v := A.cutHull.outside_valid _ E _ hf.1
    exact safe _ (Or.inr ⟨(s,t),hf,rfl⟩) (eq ▸ (oppHalf_cross xy yh v.1 v.2).mpr cross)
  by_cases bl : b≤h
  · have mem := low ab bl (fun he => absent (Or.inl he)) (fun f hf => safe f (Or.inl hf))
    exact ⟨lowPole (by omega) mem.1,lowPole bl mem.2⟩
  by_cases ah : h≤a
  · have ya : a-h<b-h := by omega
    have yl : b-h<h := by change b<2*h at bh; omega
    have eq : (a,b)=oppHalf h (a-h,b-h) := by simp [oppHalf,show b-h≠h by omega]; omega
    have mem := lower ya yl.le eq
    simpa [poleOf,h,show ¬a<halfSize p m from Nat.not_lt.mpr ah,show ¬b<halfSize p m by change ¬b<h; omega] using mem
  by_cases az : a=0
  · subst a
    have yl : b-h<h := by change b<2*h at bh; omega
    have eq : (0,b)=oppHalf h (b-h,h) := by simp [oppHalf]; omega
    have mem := lower yl le_rfl eq
    exact ⟨by simpa [poleOf,hh,h] using ends.1,by simpa [poleOf,h,show ¬b<halfSize p m by change ¬b<h; omega] using mem.1⟩
  have al : a<h := by omega
  have yl : b-h<h := by change b<2*h at bh; omega
  have small : a∈V := by
    by_contra miss
    obtain ⟨⟨s,t⟩,he,ne,lo,hi⟩ := (A.cut_spanned hp E al).mpr miss
    obtain ⟨st,th⟩ := A.cutHull.outside_valid _ E _ he
    change s<t at st; change t≤h at th; change s<a at lo; change a<t at hi
    exact safe (s,t) (Or.inl ⟨he,ne⟩) ((cyclic_cross ab st).mpr (by omega))
  have big : b-h∈V := by
    by_contra miss
    obtain ⟨⟨s,t⟩,he,ne,lo,hi⟩ := (A.cut_spanned hp E yl).mpr miss
    obtain ⟨st,th⟩ := A.cutHull.outside_valid _ E _ he
    change s<t at st; change t≤h at th; change s<b-h at lo; change b-h<t at hi
    apply safe _ (Or.inr ⟨(s,t),⟨he,ne⟩,rfl⟩)
    change Crosses (2*h-1) (fun _=>false) (a,b) (oppHalf h (s,t))
    dsimp only [oppHalf]; split <;> rw [cyclic_cross ab (by omega)] <;> omega
  change poleOf h a∈V ∧ poleOf h b∈V
  exact ⟨by simpa only [poleOf,if_pos al] using small,
    by simpa only [poleOf,if_neg (show ¬b<h by omega)] using big⟩
private theorem rotate_member {x : ℕ} (hx : x<2*halfSize p m) (mem : poleOf (halfSize p m) x∈A.cutHull.vertexSet) :
    Cyclic.shift (2*halfSize p m) A.pole.val x∈A.fullVertices := by
  let h := halfSize p m
  have bound := A.bound
  have root := A.lower p
  have i0 := A.pole.isLt
  have y : poleOf h x<h := by dsimp [poleOf]; split <;> change x<2*h at hx <;> omega
  obtain ⟨j,eq⟩ := (A.cutHull.mem_vertexSet _).mp mem
  have jp : j.val≤p := by
    by_contra! miss
    have idx : j.val=p+1 := by have := j.isLt; omega
    rw [idx,A.cut_last] at eq
    change h=poleOf h x at eq; omega
  change (if j.val≤p then A.vertex j-A.vertex 0 else h)=poleOf h x at eq
  rw [if_pos jp] at eq
  have low := A.lower j; have up := A.upper j
  apply A.mem_fullVertices.mpr
  have localMem : A.vertex j∈A.vertexSet := (A.mem_vertexSet _).mpr ⟨⟨j.val,by omega⟩,rfl⟩
  refine ⟨by dsimp [Cyclic.shift,pole,halfSize] at *; split <;> omega,?_⟩
  convert localMem using 1
  dsimp [poleOf,Cyclic.shift,pole,h,halfSize] at eq ⊢
  dsimp [halfSize] at hx
  split_ifs at * <;> omega
theorem central_closed (hp : 0<p) (E : A.cutHull.Exterior (by omega)) {e : Chord}
    (v : Valid (2*halfSize p m-1) e) (absent : e∉A.centralEdges E)
    (safe : ∀ f∈A.centralEdges E, ¬Crosses (2*halfSize p m-1) (fun _=>false) e f) :
    e.1∈A.fullVertices ∧ e.2∈A.fullVertices := by
  let h := halfSize p m
  let r := A.pole.val
  have hr : r<h := A.pole.isLt
  have hh : 0<h := by omega
  let back := Cyclic.chordMap (Cyclic.shift (2*h) (2*h-r)) e
  have invert : Cyclic.chordMap (Cyclic.shift (2*h) r) back=e := Cyclic.rotateChord_back (by omega) v.1 (by have := v.2; change e.2≤2*h-1 at this; omega)
  have bound {x : ℕ} (lx : x<2*h) : Cyclic.shift (2*h) (2*h-r) x<2*h := by dsimp [Cyclic.shift]; split <;> omega
  have vb : Valid (2*h-1) back := by
    have l := v.1; have b := v.2; change e.2≤2*h-1 at b
    have one := bound (x:=e.1) (by omega); have two := bound (x:=e.2) (by omega)
    have ne : back.1≠back.2 := by
      intro eq
      have equal : (Cyclic.chordMap (Cyclic.shift (2*h) r) back).1=(Cyclic.chordMap (Cyclic.shift (2*h) r) back).2 := by simp [Cyclic.chordMap,orderedChord,eq]
      rw [invert] at equal; omega
    dsimp [back,Cyclic.chordMap,orderedChord,Valid] at *; omega
  have forbid : back∉A.rootExterior E := fun mem => absent ⟨back,mem,invert⟩
  have comp : ∀ f∈A.rootExterior E, ¬Crosses (2*h-1) (fun _=>false) back f := by
    intro f hf cross
    have bounds : Valid (2*h-1) f := by
      rcases hf with ⟨he,_⟩|⟨⟨s,t⟩,⟨he,_⟩,rfl⟩
      · have q := A.cutHull.outside_valid _ E f he
        exact ⟨q.1,by have := q.2; change f.2≤h at this; omega⟩
      · have q := A.cutHull.outside_valid _ E (s,t) he; exact oppHalf_valid q.1 q.2
    have lb := vb.1; have hb := vb.2; have lf := bounds.1; have bf := bounds.2
    have moved := (Cyclic.rot_cross (N:=2*h) (s:=r) (a:=back.1) (b:=back.2) (c:=f.1) (d:=f.2)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mpr cross
    rw [show (back.1,back.2)=back from rfl,invert] at moved
    exact safe _ ⟨f,hf,rfl⟩ moved
  have r₀ := A.root_closed hp E vb.1 (by have := vb.2; omega) forbid comp
  have lb := vb.1; have hb := vb.2
  have a := A.rotate_member (x:=back.1) (by omega) r₀.1
  have b := A.rotate_member (x:=back.2) (by omega) r₀.2
  rw [←invert]
  change min _ _∈A.fullVertices ∧ max _ _∈A.fullVertices
  rcases le_total (Cyclic.shift (2*h) r back.1) (Cyclic.shift (2*h) r back.2) with le|le
  · simpa only [min_eq_left le,max_eq_right le] using And.intro a b
  · simpa only [min_eq_right le,max_eq_left le] using And.intro b a
end Polygon.BoundaryHull

section
namespace Polygon
structure ExteriorTemplate (M : ℕ) (V : ℕ→Prop) (E : Set Chord) : Prop where
  valid : ∀ e∈E, Valid M e
  compatible : ∀ e∈E, ∀ f∈E, ¬Crosses M (fun _=>false) e f
  safe : ∀ e, Valid M e → V e.1 → V e.2 → ∀ f∈E, ¬Crosses M (fun _=>false) e f
  closed : ∀ e, FreeChord M E e → V e.1 ∧ V e.2
namespace ExteriorTemplate
variable {M : ℕ} {V : ℕ→Prop} {E : Set Chord} (F : ExteriorTemplate M V E)
abbrev Fibre (M : ℕ) (E : Set Chord) := {T : Half M // E⊆T.edges}
def extract (T : Fibre M E) : CellTri M (fun _=>false) V where
  edges := {e | e∈T.val.edges ∧ V e.1 ∧ V e.2}
  valid _ h := ⟨T.val.valid _ h.1,h.2⟩
  compatible _ h _ g := T.val.compatible _ h.1 _ g.1
  maximal e ve a b ok := by
    refine ⟨T.val.maximal e ve (fun f hf => ?_),a,b⟩
    by_cases present : f∈E
    · exact F.safe e ve a b f present
    · have ab := F.closed f ⟨T.val.valid f hf,present,fun z hz => T.val.compatible f hf z (T.property hz)⟩
      exact ok f ⟨hf,ab⟩
def insert (I : CellTri M (fun _=>false) V) : Fibre M E := by
  refine ⟨⟨E ∪ I.edges,?_,?_,?_⟩,Set.subset_union_left⟩
  · intro e he; exact he.elim (F.valid e) (fun h => (I.valid e h).1)
  · rintro e (he|he) f (hf|hf)
    · exact F.compatible e he f hf
    · have v := I.valid f hf; exact fun c => F.safe f v.1 v.2.1 v.2.2 e he (alternates_comm c)
    · have v := I.valid e he; exact F.safe e v.1 v.2.1 v.2.2 f hf
    · exact I.compatible e he f hf
  · intro e ve ok
    by_cases he : e∈E
    · exact Or.inl he
    · have v := F.closed e ⟨ve,he,fun f hf => ok f (Or.inl hf)⟩
      exact Or.inr (I.maximal e ve v.1 v.2 (fun f hf => ok f (Or.inr hf)))
def equiv : Fibre M E ≃ CellTri M (fun _=>false) V where
  toFun := F.extract
  invFun := F.insert
  left_inv T := by
    apply Subtype.ext; apply half_ext; ext e
    change (e∈E ∨ e∈T.val.edges ∧ V e.1 ∧ V e.2) ↔ e∈T.val.edges
    constructor
    · rintro (h|h); exact T.property h; exact h.1
    · intro he
      by_cases fixed : e∈E
      · exact Or.inl fixed
      · exact Or.inr ⟨he,F.closed e ⟨T.val.valid _ he,fixed,fun f hf => T.val.compatible _ he _ (T.property hf)⟩⟩
  right_inv I := by
    apply CellTri.ext; ext e
    change ((e∈E ∨ e∈I.edges) ∧ V e.1 ∧ V e.2) ↔ e∈I.edges
    constructor
    · rintro ⟨h|h,a,b⟩
      · exact I.maximal e (F.valid e h) a b (fun f hf cr =>
          F.safe f (I.valid f hf).1 (I.valid f hf).2.1 (I.valid f hf).2.2 _ h (alternates_comm cr))
      · exact h
    · intro h; exact ⟨Or.inr h,(I.valid _ h).2⟩
end ExteriorTemplate
namespace BoundaryHull
variable {p m} (A : BoundaryHull p m) (hp : 0<p)
theorem central_template (E : A.cutHull.Exterior (by omega)) :
    ExteriorTemplate (2*(p+1+m)-1) (fun x => x∈A.fullVertices) (A.centralEdges E) := by
  let X : CentralHole p m := ⟨A,A.centralEdges E,⟨E,rfl⟩⟩
  let I : Half (p+1) := Reading.sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  exact ⟨fun _ h => (X.complete I).val.valid _ (X.complete_contains I h),
    fun _ h _ g => (X.complete I).val.compatible _ (X.complete_contains I h) _ (X.complete_contains I g),
    fun _ v a b => A.fullVertices_safe hp E v a b,fun _ h => A.central_closed hp E h.1 h.2.1 h.2.2⟩
end BoundaryHull
end Polygon
end

section
namespace Polygon
open CellCoordinates
theorem lift_invariant {h} (i : Fin h) (E : Set Chord) (ok : ∀ e∈E, Valid h e) :
    ∀ e∈liftHalfEdges i E, turnChord h e∈liftHalfEdges i E := by
  rintro _ ⟨⟨a,b⟩,fit,rfl⟩
  let K := E ∪ oppHalf h '' E
  have valid : Valid (2*h-1) (a,b) := by
    rcases fit with he|⟨⟨x,y⟩,he,eq⟩
    · obtain ⟨ab,bh⟩ := ok _ he; exact ⟨ab,by have := i.isLt; change b≤h at bh; change b≤2*h-1; omega⟩
    · exact eq ▸ oppHalf_valid (ok _ he).1 (ok _ he).2
  have stable : turnChord h (a,b)∈K := by
    rcases fit with he|⟨⟨x,y⟩,he,eq⟩
    · exact Or.inr ⟨_,he,(oppHalf_turn (ok _ he).1 (ok _ he).2).symm⟩
    · have two := oppHalf_twice (ok _ he).1 (ok _ he).2
      rw [eq] at two; change turnChord h (a,b)=(x,y) at two; exact Or.inl (two ▸ he)
  refine ⟨_,stable,?_⟩
  have agree (a : ℕ) (lt : a<2*h) : halfTurn h (Cyclic.shift (2*h) i a)=Cyclic.shift (2*h) i (halfTurn h a) := by
    have := i.isLt; dsimp [halfTurn,Cyclic.shift]; split_ifs <;> omega
  change Cyclic.chordMap _ (orderedChord _ _)=Cyclic.chordMap _ (orderedChord _ _)
  have l := valid.1; have bnd := valid.2; change a<b at l; change b≤2*h-1 at bnd
  rw [Cyclic.chordMap_order,Cyclic.chordMap_order,agree _ (by omega : a<2*h),agree _ (by omega : b<2*h)]
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
abbrev size (p m : ℕ) := p+1+m
def centerLabel (j : ℕ) := if j<p+1 then A.vertex j else size p m+A.vertex (j-(p+1))
private theorem label_strict {i j : ℕ} (ij : i<j) (jh : j<2*(p+1)) : A.centerLabel i<A.centerLabel j := by
  have up := A.upper i; have bd := A.bound
  dsimp only [centerLabel]
  split <;> split
  · rename_i _ jb; have := A.spread ij.le (show j≤p by omega); omega
  · dsimp [size]; omega
  · omega
  · have := A.spread (i:=i-(p+1)) (j:=j-(p+1)) (by omega) (by omega); omega
private theorem centerLabel_mem {i : ℕ} (ib : i<2*(p+1)) : A.centerLabel i∈A.fullVertices := by
  dsimp only [centerLabel]
  split
  · rename_i le
    exact Finset.mem_union_left _ ((A.mem_vertexSet _).mpr ⟨⟨i,le⟩,rfl⟩)
  · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A.vertex (i-(p+1)),?_,rfl⟩)
    exact (A.mem_vertexSet _).mpr ⟨⟨i-(p+1),by omega⟩,rfl⟩
noncomputable def centralCoordinates :
    CellCoordinates (2*(size p m)-1) (fun x => x∈A.fullVertices) (2*(p+1)-1) := by
  have eq : vertices (2*size p m-1) (fun x => x∈A.fullVertices)=A.fullVertices := by
    ext x; rw [mem_vertices]; exact and_iff_right_of_imp fun hx => Nat.le_sub_one_of_lt (A.mem_fullVertices.mp hx).1
  apply ofVertices; rw [eq,A.fullVertices_card]; omega
theorem central_label {i : ℕ} (ib : i<2*(p+1)) : A.centralCoordinates.label i=A.centerLabel i := by
  let C := A.centralCoordinates
  have eq (r : Fin (2*(p+1))) : C.label r∈A.fullVertices := (C.valid r (by have := r.isLt; omega)).2
  have ca : StrictMono (fun r : Fin (2*(p+1)) => C.label r) := fun a b lt => C.monotone a b lt (by have := b.isLt; omega)
  have cb : StrictMono (fun r : Fin (2*(p+1)) => A.centerLabel r) := fun a b lt => A.label_strict lt b.isLt
  have e := (Finset.orderEmbOfFin_unique A.fullVertices_card eq ca).trans
    (Finset.orderEmbOfFin_unique A.fullVertices_card (fun i => A.centerLabel_mem i.isLt) cb).symm
  exact congrFun e ⟨i,ib⟩
theorem label_turn {i : ℕ} (ib : i<2*(p+1)) :
    A.centralCoordinates.label (halfTurn (p+1) i)=halfTurn (size p m) (A.centralCoordinates.label i) := by
  have bound : halfTurn (p+1) i<2*(p+1) := by dsimp [halfTurn]; split <;> omega
  rw [A.central_label ib,A.central_label bound]
  have b := A.bound; have hi := A.upper i; have lo := A.upper (i-(p+1))
  dsimp [halfTurn,centerLabel,size]
  split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega
theorem central_chord_turn {e : Chord} (v : Valid (2*(p+1)-1) e) :
    mapPair A.centralCoordinates.label (turnChord (p+1) e)=turnChord (size p m) (mapPair A.centralCoordinates.label e) := by
  obtain ⟨a,b⟩ := e
  have ab := v.1; have bh := v.2; change a<b at ab; change b≤2*(p+1)-1 at bh
  let f := A.centralCoordinates.label
  have la := A.label_turn (i:=a) (by omega); have lb := A.label_turn (i:=b) (by omega)
  change (f (min (halfTurn (p+1) a) (halfTurn (p+1) b)),f (max (halfTurn (p+1) a) (halfTurn (p+1) b)))=_
  change _=orderedChord (halfTurn (size p m) (f a)) (halfTurn (size p m) (f b))
  have bound {j : ℕ} (bh : j<2*(p+1)) : halfTurn (p+1) j≤2*(p+1)-1 := by dsimp [halfTurn]; split <;> omega
  have mono {i j : ℕ} (il : i≤j) (jb : j≤2*(p+1)-1) : f i≤f j := by
    rcases il.eq_or_lt with rfl|lt; rfl; exact (A.centralCoordinates.monotone _ _ lt jb).le
  rw [←show f (halfTurn (p+1) a)=_ from la,←show f (halfTurn (p+1) b)=_ from lb]
  rcases le_total (halfTurn (p+1) a) (halfTurn (p+1) b) with le|le
  · simp [orderedChord,min_eq_left le,max_eq_right le,min_eq_left (mono le (bound (by omega))),max_eq_right (mono le (bound (by omega)))]
  · simp [orderedChord,min_eq_right le,max_eq_left le,min_eq_right (mono le (bound (by omega))),max_eq_left (mono le (bound (by omega)))]
end BoundaryHull
namespace CentralHole
variable {p m : ℕ} (X : CentralHole p m) (hp : 0<p)
abbrev Fibre := {T : Cyclic.CentrallySymmetric (p+1+m) // X.edges⊆T.val.edges}
include hp in
theorem exteriorTemplate : ExteriorTemplate (2*(p+1+m)-1) (fun x => x∈X.hull.fullVertices) X.edges := by
  exact X.exterior.choose_spec ▸ X.hull.central_template hp X.exterior.choose
include hp in
noncomputable def ordinaryFibre : ExteriorTemplate.Fibre (2*(p+1+m)-1) X.edges ≃ Half (2*(p+1)-1) :=
  (X.exteriorTemplate hp).equiv.trans (X.hull.centralCoordinates.equiv (fun _=>false))
theorem ordinaryFibre_mem (T : ExteriorTemplate.Fibre (2*(p+1+m)-1) X.edges) {e : Chord} (v : Valid (2*(p+1)-1) e) :
    e∈(X.ordinaryFibre hp T).edges ↔ mapPair X.hull.centralCoordinates.label e∈T.val.edges := by
  have a := X.hull.centralCoordinates.valid_label v
  exact ⟨fun he => he.2.1,fun he => ⟨v,he,a.2⟩⟩
theorem ordinaryFibre_symm (T : ExteriorTemplate.Fibre (2*(p+1+m)-1) X.edges) :
    HalfTurnInvariant (X.ordinaryFibre hp T) ↔ HalfTurnInvariant T.val := by
  let C := X.hull.centralCoordinates
  let F := X.exteriorTemplate hp
  have move {q : ℕ} {e : Chord} (qe : 0<q) (v : Valid (2*q-1) e) : Valid (2*q-1) (turnChord q e) := by
    obtain ⟨a,b⟩ := e; have ab := v.1; have bh := v.2
    change a<b at ab; change b≤2*q-1 at bh
    dsimp [Valid,turnChord,imageChord,orderedChord,halfTurn]; split_ifs <;> omega
  constructor
  · intro localT e he
    by_cases frozen : e∈X.edges
    · apply T.property
      have frozen' : e∈X.hull.centralEdges X.exterior.choose := X.exterior.choose_spec ▸ frozen
      have stable := lift_invariant X.hull.pole (X.exterior.choose.val \ {(0,p+1+m)})
        (fun f hf => X.hull.cutHull.outside_valid _ _ f hf.1) e frozen'
      exact X.exterior.choose_spec ▸ stable
    · have v := T.val.valid e he
      have ab := F.closed e ⟨v,frozen,fun f hf => T.val.compatible _ he _ (T.property hf)⟩
      have lv := C.valid_index v ab.1 ab.2
      have back := C.remap v ab.1 ab.2
      have h := (X.ordinaryFibre_mem hp T lv).mpr (by change mapPair C.label (mapPair C.index e)∈T.val.edges; rwa [back])
      have out := (X.ordinaryFibre_mem hp T (move (by omega) lv)).mp (localT _ h)
      rw [X.hull.central_chord_turn lv,show mapPair X.hull.centralCoordinates.label (mapPair C.index e)=e from back] at out
      exact out
  · intro globalT e he
    have v := (X.ordinaryFibre hp T).valid e he
    apply (X.ordinaryFibre_mem hp T (move (by omega) v)).mpr
    rw [X.hull.central_chord_turn v]
    exact globalT _ ((X.ordinaryFibre_mem hp T v).mp he)
include hp in
noncomputable def fibreEquiv : X.Fibre ≃ Cyclic.CentrallySymmetric (p+1) := by
  let D := X.ordinaryFibre hp
  refine ⟨fun T => ⟨D ⟨T.val.val,T.property⟩,(X.ordinaryFibre_symm hp _).mpr T.val.property⟩,
    fun I => ⟨⟨(D.symm I.val).val,(X.ordinaryFibre_symm hp _).mp ?_⟩,(D.symm I.val).property⟩,?_,?_⟩
  · simpa only [←show D=X.ordinaryFibre hp from rfl,D.apply_symm_apply] using I.property
  · intro T; apply Subtype.ext; apply Subtype.ext
    change (D.symm (D ⟨T.val.val,T.property⟩)).val=T.val.val
    exact congrArg Subtype.val (D.symm_apply_apply ⟨T.val.val,T.property⟩)
  · intro I; exact Subtype.ext (D.apply_symm_apply I.val)
end CentralHole
end Polygon
end

namespace Polygon
open Reading Local SignedMarks
private theorem spanning_rotate_one {N : ℕ} (hn : 0<N) (T : Half (N-1)) :
    Spanning T (Cyclic.rotate hn 1 hn T) := by
  rintro _ he ⟨⟨x,y⟩,hf,rfl⟩
  have ⟨xy,yn⟩ := T.valid _ hf
  change x<y at xy
  change y≤N-1 at yn
  have no := T.compatible _ hf _ he
  have ⟨ab,bn⟩ := T.valid _ he
  apply (cyclic_boundary ab bn).2
  let f := Cyclic.chordMap (Cyclic.shift N 1) (x,y)
  change ¬Alternates x y f.1 f.2 at no
  change f.2 = f.1+1 ∨ f.1=0 ∧ f.2=N-1
  have a : x+1<N := by omega
  by_cases b : y+1<N
  · simp only [f,Cyclic.chordMap,Cyclic.shift,orderedChord,if_pos a,if_pos b,
      min_eq_left (by omega : x+1≤y+1),max_eq_right (by omega : x+1≤y+1)] at no ⊢
    unfold Alternates at no
    omega
  · have z : y+1-N=0 := by omega
    simp only [f,Cyclic.chordMap,Cyclic.shift,orderedChord,if_pos a,if_neg b,z,
      Nat.min_zero,Nat.max_zero,true_and] at no ⊢
    unfold Alternates at no
    omega

theorem half_spanning_pair (k : ℕ) (hk : 0<k) : ∃ X Y : Half (k+2), Spanning X Y := by
  let T := doubleFan (M:=k+2) 1 (by decide) (by omega)
  exact ⟨T,_,spanning_rotate_one (N:=k+3) (by omega) T⟩

theorem cyclic_spanning_pair (k : ℕ) (hk : 0<k) : ∃ X Y : Cyclic.CentrallySymmetric (k+1), Spanning X.val Y.val := by
  let T := doubleFan (M:=k+1) 1 (by decide) (by omega)
  have h : 0<k+1 := by omega
  let S := glueHalf h T
  exact ⟨⟨S,glue_symmetric h T⟩,⟨_,Cyclic.rotate_symmetric h (show 1≤2*(k+1) by omega) _ (glue_symmetric h T)⟩,
    spanning_rotate_one (by omega) S⟩
def keyCompletions {n} (s : FaceKey n) :=
  {T : Cyclic.CentrallySymmetric (n+1) // faceEdges s ⊆ T.val.edges}
theorem key_completion_count {n} (s : FaceKey n) :
    Nat.card (keyCompletions s)=(if keyCentral s then Nat.centralBinom (s.1.val+1) else catalan (s.1.val+2)) := by
  rcases s with ⟨j,A|A⟩
  · by_cases ok : j.val+1<n
    · let X := unpair ok A
      have hm : j.val+1+2+(n-(j.val+1)-1)=n+1 := by omega
      have count := (Nat.card_congr X.fibreEquiv).trans (half_count (j.val+2)).2
      change Nat.card {T : Cyclic.CentrallySymmetric (n+1) // pairedEdges A ⊆ T.val.edges}=catalan (j.val+2)
      rw [pairedEdges,dif_pos ok]
      change Nat.card {T : Cyclic.CentrallySymmetric (j.val+1+2+(n-(j.val+1)-1)) // X.edges⊆T.val.edges}=_ at count
      rw [hm] at count
      exact count
    · exact Empty.elim (noPair ok A)
  · have hm : j.val+1+1+(n-(j.val+1))=n+1 := by have := j.isLt; omega
    have count := (Nat.card_congr (A.fibreEquiv (by omega))).trans (Cyclic.central_count (j.val+1))
    change Nat.card {T : Cyclic.CentrallySymmetric (j.val+1+1+(n-(j.val+1))) // A.edges⊆T.val.edges}=_ at count
    rw [hm] at count
    exact count
theorem paired_key_reference {n} (j : Fin n) (A : PairedFace n (j.val+1)) :
    ∃ (T U : Cyclic.CentrallySymmetric (n+1)), T.val.edges∩U.val.edges=pairedEdges A := by
  by_cases ok : j.val+1<n
  · let X := unpair ok A
    obtain ⟨T,U,sp⟩ := half_spanning_pair (j.val+1) (by omega)
    let z := X.spanningPairEquiv.symm ⟨(T,U),sp⟩
    have sol : ∃ (T U : Cyclic.CentrallySymmetric (j.val+1+2+(n-(j.val+1)-1))),T.val.edges∩U.val.edges=X.edges :=
      ⟨z.val.1,z.val.2,z.property⟩
    rw [pairedEdges,dif_pos ok]
    exact (show j.val+1+2+(n-(j.val+1)-1)=n+1 by omega) ▸ sol
  · exact Empty.elim (noPair ok A)
theorem key_weight_of_reference {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n)
    (ref : ∃ (T U : Cyclic.CentrallySymmetric (n+1)),T.val.edges∩U.val.edges=faceEdges s) :
    Nat.card (FaceFiber arc s)=faceWeight s := by
  obtain ⟨T,U,eq⟩ := ref
  obtain ⟨X,Y,common,_,_⟩ := horizontal_reference_pair arc s T U eq
  let D := commonMarks X.val Y.val
  let S := commonSymmetry X Y
  have orig : ExactMarks D X Y := by
    ext e; exact ⟨fun he => ⟨⟨e,he⟩,rfl⟩,fun ⟨i,eq⟩ => eq ▸ i.property⟩
  have mark : Set.range D.chord=horizontalExterior arc s := orig.symm.trans common
  have global : Nat.card (FaceFiber arc s)=(ExteriorPairs D).ncard := by
    change Nat.card {z : WholePair n u // z.1≠z.2 ∧ z∈linearIntervalPairs ambient ∧ z.1.val.edges∩z.2.val.edges=horizontalExterior arc s}=
      Nat.card {z : WholePair n u // z.1≠z.2 ∧ z∈linearIntervalPairs ambient ∧ z.1.val.edges∩z.2.val.edges=Set.range D.chord}
    rw [mark]
  rw [global]
  have total := (Nat.card_congr (exteriorCompletionEquiv arc s D mark)).trans (key_completion_count s)
  obtain ⟨r,kind,room⟩ := key_cloud_sector arc s S mark
  let base := commonSignedLeft X Y
  rcases s with ⟨j,A|A⟩
  · change _ ↔ false=true at kind
    have free : S.sector arc r.val≠r.val := fun fixed => Bool.noConfusion (kind.mp fixed)
    obtain ⟨⟨C⟩,others⟩ := S.paired_hub_rank (by omega) arc base r free (j.val+1) room total
    rw [S.paired_exterior_card (by omega) arc X Y orig r others free (by omega) C]
    simp [faceWeight]
  · have fixed := kind.mpr rfl
    obtain ⟨⟨C⟩,others⟩ := S.central_hub_rank (by omega) arc base r fixed (j.val+1) room total
    rw [S.central_exterior_card (by omega) arc X Y orig r others fixed (by omega) C]
    simp only [faceWeight]; split_ifs <;> omega
end Polygon

section
namespace Polygon
open CellCoordinates
def ChangesIn {M} (T U : Half M) (V : ℕ→Prop) : Prop :=
  ∀ e∈T.edges, e∉U.edges → V e.1 ∧ V e.2
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m) (hp : 0<p)
theorem outside_subset_of_changes (T U : (A.marks hp).Face)
    (confined : ChangesIn T.val U.val (fun x => x∈A.vertexSet)) :
    A.outsideEdges hp T ⊆ U.val.edges := by
  rintro e ⟨j,he⟩
  by_contra ne
  have vx := confined _ he.1 ne
  have inn : @onBank (p+m) (fun _=>false) (A.side j) (!(outward j)) e :=
    ⟨(A.hub_region hp _).mpr ((A.mem_vertexSet _).mp vx.1) j,
      (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp vx.2) j⟩
  have out : @onBank (p+m) (fun _=>false) (A.side j) (outward j) e := by simpa [marks,code] using he.2 j
  have eq : e=A.side j := by
    cases h : outward j <;> simp only [h,Bool.not_false,Bool.not_true] at inn out
    · exact bank_both_eq (A.side_valid hp j) (T.val.valid _ he.1) inn out
    · exact bank_both_eq (A.side_valid hp j) (T.val.valid _ he.1) out inn
  exact ne (eq ▸ U.property j)
end BoundaryHull
namespace CellCoordinates
variable {M p : ℕ} {V : ℕ→Prop} (C : CellCoordinates M V p)
end CellCoordinates
end Polygon
end

section
namespace Polygon
open CellCoordinates
namespace BoundaryHull
variable {p m} (A : BoundaryHull p m) (hp : 0<p)
include hp in
theorem side_safe_in_hull (j : Fin (p+1)) {e : Chord} (a : e.1∈A.vertexSet) (b : e.2∈A.vertexSet) :
    ¬Crosses (p+m) (fun _=>false) (A.side j) e := by
  have a₀ := (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp a) j
  have b₀ := (A.hub_region hp _).mpr ((A.mem_vertexSet _).mp b) j
  exact cut_safe (!(outward j)) ⟨a₀,b₀⟩
theorem side_vertices (j : Fin (p+1)) : (A.side j).1∈A.vertexSet ∧ (A.side j).2∈A.vertexSet := by
  unfold side; split
  · rename_i hj
    exact ⟨(A.mem_vertexSet _).mpr ⟨j,rfl⟩,(A.mem_vertexSet _).mpr ⟨⟨j.val+1,by omega⟩,rfl⟩⟩
  · exact ⟨(A.mem_vertexSet _).mpr ⟨0,rfl⟩,(A.mem_vertexSet _).mpr ⟨Fin.last p,rfl⟩⟩
theorem exterior_of_pair (T U : Half (p+m))
    (ht : ChangesIn T U (fun x => x∈A.vertexSet)) (hu : ChangesIn U T (fun x => x∈A.vertexSet))
    (safe : ∀ e, Valid (p+m) e → e.1∈A.vertexSet → e.2∈A.vertexSet →
      ∀ f∈T.edges ∩ U.edges, ¬Crosses (p+m) (fun _=>false) e f) :
    ∃ E : A.Exterior hp, T.edges ∩ U.edges=E.val := by
  have sides (X Y : Half (p+m)) (ch : ChangesIn X Y (fun x => x∈A.vertexSet))
      (ok : ∀ e, Valid (p+m) e → e.1∈A.vertexSet → e.2∈A.vertexSet →
      ∀ f∈X.edges ∩ Y.edges, ¬Crosses (p+m) (fun _=>false) e f) (j : Fin (p+1)) : A.side j∈X.edges := by
    have ends := A.side_vertices j
    apply X.maximal _ (A.side_valid hp j)
    intro f hf
    by_cases common : f∈Y.edges
    · exact ok _ (A.side_valid hp j) ends.1 ends.2 f ⟨hf,common⟩
    · have v := ch _ hf common
      exact A.side_safe_in_hull hp j v.1 v.2
  let X : (A.marks hp).Face := ⟨T,sides T U ht safe⟩
  let Y : (A.marks hp).Face := ⟨U,sides U T hu (fun e v a b f hf => safe e v a b f ⟨hf.2,hf.1⟩)⟩
  let E : A.Exterior hp := ⟨A.outsideEdges hp X,⟨X,rfl⟩⟩
  have eT : E.val ⊆ T.edges := fun _ ⟨_,mem⟩ => mem.1
  have eU : E.val ⊆ U.edges := A.outside_subset_of_changes hp X Y ht
  refine ⟨E,(A.common_iff_spanning hp E ⟨T,eT⟩ ⟨U,eU⟩).mpr ?_⟩
  rintro d t u
  let C := A.insideCoordinates hp
  have v := (A.fibreEquiv hp E ⟨T,eT⟩).valid d t
  have vd := C.valid_label v
  refine ⟨v,?_⟩
  intro f vf cr
  have hf := C.valid_label vf
  have one := (A.mem_vertexSet _).mpr ((A.hub_region hp _).mp hf.2.1)
  have two := (A.mem_vertexSet _).mpr ((A.hub_region hp _).mp hf.2.2)
  exact safe _ hf.1 one two _ ⟨(A.fibre_mem hp E ⟨T,eT⟩ v).mp t,(A.fibre_mem hp E ⟨U,eU⟩ v).mp u⟩
    (alternates_comm ((C.map_cross_iff _ v vf).mpr cr))
end BoundaryHull
end Polygon
end

section
namespace Polygon
open CellCoordinates
namespace BoundaryHull
variable {p m} (A : BoundaryHull p m) (hp : 0<p)
theorem low_side (E : A.cutHull.Exterior (by omega)) {i : ℕ} (hi : i<p+1) :
    mapPair A.centralCoordinates.label (i,i+1)∈A.centralEdges E := by
  let h := size p m
  let j : Fin (p+1+1) := ⟨i,by omega⟩
  let d := A.cutHull.side j
  have dE : d∈E.val := E.property.choose_spec ▸ A.cutHull.sides_outside _ E.property.choose j
  have low := A.lower i; have up := A.upper i; have bd := A.bound; have ip : i≤p := by omega
  have aLabel := A.central_label (i:=i) (by omega)
  have bLabel := A.central_label (i:=i+1) (by omega)
  have root : d=(A.vertex i-A.vertex 0,if i<p then A.vertex (i+1)-A.vertex 0 else h) := by
    simp only [d,side,j,if_pos hi,cutHull,if_pos ip]
    split_ifs <;> first | rfl | omega
  have dne : d≠(0,h) := by
    rw [root]; intro equal; simp only [Prod.mk.injEq] at equal
    by_cases lt : i<p
    · rw [if_pos lt] at equal; have := A.upper (i+1); dsimp [h,size] at equal; omega
    · have : i=p := by omega
      have := A.spread (Nat.zero_le i) ip; omega
  refine ⟨d,Or.inl ⟨dE,dne⟩,?_⟩
  have nxt := A.lower (i+1); have cap := A.upper (i+1)
  by_cases lt : i<p
  · simp only [root,if_pos lt,aLabel,bLabel,Cyclic.chordMap,Cyclic.shift,orderedChord,mapPair,centerLabel,if_pos hi,
      if_pos (show i+1<p+1 by omega),pole]
    try dsimp [h,size]
    have := A.inc i lt
    split_ifs <;> ext <;> dsimp <;> omega
  · have ip : i=p := by omega
    subst i
    simp only [root,lt_irrefl,if_false,aLabel,bLabel,Cyclic.chordMap,Cyclic.shift,orderedChord,mapPair,centerLabel,
      if_pos (show p<p+1 by omega),Nat.sub_self,pole]
    try dsimp [h,size]
    split_ifs <;> ext <;> dsimp <;> omega
theorem central_boundary_mem (E : A.cutHull.Exterior (by omega)) {d : Chord}
    (edge : Boundary (2*(p+1)-1) (fun _=>false) d) :
    mapPair A.centralCoordinates.label d ∈A.centralEdges E := by
  let q := p+1
  have turn_low (i : ℕ) (iq : i<q) :
      mapPair A.centralCoordinates.label (turnChord q (i,i+1))∈A.centralEdges E := by
    rw [A.central_chord_turn (by exact ⟨by dsimp; omega,by dsimp [q]; omega⟩)]
    exact lift_invariant A.pole (E.val \ {(0,p+1+m)}) (fun e he => A.cutHull.outside_valid _ E e he.1) _
      (A.low_side hp E iq)
  obtain ⟨a,b⟩ := d
  have ab := edge.1.1; have bh := edge.1.2
  change a<b at ab; change b≤2*(p+1)-1 at bh
  rcases (cyclic_boundary ab bh).mp edge with bq|⟨rfl,rfl⟩
  · subst b
    by_cases aq : a<q
    · exact A.low_side hp E aq
    · let i := a-q
      have l : i+1<q := by dsimp [i,q] at *; omega
      have eq : turnChord q (i,i+1)=(a,a+1) := by
        dsimp [turnChord,imageChord,orderedChord,halfTurn,i,q] at *
        split_ifs <;> ext <;> dsimp <;> omega
      exact eq ▸ turn_low i (by omega)
  · have eq : turnChord q (p,p+1)=(0,2*(p+1)-1) := by
      dsimp [turnChord,imageChord,orderedChord,halfTurn,q]; split_ifs <;> ext <;> dsimp <;> omega
    exact eq ▸ turn_low p (by dsimp [q]; omega)
end BoundaryHull
namespace CentralHole
variable {p m} (X : CentralHole p m) (hp : 0<p)
theorem common_iff_spanning (T U : X.Fibre) :
    T.val.val.edges ∩ U.val.val.edges=X.edges ↔ Spanning ((X.fibreEquiv hp) T).val ((X.fibreEquiv hp) U).val := by
  let C := X.hull.centralCoordinates
  let F := X.exteriorTemplate hp
  let P : ExteriorTemplate.Fibre (2*(p+1+m)-1) X.edges := ⟨T.val.val,T.property⟩
  let Q : ExteriorTemplate.Fibre (2*(p+1+m)-1) X.edges := ⟨U.val.val,U.property⟩
  change _ ↔ Spanning (X.ordinaryFibre hp P) (X.ordinaryFibre hp Q)
  constructor
  · intro eq d t u
    have vd := (X.ordinaryFibre hp P).valid _ t
    have global : mapPair C.label d∈X.edges := eq ▸
      (show mapPair C.label d∈T.val.val.edges ∩ U.val.val.edges from
        ⟨(X.ordinaryFibre_mem hp P vd).mp t,(X.ordinaryFibre_mem hp Q vd).mp u⟩)
    refine ⟨vd,?_⟩
    intro f vf cross
    obtain ⟨v,a,b⟩ := C.valid_label vf
    exact F.safe _ v a b _ global (alternates_comm ((C.map_cross_iff _ vd vf).mpr cross))
  · intro span
    refine Set.Subset.antisymm ?_ (fun e he => ⟨T.property he,U.property he⟩)
    rintro e ⟨t,u⟩
    by_contra ne
    have v := T.val.val.valid _ t
    have ab := F.closed e ⟨v,ne,fun f hf => T.val.val.compatible _ t _ (T.property hf)⟩
    have vd := C.valid_index v ab.1 ab.2
    have back := C.remap v ab.1 ab.2
    have left := (X.ordinaryFibre_mem hp P vd).mpr (by change mapPair C.label (mapPair C.index e)∈T.val.val.edges; rwa [back])
    have right := (X.ordinaryFibre_mem hp Q vd).mpr (by change mapPair C.label (mapPair C.index e)∈U.val.val.edges; rwa [back])
    have mem := X.hull.central_boundary_mem hp X.exterior.choose (span _ left right)
    apply ne; change mapPair C.label (mapPair C.index e)∈X.hull.centralEdges X.exterior.choose at mem
    rwa [back,←X.exterior.choose_spec] at mem
include hp in
noncomputable def spanningPairEquiv :
    {z : Cyclic.CentrallySymmetric (p+1+m) × Cyclic.CentrallySymmetric (p+1+m) //
      z.1.val.edges ∩ z.2.val.edges=X.edges} ≃
    {z : Cyclic.CentrallySymmetric (p+1) × Cyclic.CentrallySymmetric (p+1) // Spanning z.1.val z.2.val} := by
  let D := X.fibreEquiv hp
  let f (z : {z : Cyclic.CentrallySymmetric (p+1+m) × Cyclic.CentrallySymmetric (p+1+m) //
      z.1.val.edges ∩ z.2.val.edges=X.edges}) : X.Fibre × X.Fibre :=
    (⟨z.val.1,fun e h => (show e∈z.val.1.val.edges ∩ z.val.2.val.edges by rwa [z.property]).1⟩,
     ⟨z.val.2,fun e h => (show e∈z.val.1.val.edges ∩ z.val.2.val.edges by rwa [z.property]).2⟩)
  refine ⟨fun z => ⟨(D (f z).1,D (f z).2),(X.common_iff_spanning hp _ _).mp z.property⟩,
    fun z => ⟨((D.symm z.val.1).val,(D.symm z.val.2).val),(X.common_iff_spanning hp _ _).mpr ?_⟩,?_,?_⟩
  · simpa only [←show D=X.fibreEquiv hp from rfl,D.apply_symm_apply] using z.property
  · intro z; apply Subtype.ext; exact Prod.ext (congrArg Subtype.val (D.symm_apply_apply (f z).1)) (congrArg Subtype.val (D.symm_apply_apply (f z).2))
  · intro z; apply Subtype.ext; exact Prod.ext (D.apply_symm_apply z.val.1) (D.apply_symm_apply z.val.2)
end CentralHole
end Polygon
end

namespace Polygon
open Reading Local
theorem key_reference_pair {n} (s : FaceKey n) :
    ∃ (T U : Cyclic.CentrallySymmetric (n+1)),T.val.edges∩U.val.edges=faceEdges s := by
  rcases s with ⟨j,A|A⟩
  · exact paired_key_reference j A
  · let k := j.val+1
    obtain ⟨T,U,sp⟩ := cyclic_spanning_pair k (by dsimp [k];omega)
    let z := (A.spanningPairEquiv (by omega)).symm ⟨(T,U),sp⟩
    have sol : ∃ (T U : Cyclic.CentrallySymmetric (j.val+1+1+(n-(j.val+1)))),T.val.edges∩U.val.edges=A.edges :=
      ⟨z.val.1,z.val.2,z.property⟩
    exact (show j.val+1+1+(n-(j.val+1))=n+1 by have := j.isLt; omega) ▸ sol
theorem key_weight {n u} (arc : OppositeArcs (n+1) u) (s : FaceKey n) : Nat.card (FaceFiber arc s)=faceWeight s :=
  key_weight_of_reference arc s (key_reference_pair s)
end Polygon

namespace Polygon
open Reading
def RecognizesCentral : Prop := ∀ {p m : ℕ} (hp : 0<p) (A : BoundaryHull p m)
    (T U : Cyclic.CentrallySymmetric (p+1+m)), safeCommon T.val U.val A.fullVertices →
    confinedTo T.val U.val A.fullVertices → confinedTo U.val T.val A.fullVertices →
      ∃ X : CentralHole p m, T.val.edges∩U.val.edges=X.edges
def RecognizesPaired : Prop := ∀ {n} (T U : Cyclic.CentrallySymmetric (n+1)) (V : Finset ℕ),
    4≤V.card → (∀ x∈V, x<2*(n+1)) → safeCommon T.val U.val V → pairedSupport T.val U.val V →
      ∃ (j : Fin n) (A : PairedFace n (j.val+1)), T.val.edges∩U.val.edges=pairedEdges A
theorem cover_of_recognition (central : RecognizesCentral) (paired : RecognizesPaired) {n u}
    (arc : OppositeArcs (n+1) u) : CoversAll arc := by
  intro z ne lin
  let T := cyclicEquiv (by omega) arc z.1; let U := cyclicEquiv (by omega) arc z.2
  obtain ⟨V,big,bd,safe,h|h⟩ := exists_cyclic_support arc z ne lin
  · obtain ⟨turn,left,right⟩ := h
    obtain ⟨j,A,ae⟩ := index_fixed_vertices V big bd turn
    let k := j.val+1; let m := n-k
    have go (H : ℕ) (sz : H=k+1+m) (T U : Cyclic.CentrallySymmetric H)
        (s : safeCommon T.val U.val A.fullVertices) (a : confinedTo T.val U.val A.fullVertices)
        (b : confinedTo U.val T.val A.fullVertices) : ∃ X : CentralHole k m, T.val.edges∩U.val.edges=X.edges := by
      subst H
      exact central (by omega) A T U s a b
    obtain ⟨X,eq⟩ := go (n+1) (by have := j.isLt; dsimp [k,m];omega) T U (ae.symm ▸ safe) (ae.symm ▸ left) (ae.symm ▸ right)
    exact ⟨⟨j,.inr X⟩,eq⟩
  · obtain ⟨j,A,eq⟩ := paired T U V big bd safe h
    exact ⟨⟨j,.inl A⟩,eq⟩
theorem total_via_recognition (central : RecognizesCentral) (paired : RecognizesPaired) {n}
    (ω : List (Fin n)) (hn : 1≤n) :
    geometricCount ω=(2*n).choose n*(2*n+1)/2+n*(2*n-2).choose n+(n-1)*(2*n-2).choose (n+1) :=
  registered_total_of_faces ω hn (cover_of_recognition central paired _) (key_weight _)
end Polygon

namespace Polygon
open CellCoordinates
theorem closed_of_common_pair {M p m} (hp : 0<p) (sum : M=p+m) (V : Finset ℕ)
    (card : V.card=p+1) (bound : ∀ x∈V, x≤M) (T U : Half M)
    (ht : ChangesIn T U (fun x => x∈V)) (hu : ChangesIn U T (fun x => x∈V))
    (safe : ∀ x∈V, ∀ y∈V, ∀ f∈T.edges∩U.edges, ¬Crosses M (fun _=>false) (x,y) f)
    {e : Chord} (free : FreeChord M (T.edges ∩ U.edges) e) : e.1∈V ∧ e.2∈V := by
  subst M
  let A := BoundaryHull.ofSet V card bound
  have eq : A.vertexSet=V := BoundaryHull.ofSet_vertexSet V card bound
  have cl : ChangesIn T U (fun x => x∈A.vertexSet) := by rwa [eq]
  have cr : ChangesIn U T (fun x => x∈A.vertexSet) := by rwa [eq]
  obtain ⟨E,hE⟩ := A.exterior_of_pair hp T U cl cr (fun e _ a b f hf => safe e.1 (eq ▸ a) e.2 (eq ▸ b) f hf)
  have z := A.free_in_hub hp E (e:=e) (hE ▸ free)
  rwa [eq] at z
theorem BoundaryHull.exterior_of_template {p m} (A : BoundaryHull p m) (hp : 0<p) (E : Set Chord)
    (F : ExteriorTemplate (p+m) (fun x => x∈A.vertexSet) E) (sides : ∀ i, A.side i∈E) :
    ∃ X : A.Exterior hp, E=X.val := by
  let C := A.insideCoordinates hp
  let I : Half p := Reading.sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  let CI := C.extend (u:=fun _=>false) I
  have verts {x} : region (p+m) (fun _=>false) (A.marks hp).chord (BoundaryHull.code none) x ↔ x∈A.vertexSet :=
    (A.hub_region hp _).trans (A.mem_vertexSet _).symm
  let J : CellTri (p+m) (fun _=>false) (fun x => x∈A.vertexSet) := {
    edges := CI.edges
    valid := fun f hf => ⟨(CI.valid f hf).1,verts.mp (CI.valid f hf).2.1,verts.mp (CI.valid f hf).2.2⟩
    compatible := CI.compatible
    maximal := fun f vf a b => CI.maximal f vf (verts.mpr a) (verts.mpr b) }
  let R := F.insert J
  let S : (A.marks hp).Face := ⟨R.val,fun i => R.property (sides i)⟩
  let X : A.Exterior hp := ⟨A.outsideEdges hp S,⟨S,rfl⟩⟩
  refine ⟨X,Set.Subset.antisymm ?_ ?_⟩
  · intro e he
    by_contra missing
    have ve := F.valid _ he
    have ab := A.free_in_hub hp X (e:=e) ⟨ve,missing,fun f hf => by
      obtain ⟨j,mem⟩ := hf; exact R.val.compatible _ (R.property he) _ mem.1⟩
    have v := C.valid_index ve (verts.mpr ab.1) (verts.mpr ab.2)
    have bk := C.remap ve (verts.mpr ab.1) (verts.mpr ab.2)
    have bd : Boundary p (fun _=>false) (mapPair C.index e) := by
      refine ⟨v,?_⟩; intro f vf cr
      have w := C.valid_label vf
      apply F.safe _ w.1 (verts.mp w.2.1) (verts.mp w.2.2) e he
      have orig := (C.map_cross_iff (fun _=>false) v vf).mpr cr
      rwa [bk,show Crosses (p+m) (fun _=>false) e (mapPair C.label f) ↔ Crosses (p+m) (fun _=>false) (mapPair C.label f) e from ⟨alternates_comm,alternates_comm⟩] at orig
    have present := (A.side_iff_local_boundary hp X v).mpr bd
    change mapPair C.label (mapPair C.index e)∈X.val at present
    exact missing (bk ▸ present)
  · rintro e ⟨j,mem⟩
    by_contra miss
    have ve := S.val.valid _ mem.1
    have ab := F.closed e ⟨ve,miss,fun f hf => S.val.compatible _ mem.1 _ (R.property hf)⟩
    have inn : @onBank (p+m) (fun _=>false) (A.side j) (!(BoundaryHull.outward j)) e :=
      ⟨verts.mpr ab.1 j,verts.mpr ab.2 j⟩
    have out : @onBank (p+m) (fun _=>false) (A.side j) (BoundaryHull.outward j) e := by
      simpa [BoundaryHull.marks,BoundaryHull.code] using mem.2 j
    have eq : e=A.side j := by
      cases b : BoundaryHull.outward j <;> simp only [b,Bool.not_true,Bool.not_false] at inn out
      · exact bank_both_eq (A.side_valid hp j) ve inn out
      · exact bank_both_eq (A.side_valid hp j) ve out inn
    exact miss (eq ▸ sides j)
end Polygon

section
namespace Polygon
def translateChord (r : ℕ) (e : Chord) : Chord := (r+e.1,r+e.2)
theorem translate_valid {h} (i : Fin h) {e : Chord} (v : Valid h e) :
    Valid (2*h-1) (translateChord i e) := by
  have l := v.1; have b := v.2; have r := i.isLt
  exact ⟨Nat.add_lt_add_left l _,by dsimp [translateChord]; omega⟩
theorem translate_rotate {h} (i : Fin h) {e : Chord} (v : Valid h e) :
    Cyclic.chordMap (Cyclic.shift (2*h) i) e=translateChord i e := by
  have l := v.1; have b := v.2; have r := i.isLt
  dsimp [Cyclic.chordMap,Cyclic.shift,orderedChord,translateChord]
  split_ifs <;> ext <;> dsimp <;> omega
theorem translate_cross {h} (i : Fin h) {e f : Chord} (ve : Valid h e) (vf : Valid h f) :
    Crosses (2*h-1) (fun _=>false) (translateChord i e) (translateChord i f) ↔ Crosses h (fun _=>false) e f := by
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  rw [cyclic_cross ve.1 vf.1,translateChord,translateChord,cyclic_cross (Nat.add_lt_add_left ve.1 _) (Nat.add_lt_add_left vf.1 _)]
  simp
theorem in_one_half {h} (i : Fin h) {e : Chord} (ve : Valid (2*h-1) e)
    (safe : ¬Crosses (2*h-1) (fun _=>false) (diameterAt h i) e) :
    (i.val ≤ e.1 ∧ e.2 ≤ i.val+h) ∨ (i.val ≤ (turnChord h e).1 ∧ (turnChord h e).2 ≤ i.val+h) := by
  obtain ⟨a,b⟩ := e
  have r := i.isLt; have ab := ve.1; have bh := ve.2; change a<b at ab; change b ≤ 2*h-1 at bh
  dsimp only [diameterAt] at safe; rw [cyclic_cross (by omega) ab] at safe
  dsimp [turnChord,imageChord,orderedChord,halfTurn]; split_ifs <;> omega
theorem in_half_iff {h} (i : Fin h) {e : Chord} (ve : Valid (2*h-1) e) :
    (i.val ≤ e.1 ∧ e.2 ≤ i.val+h) ↔ ∃ f, Valid h f ∧ translateChord i f=e := by
  obtain ⟨a,b⟩ := e
  have ab := ve.1; change a<b at ab
  refine ⟨fun ⟨lo,hi⟩ => ⟨(a-i.val,b-i.val),⟨by change a-i.val<b-i.val; omega,by change b-i.val ≤ h; omega⟩,?_⟩,?_⟩
  · dsimp at lo hi; apply Prod.ext <;> dsimp [translateChord] <;> omega
  · rintro ⟨f,hf,eq⟩
    have x := congrArg Prod.fst eq; have y := congrArg Prod.snd eq
    dsimp [translateChord] at x y ⊢; have := hf.2; omega
theorem symmetric_half_ext {h} (i : Fin h) (G H : Set Chord)
    (vG : ∀ e∈G, Valid (2*h-1) e) (vH : ∀ e∈H, Valid (2*h-1) e)
    (tG : ∀ e∈G, turnChord h e∈G) (tH : ∀ e∈H, turnChord h e∈H)
    (dG : ∀ e∈G, ¬Crosses (2*h-1) (fun _=>false) (diameterAt h i) e)
    (dH : ∀ e∈H, ¬Crosses (2*h-1) (fun _=>false) (diameterAt h i) e)
    (agree : ∀ e, Valid h e → (translateChord i e∈G ↔ translateChord i e∈H)) : G=H := by
  have hh : 0<h := by have := i.isLt; omega
  have sub (S T : Set Chord) (vs : ∀ e∈S, Valid (2*h-1) e) (ts : ∀ e∈S, turnChord h e∈S)
      (tt : ∀ e∈T, turnChord h e∈T) (ds : ∀ e∈S, ¬Crosses (2*h-1) (fun _=>false) (diameterAt h i) e)
      (lift : ∀ e, Valid h e → translateChord i e∈S → translateChord i e∈T) : S⊆T := by
    intro e he
    rcases in_one_half i (vs e he) (ds e he) with direct|opposite
    · obtain ⟨f,v,eq⟩ := (in_half_iff i (vs e he)).mp direct
      exact eq ▸ lift f v (eq ▸ he)
    · obtain ⟨f,v,eq⟩ := (in_half_iff i (vs _ (ts e he))).mp opposite
      have turned : turnChord h e∈T := eq ▸ lift f v (eq ▸ ts e he)
      simpa only [turn_double hh (vs e he)] using tt _ turned
  exact Set.Subset.antisymm (sub G H vG tG tH dG (fun e v => (agree e v).mp)) (sub H G vH tH tG dH (fun e v => (agree e v).mpr))
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m)
theorem cut_vertex_iff {x : ℕ} (xh : x ≤ size p m) :
    x∈A.cutHull.vertexSet ↔ A.pole.val+x∈A.fullVertices := by
  let h := size p m
  let r := A.pole.val
  have hr : r<h := A.pole.isLt
  have br := A.bound
  change x∈A.cutHull.vertexSet ↔ r+x∈A.fullVertices
  rw [A.cutHull.mem_vertexSet,A.mem_fullVertices]
  by_cases top : x=h
  · rw [top]
    have pole : r∈A.vertexSet := (A.mem_vertexSet _).mpr ⟨0,rfl⟩
    exact ⟨fun _ => ⟨by change r+h<2*h; omega,by simpa [poleOf,h] using pole⟩,fun _ => ⟨Fin.last (p+1),A.cut_last⟩⟩
  · have xlt : x<h := by change x ≤ h at xh; omega
    constructor
    · rintro ⟨j,eq⟩
      have jp : j.val ≤ p := by
        by_contra! above
        have z : j.val=p+1 := by have := j.isLt; omega
        rw [z,A.cut_last] at eq; exact top eq.symm
      change (if j.val ≤ p then A.vertex j-A.vertex 0 else h)=x at eq
      rw [if_pos jp] at eq
      have lo := A.lower j; have up := A.upper j
      have val : r+x=A.vertex j := by dsimp [r,pole]; omega
      have lim : r+x<h := by rw [val]; dsimp [h,size]; omega
      refine ⟨by omega,?_⟩
      change poleOf h (r+x)∈A.vertexSet
      rw [poleOf,if_pos lim,val]; exact (A.mem_vertexSet _).mpr ⟨⟨j.val,by omega⟩,rfl⟩
    · rintro ⟨_,mem⟩
      have low {x : ℕ} (hx : x∈A.vertexSet) : r ≤ x := by
        obtain ⟨j,rfl⟩ := (A.mem_vertexSet _).mp hx; exact A.lower j
      change poleOf h (r+x)∈A.vertexSet at mem
      have lim : r+x<h := by
        by_contra! hi
        rw [poleOf,if_neg (by omega)] at mem; have := low mem; omega
      rw [poleOf,if_pos lim] at mem
      obtain ⟨j,eq⟩ := (A.mem_vertexSet _).mp mem
      let z : Fin (p+1+1) := ⟨j.val,by have := j.isLt; omega⟩
      refine ⟨z,?_⟩
      change (if j.val ≤ p then A.vertex j-A.vertex 0 else h)=x
      rw [if_pos (Nat.le_of_lt_succ j.isLt),eq]
      dsimp [r,pole]; omega
end BoundaryHull
end Polygon
end

section
namespace Polygon
open Reading
private theorem cross_slice {h} (i : Fin h) {e f : Chord} (ve : Valid h e) (vf : Valid (2*h-1) f)
    (ok : ¬Crosses (2*h-1) (fun _=>false) (diameterAt h i) f)
    (cr : Crosses (2*h-1) (fun _=>false) (translateChord i e) f) : ∃ g, Valid h g ∧ translateChord i g=f := by
  apply (in_half_iff i vf).mp
  obtain ⟨a,b⟩ := e; obtain ⟨x,y⟩ := f
  have hi := i.isLt; have ab := ve.1; have bh := ve.2; have xy := vf.1
  change a<b at ab; change b ≤ h at bh; change x<y at xy
  change ¬Crosses _ _ (i.val,i.val+h) (x,y) at ok
  change Crosses _ _ (i.val+a,i.val+b) (x,y) at cr
  rw [cyclic_cross (by omega) xy] at ok cr
  exact ⟨by dsimp; omega,by dsimp; omega⟩
namespace BoundaryHull
variable {p m : ℕ} (A : BoundaryHull p m) (hp : 0<p)
private noncomputable def reference : A.cutHull.Exterior (by omega) := by
  let D := A.cutHull
  let base : Half (p+1) := sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  let gaps : D.Fillings := fun _ => sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
  let T := (D.completions (by omega)).symm (base,gaps)
  exact ⟨D.outsideEdges (by omega) T,⟨T,rfl⟩⟩
include hp in
theorem recognize_central (T U : Cyclic.CentrallySymmetric (p+1+m))
    (ht : ChangesIn T.val U.val (fun x => x∈A.fullVertices))
    (hu : ChangesIn U.val T.val (fun x => x∈A.fullVertices))
    (safe : ∀ x∈A.fullVertices, ∀ y∈A.fullVertices, ∀ f∈T.val.edges∩U.val.edges,
      ¬Crosses (2*(p+1+m)-1) (fun _=>false) (x,y) f) :
    ∃ X : CentralHole p m, T.val.edges ∩ U.val.edges=X.edges := by
  let h := p+1+m
  let i := A.pole
  let G := T.val.edges ∩ U.val.edges
  let V := A.fullVertices
  let D := A.cutHull
  let d : Chord := (0,h)
  let R : Set Chord := {e | Valid h e ∧ (translateChord i e∈G ∨ e=d)}
  have hh : 0<h := by dsimp [h]; omega
  have hi : i.val<h := i.isLt
  have vG (e : Chord) (he : e∈G) : Valid (2*h-1) e := T.val.valid _ he.1
  have symG (e : Chord) (he : e∈G) : turnChord h e∈G := ⟨T.property _ he.1,U.property _ he.2⟩
  have mem (x : ℕ) (xh : x ≤ h) : x∈D.vertexSet ↔ i.val+x∈V := A.cut_vertex_iff xh
  have ends : i.val∈V ∧ i.val+h∈V := by
    have lo := (mem 0 (by omega)).mp ((D.mem_vertexSet _).mpr ⟨0,A.cut_first⟩)
    have top := (mem h le_rfl).mp ((D.mem_vertexSet _).mpr ⟨Fin.last (p+1),A.cut_last⟩)
    exact ⟨by simpa only [Nat.add_zero] using lo,top⟩
  have dsafe (e : Chord) (he : e∈G) : ¬Crosses (2*h-1) (fun _=>false) (diameterAt h i) e :=
    safe _ ends.1 _ ends.2 e he
  have absent : diameterAt h i∉G := by
    let z := A.vertex 1
    have vv : z∈A.vertexSet := (A.mem_vertexSet _).mpr ⟨⟨1,by omega⟩,rfl⟩
    have zi : i.val<z := A.inc 0 hp
    have zh : z<h := by have := A.upper 1; have := A.bound; dsimp [z,h]; omega
    have one : z∈V := Finset.mem_union_left _ vv
    have two : z+h∈V := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z,vv,Nat.add_comm _ _⟩)
    intro he; apply safe _ one _ two _ he
    exact (cyclic_cross (by omega : z<z+h) (by omega : i.val < i.val+h)).mpr (by omega)
  have closed (e : Chord) (free : FreeChord (2*h-1) G e) : e.1∈V ∧ e.2∈V := by
    apply closed_of_common_pair (p:=2*p+1) (m:=2*m) (by omega) (by omega) _ _ _ T.val U.val ht hu safe free
    · rw [A.fullVertices_card]; omega
    · intro x hx; have z := (A.mem_fullVertices.mp hx).1; omega
  have tmpl : ExteriorTemplate h (fun x => x∈D.vertexSet) R := by
    refine ⟨fun _ he => he.1,?_,?_,?_⟩
    · intro e he f hf
      rcases he.2 with eg|ed
      · rcases hf.2 with fg|fd
        · exact fun cross => T.val.compatible _ eg.1 _ fg.1 ((translate_cross i he.1 hf.1).mpr cross)
        · obtain ⟨a,b⟩ := e; rw [fd]; change ¬Crosses h (fun _=>false) (a,b) (0,h)
          rw [cyclic_cross he.1.1 hh]; have n := he.1.2; change b ≤ h at n; omega
      · obtain ⟨a,b⟩ := f; rw [ed]; change ¬Crosses h (fun _=>false) (0,h) (a,b)
        rw [cyclic_cross hh hf.1.1]; have n := hf.1.2; change b ≤ h at n; omega
    · intro e v va vb f hf
      rcases hf.2 with fg|fd
      · exact fun cross => safe _ ((mem _ (v.1.le.trans v.2)).mp va) _ ((mem _ v.2).mp vb) _ fg
          ((translate_cross i v hf.1).mpr cross)
      · obtain ⟨a,b⟩ := e; rw [fd]; change ¬Crosses h (fun _=>false) (a,b) (0,h)
        rw [cyclic_cross v.1 hh]; have n := v.2; change b ≤ h at n; omega
    · intro e free
      have ve := free.1
      have ne : translateChord i e∉G := fun he => free.2.1 ⟨ve,Or.inl he⟩
      have full := closed (translateChord i e) ⟨translate_valid i ve,ne,fun f hf cross => by
        obtain ⟨g,vg,eq⟩ := cross_slice i ve (vG _ hf) (dsafe _ hf) cross
        apply free.2.2 g ⟨vg,Or.inl (eq ▸ hf)⟩
        apply (translate_cross i ve vg).mp
        rwa [eq]⟩
      exact ⟨(mem _ (ve.1.le.trans ve.2)).mpr full.1,(mem _ ve.2).mpr full.2⟩
  have sides (j : Fin (p+1+1)) : D.side j∈R := by
    let e := D.side j
    have ve : Valid h e := D.side_valid (by omega) j
    refine ⟨ve,?_⟩
    by_cases cut : e=d
    · exact Or.inr cut
    left
    have fmem : e∈(A.reference hp).val := (A.reference hp).property.choose_spec ▸ D.sides_outside _ (A.reference hp).property.choose j
    have outer : translateChord i e∈A.centralEdges (A.reference hp) := by
      rw [←translate_rotate i ve]
      exact ⟨e,Or.inl ⟨fmem,cut⟩,rfl⟩
    obtain ⟨x,y⟩ := D.side_vertices j
    have va := (mem _ (ve.1.le.trans ve.2)).mp x; have vb := (mem _ ve.2).mp y
    have test (P Q : Half (2*h-1)) (changed : ChangesIn P Q (fun x => x∈V)) (common : ∀ f∈P.edges∩Q.edges, f∈G) :
        translateChord i e∈P.edges := by
      apply P.maximal _ (translate_valid i ve)
      intro f hf
      by_cases both : f∈Q.edges
      · exact safe _ va _ vb f (common f ⟨hf,both⟩)
      · have v := changed f hf both
        exact fun cross => A.fullVertices_safe hp (A.reference hp) (P.valid f hf) v.1 v.2 _ outer (alternates_comm cross)
    exact ⟨test T.val U.val ht (fun _ he => he),test U.val T.val hu (fun _ he => ⟨he.2,he.1⟩)⟩
  obtain ⟨E,eE⟩ := D.exterior_of_template (by omega) R tmpl sides
  let X : CentralHole p m := ⟨A,A.centralEdges E,⟨E,rfl⟩⟩
  have fullForm : G=X.edges := by
    let I : Half (p+1) := sweepTriangulation (fun _=>false) id (fun _ h _ => h) (fun _ _ _ _ _ _ h => h)
    let W := X.complete I
    have dw : diameterAt h i∈W.val.edges := Cyclic.diameter_in_build hh i _
    apply symmetric_half_ext i G X.edges vG (fun e he => W.val.valid e (X.complete_contains I he)) symG
      (fun e he => lift_invariant i (E.val \ {d}) (fun f hf => D.outside_valid _ E f hf.1) e he)
      dsafe (fun e he => W.val.compatible _ dw e (X.complete_contains I he))
    intro e ve
    change translateChord i e∈G ↔ translateChord i e∈liftHalfEdges i (E.val \ {d})
    rw [←translate_rotate i ve,liftHalfEdges_mem i (fun f hf => D.outside_valid _ E f hf.1) ve,←eE,translate_rotate i ve]
    change translateChord i e∈G ↔ (Valid h e ∧ (translateChord i e∈G ∨ e=d)) ∧ e≠d
    refine ⟨fun he => ⟨⟨ve,Or.inl he⟩,?_⟩,fun h => h.1.2.resolve_right h.2⟩
    intro eq; subst e; apply absent
    simpa only [d,translateChord,Nat.add_zero,diameterAt] using he
  exact ⟨X,fullForm⟩
end BoundaryHull
end Polygon
end

namespace Polygon
open Reading
private theorem antipode_bound {h x : ℕ} (xb : x<2*h) : halfTurn h x<2*h := by unfold halfTurn;split <;> omega
private theorem antipode_back {h x : ℕ} (xb : x<2*h) : halfTurn h (halfTurn h x)=x := by unfold halfTurn;split_ifs <;> omega
private theorem rotate_support {h} (T U : Cyclic.CentrallySymmetric h) (V : Finset ℕ)
    (bound : ∀ x∈V,x<2*h) (safe : safeCommon T.val U.val V) :
    safeCommon T.val U.val (V.image (halfTurn h)) := by
  rintro _ gx _ gy ⟨a,b⟩ ed cross
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp gx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp gy
  have ab := T.val.valid _ ed.1
  have xh := bound _ hx; have yh := bound _ hy
  have ah : a<2*h := by have l := ab.1;have r := ab.2;change a<b at l;change b≤2*h-1 at r;omega
  have bh : b<2*h := by have t := ab.2;change b≤2*h-1 at t; omega
  have eq (z) (zh : z<2*h) : Cyclic.shift (2*h) h z=halfTurn h z := by unfold Cyclic.shift halfTurn;split_ifs <;> omega
  have inverse := (Cyclic.rot_cross (s:=h) (by omega) (antipode_bound xh) (antipode_bound yh) ah bh).mpr cross
  simp only [Cyclic.chordMap,eq _ (antipode_bound xh),eq _ (antipode_bound yh),eq a ah,eq b bh,
    antipode_back xh,antipode_back yh] at inverse
  apply safe x hx y hy _ ⟨T.property (a,b) ed.1,U.property (a,b) ed.2⟩
  by_cases xy : x≤y
  · simpa only [orderedChord,min_eq_left xy,max_eq_right xy] using inverse
  · have yx : y≤x := by omega
    have tr : Crosses (2*h-1) (fun _=>false) (y,x) (orderedChord (halfTurn h a) (halfTurn h b)) := by
      simpa only [orderedChord,min_eq_right yx,max_eq_left yx] using inverse
    exact alternates_swap₁ tr
private theorem rotate_confined {h} {T U : Half (2*h-1)} {V : Finset ℕ} (steps : orbitConfined T U V) :
    orbitConfined T U (V.image (halfTurn h)) := by
  intro e he ne
  have w := T.valid _ he
  have lh : e.1<2*h := by have := w.1;have := w.2; omega
  have rh : e.2<2*h := by have := w.2; omega
  rcases steps e he ne with a|b
  · exact .inr ⟨Finset.mem_image_of_mem _ a.1,Finset.mem_image_of_mem _ a.2⟩
  · exact .inl ⟨Finset.mem_image.mpr ⟨_,b.1,antipode_back lh⟩,Finset.mem_image.mpr ⟨_,b.2,antipode_back rh⟩⟩
private theorem anchored_half {h} (hh : 0<h) (i : Fin h) (T : Cyclic.CentrallySymmetric h)
    (diam : diameterAt h i∈T.val.edges) : ∃ L : Half h,Cyclic.build hh (i,L)=T := by
  let D := Cyclic.diameterEquiv hh
  have key := Cyclic.continued_diameter hh T i diam
  refine ⟨(D.symm T).2,?_⟩
  rw [←key]
  exact D.apply_symm_apply T
private theorem half_at {h} (hh : 0<h) (i : Fin h) (L : Half h) {a b} (ab : a<b) (bh : b≤h) :
    (a+i.val,b+i.val)∈(Cyclic.build hh (i,L)).val.edges ↔ (a,b)∈L.edges := by
  have il := i.isLt
  have ht := liftHalfEdges_mem i L.valid (e:=(a,b)) ⟨ab,bh⟩
  rw [liftHalfEdges_tri hh] at ht
  simpa [Cyclic.chordMap,Cyclic.shift,orderedChord,show a+i.val<2*h by omega,
    show b+i.val<2*h by omega,ab.le] using ht
private theorem confine_half {h} (hh : 0<h) (i : Fin h) (L R : Half h) (V : Finset ℕ)
    (inside : ∀ x∈V,i.val≤x ∧ x≤ i.val+h)
    (steps : orbitConfined (Cyclic.build hh (i,L)).val (Cyclic.build hh (i,R)).val V) :
    ChangesIn L R (fun x => x+i.val∈V) := by
  rintro ⟨a,b⟩ ed miss
  obtain ⟨ab,bh⟩ := L.valid _ ed
  change a<b at ab; change b≤h at bh
  rcases steps (a+i.val,b+i.val) ((half_at hh i L ab bh).mpr ed)
    (fun z => miss ((half_at hh i R ab bh).mp z)) with both|turned
  · exact both
  · have av := inside _ turned.1
    have bv := inside _ turned.2
    change i.val≤halfTurn h (a+i.val) ∧ halfTurn h (a+i.val)≤ i.val+h at av
    change i.val≤halfTurn h (b+i.val) ∧ halfTurn h (b+i.val)≤ i.val+h at bv
    have il := i.isLt
    unfold halfTurn at av bv
    have endpts : a=0 ∧ b=h := by split_ifs at av bv <;> omega
    rcases endpts with ⟨rfl,rfl⟩
    exact False.elim (miss (outer_edge hh R))
private theorem safe_half {h} (hh : 0<h) (i : Fin h) (L R : Half h) (V : Finset ℕ)
    (safe : safeCommon (Cyclic.build hh (i,L)).val (Cyclic.build hh (i,R)).val V) :
    ∀ e, Valid h e → e.1+i.val∈V → e.2+i.val∈V → ∀ f∈L.edges∩R.edges,
      ¬Crosses h (fun _=>false) e f := by
  rintro ⟨a,b⟩ v ax bx ⟨c,d⟩ common cross
  obtain ⟨cd,dh⟩ := L.valid _ common.1
  have cn : (c+i.val,d+i.val)∈(Cyclic.build hh (i,L)).val.edges ∩ (Cyclic.build hh (i,R)).val.edges :=
    ⟨(half_at hh i L cd dh).mpr common.1,(half_at hh i R cd dh).mpr common.2⟩
  apply safe _ ax _ bx _ cn
  simpa [Crosses,Alternates,position] using cross
private theorem half_exterior {p m} (hp : 0<p) (i : Fin (p+m)) (L R : Half (p+m)) (W : Finset ℕ)
    (size : W.card=p+1) (bound : ∀ x∈W,x≤p+m)
    (left : ChangesIn L R (·∈W)) (right : ChangesIn R L (·∈W))
    (safe : ∀ e, Valid (p+m) e → e.1∈W → e.2∈W → ∀ f∈L.edges∩R.edges,
      ¬Crosses (p+m) (fun _=>false) e f) :
    ∃ X : OrdinaryHole p m hp, liftHalfEdges i (L.edges∩R.edges)=X.edges := by
  let A : BoundaryHull p m := BoundaryHull.ofSet W size bound
  have av : A.vertexSet=W := BoundaryHull.ofSet_vertexSet .. 
  obtain ⟨E,common⟩ := A.exterior_of_pair hp L R (av ▸ left) (av ▸ right) (av ▸ safe)
  exact ⟨⟨i,A,liftHalfEdges i (L.edges∩R.edges),⟨E,congrArg _ common⟩⟩,rfl⟩
private theorem key_from_half {n} (i : Fin (n+1)) (L R : Half (n+1)) (W : Finset ℕ)
    (big : 4≤W.card) (bound : ∀ x∈W,x≤n+1)
    (left : ChangesIn L R (·∈W)) (right : ChangesIn R L (·∈W))
    (safe : ∀ e, Valid (n+1) e → e.1∈W → e.2∈W → ∀ f∈L.edges∩R.edges,
      ¬Crosses (n+1) (fun _=>false) e f) :
    ∃ j : Fin n, ∃ A : PairedFace n (j.val+1),liftHalfEdges i (L.edges∩R.edges)=pairedEdges A := by
  have sub : W⊆Finset.range (n+2) := fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (bound x hx))
  have high : W.card≤n+2 := by simpa using Finset.card_le_card sub
  let j : Fin n := ⟨W.card-4,by omega⟩
  have ok : j.val+1<n := by dsimp [j];omega
  have size : W.card=j.val+1+2+1 := by dsimp [j];omega
  have shape : j.val+1+2+(n-(j.val+1)-1)=n+1 := by omega
  have get {N : ℕ} (eq : j.val+1+2+(n-(j.val+1)-1)=N) (off : Fin N) (A B : Half N)
      (bd : ∀ x∈W,x≤N) (l : ChangesIn A B (·∈W)) (r : ChangesIn B A (·∈W))
      (s : ∀ e, Valid N e → e.1∈W → e.2∈W → ∀ f∈A.edges∩B.edges, ¬Crosses N (fun _=>false) e f) :
      ∃ X : OrdinaryHole (j.val+1+2) (n-(j.val+1)-1) (by omega), liftHalfEdges off (A.edges∩B.edges)=X.edges := by
    subst N
    exact half_exterior (by omega) off A B W size bd l r s
  obtain ⟨X,edges⟩ := get shape i L R bound left right safe
  refine ⟨j,(unpair ok).symm X,?_⟩
  simpa only [pairedEdges,dif_pos ok,Equiv.apply_symm_apply] using edges
private theorem recognize_half {n} (T U : Cyclic.CentrallySymmetric (n+1)) (i : Fin (n+1))
    (diam : diameterAt (n+1) i∈T.val.edges∩U.val.edges) (V : Finset ℕ) (big : 4≤V.card)
    (inside : ∀ x∈V,i.val≤x ∧ x ≤ i.val+(n+1)) (safe : safeCommon T.val U.val V)
    (tu : orbitConfined T.val U.val V) (ut : orbitConfined U.val T.val V) :
    ∃ j : Fin n, ∃ A : PairedFace n (j.val+1),T.val.edges∩U.val.edges=pairedEdges A := by
  obtain ⟨L,rfl⟩ := anchored_half (by omega) i T diam.1
  obtain ⟨R,rfl⟩ := anchored_half (by omega) i U diam.2
  let W := V.image (fun x=>x-i.val)
  have wc : W.card=V.card := Finset.card_image_of_injOn (by
    intro x hx y hy eq;have a := (inside x hx).1; have b := (inside y hy).1; change x-i.val=y-i.val at eq; omega)
  have mem (x) : x∈W ↔ x+i.val∈V := by
    constructor
    · intro m;obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp m
      have le := (inside z hz).1
      rwa [Nat.sub_add_cancel le]
    · intro m; exact Finset.mem_image.mpr ⟨x+i.val,m,by omega⟩
  have wb (x) (m : x∈W) : x≤n+1 := by have := (inside _ ((mem x).mp m)).2;omega
  have ch {A B : Half (n+1)} (z : ChangesIn A B (fun x => x+i.val∈V)) : ChangesIn A B (·∈W) :=
    fun e p q => ⟨(mem _).mpr (z e p q).1,(mem _).mpr (z e p q).2⟩
  rw [build_edges_inter]
  exact key_from_half i L R W (wc ▸ big) wb (ch (confine_half (by omega) i L R V inside tu))
    (ch (confine_half (by omega) i R L V inside ut)) (fun e v a b =>
      safe_half (by omega) i L R V safe e v ((mem _).mp a) ((mem _).mp b))
theorem paired_recognition {n} (T U : Cyclic.CentrallySymmetric (n+1)) (i : Fin (n+1))
    (diam : diameterAt (n+1) i∈T.val.edges∩U.val.edges) (V : Finset ℕ) (big : 4≤V.card)
    (bound : ∀ x∈V,x<2*(n+1))
    (side : (∀ x∈V,i.val≤x ∧ x ≤ i.val+(n+1)) ∨ (∀ x∈V,x ≤ i.val ∨ i.val+(n+1)≤x))
    (safe : safeCommon T.val U.val V) (tu : orbitConfined T.val U.val V) (ut : orbitConfined U.val T.val V) :
    ∃ j : Fin n, ∃ A : PairedFace n (j.val+1),T.val.edges∩U.val.edges=pairedEdges A := by
  rcases side with inside|outside
  · exact recognize_half T U i diam V big inside safe tu ut
  let W := V.image (halfTurn (n+1))
  have wc : W.card=V.card := Finset.card_image_of_injOn (by
    intro x hx y hy eq
    have e := congrArg (halfTurn (n+1)) eq
    simpa only [antipode_back (bound x hx),antipode_back (bound y hy)] using e)
  have inside (x) (hx : x∈W) : i.val≤x ∧ x ≤ i.val+(n+1) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have z := outside y hy; have lim := bound y hy; have il := i.isLt
    unfold halfTurn; split <;> omega
  exact recognize_half T U i diam W (wc ▸ big) inside (rotate_support T U V bound safe)
    (rotate_confined tu) (rotate_confined ut)
theorem paired_support_key {n} (T U : Cyclic.CentrallySymmetric (n+1)) (V : Finset ℕ) (big : 4≤V.card)
    (bound : ∀ x∈V,x<2*(n+1)) (safe : safeCommon T.val U.val V) (support : pairedSupport T.val U.val V) :
    ∃ j : Fin n, ∃ A : PairedFace n (j.val+1),T.val.edges∩U.val.edges=pairedEdges A := by
  obtain ⟨tu,ut,i,ih,diam,side⟩ := support
  exact paired_recognition T U ⟨i,ih⟩ diam V big bound side safe tu ut
end Polygon

namespace Polygon
open Reading
theorem all_ranks {n} (ω : List (Fin n)) (hn : 1≤n) :
    geometricCount ω=(2*n).choose n*(2*n+1)/2+n*(2*n-2).choose n+(n-1)*(2*n-2).choose (n+1) := by
  apply total_via_recognition _ _ ω hn
  · intro p m hp A T U safe a b; exact A.recognize_central hp T U a b safe
  · intro n T U V big bd safe paired; exact paired_support_key T U V big bd safe paired
end Polygon
end A344228

theorem OMA.solution : type_of% @OMA.S_oeis_a344228.main := by
  intro n hn ω nd hl
  exact (A344228.Reading.registered_geometric_ncard n ω nd hl).trans (A344228.Polygon.all_ranks ω hn)
