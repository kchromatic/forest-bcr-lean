import ForestBCR.LocationCells

/-!
Length identities and normalized child windows on a common sheet.
Every open cell tests all the supplied breakpoints by one midpoint.
Any selected position in its closure gives the same choice of cell.
-/
noncomputable section
namespace ForestBCR.Pruning.Run.Sheet.Mosaic
open Network Finset ForestBCR.Subdivision
open scoped Classical
variable {V E D R C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {P : Finset E} {r : R} {u : D × Bool}
    {k : Finset E → Finset V → D} {c : E → ℝ} {B : Finset ℝ} [Fintype C]
    {s : H.Sheet k L C} {i j : C} {t a b l : ℝ} (m : s.Mosaic B)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

def Inside (i : C) (r : R) (u : D × Bool) (a b : ℝ) :=
  s.Along i r u ∧ a < m.mid i u ∧ m.mid i u < b

def top (i : C) (r : R) (u : D × Bool) := if s.Along i r u then m.hi i u else m.lo i u

lemma top_eq (h : s.Along i r u) : m.top i r u = m.hi i u := ite_eq_left h

lemma miss (ht : t ∈ B) (i u) : m.hi i u ≤ t ∨ t ≤ m.lo i u := by
  by_contra! h
  exact m.clear i u _ h.2 h.1 ht

lemma include_lo (ht : t ∈ B) (h : t < m.mid i u) : t ≤ m.lo i u :=
  (m.miss ht i u).resolve_left (not_le_of_gt (h.trans (m.interior i u).2))

lemma include_hi (ht : t ∈ B) (h : m.mid i u < t) : m.hi i u ≤ t :=
  (m.miss ht i u).resolve_right (not_le_of_gt ((m.interior i u).1.trans h))

lemma range (ha : a ∈ B) (hb : b ∈ B) (h : m.Inside i r u a b) :
    a ≤ m.lo i u ∧ m.hi i u ≤ b := ⟨m.include_lo ha h.2.1,m.include_hi hb h.2.2⟩

include hist hs hk in
lemma disjoint (r u) : DisjointLevels (fun i => m.lo i u) (fun i => m.top i r u) := by
  intro i j hn hi hj
  simp only [top] at hi hj ⊢
  split at hi
  next h =>
    split at hj
    next h' =>
      rw [ite_eq_left h,ite_eq_left h']
      exact m.apart hist hs hk hn h h'
    exact (lt_irrefl _ hj).elim
  exact (lt_irrefl _ hi).elim

include hist hs hk in
lemma sum_bound (r u) (A : Finset C) (hab : a ≤ b) (h : ∀ i ∈ A, s.Along i r u)
    (hl : ∀ i ∈ A, a ≤ m.lo i u) (hh : ∀ i ∈ A, m.hi i u ≤ b) :
    ∑ i ∈ A, s.len i ≤ b-a := by
  have hx := (m.disjoint hist hs hk r u).bound A hab hl
    (fun i hi => (m.top_eq (h i hi)).le.trans (hh i hi))
    (fun i hi => (m.strict i u).le.trans_eq (m.top_eq (h i hi)).symm)
  exact (sum_congr rfl fun i hi => by rw [m.top_eq (h i hi),m.length]).le.trans hx

include hist hs hk in
lemma initial_mass (r u) (ht : t ∈ B) (h₀ : 0 ≤ t) (h₁ : t ≤ H.G.phi L (H.root r) (H.loc u)) :
    ∑ i with m.Inside i r u 0 t, s.len i = t := by
  let A := univ.filter (fun i => s.Along i r u)
  let W := A.filter (fun i => m.mid i u < t)
  have he : univ.filter (fun i => m.Inside i r u 0 t) = W := by
    ext i;unfold W A;rw [mem_filter,mem_filter,mem_filter];simp only [mem_univ,true_and]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,((m.bounds hist h.1).1.trans_lt
      (m.interior i u).1),h.2⟩⟩
  rw [he]
  have hl (i) (hi : i ∈ W) : s.Along i r u := (mem_filter.mp (mem_filter.mp hi).1).2
  have hr (i) (hi : i ∈ A \ W) : s.Along i r u := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hh := m.sum_bound hist hs hk r u W h₀ hl (fun i hi => (m.bounds hist (hl i hi)).1)
    (fun i hi => m.include_hi ht (mem_filter.mp hi).2)
  have hg (i) (hi : i ∈ A \ W) : t ≤ m.lo i u := by
    have hh : ¬m.mid i u < t := fun h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    exact m.include_lo ht ((not_lt.mp hh).lt_of_ne (by intro h;exact m.avoids i u (h ▸ ht)))
  have hb := m.sum_bound hist hs hk r u (A \ W) h₁ hr hg
    (fun i hi => (m.bounds hist (hr i hi)).2)
  have hp := sum_sdiff (show W ⊆ A from filter_subset ..) (f:=s.len)
  have ha : ∑ i ∈ A, s.len i = _ := s.total hs hk r u
  linarith

include hist hs hk in
lemma interval_mass (r u) (ha : a ∈ B) (hb : b ∈ B) (h₀ : 0 ≤ a) (h₁ : a ≤ b)
    (h₂ : b ≤ H.G.phi L (H.root r) (H.loc u)) :
    ∑ i with m.Inside i r u a b, s.len i = b-a := by
  refine eq_sub_of_add_eq ?_
  have h := m.initial_mass hist hs hk r u ha h₀ (h₁.trans h₂)
  have h' := m.initial_mass hist hs hk r u hb (h₀.trans h₁) h₂
  conv_rhs => rw [← h']
  conv_lhs => rhs;rw [← h]
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hn : m.mid i u ≠ a := fun e => m.avoids i u (e.symm ▸ ha)
  by_cases hh : s.Along i r u
  · have hp := (m.bounds hist hh).1.trans_lt (m.interior i u).1
    rcases lt_or_gt_of_ne hn with h|h
    · simp [Inside,hh,h,h.trans_le h₁,hp,not_lt.mpr h.le]
    simp [Inside,hh,h,not_lt.mpr h.le,hp]
  simp [Inside,hh]

include hist hs hk in
lemma cover (r u) (ht : 0 ≤ t) (hφ : t < H.G.phi L (H.root r) (H.loc u)) :
    ∃ i, s.Along i r u ∧ m.lo i u ≤ t ∧ t < m.hi i u := by
  by_contra! h
  let A := univ.filter (fun i => s.Along i r u)
  let W := A.filter (fun i => m.lo i u ≤ t)
  have hl (i) (hi : i ∈ W) : s.Along i r u := (mem_filter.mp (mem_filter.mp hi).1).2
  have hr (i) (hi : i ∈ A \ W) : s.Along i r u := (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hh := m.sum_bound hist hs hk r u W ht hl (fun i hi => (m.bounds hist (hl i hi)).1)
    (fun i hi => h i (hl i hi) (mem_filter.mp hi).2)
  have hg (i) (hi : i ∈ A \ W) : t < m.lo i u := by
    exact lt_of_not_ge (fun he => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
  have hp := sum_sdiff (show W ⊆ A from filter_subset ..) (f:=s.len)
  have ha : ∑ i ∈ A, s.len i = _ := s.total hs hk r u
  rcases (A \ W).eq_empty_or_nonempty with he|hn
  · rw [he,sum_empty] at hp;linarith
  obtain ⟨i,hi,hm⟩ := exists_min_image (A \ W) (fun i => m.lo i u) hn
  have hx := (m.strict i u).le.trans (m.bounds hist (hr i hi)).2
  have hb := m.sum_bound hist hs hk r u (A \ W) hx hr hm
    (fun i hi => (m.bounds hist (hr i hi)).2)
  linarith [hg i hi]

include hist hs hk in
lemma nonempty (r u) (ha : a ∈ B) (hb : b ∈ B) (h₀ : 0 ≤ a)
    (h₁ : a < b) (h₂ : a < H.G.phi L (H.root r) (H.loc u)) :
    ∃ i, m.Inside i r u a b := by
  obtain ⟨i,hi,hl,hh⟩ := m.cover hist hs hk r u h₀ h₂
  have he := (m.miss ha i u).resolve_left hh.not_ge
  have hg := (m.miss hb i u).resolve_right (hl.trans_lt h₁).not_ge
  exact ⟨i,hi,he.trans_lt (m.interior i u).1,(m.interior i u).2.trans_le hg⟩

def winLo (i : C) (r : R) (u : D × Bool) (l : ℝ) :=
  if 0 < l ∧ m.Inside i r u l (Params.a*l) then m.lo i u/l - 1 else 0
def winHi (i : C) (r : R) (u : D × Bool) (l : ℝ) :=
  if 0 < l ∧ m.Inside i r u l (Params.a*l) then m.hi i u/l - 1 else 0

include hist hs hk in
theorem pieces (r u l) : DisjointLevels (fun i => m.winLo i r u l) (fun i => m.winHi i r u l) := by
  intro i j hn hi hj
  by_cases h : 0 < l ∧ m.Inside i r u l (Params.a*l)
  · by_cases h' : 0 < l ∧ m.Inside j r u l (Params.a*l)
    · simp only [winLo,winHi,h,h']
      exact (m.apart hist hs hk hn h.2.1 h'.2.1).imp
        (fun he => sub_le_sub (div_le_div_of_nonneg_right he h.1.le) le_rfl)
        (fun he => sub_le_sub (div_le_div_of_nonneg_right he h.1.le) le_rfl)
    · simp [winLo,winHi,h'] at hj
  · simp [winLo,winHi,h] at hi

lemma window (hl : 0 < l) (ha : l ∈ B) (hb : Params.a*l ∈ B)
    (h : m.Inside i r u l (Params.a*l)) :
    0 ≤ m.winLo i r u l ∧ m.winLo i r u l ≤ m.winHi i r u l ∧ m.winHi i r u l ≤ Params.ε ∧
      s.len i = (m.winHi i r u l - m.winLo i r u l)*l := by
  rw [winLo,winHi,ite_eq_left ⟨hl,h⟩,ite_eq_left ⟨hl,h⟩]
  obtain ⟨hx,hy⟩ := m.range ha hb h
  refine ⟨sub_nonneg.mpr ((one_le_div hl).mpr hx),
    sub_le_sub (div_le_div_of_nonneg_right (m.strict i u).le hl.le) le_rfl,?_,?_⟩
  · apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact (div_le_iff₀ hl).mpr hy
  rw [sub_sub_sub_cancel_right,sub_mul,div_mul_cancel₀ _ hl.ne',div_mul_cancel₀ _ hl.ne',m.length]

lemma window_eq (hl : 0 < l) (h : m.Inside i r u l (Params.a*l)) :
    (1 + m.winLo i r u l)*l = m.lo i u ∧ (1 + m.winHi i r u l)*l = m.hi i u := by
  rw [winLo,winHi,ite_eq_left ⟨hl,h⟩,ite_eq_left ⟨hl,h⟩]
  constructor <;> simp only [add_sub_cancel,div_mul_cancel₀ _ hl.ne']

end ForestBCR.Pruning.Run.Sheet.Mosaic
