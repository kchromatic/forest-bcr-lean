import ForestBCR.Routing

/-! # Assignment levels and two simultaneous path lists -/
noncomputable section
namespace ForestBCR
open Finset
open scoped Classical
variable {I V E D R : Type}

/-- Degenerate intervals carry no service and may occur anywhere. -/
def DisjointLevels (l u : I → ℝ) :=
  ∀ i j, i ≠ j → l i < u i → l j < u j → u i ≤ l j ∨ u j ≤ l i

theorem DisjointLevels.bound {l u : I → ℝ} (hd : DisjointLevels l u)
    (S : Finset I) {a b : ℝ} (hab : a ≤ b) (hlo : ∀ i ∈ S, a ≤ l i)
    (hhi : ∀ i ∈ S, u i ≤ b) (h : ∀ i ∈ S, l i ≤ u i) :
    ∑ i ∈ S, (u i - l i) ≤ b - a := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hne
    · simp [h0,hab]
    obtain ⟨i,hi,hmax⟩ := S.exists_max_image u hne
    have sub := erase_subset i S
    rw [← add_sum_erase S _ hi]
    rcases (h i hi).eq_or_lt with he|hlt
    · rw [he,sub_self,zero_add]
      exact ih _ (erase_ssubset hi) hab (fun j hj => hlo j (sub hj))
        (fun j hj => hhi j (sub hj)) (fun j hj => h j (sub hj))
    let T := (S.erase i).filter fun j => l j < u j
    have ht : T ⊂ S := (filter_subset _ _).trans_ssubset (erase_ssubset hi)
    have hT (j) (hj : j ∈ T) : u j ≤ l i := by
      obtain ⟨he,hj'⟩ := mem_filter.mp hj
      exact (hd j i (mem_erase.mp he).1 hj' hlt).resolve_right (by
        intro hbad; linarith [hmax j (ht.1 hj)])
    have hi' := ih T ht (hlo i hi) (fun j hj => hlo j (ht.1 hj)) hT
      (fun j hj => h j (ht.1 hj))
    have heq : ∑ j ∈ T, (u j - l j) = ∑ j ∈ S.erase i, (u j - l j) := by
      apply sum_subset (filter_subset _ _)
      intro j hj hn
      have hh := h j (sub hj)
      exact sub_eq_zero.mpr (le_antisymm (not_lt.mp fun he => hn
        (mem_filter.mpr ⟨hj,he⟩)) hh)
    linarith [hhi i hi]

namespace Network
open Pruning Routing
variable (G : Network V E D)

def src : E ⊕ E → V := Sum.elim G.left G.right
def dst : E ⊕ E → V := Sum.elim G.right G.left
def arcs (x : Point E D R) (r : R) : E ⊕ E → ℝ := Sum.elim (x.fwd r) (x.rev r)

theorem arcs_out [Fintype E] (x : Point E D R) (r : R) (U : Finset V) :
    Pruning.outgoing G.src G.dst (arcs x r) U = G.outgoing (x.fwd r) (x.rev r) U := by
  simp only [Pruning.outgoing,Fintype.sum_sum_type,Network.outgoing,
    src,dst,arcs,Sum.elim_inl,Sum.elim_inr,sum_add_distrib]
  congr 1 <;> apply sum_congr rfl <;> intro e _ <;>
    by_cases ha : G.left e ∈ U <;> by_cases hb : G.right e ∈ U <;> simp [leaves,ha,hb]

variable [Fintype V] [Fintype E] [Fintype R] {G} {x : Point E D R} {root : R → V}

omit [Fintype V] in
theorem Valid.arc_nn (h : G.Valid root x) (r : R) (e) : 0 ≤ arcs x r e := by
  cases e with
  | inl e => exact h.fwd _ e
  | inr e => exact h.rev _ e

/-- Lemma on disjoint intervals, with the path weights as output.
The indexed requests may use any endpoints in the relevant row. -/
theorem Valid.levels [Fintype I] (h : G.Valid root x) (r : R)
    (i : I → D) (s : I → V) (hs : ∀ j, s j = G.first (i j) ∨ s j = G.second (i j))
    (l u : I → ℝ) (hd : DisjointLevels l u) (hn : ∀ j, 0 ≤ l j)
    (hl : ∀ j, l j ≤ u j) (hu : ∀ j, u j ≤ x.p (i j) r) :
    ∃ w, Packing G.src G.dst (arcs x r) (root r) s (fun j => u j - l j) w := by
  refine route_all ?_ (h.arc_nn r) (fun j => sub_nonneg.mpr (hl j))
  intro U hr
  rw [← sum_filter]
  have h0 : 0 ≤ Pruning.outgoing G.src G.dst (arcs x r) U :=
    sum_nonneg fun e _ => mul_nonneg (by unfold leaves; split <;> simp) (h.arc_nn r e)
  rw [arcs_out] at h0 ⊢
  nth_rw 1 [← sub_zero (G.outgoing _ _ U)]
  refine hd.bound _ h0 (fun j _ => hn j) ?_ (fun j _ => hl j)
  intro j hj
  have hh := (mem_filter.mp hj).2
  apply (hu j).trans (h.cut r (i j) U hr ?_)
  rcases hs j with he|he
  · exact Or.inl (he ▸ hh)
  · exact Or.inr (he ▸ hh)


end Network
/-! ### Running maxima for any fixed priority order -/

variable [Fintype D]
def peak (p : D → ℝ) (S : Finset D) :=
  (insert (0:ℝ) (S.image p)).max' ⟨0,mem_insert_self _ _⟩
variable {p : D → ℝ} {S : Finset D}

omit [Fintype D] in
theorem peak_nonneg (p : D → ℝ) (S : Finset D) : 0 ≤ peak p S :=
  le_max' _ _ (mem_insert_self _ _)
omit [Fintype D] in
theorem le_peak {i : D} (hi : i ∈ S) : p i ≤ peak p S :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem p hi))
omit [Fintype D] in
theorem peak_mem (p : D → ℝ) (S : Finset D) :
    peak p S = 0 ∨ ∃ i ∈ S, p i = peak p S :=
  (mem_insert.mp (max'_mem _ _)).imp_right fun h => mem_image.mp h

variable [LinearOrder D]
def before (p : D → ℝ) (i : D) : ℝ := peak p (univ.filter fun j => j < i)
def base (p : D → ℝ) (i : D) := min (p i) (before p i)
def increment (p : D → ℝ) (i : D) := p i - base p i

theorem increment_nonneg (p : D → ℝ) (i : D) : 0 ≤ increment p i :=
  sub_nonneg.mpr (min_le_left _ _)
theorem before_le {i j : D} (h : i < j) : p i ≤ before p j :=
  le_peak (mem_filter.mpr ⟨mem_univ _,h⟩)

theorem disjoint_owners (p : D → ℝ) : DisjointLevels (base p) p := by
  intro i j h hi hj
  have aux (k) (hk : base p k < p k) : base p k = before p k := by
    unfold base at *
    rcases le_total (p k) (before p k) with hh|hh
    · simp [min_eq_left hh] at hk
    · rw [min_eq_right hh]
  rw [aux i hi,aux j hj]
  exact (lt_or_gt_of_ne h).imp before_le before_le

theorem sum_increment (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ i ∈ S, ∀ j, j < i → j ∈ S) :
    ∑ i ∈ S, increment p i = peak p S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h0|hne
    · simp [h0,peak]
    obtain ⟨i,hi,hm⟩ := S.exists_max_image id hne
    have eq : S.erase i = univ.filter (fun j => j < i) := by
      ext j
      simp only [mem_erase,mem_filter,mem_univ,true_and]
      exact ⟨fun h => lt_of_le_of_ne (hm _ h.2) h.1,fun h => ⟨h.ne,hs i hi j h⟩⟩
    have sub (j) (hj : j ∈ S.erase i) (k) (hk : k < j) : k ∈ S.erase i := by
      rw [eq] at hj ⊢
      exact mem_filter.mpr ⟨mem_univ _,hk.trans (mem_filter.mp hj).2⟩
    rw [← add_sum_erase S _ hi,ih _ (erase_ssubset hi) sub,eq]
    have hm' : peak p S = max (p i) (before p i) := by
      apply le_antisymm
      · rcases peak_mem p S with h|⟨j,hj,h⟩
        · rw [h]; exact (hp _).trans (le_max_left _ _)
        rw [← h]
        rcases (show j ≤ i from hm j hj).eq_or_lt with he|hl
        · rw [he]; exact le_max_left _ _
        · exact (before_le hl).trans (le_max_right _ _)
      · apply max_le (le_peak hi)
        unfold before
        rw [← eq]
        rcases peak_mem p (S.erase i) with h|⟨j,hj,h⟩
        · rw [h]; exact peak_nonneg _ _
        · rw [← h]; exact le_peak (mem_erase.mp hj).2
    rw [hm']
    change p i - min (p i) (before p i) + before p i = _
    linarith [min_add_max (p i) (before p i)]

namespace Network
open Routing
variable [Fintype V] [Fintype E] [Fintype R]
    {G : Network V E D} {x : Point E D R} {root : R → V}

def share (x : Point E D R) (r : R) (i : D) := x.p i r
def theta (x : Point E D R) (i : D) := ∑ r, increment (share x r) i

omit [Fintype V] in
theorem Valid.theta_bounds (h : G.Valid root x) (i : D) : 0 ≤ theta x i ∧ theta x i ≤ 1 := by
  refine ⟨sum_nonneg fun _ _ => increment_nonneg _ _,?_⟩
  rw [← h.mass i]
  exact sum_le_sum fun r _ => sub_le_self _ (le_min (h.p i r) (peak_nonneg _ _))

theorem Valid.owner_routes (h : G.Valid root x) (r : R) (s : D → V)
    (hs : ∀ i, s i = G.first i ∨ s i = G.second i) :
    ∃ w, Packing G.src G.dst (arcs x r) (root r) s (increment (share x r)) w := by
  exact h.levels r id s hs (base (share x r)) (share x r) (disjoint_owners _)
    (fun i => le_min (h.p i r) (peak_nonneg _ _)) (fun _ => min_le_left _ _) (fun _ => le_rfl)

/-- Independently routed lists, valid for any consistent choice of which
endpoint comes first in each row. -/
theorem Valid.both_lists (h : G.Valid root x) (swap : R → D → Bool) :
    ∃ w₁ w₂ : R → D → Finset (E ⊕ E) → ℝ, ∀ r,
      Packing G.src G.dst (arcs x r) (root r)
        (fun i => if swap r i then G.first i else G.second i) (increment (share x r)) (w₁ r) ∧
      Packing G.src G.dst (arcs x r) (root r)
        (fun i => if swap r i then G.second i else G.first i) (increment (share x r)) (w₂ r) := by
  choose u hu using fun r => h.owner_routes r (fun i => if swap r i then G.first i else G.second i)
    (fun i => by split <;> simp)
  choose v hv using fun r => h.owner_routes r (fun i => if swap r i then G.second i else G.first i)
    (fun i => by split <;> simp)
  exact ⟨u,v,fun r => ⟨hu r,hv r⟩⟩

end Network
end ForestBCR
