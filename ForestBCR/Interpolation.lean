import ForestBCR.Physical

/-!
# Interior points without a topological realization of the graph

The two endpoints are rounded with one common threshold. Their average
connection cost bounds the distance to the geodesic point in the price
tree. Any realized link has cost at least this average minimum.
-/
noncomputable section
namespace ForestBCR.Segments
open Network Selection.Levels Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {s : ℝ} {a b u v : V}

theorem priced (hist : G.History x P c L) {N : Finset E} (h : G.part N u = G.part N v) :
    G.phi L u v ≤ price c N := by
  have hh (T : Finset E) : G.cutDist T u v ≤ price (G.rate (G.growing x T)) N := by
    rw [degree_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (G.growth_sub T x)
      (fun U _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro U _
    unfold side
    split
    next ht =>
      have he : (N.filter (G.crosses U)).Nonempty := by
        by_contra hn
        have hc : G.closed N U := fun e he => by
          by_contra h';exact hn ⟨e,mem_filter.mpr ⟨he,h'⟩⟩
        have hp : v ∈ G.part N u := (mem_part_iff_eq (G.mem_parts N u) _).mpr h.symm
        exact ht ((mem_part.mp hp).stays _ hc).symm
      exact_mod_cast card_pos.mpr he
    exact Nat.cast_nonneg _
  induction hist with
  | @done P c hc => simpa [phi,integrate] using (show 0 ≤ price c N from sum_nonneg fun e _ => hc e)
  | @next T c t e L ht _ _ _ ih =>
    rw [price_debit] at ih
    simp only [phi,integrate,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih,mul_le_mul_of_nonneg_left (hh T) ht]

/-- Add a fallback above the tree distance for pairs in different components.
When the pair is connected a true minimum is used. -/
def choices (G : Network V E D) (u v : V) :=
  univ.filter (fun N => G.part N u = G.part N v)
def fee (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (M : ℝ) (u v : V) :=
  if h : (choices G u v).Nonempty then ((choices G u v).image (price c)).min' (h.image _)
  else M + G.phi L u v

variable {M : ℝ}
theorem fee_le {N : Finset E} (h : G.part N u = G.part N v) :
    fee G c L M u v ≤ price c N := by
  have hh : N ∈ choices G u v := mem_filter.mpr ⟨mem_univ _,h⟩
  rw [fee,dite_eq_left (show (choices G u v).Nonempty from ⟨_,hh⟩)]
  exact min'_le _ _ (mem_image_of_mem _ hh)

theorem fee_real (h : G.part univ u = G.part univ v) (c : E → ℝ) (L : List (Phase V E)) (M : ℝ) :
    ∃ N, G.part N u = G.part N v ∧ price c N = fee G c L M u v := by
  have hh : (choices G u v).Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  rw [fee,dite_eq_left hh]
  obtain ⟨N,hN,he⟩ := mem_image.mp (min'_mem _ (hh.image (price c)))
  exact ⟨N,(mem_filter.mp hN).2,he⟩

theorem fee_tree (hist : G.History x P c L) (hm : 0 ≤ M) (u v : V) :
    G.phi L u v ≤ fee G c L M u v := by
  unfold fee
  split
  next h =>
    obtain ⟨N,hN,he⟩ := mem_image.mp (min'_mem _ (h.image (price c)))
    rw [← he]
    exact priced hist (mem_filter.mp hN).2
  exact le_add_of_nonneg_left hm

def mix (s a b : ℝ) := (1-s) * a + s * b

theorem mix_mono {a b c d : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : a ≤ c) (hb : b ≤ d) :
    mix s a b ≤ mix s c d := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs'))
      (mul_le_mul_of_nonneg_left hb hs)

def between (u v : V) (s t : ℝ) := if t ≤ s then v else u

def Blend (s : ℝ) := 0 ≤ s ∧ s ≤ 1

theorem Blend.tests (hs : Blend s) : ∃ T : Finset ℝ, Grid T ∧ (s = 0 ∨ s ∈ T) := by
  rcases hs.1.eq_or_lt with h|h
  · exact ⟨{1},by simp [Grid],.inl h.symm⟩
  exact ⟨{s,1},⟨by simp,fun t ht => by
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl;exact ⟨h,hs.2⟩;norm_num⟩,.inr (by simp)⟩

theorem Blend.average (_hs : Blend s) {T} (ht : Grid T) (hm : s = 0 ∨ s ∈ T) (a b : ℝ) :
    (∑ t ∈ T, width T t * (if t ≤ s then b else a)) = mix s a b := by
  have he := layers T (fun t h => (ht.2 t h).1) hm
  calc
    _ = ∑ t ∈ T, (width T t * a + (width T t * (if t ≤ s then (1:ℝ) else 0)) * (b-a)) :=
      sum_congr rfl fun t _ => by split <;> ring
    _ = _ := by rw [sum_add_distrib,← sum_mul,← sum_mul,ht.total,← he];unfold mix;ring

theorem link.minimum {z : ℝ} (hl : link G c z (site u) (between a b s)) (hs : Blend s) :
    mix s (fee G c L M u a) (fee G c L M u b) ≤ z := by
  obtain ⟨S,hS,h⟩ := hl
  obtain ⟨T,hT,ht⟩ := hs.tests
  have hg : Grid (S ∪ T) := ⟨mem_union_left _ hS.1,fun t hh =>
    (mem_union.mp hh).elim (hS.2 t) (hT.2 t)⟩
  obtain ⟨F,hF,hp⟩ := h _ hg subset_union_left
  rw [← hs.average hg (ht.imp_right (mem_union_right _))]
  refine le_trans (sum_le_sum fun t hm => mul_le_mul_of_nonneg_left ?_
    (width_nn (hg.2 t hm).1.le _)) hF
  have hh := fee_le (M:=M) (L:=L) (c:=c) (hp t hm)
  simpa only [site,between,apply_ite (fee G c L M u)] using hh

theorem attain (hist : G.History x P c L) (hs : Blend s)
    (hc : G.part univ a = G.part univ b)
    (hl : mix s (fee G c L M u a) (fee G c L M u b) < M) :
    link G c (mix s (fee G c L M u a) (fee G c L M u b)) (site u) (between a b s) := by
  have he : G.part univ u = G.part univ a := by
    by_contra hn
    have hh (v) (h : G.part univ u ≠ G.part univ v) : M ≤ fee G c L M u v := by
      unfold fee
      split
      next h' =>
        obtain ⟨N,hN⟩ := h'
        exact (h (enlarge (mem_filter.mp hN).2 (subset_univ _))).elim
      exact le_add_of_nonneg_right (Window.phi_nn hist u v)
    have h' := mix_mono hs.1 hs.2 (hh a hn) (hh b (fun h => hn (h.trans hc.symm)))
    exact (not_le_of_gt hl) ((show M = mix s M M by unfold mix; ring).le.trans h')
  obtain ⟨A,hA,h₁⟩ := fee_real he c L M
  obtain ⟨B,hB,h₂⟩ := fee_real (he.trans hc) c L M
  obtain ⟨T,hT,ht⟩ := hs.tests
  refine ⟨T,hT,fun U hU htu => ⟨fun t => if t ≤ s then B else A,?_,?_⟩⟩
  · simp only [apply_ite (price c),h₁,h₂]
    exact (hs.average hU (ht.imp_right (fun h => htu h)) _ _).le
  intro t _
  dsimp only [between,site]; split <;> assumption
end ForestBCR.Segments
