import ForestBCR.PruningMatch
noncomputable section
namespace ForestBCR.Ext
open Finset Network Routing Selection Window Pruning.Run
open ExtArea (score)
open Params (A hG)
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {H : Pruning.Run V E D R} {L : List (Phase V E)} {P : Finset E}
    {k : Finset E → Finset V → D} {c : E → ℝ} {r : R} {i : D}
    {U : Finset V} {t : ℕ} {u : D × Bool} {T : AP E} {j : Pair E}
    {n : R → D × Bool → ℝ} {w : R → D × Bool → AP E → ℝ}
variable (d : Lists H.G H.root H.x)
    (hw : ∀ r, H.Maximizing k r (n r) (w r))

def stake (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (r : R) (u : D × Bool) (p : Finset E × Finset V)
    (i : D) (j : Pair E) := ∑ T, matching d k w r p.1 p.2 u T i j

def amount (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (L : List (Phase V E)) (c : E → ℝ)
    (r : R) (u : D × Bool) (p : Finset E × Finset V) :=
  ∑ i ∈ univ.erase u.1, ∑ j, stake d k w r u p i j * H.extBid k L c u i (path j)

def best (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (L : List (Phase V E)) (c : E → ℝ)
    (r : R) (u : D × Bool) :=
  (univ.exists_max_image (amount d k w L c r u) univ_nonempty).choose

def value (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (L : List (Phase V E)) (c : E → ℝ)
    (r : R) (u : D × Bool) := amount d k w L c r u (best d k w L c r u)

def paid (H : Pruning.Run V E D R) (w : R → D × Bool → AP E → ℝ)
    (L : List (Phase V E)) (c : E → ℝ) (r : R) (u : D × Bool) :=
  ∑ T, H.extraCost c L r T * w r u T

def target (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (n : R → D × Bool → ℝ)
    (L : List (Phase V E)) (c : E → ℝ) (r : R) (u : D × Bool) :=
  value d k w L c r u + 2 * (n r u * H.deficit L r (H.duration k L r) u) +
    paid H w L c r u + increment (share H.x r) u.1 * H.duration k L r u

include hw
lemma value_nn (L c r u) : 0 ≤ value d k w L c r u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sum_nonneg fun _ _ => nonneg d hw ..) (H.extBid_nn ..)

omit d in
lemma paid_nn (h : H.G.History H.x.total P c L) (r u) : 0 ≤ paid H w L c r u :=
  sum_nonneg fun _ _ => mul_nonneg (extra_nn h ..) ((hw r).routes.nn ..)

lemma target_ge (h : H.G.History H.x.total P c L) (r u) :
    2 * (n r u * H.deficit L r (H.duration k L r) u) ≤ target d k w n L c r u := by
  have hn := mul_nonneg (increment_nonneg (share H.x r) u.1) (duration_nn h k r u)
  unfold target
  linarith only [hn,paid_nn hw h r u,value_nn d hw L c r u]

lemma matched (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hm : matching d k w r P U u T i j ≠ 0) {z : ℝ}
    (hφ : ∀ v, splits U v (H.root r) →
      H.G.phi L (H.root r) (H.loc u) - z ≤ H.G.phi L (H.root r) v)
    (hd : H.root r ∈ U → ∀ i ∈ H.G.separated P,
      H.G.phi L (H.root r) (H.loc u) - z ≤ H.G.meetTime L i)
    (ha : H.root r ∉ U → ∀ i ∈ H.G.separated P, H.duration k L r u ≤ H.G.meetTime L i) :
    score (H.duration k L r u) z ≤ H.extBid k L c u i (path j) +
      2 * H.deficit L r (H.duration k L r) u + H.extraCost c L r T := by
  obtain ⟨e,he,hf⟩ := Ports.support hm
  obtain ⟨hpos,het,ht,_⟩ := traffic_support he
  obtain ⟨hi,hj,he'⟩ := seat_use d hf
  have hψ := hφ _ (oriented.mp ht)
  obtain ⟨h₁,h₂⟩ := support d hj
  have hr : Route H.G.src H.G.dst (H.root r) (H.loc u) T := (hw r).routes.support _ _ hpos
  obtain ⟨B,hb,hb'⟩ := hr.prefix_cost het hist
  let S := path j ∪ B
  have hreach : H.G.part S (H.G.first i) = H.G.part S (H.root r) :=
    ((d.ends r i).reach (h₁.part (subset_union_left.trans subset_union_left))
      (h₂.part (subset_union_right.trans subset_union_left))).1
  have ht' : H.G.part S (H.G.src e) = H.G.part S (H.root r) := by
    rcases he' with h|h
    · obtain ⟨Y,hy,hY⟩ := h₁.suffix h
      exact hY.part ((image_mono _ hy).trans (subset_union_left.trans subset_union_left))
    · obtain ⟨Y,hy,hY⟩ := h₂.suffix h
      exact hY.part ((image_mono _ hy).trans (subset_union_right.trans subset_union_left))
  have hbid := extBid_offer (H:=H) (k:=k) (c:=c) (L:=L) (u:=u) (P:=B) (N:=path j)
    ((hb S subset_union_right).trans (ht'.trans hreach.symm))
  have hb'' : H.extraCost c L r T = price (arcCost c) T - H.G.phi L (H.root r) (H.loc u) := by
    have hh := hr.telescope (H.G.phi L (H.root r))
    rw [H.G.phi_root,sub_zero] at hh
    unfold extraCost price Network.toll
    rw [sum_sub_distrib,hh]
  have hc : price c B ≤ z + H.extraCost c L r T := by
    rw [hb'']
    change _ ≤ H.G.phi L (H.root r) (H.G.src e) at hψ
    linarith only [hψ,hb']
  have hl := duration_nn hist k r u
  have he := min_le_together hist hs ho hk r i u
  let l := H.duration k L r u
  have hz : score l z ≤ 2*l - z := by
    unfold score; norm_num [A]
    rcases le_total z l with h|h
    · left; linarith only [h,show 0 ≤ l from hl]
    · right; linarith only [h,show 0 ≤ l from hl]
  change score l z ≤ _
  rcases le_total l (H.G.meetTime L i) with h|h
  · rw [min_eq_left h] at he
    have hn : 0 ≤ H.deficit L r (H.duration k L r) u := le_max_right ..
    linarith only [hz,hc,hbid,he,hn]
  · rw [min_eq_right h] at he
    have hh : H.G.phi L (H.root r) (H.loc u) - z ≤ H.G.meetTime L i ∨ l = H.G.meetTime L i := by
      by_cases hr : H.root r ∈ U
      · exact .inl (hd hr _ hi)
      · exact .inr (le_antisymm (ha hr _ hi) h)
    have hn : A*l - H.G.phi L (H.root r) (H.loc u) ≤ H.deficit L r (H.duration k L r) u :=
      le_max_left ..
    rcases hh with hh|hh
    · apply (min_le_right ..).trans;linarith only [hh,hn,hc,hbid,he]
    · have hp : 0 ≤ H.deficit L r (H.duration k L r) u := le_max_right ..
      linarith only [hz,hh,hc,hbid,he,hp]

lemma compare (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hsp : splits U (H.loc u) (H.root r)) {z : ℝ}
    (hφ : ∀ v, splits U v (H.root r) →
      H.G.phi L (H.root r) (H.loc u) - z ≤ H.G.phi L (H.root r) v)
    (hd : H.root r ∈ U → ∀ i ∈ H.G.separated P,
      H.G.phi L (H.root r) (H.loc u) - z ≤ H.G.meetTime L i)
    (ha : H.root r ∉ U → u ∉ H.sources k r P ∧ ∀ i ∈ H.G.separated P,
      H.duration k L r u ≤ H.G.meetTime L i) :
    score (H.duration k L r u) z * n r u ≤ target d k w n L c r u +
      H.duration k L r u * failed d k w r u P U := by
  let l := H.duration k L r u
  let g := H.deficit L r (H.duration k L r) u
  let F (T : AP E) := H.extraCost c L r T
  let M := matching d k w r P U u
  let b (i : D) (j : Pair E) := H.extBid k L c u i (path j)
  let gain i j := if i = u.1 then l else b i j
  have hn : 0 ≤ l := duration_nn hist k r u
  have hv : u ∈ visitors H k r P U := mem_filter.mpr ⟨mem_univ _,oriented.mpr hsp,
    or_iff_not_imp_left.mpr fun h => (ha h).1⟩
  have hz : score l z ≤ l := by
    refine (min_le_left ..).trans ?_; norm_num [A];linarith
  have hh (T i j) : score l z * M T i j ≤
      M T i j * gain i j + (2*g + F T)*M T i j := by
    by_cases h : M T i j = 0
    · simp [h]
    rw [mul_comm (M T i j),← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nonneg d hw ..)
    unfold gain
    split
    · exact hz.trans (le_add_of_nonneg_right (add_nonneg
        (mul_nonneg (by norm_num) (le_max_right ..)) (extra_nn hist ..)))
    · rw [← add_assoc]
      exact matched d hw hist hs ho hk h hφ hd (fun h => (ha h).2)
  have he (T) : score l z * w r u T ≤
      (∑ i, ∑ j, M T i j * gain i j) + 2*g*w r u T + F T * w r u T +
      l*(w r u T - ∑ i, ∑ j, M T i j) := by
    have hu : ∑ i, ∑ j, M T i j ≤ w r u T := (row d hw r P U u T).trans_eq (ite_eq_left hv)
    have h₁ := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hh T i j
    simp only [sum_add_distrib,← mul_sum] at h₁
    have h₂ := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*g+F T from add_nonneg
      (mul_nonneg (by norm_num) (le_max_right ..)) (extra_nn hist ..))
    have h₃ := mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr hu)
    linarith only [h₁,h₂,h₃]
  have hsum := sum_le_sum (s:=univ) fun T _ => he T
  simp only [sum_add_distrib,← mul_sum,(hw r).routes.amount] at hsum
  have hstake : ∑ T, ∑ i, ∑ j, M T i j * gain i j =
      (∑ j, stake d k w r u (P,U) u.1 j * l) + amount d k w L c r u (P,U) := by
    rw [sum_comm,← add_sum_erase _ _ (mem_univ u.1)]
    congr 1
    · rw [sum_comm]
      exact sum_congr rfl fun j _ => by simp [stake,M,gain,sum_mul]
    · refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => by simp [stake,M,gain,b,sum_mul,(mem_erase.mp hi).1]
  rw [hstake] at hsum
  have hs₁ : ∑ j, stake d k w r u (P,U) u.1 j * l ≤ increment (share H.x r) u.1 * l := by
    rw [← sum_mul,← total d r u.1]
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => col d hw ..) hn
  have hs₂ : amount d k w L c r u (P,U) ≤ value d k w L c r u :=
    (univ.exists_max_image (amount d k w L c r u) univ_nonempty).choose_spec.2 _ (mem_univ _)
  unfold target failed
  simp only [ite_eq_left hv]
  unfold M l g F at *
  unfold paid
  linarith only [hs₁,hs₂,hsum]
end ForestBCR.Ext
