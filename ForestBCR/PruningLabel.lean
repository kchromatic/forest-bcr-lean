import ForestBCR.PruningCompare
noncomputable section
namespace ForestBCR.Ext
open Finset Network Routing Selection Window Pruning.Run
open ExtArea (score fee)
open Params (A hG)
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {H : Pruning.Run V E D R} {L : List (Phase V E)} {P : Finset E}
    {k : Finset E → Finset V → D} {c : E → ℝ} {r : R} {i : D}
    {U : Finset V} {t : ℕ} {u : D × Bool} {T : AP E} {j : Pair E}
    {n : R → D × Bool → ℝ} {w : R → D × Bool → AP E → ℝ}
variable (d : Lists H.G H.root H.x)
    (hw : ∀ r, H.Maximizing k r (n r) (w r))

def dues (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (L : List (Phase V E)) (r : R) (u : D × Bool) :=
  integrate L (fee H.G (H.root r) (H.loc u) (failed d k w r u))

include hw

lemma dues_nn (hist : H.G.History H.x.total P c L) (r u) : 0 ≤ dues d k w L r u := by
  refine integrate_nn hist fun T => ?_
  unfold fee
  exact add_nonneg (mul_nonneg (ExtArea.rate_nn ..) (failed_nn d hw ..))
    (mul_nonneg (ExtArea.rate_nn ..) (failed_nn d hw ..))

theorem label (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (r u) :
    (2*A-3-3*hG/2)*H.duration k L r u * n r u ≤ target d k w n L c r u + dues d k w L r u/hG := by
  let l := H.duration k L r u
  let D₀ := H.G.phi L (H.root r) (H.loc u)
  have hn : 0 ≤ n r u := Pruning.Rank.positive (hw r).routes u
  have hc := target_ge d hw hist r u
  have hl : 0 ≤ l := duration_nn hist k r u
  have hde : A*l - D₀ ≤ H.deficit L r (H.duration k L r) u := le_max_left ..
  have hd : score l D₀ * n r u ≤ target d k w n L c r u := by
    have hh : score l D₀ ≤ 2*H.deficit L r (H.duration k L r) u := by
      have hφ : 0 ≤ D₀ := Window.phi_nn hist .. 
      apply (min_le_right ..).trans
      linarith only [hφ,hde]
    exact (mul_le_mul_of_nonneg_right hh hn).trans (by linarith only [hc])
  have ht : 0 ≤ target d k w n L c r u :=
    le_trans (mul_nonneg (by norm_num) (mul_nonneg hn (le_max_right ..))) hc
  refine ExtArea.finish hl hn ht (dues_nn d hw hist r u) hd ?_
  have hdec : ∀ p ∈ L, ∀ q ∈ L, q.prior ⊆ p.prior →
      u ∈ H.sources k r p.prior → u ∈ H.sources k r q.prior := by
    intro p hp q hq h
    obtain ⟨t,ht⟩ := hs.covers p hp
    obtain ⟨s,hs'⟩ := hs.covers q hq
    rcases le_total s t with hle|hle
    · rw [← ht,← hs']
      exact fun hu => sources_earlier hk (prefix_all hs ho _) hle _ hu
    have he : p.prior ⊆ q.prior := by rw [← ht,← hs']; exact H.grow hle
    rw [Subset.antisymm he h]
    exact id
  have hh := ExtArea.both (r:=H.root r) (v:=H.loc u) (d:=D₀)
    (Φ:=H.G.phi L (H.root r)) (height:=H.G.meetTime L)
    (sources:=fun P => u ∈ H.sources k r P) (f:=failed d k w r u)
    (C:=target d k w n L c r u) hist hl hn 0 0
    (by simp [D₀]) (fun _ _ _ _ => by simp) hdec
    (fun _ _ _ => by rw [zero_add]; exact le_rfl) (fun _ _ _ _ => by simp)
    (fun _ _ _ _ => failed_nn d hw ..)
    (fun _ _ _ _ hsp _ hφ hd ha => compare d hw hist hs ho hk hsp hφ hd ha)
  rw [sub_zero] at hh
  exact hh

lemma cap (r u p) :
    ∑ i ∈ univ.erase u.1, ∑ j, stake d k w r u p i j ≤ n r u := by
  have hn (i j) : 0 ≤ stake d k w r u p i j := sum_nonneg fun _ _ => nonneg d hw ..
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => sum_nonneg (fun j _ => hn i j))).trans ?_
  unfold stake
  simp_rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j : Pair E) T => matching d k w r p.1 p.2 u T _ j)]
  rw [sum_comm,← (hw r).routes.amount u]
  refine sum_le_sum fun T _ => (row d hw ..).trans ?_
  split
  · exact le_rfl
  · exact (hw r).routes.nn _ _

def witness (L : List (Phase V E)) (c : E → ℝ) (u : D × Bool) : Attach.Witness (original d).centers u.1 where
  m i y := stake d k w y.1 u (best d k w L c y.1 u) i y.2
  nn _ _ := sum_nonneg fun _ _ => nonneg d hw ..
  cap i y := col d hw ..
  total := by
    simp_rw [Fintype.sum_prod_type (fun y : R × Pair E => _)]
    rw [sum_comm,← H.valid.mass u.1]
    exact sum_le_sum fun r _ => (cap d hw r u _).trans ((hw r).capacity u)

theorem value_total [Nonempty D] (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) {t₀ : ℝ}
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    ∑ r, ∑ u, value d k w L c r u ≤
      t₀/Params.q + Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) := by
  intro s
  let tr := (original d).trial k L c
  have hh := (tr.expectation (witness d hw L c)).trans ((original d).predicted hist hs hk ht)
  let W := witness d hw L c
  have he : ∑ z, tr.cap W z * max (tr.value z) 0 = ∑ r, ∑ u, value d k w L c r u := by
    rw [Fintype.sum_prod_type, sum_comm (s:=univ) (t:=univ) (f:=value d k w L c)]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    unfold value amount
    simp_rw [Fintype.sum_prod_type (fun y : R × Pair E => _)]
    rw [sum_comm (s:=univ) (t:=univ.erase u.1)]
    rw [← add_sum_erase _ _ (mem_univ u.1)]
    have hz : ∀ y, tr.cap W (u,u.1,y) = 0 := fun _ => ite_eq_left rfl
    simp only [hz,zero_mul,sum_const_zero,zero_add]
    refine sum_congr rfl fun i hi => sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
    unfold CenterTrials.Trial.cap
    rw [ite_eq_right (show i ≠ tr.attach u from (mem_erase.mp hi).1),
      max_eq_left (show 0 ≤ tr.value (u,i,r,j) from H.extBid_nn ..)]
    rfl
  change Params.p * tr.fixed + Params.q * (∑ z, tr.cap W z * max (tr.value z) 0) ≤ _ at hh
  rw [he] at hh
  have hf : -(2*H.thirdTotal L + 2*s.F + 2*s.excess) ≤ tr.fixed := fixed d hist ho k
  norm_num [Params.q,Params.p,div_eq_mul_inv] at hh ⊢
  linarith only [hh,hf]
end ForestBCR.Ext
