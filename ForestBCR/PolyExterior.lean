import ForestBCR.PolyDistances

/-!
# Exterior bound on the actual survivors

Here the simultaneous flow is entirely analytical. As in PruningLabel
and PruningExterior, its path decomposition proves a lower bound for
the expected score of paired centers. We only require a score comparison
for that trial and the checked root-distance tests, without the universal
purchase and network hypotheses of the existence argument.
-/
noncomputable section
namespace ForestBCR.Poly.Deletion
open Ext
open Finset Network Routing Selection Window Pruning.Run
open ExtArea (fee)
open Params (A hG)
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {H : Pruning.Run V E D R} {L : List (Phase V E)} {P : Finset E}
    {k : Finset E → Finset V → D} {c : E → ℝ} {S : Finset (D × Bool)}
    {n : R → D × Bool → ℝ} {w : R → D × Bool → AP E → ℝ}
variable (d : Lists H.G H.root H.x)
    (hw : ∀ r, H.Maximizing k r (n r) (w r))
include hw
theorem from_prediction (hist : H.G.History H.x.total ∅ c L)
    (ho : H.G.Ordered L) {t₀ : ℝ}
    (ht : ((original d).trial k L c).predicted ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    ∑ r, ∑ u, Ext.value d k w L c r u ≤
      t₀/Params.q + Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) := by
  intro s
  let tr := (original d).trial k L c
  have hh := (tr.expectation (witness d hw L c)).trans ht
  let W := witness d hw L c
  have he : ∑ z, tr.cap W z * max (tr.value z) 0 = ∑ r, ∑ u, Ext.value d k w L c r u := by
    rw [Fintype.sum_prod_type, sum_comm (s:=univ) (t:=univ) (f:=Ext.value d k w L c)]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    unfold Ext.value amount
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

lemma target_survivors (hist : H.G.History H.x.total ∅ c L)
    (ho : H.G.Ordered L)
    (hp : DistanceTests H k L c S) {t₀ : ℝ} (ht : ((original d).trial k L c).predicted ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    ∑ r, ∑ u ∈ S, target d k w n L c r u ≤
      t₀/Params.q + Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) +
        3*s.excess + 2*(A+1)*H.widthTotal k L := by
  intro s
  have hv : ∑ r, ∑ u ∈ S, Ext.value d k w L c r u ≤
      t₀/Params.q + Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) :=
    le_trans (sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => value_nn d hw ..)) (from_prediction d hw hist ho ht)
  have he : ∑ r, ∑ u ∈ S, increment (share H.x r) u.1 * H.duration k L r u ≤
      2 * H.widthTotal k L :=
    le_trans (sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (increment_nonneg ..) (duration_nn hist ..))) (same_bound hist k)
  simp only [target,sum_add_distrib,← mul_sum]
  unfold s at *
  linarith only [hv,he,deficit_rows hist hw hp,paid_total hw hist S]

theorem exterior_of_prediction (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hp : DistanceTests H k L c S) {t₀ : ℝ} (ht : ((original d).trial k L c).predicted ≤ t₀)
    (hS : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t₀/(2-A)) (hd : ∀ p ∈ L, d.outside p.prior) :
    let s := H.G.stats H.root H.x c L
    (2*A-3-3*hG/2)*(H.exteriorTotal k L - t₀/(2-A)) ≤ t₀/Params.q +
      Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) +
      3*s.excess + 2*(A+1)*H.widthTotal k L + (s.F+2*H.widthTotal k L)/hG := by
  intro s
  have he := (sub_le_sub_left hS (H.exteriorTotal k L)).trans (Pruning.Run.deleted hist hs hk hw S)
  apply (mul_le_mul_of_nonneg_left he (by norm_num [A,hG] : 0 ≤ 2*A-3-3*hG/2)).trans
  have hh := sum_le_sum (s:=univ) fun r _ =>
    sum_le_sum (s:=S) fun u _ => label d hw hist hs ho hk r u
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul] at hh
  simp_rw [mul_sum]
  have h₁ := target_survivors d hw hist ho hp ht
  have h₂ := div_le_div_of_nonneg_right (dues_total d hw hist hs ho hk hd S)
      (by norm_num [hG] : 0 ≤ hG)
  have he' : (∑ r, ∑ u ∈ S, (2*A-3-3*hG/2) * (n r u * H.duration k L r u)) =
      ∑ r, ∑ u ∈ S, (2*A-3-3*hG/2)*H.duration k L r u * n r u :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he']
  exact hh.trans (add_le_add h₁ (by simpa only [div_eq_mul_inv] using! h₂))

end ForestBCR.Poly.Deletion
