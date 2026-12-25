import ForestBCR.PruningLabel
/-!
Exterior services estimate from the initial history and the bound on
all physical purchase scores. The proof uses the same survivors as
any later packing argument, and applies to an arbitrary feasible LP point.
-/
noncomputable section
namespace ForestBCR.Ext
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
lemma dues_total (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hd : ∀ p ∈ L, d.outside p.prior) (S : Finset (D × Bool)) :
    ∑ r, ∑ u ∈ S, dues d k w L r u ≤
      integrate L (H.G.fCharge H.root H.x) + 2 * H.widthTotal k L := by
  refine le_trans ?_ (port_integral hist hs.covers hk hw (fun t => rules d hw hs ho hd hk (t:=t)))
  unfold dues portLoss
  simp_rw [integrate_sum]
  apply hist.monotone
  intro P
  refine sum_le_sum fun r _ => ?_
  simp_rw [ExtArea.fee_eq]
  rw [sum_comm]
  refine sum_le_sum fun U _ => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => failed_nn d hw ..))
  apply sum_le_sum
  intro u _
  split
  · exact le_rfl
  · exact failed_nn d hw ..

omit d in
lemma paid_total (hist : H.G.History H.x.total ∅ c L) (S : Finset (D × Bool)) :
    ∑ r, ∑ u ∈ S, paid H w L c r u ≤ (H.G.stats H.root H.x c L).excess := by
  rw [← hist.excess H.root]
  refine sum_le_sum fun r _ => ?_
  refine le_trans ?_ ((hw r).routes.cost (hist.toll_nn _))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => paid_nn hw hist ..)

lemma target_total [Nonempty D] (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hp : H.Packed k L c S) {t₀ : ℝ} (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    ∑ r, ∑ u ∈ S, target d k w n L c r u ≤
      t₀/Params.q + Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) +
        3*s.excess + 2*(A+1)*H.widthTotal k L := by
  intro s
  have hv : ∑ r, ∑ u ∈ S, value d k w L c r u ≤
      t₀/Params.q + Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) :=
    le_trans (sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => value_nn d hw ..)) (value_total d hw hist hs ho hk ht)
  have he : ∑ r, ∑ u ∈ S, increment (share H.x r) u.1 * H.duration k L r u ≤
      2 * H.widthTotal k L :=
    le_trans (sum_le_sum fun r _ => sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => mul_nonneg (increment_nonneg ..) (duration_nn hist ..))) (same_bound hist k)
  simp only [target,sum_add_distrib,← mul_sum]
  unfold s at *
  linarith only [hv,he,deficit_rows hist hw hp,paid_total hw hist S]

theorem exterior_of_lists [Nonempty D] (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hp : H.Packed k L c S) {t₀ : ℝ} (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t₀)
    (hS : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t₀/(2-A)) (hd : ∀ p ∈ L, d.outside p.prior) :
    let s := H.G.stats H.root H.x c L
    (2*A-3-3*hG/2)*(H.exteriorTotal k L - t₀/(2-A)) ≤ t₀/Params.q +
      Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) +
      3*s.excess + 2*(A+1)*H.widthTotal k L + (s.F+2*H.widthTotal k L)/hG := by
  intro s
  have he := (sub_le_sub_left hS (H.exteriorTotal k L)).trans (deleted hist hs hk hw S)
  apply (mul_le_mul_of_nonneg_left he (by norm_num [A,hG] : 0 ≤ 2*A-3-3*hG/2)).trans
  have hh := sum_le_sum (s:=univ) fun r _ =>
    sum_le_sum (s:=S) fun u _ => label d hw hist hs ho hk r u
  simp only [sum_add_distrib,div_eq_mul_inv,← sum_mul] at hh
  simp_rw [mul_sum]
  have h₁ := target_total d hw hist hs ho hk hp ht
  have h₂ := div_le_div_of_nonneg_right (dues_total d hw hist hs ho hk hd S)
      (by norm_num [hG] : 0 ≤ hG)
  have he' : (∑ r, ∑ u ∈ S, (2*A-3-3*hG/2) * (n r u * H.duration k L r u)) =
      ∑ r, ∑ u ∈ S, (2*A-3-3*hG/2)*H.duration k L r u * n r u :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he']
  exact hh.trans (add_le_add h₁ (by simpa only [div_eq_mul_inv] using! h₂))

omit d hw in
theorem exterior [Nonempty D] (hist : H.G.History H.x.total ∅ c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    {t₀ : ℝ} (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t₀) :
    let s := H.G.stats H.root H.x c L
    (2*A-3-3*hG/2)*(H.exteriorTotal k L - t₀/(2-A)) ≤ t₀/Params.q +
      Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) +
      3*s.excess + 2*(A+1)*H.widthTotal k L + (s.F+2*H.widthTotal k L)/hG := by
  choose n w hw using common_max hs ho hk
  obtain ⟨d,hd⟩ := Lists.orientation hist H.valid
  obtain ⟨S,hp,hS⟩ := deletion hist hs ho hk ht
  exact exterior_of_lists d hw hist hs ho hk hp ht hS hd
end ForestBCR.Ext
