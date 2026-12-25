import ForestBCR.RayLeaders

/-!
# Net profit from all restored pieces

Only the individual physical paths and their local attachment rules
enter here. Duration, winner, cost and collision terms are derived from
them and the timed comparison against actual edge purchases.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family.Pieces
open Network Finset Window Routing Params Segments
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}
    {l : Lists H.G H.root H.x} {θ t₀ : ℝ} (p : d.Pieces l k L c D₀ v θ)

def failures := ∑ i, d.mass i * p.loss i
def deficit := 2 * ∑ i, d.mass i * p.extra i

omit [Fintype T] in
lemma winner_cost (hθ : θ ≤ ε) (i) (hi : i ∈ p.W) :
    p.walk i (p.pick i) ≤ a * p.winners.span k L i + p.excess i := by
  obtain ⟨hu,_,hf,_⟩ := mem_filter.mp (p.best hi).1
  have hh := p.price i _ hu
  rw [Allocation.long,Allocation.short,ite_eq_left hf,ite_eq_left hf,mul_zero,add_zero] at hh
  exact hh.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hθ _)
    (p.f.time_pos _ _ hu).le) (single_le_sum (p.nn i) hu))

omit [Fintype T] in
lemma excess_nn (i) : 0 ≤ p.excess i := sum_nonneg (p.nn i)

include p in
lemma excess_nonneg : 0 ≤ v.excess := by
  rw [← p.f.surplus_total]
  exact sum_nonneg fun i _ => mul_nonneg (d.nn _) (p.excess_nn i)

lemma winner_bound [LinearOrder (Triple D)]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c D₀)
    (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t₀)
    (hθ : θ ≤ ε) :
    let s := H.G.stats H.root H.x c L
    p.deficit ≤ 4 * (s.excess + A * lam * H.widthTotal k L) +
      (2*H.thirdTotal L + 2*s.F + 2*s.excess + 6*t₀) + 5 * v.excess := by
  have hh := p.winners.estimate hist hs ho hk hp ht (fun i => p.walk i (p.pick i)) p.excess
    (fun i hi => ⟨p.winner_path i hi⟩) (p.winner_cost hθ)
  simp only [deficit,extra,mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  rw [← p.f.surplus_total]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => mul_nonneg (d.nn i) (p.excess_nn i))

def bill (i : G) := p.z.bill c i + ∑ u ∈ d.labels i, p.walk i u
def net (i : G) := 2 * d.duration k L i - (p.bill i - d.income L i) -
  2 * (p.finish i - d.height L i)

omit [Fintype T] in
lemma group_net (i : G) :
    (1-θ) * (∑ u ∈ d.labels i, p.f.long i u) - 2 * p.loss i - p.excess i -
    B' * p.short i - (p.z.bill c i - d.income L i) - 2 * p.extra i ≤ p.net i := by
  have he : d.duration k L i = (∑ u ∈ d.labels i, p.f.long i u) + p.short i := by
    rw [short,← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold Allocation.long Allocation.short
    split <;> simp
  have hp := sum_le_sum (p.price i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hp
  rw [net,he,bill,finish]
  unfold excess short
  linarith only [hp]

lemma total_net :
    v.fullLength - (θ*v.fullLength + 2*p.failures) - v.excess -
    B' * v.shortLength - p.z.cost c L - p.deficit ≤ ∑ i, d.mass i * p.net i := by
  have hh := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (p.group_net i) (d.nn i))
  have he (f : G → ℝ) (x : ℝ) :
      ∑ i, d.mass i * (x * f i) = x * ∑ i, d.mass i * f i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..
  simp only [mul_sub,sum_sub_distrib] at hh
  rw [he,he,he,he,p.f.full_total] at hh
  rw [← p.f.surplus_total,← p.f.short_total]
  simp only [failures,deficit,Tags.cost,excess,short,mul_sub,sum_sub_distrib] at hh ⊢
  linarith only [hh]

theorem profit (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (ht : ∀ S, 2 * H.G.savedRank S L - ForestBCR.price c S ≤ t₀) :
    v.fullLength - (θ*v.fullLength + 2*p.failures) - v.excess -
      B' * v.shortLength - p.z.cost c L - p.deficit ≤
    t₀/α + 5*α*v.duration + 4*lam*H.widthTotal k L := by
  refine p.total_net.trans ?_
  have h := d.rank_bound hist hs ho hk p.bill p.finish
    (fun i => (height_nn hist i).trans (p.owner_finish i))
    p.owner_finish (p.ray_finish hist) (fun i => (p.attached i).purchase hist.cost_nonneg) ht
  rw [← p.f.duration_total]
  refine le_trans (le_of_eq ?_) h
  simp only [net,Family.T,mul_sub,sum_sub_distrib,mul_sum]
  exact congrArg₂ (· - ·)
    (congrArg (· - _) (sum_congr rfl fun i _ => mul_left_comm _ _ _))
    (congrArg₂ (· - ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
      (sum_congr rfl fun i _ => mul_left_comm _ _ _))

end ForestBCR.Pruning.Run.Family.Pieces
end
