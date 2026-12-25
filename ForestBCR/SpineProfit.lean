import ForestBCR.SpineWinners

/-!
# The polynomial degree-two target for the ray purchase

The credit need only be compared with the score obtained by fixing one
group per demand or direct block. Neither the saved rank of an arbitrary
network nor a maximum-score quantifier over many purchases occurs in
the final duration comparison.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Selection Params
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t : ℕ}
    (d : H.Family G)


def forecast (k : Finset E → Finset V → D) (L : List (Phase V E)) (s : Choices D G) :=
  integrate L (fun A => (d.slots k A).score (d.raw k A) s)

def award (k : Finset E → Finset V → D) (L : List (Phase V E)) (cost : G → ℝ)
    (s : Choices D G) := d.forecast k L s - d.bill cost s

def prediction (k : Finset E → Finset V → D) (L : List (Phase V E)) (cost : G → ℝ) :=
  d.groups.law.exp (d.award k L cost)

theorem forecast_lower (hist : H.G.History x P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) :
    α * (integrate L (d.gain k) - 5*α*integrate L (d.total k) - 4*lam*H.widthTotal k L) ≤
      d.groups.law.exp (d.forecast k L) := by
  induction hist with
  | done => simp [forecast,integrate,widthTotal,Law.exp]
  | @next P c dt e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := (d.slots k (H.edges t)).repeat_bound (d.raw k (H.edges t)) (d.same_bound k (hk t))
    rw [total_time,he] at hh
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    unfold forecast at hi ⊢
    simp only [widthTotal,integrate,List.map_cons,List.sum_cons] at hi ⊢
    rw [Law.exp_add,Law.exp_mul]
    change α * (d.gain k P - 5 * α * d.total k P - 4 * lam * H.phaseP (k P) P) ≤ _ at hh
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

theorem forecast_upper (hist : H.G.History x P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (s : Choices D G) (U : Finset E)
    (hu : ∀ i ∈ d.groups.selected s, H.connects U (d.tree i)) :
    d.forecast k L s ≤ 2 * H.G.savedRank U L := by
  induction hist with
  | done => simp [forecast,integrate,savedRank]
  | @next P c dt e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := d.ranked (hk t) s hu x
    rw [he] at hh
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    simp only [forecast,integrate,savedRank,chargeBlocks,List.map_cons,List.sum_cons] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

theorem award_upper (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (s : Choices D G) (Q : G → Finset E)
    (cost : G → ℝ) (hc : ∀ i, H.connects (Q i) (d.tree i)) (hp : ∀ i, price c (Q i) ≤ cost i) :
    d.award k L cost s ≤ 2 * H.G.savedRank (d.buy Q s) L - price c (d.buy Q s) := by
  refine sub_le_sub (d.forecast_upper hist hs.covers hk s _
    (fun i hi => (hc i).mono (subset_biUnion_of_mem Q hi))) ?_
  unfold buy bill
  generalize d.groups.selected s = A
  let _ := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin _).injective
  refine le_trans (union_price (A:=Q) hist.cost_nonneg A) ?_
  exact sum_le_sum fun i _ => hp i

theorem credit_prediction (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (cost : G → ℝ)
    {t₀ : ℝ} (ht : d.prediction k L cost ≤ t₀) :
    integrate L (d.gain k) - ∑ i, d.mass i*cost i ≤
      t₀/α + 5*α*integrate L (d.total k) + 4*lam*H.widthTotal k L := by
  have hr := d.forecast_lower hist hs.covers hk
  unfold prediction award at ht
  rw [Law.exp_sub,bill_eq] at ht
  norm_num [α,div_eq_mul_inv] at ht hr ⊢
  linarith only [ht,hr]

theorem rank_prediction (hist : H.G.History x P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (cost z : G → ℝ)
    (hz : ∀ i, 0 ≤ z i) (ha : ∀ i, d.height L i ≤ z i)
    (hu : ∀ i, ∀ u ∈ d.labels i, H.rayTime k L (d.row i) u ≤ z i)
    {t₀ : ℝ} (ht : d.prediction k L cost ≤ t₀) :
    2 * d.T k L - (∑ i, d.mass i * (cost i - d.income L i)) -
      2 * (∑ i, d.mass i * (z i-d.height L i)) ≤
      t₀/α + 5*α*d.T k L + 4*lam*H.widthTotal k L := by
  have hh := d.credit_prediction hist hs hk cost ht
  have he := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (d.one_group hist hs ho hk i (hz i) (ha i) (hu i)) (d.nn i))
  unfold gain total at hh
  rw [d.mass_integral L (d.raw k),d.mass_integral L (d.time k)] at hh
  simp_rw [duration_eq] at hh
  unfold T
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,mul_sum,mul_left_comm] at hh he ⊢
  linarith only [he,hh]


end ForestBCR.Pruning.Run.Family

namespace ForestBCR.Pruning.Run.Family.Pieces
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}
    {l : Lists H.G H.root H.x} {θ t₀ : ℝ} (p : d.Pieces l k L c D₀ v θ)


theorem profit_prediction (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (ht : d.prediction k L p.bill ≤ t₀) :
    v.fullLength - (θ*v.fullLength + 2*p.failures) - v.excess -
      B' * v.shortLength - p.z.cost c L - p.deficit ≤
    t₀/α + 5*α*v.duration + 4*lam*H.widthTotal k L := by
  refine p.total_net.trans ?_
  have h := d.rank_prediction hist hs ho hk p.bill p.finish
    (fun i => (height_nn hist i).trans (p.owner_finish i))
    p.owner_finish (p.ray_finish hist) ht
  rw [← p.f.duration_total]
  refine le_trans (le_of_eq ?_) h
  simp only [net,Family.T,mul_sub,sum_sub_distrib,mul_sum]
  exact congrArg₂ (· - ·)
    (congrArg (· - _) (sum_congr rfl fun i _ => mul_left_comm _ _ _))
    (congrArg₂ (· - ·) (sum_congr rfl fun i _ => mul_left_comm _ _ _)
      (sum_congr rfl fun i _ => mul_left_comm _ _ _))

end ForestBCR.Pruning.Run.Family.Pieces
end


