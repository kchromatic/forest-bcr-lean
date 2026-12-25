import ForestBCR.Coupon
/-!
# Separating root estimate, from a physical history and the bidirected LP
-/
noncomputable section
namespace ForestBCR.Window
open Finset Network Routing Pruning.Run Params Selection
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R} {L : List (Phase V E)}
    {c : E → ℝ} {P : Finset E}

def agg (f : R → D → ℝ) := ∑ r, ∑ i, f r i

omit [Fintype V] [Fintype E] [LinearOrder D] in
theorem agg_add (a b : R → D → ℝ) :
    agg (fun r i => a r i + b r i) = agg a + agg b := by simp [agg,sum_add_distrib]

omit [Fintype V] [Fintype E] [LinearOrder D] in
theorem agg_mul (m : ℝ) (a : R → D → ℝ) :
    agg (fun r i => m * a r i) = m * agg a := by simp [agg,← mul_sum]

omit [Fintype E] [Fintype V] in
theorem flow_integral (x : Point E D R) (L : List (Phase V E)) (f : R → D → Finset E → ℝ) :
    ownerSum x (fun r i => integrate L (f r i)) =
    integrate L (fun P => ownerSum x (fun r i => f r i P)) := by
  induction L with
  | nil => simp [ownerSum,integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,ownerSum,add_mul,sum_add_distrib] at ih ⊢
    rw [ih]
    simp only [mul_assoc,mul_sum]

theorem credit_total (hv : G.Valid root x) (ho : G.Ordered L) :
    ownerSum x (fun r i => rootCredit G L i (root r)) =
      integrate L (G.maxCharge x) + 2 * integrate L (G.Dphase root x) -
        2 * integrate L (G.NEphase root x) := by
  induction L with
  | nil => simp [rootCredit,integrate,ownerSum]
  | cons p L ih =>
    have hh := hv.owner_max (ho p (List.mem_cons_self ..))
    have ht := ih (fun u hu => ho u (List.mem_cons_of_mem _ hu))
    have hs (r i) : rootCredit G (p::L) i (root r) = 2 * p.duration *
        earned G p.prior i (root r) + rootCredit G L i (root r) := by
      simp only [rootCredit,integrate,List.map_cons,List.sum_cons];ring
    simp_rw [hs]
    rw [ownerSum_add,ownerSum_mul,ht]
    have he : ownerSum x (fun r i => earned G p.prior i (root r)) =
        ownerSum x (fun _ i => G.delay p.prior i) + G.Dphase root x p.prior -
        G.NEphase root x p.prior := by
      simp [earned,Dphase,NEphase,ownerSum,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
    rw [he]
    simp only [integrate,List.map_cons,List.sum_cons]
    linarith only [congrArg (p.duration * ·) hh]

namespace Lists
variable (d : Lists G root x)
theorem expense_bound (hist : G.History x.total P c L)
    (hv : G.Valid root x) (ho : G.Ordered L) :
    agg (d.expense c L) ≤ 2 * (integrate L (G.fCharge root x) + (G.stats root x c L).excess) := by
  have he : agg (d.expense c L) = bill c d.u + bill c d.w -
      ownerSum x (fun r i => rootCredit G L i (root r)) := by
    simp [agg,expense,bill,cost,ownerSum,sum_sub_distrib,sum_add_distrib]
  have hs : ownerSum x (fun r i => G.phi L (root r) (d.a r i)) +
      ownerSum x (fun r i => G.phi L (root r) (d.b r i)) =
      ownerSum x (fun r i => G.phi L (root r) (G.first i) + G.phi L (root r) (G.second i)) := by
    rw [← ownerSum_add]
    congr 1
    funext r i
    rcases d.ends r i with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [ha,hb,add_comm]
  rw [he,credit_total hv ho]
  linarith only [hist.route_bill d.hu,hist.route_bill d.hw,hist.sum_pair hv ho,hs]

def centers (hv : G.Valid root x) : Centers D (R × AP E) where
  wt i a := d.u a.1 i a.2
  nn i a := (d.hu _).nn ..
  total i := by
    rw [Fintype.sum_prod_type]
    simp only [fun r => (d.hu r).amount i]
    exact (hv.theta_bounds i).2

def witnesses (hv : G.Valid root x) (Q : R → D → Finset E) (i : D) :
    Attach.Witness (d.centers hv) i where
  m j a := d.stake a.1 i (Q a.1 i) j a.2
  nn _ _ := d.stake_nn ..
  cap _ _ := d.stake_cap ..
  total := by
    simp_rw [Fintype.sum_prod_type]
    rw [sum_comm]
    exact (sum_le_sum fun r _ => d.stake_total r i (Q r i)).trans (hv.theta_bounds i).2

def alt (c : E → ℝ) (L : List (Phase V E)) (Q : R → D → Finset E) :=
  agg (fun r i => d.other c L r i (Q r i))

theorem lower (hist : G.History x.total P c L) (hv : G.Valid root x)
    (hd : ∀ a ∈ L, d.outside a.prior) (ho : G.Ordered L) :
    ∃ Q, (1-h/2) * integrate L (G.Dphase root x) ≤
      agg (d.fixed c L) + 2 * agg (d.expense c L) + d.alt c L Q +
        integrate L (G.fCharge root x) / h := by
  choose Q hQ using d.best_phase hist
  refine ⟨Q,?_⟩
  have hv' := sum_le_sum (s:=univ) fun r _ => sum_le_sum (s:=univ) fun i _ => hQ r i
  have he : ownerSum x (fun r i => len G L i (root r)) = integrate L (G.Dphase root x) :=
    flow_integral x L (fun r i P => G.third P i (root r))
  rw [← he,ownerSum]
  unfold alt agg
  simp only [mul_assoc,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum] at hv'
  apply le_trans hv'
  apply add_le_add le_rfl
  rw [← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by norm_num [h])
  exact d.total_loss hv hist hd ho

end Lists
end ForestBCR.Window


namespace ForestBCR.Pruning.Run
open Finset Network Window Params Selection
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    [Nonempty D] {H : Run V E D R} {L : List (Phase V E)} {c : E → ℝ} {t : ℝ}

theorem combined_trial (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t) (d : Lists H.G H.root H.x)
    (Q : R → D → Finset E) :
    p * agg (d.fixed c L) + Params.q * d.alt c L Q ≤ t := by
  apply le_trans _ (center_trial hist hs ht (fun x : R × AP E => x.2.image und)
    (d.centers H.valid) (d.witnesses H.valid Q))
  apply le_of_eq
  congr 2
  · unfold agg Lists.fixed
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, Lists.centers]
  · unfold Lists.alt agg Lists.other
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    simp only [Fintype.sum_prod_type, Lists.witnesses]

/-- Proposition 4, with all objects coming from the original point and history. -/
theorem root_estimate (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t) :
    let s := H.G.stats H.root H.x c L
    (1 - h / 2) * H.thirdTotal L ≤ t / Params.q + s.F / h +
      2 * (1 + p / Params.q) * (s.F + s.excess) := by
  obtain ⟨d,hd⟩ := Lists.orientation hist H.valid
  obtain ⟨Q,hQ⟩ := d.lower hist H.valid hd ho
  have hh := combined_trial hist hs ht d Q
  have he := d.expense_bound hist H.valid ho
  have hn : 0 ≤ agg (d.fixed c L) + agg (d.expense c L) := by
    rw [← agg_add]
    apply sum_nonneg
    intro r _
    apply sum_nonneg
    intro i _
    obtain ⟨f⟩ := d.coupons hist r i
    exact f.signs.2
  dsimp only [thirdTotal]
  change (1-h/2) * integrate L (H.G.Dphase H.root H.x) ≤
    t / Params.q + integrate L (H.G.fCharge H.root H.x) / h +
    2 * (1 + p / Params.q) * (integrate L (H.G.fCharge H.root H.x) +
      (H.G.stats H.root H.x c L).excess)
  norm_num [Params.q,p,h] at hh hQ ⊢
  linarith only [hh,hQ,he,hn]
end ForestBCR.Pruning.Run

