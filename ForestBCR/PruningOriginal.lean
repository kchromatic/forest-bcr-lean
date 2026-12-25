import ForestBCR.PruningArea

/-!
Physical paired-path centers, using product coupling within each row
and demand. Their first and second projections both retain capacity.
-/
noncomputable section
namespace ForestBCR.Ext
open Finset Network Routing Selection Window Pruning.Run
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {H : Pruning.Run V E D R} {L : List (Phase V E)} {P : Finset E}
    {k : Finset E → Finset V → D} {c : E → ℝ} {r : R} {i : D}

abbrev Pair (E : Type) := AP E × AP E

variable (d : Lists H.G H.root H.x)
def wt (r i) (j : Pair E) :=
  d.u r i j.1 * d.w r i j.2 / increment (share H.x r) i

theorem positive (r i j) : 0 ≤ wt d r i j :=
  div_nonneg (mul_nonneg ((d.hu r).nn ..) ((d.hw r).nn ..)) (increment_nonneg ..)

theorem fst (r i T) : ∑ Z, wt d r i (T,Z) = d.u r i T := by
  simp only [wt,div_eq_mul_inv,← sum_mul,← mul_sum,(d.hw r).amount]
  rw [← div_eq_mul_inv]
  by_cases hn : increment (share H.x r) i = 0
  · have hh := single_le_sum (f:=d.u r i) (fun Z _ => (d.hu r).nn i Z) (mem_univ T)
    rw [(d.hu r).amount,hn] at hh
    simp [hn,le_antisymm hh ((d.hu r).nn ..)]
  exact mul_div_cancel_right₀ _ hn

theorem snd (r i Z) : ∑ T, wt d r i (T,Z) = d.w r i Z := by
  simp only [wt,div_eq_mul_inv,← sum_mul,(d.hu r).amount]
  rw [← div_eq_mul_inv]
  by_cases hn : increment (share H.x r) i = 0
  · have hh := single_le_sum (f:=d.w r i) (fun T _ => (d.hw r).nn i T) (mem_univ Z)
    rw [(d.hw r).amount,hn] at hh
    simp [hn,le_antisymm hh ((d.hw r).nn ..)]
  rw [mul_comm,mul_div_cancel_right₀ _ hn]

theorem total (r i) : ∑ j, wt d r i j = increment (share H.x r) i := by
  rw [Fintype.sum_prod_type]
  simp_rw [fst,(d.hu r).amount]

theorem support {j} (h : wt d r i j ≠ 0) :
    Route H.G.src H.G.dst (H.root r) (d.a r i) j.1 ∧
    Route H.G.src H.G.dst (H.root r) (d.b r i) j.2 := by
  refine ⟨(d.hu r).support i _ ?_,(d.hw r).support i _ ?_⟩ <;>
    intro he <;> simp [wt,he] at h

def path (j : Pair E) := j.1.image und ∪ j.2.image und

def original : H.Original (R × Pair E) where
  centers := ⟨fun i j => wt d j.1 i j.2,fun _ _ => positive d ..,fun i => by
    rw [Fintype.sum_prod_type]
    simp_rw [total]
    exact (H.valid.theta_bounds _).2⟩
  row := Prod.fst
  path _ j := path j.2
  pair i j h := by
    obtain ⟨ha,hb⟩ := support d h.ne'
    have hh := (d.ends j.1 i).reach (ha.part subset_union_left) (hb.part subset_union_right)
    exact hh.2.trans hh.1.symm

omit [Fintype R] in
lemma marginal_cost {a b : AP E → ℝ} {p : Pair E → ℝ}
    (h₁ : ∀ T, ∑ Z, p (T,Z) = a T) (h₂ : ∀ Z, ∑ T, p (T,Z) = b Z)
    (hn : ∀ j, 0 ≤ p j) (hc : ∀ e, 0 ≤ c e) :
    ∑ j, p j * price c (path j) ≤
      (∑ T, price (arcCost c) T * a T) + ∑ Z, price (arcCost c) Z * b Z := by
  have hh (j : Pair E) : price c (path j) ≤ price (arcCost c) j.1 + price (arcCost c) j.2 :=
    (price_union hc ..).trans (add_le_add (arc_price hc _) (arc_price hc _))
  refine le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hh j) (hn _)) ?_
  simp only [mul_add,sum_add_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun j => p j * price (arcCost c) j.2)]
  apply add_le_add
  · exact sum_le_sum fun j _ => by dsimp only; rw [← sum_mul,h₁,mul_comm]
  · rw [sum_comm]
    exact sum_le_sum fun j _ => by dsimp only; rw [← sum_mul,h₂,mul_comm]

lemma fixed_floor (hc : ∀ e, 0 ≤ c e) (k L) :
    ownerSum H.x (fun r i => H.ownerPart L i (H.root r)) - bill c d.u - bill c d.w ≤
      ((original d).trial k L c).fixed := by
  rw [CenterTrials.Trial.fixed]
  simp_rw [Fintype.sum_prod_type (fun j : R × Pair E => _)]
  rw [sum_comm]
  unfold ownerSum bill
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro r _
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  change _ ≤ ∑ j, wt d r i j * (H.ownerPart L i (H.root r) - price c (path j))
  simp only [mul_sub,sum_sub_distrib]
  rw [← sum_mul,total,mul_comm]
  linarith only [marginal_cost (fst d r i) (snd d r i) (positive d r i) hc]

lemma owner_identity (ho : H.G.Ordered L) :
    ownerSum H.x (fun r i => H.ownerPart L i (H.root r)) =
      integrate L (H.G.maxCharge H.x) - 2*integrate L (H.G.NEphase H.root H.x) := by
  induction L with
  | nil => simp [ownerPart,integrate,ownerSum]
  | cons p L ih =>
    have hh := H.valid.owner_max (ho p (List.mem_cons_self ..))
    have ht := ih (fun q hq => ho _ (List.mem_cons_of_mem _ hq))
    simp only [ownerPart,integrate,List.map_cons,List.sum_cons,ownerSum,NEphase,
      mul_add,mul_sub,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib] at ht hh ⊢
    simp only [mul_assoc,← mul_sum] at ht hh ⊢
    linarith only [congrArg (p.duration * ·) hh,ht]

lemma fixed (hist : H.G.History H.x.total P c L) (ho : H.G.Ordered L)
    (k : Finset E → Finset V → D) :
    let s := H.G.stats H.root H.x c L;
    -(2*H.thirdTotal L + 2*s.F + 2*s.excess) ≤ ((original d).trial k L c).fixed := by
  intro s
  refine le_trans ?_ (fixed_floor d hist.cost_nonneg k L)
  rw [owner_identity ho]
  have hh := hist.sum_pair H.valid ho
  have he (r i) : H.G.phi L (H.root r) (H.G.first i) + H.G.phi L (H.root r) (H.G.second i) =
      H.G.phi L (H.root r) (d.a r i) + H.G.phi L (H.root r) (d.b r i) := by
    rcases d.ends r i with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb]; exact add_comm ..
  simp_rw [he] at hh
  rw [ownerSum_add] at hh
  change -(2*integrate L (H.G.Dphase H.root H.x) + 2*integrate L (H.G.fCharge H.root H.x) +
    2*(H.G.stats H.root H.x c L).excess) ≤ _
  linarith only [hh,hist.route_bill d.hu,hist.route_bill d.hw]
end ForestBCR.Ext
