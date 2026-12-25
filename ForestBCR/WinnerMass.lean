import ForestBCR.WinnerPrice

/-!
# The mass budgets for winners

A winning label contributes at most its row share to the distance
test. A nondirect winner can also charge one physical triple. Each
demand supplies at most one unit as owner and one unit per label as
winner. All price comparisons use the same selected greedy trial.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Window Routing
open Params (A lam)
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E} {t₀ : ℝ}

section
variable [LinearOrder (Triple D)]

omit [Fintype G] in
lemma weighted_offers (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t₀)
    (J : Finset G) (f : G → Triple D) (w : G → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ a, ∑ i ∈ J with (H.tripleTrial k L c).uses (f i) a, w i ≤ 3) :
    ∑ i ∈ J, w i * H.offer k L c (f i) ≤ 6*t₀ := by
  let d := H.tripleTrial k L c
  let z e := if 0 < d.score e then ∑ i ∈ J with f i = e, w i else 0
  have hz (e) : 0 ≤ z e := by
    unfold z; split; exact sum_nonneg fun i _ => hw i; exact le_rfl
  have hc' (a) : ∑ e ∈ H.tests with d.uses e a, z e ≤ 3 := by
    apply le_trans _ (hc a)
    rw [← sum_fiberwise (J.filter (fun i => d.uses (f i) a)) f]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (H.tests.filter (fun e => d.uses e a)))
      (fun e _ _ => sum_nonneg fun i _ => hw i))
    refine sum_le_sum fun e he => ?_
    have he' : d.uses e a := (mem_filter.mp he).2
    unfold z
    split
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,h.symm ▸ he'⟩,h⟩
    exact sum_nonneg fun _ _ => hw _
  have he : ∑ i ∈ J, w i * H.offer k L c (f i) = ∑ e ∈ H.tests, z e * d.score e := by
    rw [← sum_fiberwise J f]
    refine Eq.trans (sum_subset (subset_univ H.tests) ?_).symm ?_
    · intro e _ hn
      refine sum_eq_zero fun i hi => ?_
      rw [(mem_filter.mp hi).2]
      simp [offer,hn]
    refine sum_congr rfl fun e he => ?_
    have hv (i) (hi : i ∈ J.filter (fun i => f i = e)) :
        w i * H.offer k L c (f i) = w i * max (d.score e) 0 := by
      rw [(mem_filter.mp hi).2,offer,ite_eq_left he]
    rw [sum_congr rfl hv,← sum_mul]
    by_cases h : 0 < d.score e
    · simp [max_eq_left h.le,z,h]
    · simp [max_eq_right (not_lt.mp h),z,h]
  rw [he]
  have ha := d.charge H.tests hz hc' H.tests.card le_rfl
  change ∑ e ∈ d.greedy H.tests.card H.tests, d.score e ≤ t₀ at ht
  linarith only [ha,ht]

end

namespace Family
variable {d : H.Family G} {D₀ : Finset (D × Bool)}

/-- A winner is attached directly to the root or to an original owner.
Two matched paths are tagged in the latter case. The tags have the
fixed list marginals, restricted to groups that win. -/
structure Winners (d : H.Family G) (D₀ : Finset (D × Bool))
    (l : Lists H.G H.root H.x) where
  W : Finset G
  pick : G → D × Bool
  u : G → AP E
  w : G → AP E
  ray : ∀ i ∈ W, pick i ∈ d.labels i
  kept : ∀ i ∈ W, pick i ∈ D₀
  left : ∀ r a T, ∑ i ∈ W with d.row i = r ∧ d.owner i = some a ∧ u i = T, d.mass i ≤ l.u r a T
  right : ∀ r a T, ∑ i ∈ W with d.row i = r ∧ d.owner i = some a ∧ w i = T, d.mass i ≤ l.w r a T

namespace Winners
variable {l : Lists H.G H.root H.x} (z : d.Winners D₀ l)

def supply (r : R) (u : D × Bool) :=
  ∑ i ∈ z.W with d.row i = r ∧ z.pick i = u, d.mass i

lemma supply_le (r : R) (u : D × Bool) : z.supply r u ≤ H.mass r u := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => d.nn i)) (d.rays r u)
  intro i hi
  obtain ⟨hi,hr,hu⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,hr,hu ▸ z.ray i hi⟩

lemma supply_total (u) : ∑ i ∈ z.W with z.pick i = u, d.mass i ≤ 1 := by
  rw [← sum_fiberwise _ d.row]
  refine le_trans (sum_le_sum fun r _ => ?_) (H.valid.mass u.1).le
  refine le_trans (le_of_eq ?_) (z.supply_le r u)
  rw [supply,filter_filter]
  exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl

lemma submass (r a) :
    (∑ i ∈ z.W with d.row i = r ∧ d.owner i = some a, d.mass i) ≤
      increment (share H.x r) a := by
  rw [← sum_fiberwise _ z.u,← (l.hu r).amount a]
  refine sum_le_sum fun T _ => ?_
  rw [filter_filter]
  simp only [and_assoc]
  exact z.left r a T

lemma owner_mass (a) : ∑ i ∈ z.W with d.owner i = some a, d.mass i ≤ 1 := by
  rw [← sum_fiberwise _ d.row]
  refine le_trans (sum_le_sum fun r _ => ?_) (H.valid.theta_bounds a).2
  refine le_trans (le_of_eq ?_) (z.submass r a)
  rw [filter_filter]
  exact sum_congr (by ext; simp [and_comm]) fun _ _ => rfl

def owned := z.W.filter fun i => (d.owner i).isSome
def test (i : G) : Triple D := ((d.owner i).getD (z.pick i).1,z.pick i)
def bid (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ) (i : G) :=
  if (d.owner i).isSome then H.offer k L c (z.test i) else 0

lemma incident (k L c a) :
    ∑ i ∈ z.owned with (H.tripleTrial k L c).uses (z.test i) a, d.mass i ≤ 3 := by
  let A := z.W.filter (fun i => d.owner i = some a)
  let B (b : Bool) := z.W.filter (fun i => z.pick i = (a,b))
  have hs : z.owned.filter (fun i => (H.tripleTrial k L c).uses (z.test i) a) ⊆
      (A ∪ B true) ∪ B false := by
    intro i hi
    obtain ⟨hm,hᵢ⟩ := mem_filter.mp hi
    obtain ⟨hw,ho⟩ := mem_filter.mp hm
    simp only [mem_union,mem_filter,A,B,hw,true_and]
    rcases hᵢ with h|h
    · change (d.owner i).getD (z.pick i).1 = a at h
      cases he : d.owner i <;> simp [he] at h ho ⊢
      exact Or.inl (Or.inl h)
    · change (z.pick i).1 = a at h
      cases he : z.pick i with
      | mk j b => cases b <;> simp [he] at h <;> simp [h]
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => d.nn i)) ?_
  have h₁ := price_union d.nn A (B true)
  have h₂ := price_union d.nn (A ∪ B true) (B false)
  unfold price at h₁ h₂
  unfold A B at *
  linarith only [h₁,h₂,z.owner_mass a,z.supply_total (a,true),z.supply_total (a,false)]


lemma bid_sum [LinearOrder (Triple D)]
    (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t₀) :
    ∑ i ∈ z.W, d.mass i * z.bid k L c i ≤ 6*t₀ := by
  have hh := weighted_offers ht z.owned z.test d.mass d.nn (z.incident k L c)
  rw [owned,sum_filter] at hh
  simpa only [bid,mul_ite,mul_zero] using hh

def gap (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ) (i : G) :=
  H.shortfall c (d.row i) (H.rayTime k L (d.row i)) (z.pick i)

lemma dist_sum (hist : H.G.History H.x.total P c L) (hp : H.Packed k L c D₀) :
    ∑ i ∈ z.W, d.mass i * z.gap k L c i ≤ A * (lam * H.widthTotal k L) := by
  refine le_trans (le_of_eq ?_) (hp.ray_distance hist z.supply z.supply_le)
  rw [← sum_fiberwise z.W d.row]
  refine sum_congr rfl fun r _ => ?_
  have h : ∀ i ∈ z.W.filter (fun i => d.row i = r), z.pick i ∈ D₀ :=
    fun i hi => z.kept i (mem_filter.mp hi).1
  rw [← sum_fiberwise_of_maps_to h]
  refine sum_congr rfl fun u _ => ?_
  rw [supply,sum_mul,filter_filter]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨_,hr,hu⟩ := mem_filter.mp hi
  rw [gap,hr,hu]

def due (f : R → D → AP E → ℝ) (b : G → AP E) (i : G) :=
  if (d.owner i).isSome then f (d.row i) ((d.owner i).getD (z.pick i).1) (b i) else 0

lemma due_bound (f : R → D → AP E → ℝ) (b : G → AP E) (w : R → D → AP E → ℝ)
    (hf : ∀ r a T, 0 ≤ f r a T)
    (hw : ∀ r a T,
      (∑ i ∈ z.W with d.row i = r ∧ d.owner i = some a ∧ b i = T, d.mass i) ≤ w r a T) :
    ∑ i ∈ z.W, d.mass i * z.due f b i ≤ ∑ r, ∑ a, ∑ T, f r a T * w r a T := by
  let g (i) := (d.row i, (d.owner i).getD (z.pick i).1, b i)
  have he : ∑ i ∈ z.W, d.mass i * z.due f b i =
      ∑ i ∈ z.owned, d.mass i * f (g i).1 (g i).2.1 (g i).2.2 := by
    simp only [owned,due,g,sum_filter,mul_ite,mul_zero]
  rw [he,← sum_fiberwise z.owned g,Fintype.sum_prod_type]
  refine sum_le_sum fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun a _ => sum_le_sum fun T _ => ?_
  have hh : ∑ i ∈ z.owned with g i = (r,a,T), d.mass i ≤ w r a T := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => d.nn _)) (hw r a T)
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    obtain ⟨hi,ho⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    cases he : d.owner i <;> simp [g,he] at hg ho ⊢
    exact hg
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (hf r a T))
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,mul_comm]

def first (L : List (Phase V E)) (c : E → ℝ) :=
  z.due (fun r _ => H.excessPrice L r c) z.u
def second (L : List (Phase V E)) (c : E → ℝ) :=
  z.due (fun r _ => H.excessPrice L r c) z.w
def surcharge (L : List (Phase V E)) :=
  z.due (fun r a _ => Record.margin H.G L a (H.root r)) z.u

lemma first_sum (hist : H.G.History H.x.total P c L) :
    ∑ i ∈ z.W, d.mass i * z.first L c i ≤ (H.G.stats H.root H.x c L).excess := by
  rw [← hist.excess H.root]
  refine le_trans (z.due_bound _ _ l.u (fun _ _ _ => excess_nn hist ..) z.left) ?_
  exact sum_le_sum fun r _ => (l.hu r).cost (hist.toll_nn _)

lemma second_sum (hist : H.G.History H.x.total P c L) :
    ∑ i ∈ z.W, d.mass i * z.second L c i ≤ (H.G.stats H.root H.x c L).excess := by
  rw [← hist.excess H.root]
  refine le_trans (z.due_bound _ _ l.w (fun _ _ _ => excess_nn hist ..) z.right) ?_
  exact sum_le_sum fun r _ => (l.hw r).cost (hist.toll_nn _)

lemma surcharge_sum (hist : H.G.History H.x.total P c L) (ho : H.G.Ordered L) :
    ∑ i ∈ z.W, d.mass i * z.surcharge L i ≤
      2 * (H.thirdTotal L + integrate L (H.G.fCharge H.root H.x)) := by
  refine le_trans (z.due_bound _ _ l.u (fun _ _ _ => Record.margin_nn hist ..) z.left) ?_
  refine le_trans (le_of_eq ?_) (Record.margin_total hist H.valid ho)
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  rw [← mul_sum,(l.hu r).amount a]

end Winners
end Family
end ForestBCR.Pruning.Run
end
