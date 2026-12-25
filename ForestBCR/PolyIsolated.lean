import ForestBCR.PolyTests
import ForestBCR.Reduction

/-!
# Linking the isolation machine to the analytical estimates

The pruning arguments supply a cover. Their existential forest from
ordinary growth need not agree with the machine's answer. Keeping the
cover itself as a witness lets us use the universal property of the
actual output instead.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)} {c : E → ℝ}
    {K : Finset E → Finset V → D} {B : Finset E}

/-- Strengthening of buy_representatives for every choice of shortest paths. -/
theorem buy_paths {A : D → Finset E} (ha : ∀ i, H.G.Shortest c i (A i)) (h : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t))) :
    let B := H.purchased.biUnion A
    (∀ t i, H.Good t i → H.G.Path B (H.G.first i) (H.G.second i)) ∧
      price c B ≤ integrate L H.G.sepCharge - H.freeSum K L +
      20/3 * (2 * integrate L (H.G.Dphase H.root H.x) + 2 * integrate L (H.G.fCharge H.root H.x)
        + 2 * (H.G.stats H.root H.x c L).excess) := by
  refine ⟨?_,?_⟩
  · intro j i hi
    have sub : A i ⊆ H.purchased.biUnion A :=
      fun _ he => mem_biUnion.mpr ⟨i,buys.mpr ⟨j,hi⟩,he⟩
    exact mem_part.mp (part_grow sub _ (mem_part.mpr (ha i).1))
  let cost i := (price c (A i) - 2 * H.G.meetTime L i) * theta H.x i
  have hn i := sub_nonneg.mpr (h.distance (ha i).1)
  have hc : ∑ i ∈ H.purchased, cost i ≤ ∑ i, cost i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => mul_nonneg (hn i) (H.valid.theta_bounds i).1)
  have hsub : ∑ i ∈ H.purchased, price c (A i) ≤
      ∑ i ∈ H.purchased, (2 * H.G.meetTime L i + 20/3 * cost i) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨s,hg⟩ := buys.mp hi
    have th : 3/20 ≤ theta H.x i := hg.threshold.trans_eq (hs.hθ i)
    unfold cost
    linarith [mul_nonneg (hn i) (sub_nonneg.mpr th)]
  rw [sum_add_distrib,← mul_sum] at hsub
  have he := h.spread H.valid ho ha
  have hit := integrated_purchases h hs.covers hs.hθ hk
  have hx : 0 ≤ integrate L (H.G.NEphase H.root H.x) := by
    have hh : ∀ P, 0 ≤ H.G.NEphase H.root H.x P := by
      intro P
      unfold NEphase ownerSum
      rw [sum_comm]
      exact sum_nonneg fun i _ => H.owed_nn _ _
    have hi := h.monotone hh
    simpa [integrate] using hi
  apply (union_price h.cost_nonneg H.purchased).trans
  unfold cost at hsub hc
  rw [← mul_sum] at hsub hit
  linarith


omit [Fintype D] in
theorem explicit_cover {z : R → E ⊕ E → ℝ} (hz : ∀ r, H.Row r (z r)) {B : Finset E}
    (hbuy : ∀ t i, H.Good t i → H.G.Path B (H.G.first i) (H.G.second i))
    (c : E → ℝ) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ H.G.covers B y ∧ 2 * budget c y = 20/3 * budget c (kept z) := by
  let k := fun e => (10/3:ℝ) * kept z e
  have hk (e) : 0 ≤ k e := mul_nonneg (by norm_num) (sum_nonneg fun r _ =>
    add_nonneg ((hz r).nonneg _) ((hz r).nonneg _))
  have hcover : H.G.covers B k := by
    intro A hA hsep
    have hh := residualcut hz (fun t i hi => (hbuy t i hi).stays _ hA) hsep
    rw [← load_kept] at hh
    have he : H.G.load k A = 10/3 * H.G.load (kept z) A := by
      unfold Network.load
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases h : H.G.crosses A e <;> simp [h,k]
    linarith
  have he : budget c k = 10/3 * budget c (kept z) := by
    unfold budget
    rw [mul_sum]
    exact sum_congr rfl fun e _ => mul_left_comm _ _ _
  exact ⟨k,hk,hcover,by rw [he]; ring⟩

theorem purchased_residual {A : D → Finset E} (hA : ∀ i, H.G.Shortest c i (A i))
    (hB : B = H.purchased.biUnion A)
    (h : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t))) :
    let s := H.G.stats H.root H.x c L
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ H.G.covers B y ∧
      price c B + 2 * budget c y ≤ s.B - s.J - s.Ds + 20/3 *
      (2 * H.thirdTotal L + 3 * s.F + 2 * s.excess + s.Z + 5/2 * H.widthTotal K L +
        H.exteriorTotal K L + (4 * (20/3) + 10) * s.Ds + 2 * s.J) := by
  subst B
  obtain ⟨hbuy,hprice⟩ := buy_paths hA h hs ho hk
  choose z hz using H.row_exists
  obtain ⟨y,hy,hcov,he⟩ := explicit_cover hz hbuy c
  refine ⟨y,hy,hcov,?_⟩
  rw [he]
  have hc := retained_cost h hs hk hz
  obtain ⟨_,_,_,_,h0,_,_,hys,_⟩ := h.accounting H.valid
  unfold freeSum at hprice
  simp only [widthTotal,exteriorTotal,thirdTotal,Stats.Ds,Stats.Ys,Stats.excess,Stats.J,
    Stats.L₀,Stats.Z,stats] at h0 hys hc hprice ⊢
  linarith only [h0,hys,hc,hprice]
open Params in
theorem output_bound {A : D → Finset E} (hA : ∀ i, H.G.Shortest c i (A i))
    (hB : B = H.purchased.biUnion A) (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t)))
    {F : Finset E} (hres : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → H.G.covers B y →
      price c F ≤ price c B + 2 * budget c y)
    (hl : price c F ≤ 2 * charged L)
    (he : FourEstimates (H.G.stats H.root H.x c L) (H.thirdTotal L) (H.widthTotal K L)
      (H.exteriorTotal K L) (2 * charged L - price c F)) :
    price c F ≤ (2 - 1/114847) * budget c H.x.total := by
  obtain ⟨y,hy,hcov,hp⟩ := purchased_residual hA hB hist hs ho hk
  let s := H.G.stats H.root H.x c L
  obtain ⟨hf0,hw,hk0,hn,h₀,hk',_,_,hd⟩ := hist.accounting H.valid
  obtain ⟨T,ht,hz⟩ := he.rays
  have hc : C = 20/3 := by norm_num [C,σ]
  have hwit : Nonempty (Ledger s.B (price c F) (price c F)) := by
    refine ⟨⟨2 * charged L - price c F,s.F,s.W,s.Dn,s.L₀,s.K,s.J,s.M,
      H.thirdTotal L,H.widthTotal K L,H.exteriorTotal K L,T,s.Z,sub_nonneg.mpr hl,
      hf0,hw,hn,h₀,hk0,?_,rfl,hk',rfl,he.centers,he.triples,he.exterior,ht,hz,?_⟩⟩
    · change 2 * s.B - price c F = 2 * s.Y - price c F + 2*s.F + 2*s.W + 2*s.Dn + 2*s.L₀
      unfold Stats.Ds at hd
      unfold s
      linarith
    · rw [hc]
      exact (hres _ hy hcov).trans hp
  obtain ⟨w⟩ := hwit
  simpa only [min_self,s,stats] using w.sharp
end ForestBCR.Pruning.Run

namespace ForestBCR.Poly
open Network Finset Pruning
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}

def paths (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (i : Fin d) : Finset (Fin m) :=
  edges m (shortest (encode G) (List.ofFn c) i.val)

local instance (priority := 5000) klassIso {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

theorem buy_eq {L : List (Phase (Fin n) (Fin m))} (hg : H.G = G) (hx : H.x = p.real)
    (hl : history (request G c p) = schedule L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → edges m (buy (request G c p)) = H.purchased.biUnion (paths G c) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs
  have hm : (request G c p).1.2.length = m := by simp [request,config]
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  ext e
  rw [buy,hm,hd,List.map_range_eq_ofFn]
  simp only [edges,mem_filter,mem_univ,true_and,List.getD_ofFn,List.any_eq_true,
    List.mem_range,Bool.and_eq_true,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hw,hb⟩
    exact ⟨⟨i,hi⟩,(wanted_eq G c p hg hx hl _ hs).mp hw,
      mem_filter.mpr ⟨mem_univ _,hb⟩⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i.val,i.isLt,(wanted_eq G c p hg hx hl i hs).mpr hi,(mem_filter.mp he).2⟩

end ForestBCR.Poly
