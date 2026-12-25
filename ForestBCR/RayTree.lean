import ForestBCR.PriceTree
import ForestBCR.PruningDistance

/-! # Durations and projections of the actual ray lists -/
noncomputable section
namespace ForestBCR
open Network Finset Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] {G : Network V E D}
    {L : List (Phase V E)} {P : Finset E} {c x : E → ℝ} {a b r : V}

theorem Network.History.on_list (hist : G.History x P c L) {f g : Finset E → ℝ}
    (h : ∀ a ∈ L, f a.prior ≤ g a.prior) : integrate L f ≤ integrate L g := by
  induction hist with
  | done => exact le_rfl
  | next ht _ _ _ ih =>
    exact add_le_add
      (mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..)) ht)
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem Network.History.separate_projection (hist : G.History x P c L)
    {f : Finset E → Prop} [DecidablePred f]
    (h : ∀ u ∈ L, f u.prior → G.part u.prior a ∈ G.act u.prior ∧
        r ∉ G.part u.prior a ∧ b ∉ G.part u.prior a) :
    integrate L (fun S => if f S then 1 else 0) ≤ G.projection L r a b := by
  have he (S) : G.cutDist S r a - (∑ U ∈ G.act S, both U r a b) =
      ∑ U ∈ G.act S, if splits U a r ∧ ¬splits U b r then (1:ℝ) else 0 := by
    rw [cutDist,← sum_sub_distrib]
    apply sum_congr rfl
    intro U _
    by_cases h : splits U a r <;> by_cases k : splits U b r <;> norm_num [h,k,both,side]
  induction hist with
  | done => simp [projection,phi,stem,integrate]
  | @next P c t e L ht _ _ _ ih =>
    have hh : (if f P then (1:ℝ) else 0) ≤ G.cutDist P r a - ∑ U ∈ G.act P, both U r a b := by
      rw [he]
      have hn (U) (_ : U ∈ G.act P) : 0 ≤
          if splits U a r ∧ ¬splits U b r then (1:ℝ) else 0 := by split <;> simp
      split
      next h' =>
        obtain ⟨hu,hr,hb⟩ := h _ (List.mem_cons_self ..) h'
        apply le_trans _ (single_le_sum hn hu)
        rw [ite_eq_left ⟨fun hh => hr (hh.mp (G.self_part ..)),not_not.mpr (iff_of_false hb hr)⟩]
      exact sum_nonneg hn
    have hi := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp only [projection,phi,stem,integrate,List.map_cons,List.sum_cons] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh ht]

namespace Pruning.Run
variable [Fintype R] [Fintype D] [LinearOrder D] {H : Run V E D R}
    {k : Finset E → Finset V → D} {u v : D × Bool} {r : R} {S : Finset (D × Bool)}

theorem ray_time_nn (hist : H.G.History H.x.total P c L) (k r u) :
    0 ≤ H.rayTime k L r u := integrate_nn hist (fun _ => by split <;> simp)

theorem ray_start (hist : H.G.History H.x.total P c L) (k r u) :
    H.rayTime k L r u ≤ H.G.phi L (H.root r) (H.loc u) := by
  rw [← sub_zero (H.G.phi ..),← show H.G.stem L (H.root r) (H.loc u) (H.root r) = 0 by
    simp [stem,integrate,both,splits]]
  refine hist.separate_projection (a:=H.loc u) (b:=H.root r) (r:=H.root r) (f:=fun T => u ∈ H.rays k r T) ?_
  intro a _ h
  obtain ⟨ha,hr,_⟩ := mem_filter.mp h
  exact ⟨(mem_filter.mp ha).2.1,hr,hr⟩

theorem ray_meet (hist : H.G.History H.x.total P c L)
    (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hne : u ≠ v) (hle : H.rayTime k L r u ≤ H.rayTime k L r v) :
    H.rayTime k L r u ≤ H.G.projection L (H.root r) (H.loc u) (H.loc v) := by
  have point (p) (hp : p ∈ L) (hu : u ∈ H.rays k r p.prior)
      (hv : v ∈ H.rays k r p.prior) : H.G.part p.prior (H.loc u) ∈ H.G.act p.prior ∧
        H.root r ∉ H.G.part p.prior (H.loc u) ∧ H.loc v ∉ H.G.part p.prior (H.loc u) := by
    obtain ⟨t,he⟩ := hs.covers p hp
    rw [← he] at hu hv ⊢
    obtain ⟨h₁,h₂,_⟩ := mem_filter.mp hu
    refine ⟨(mem_filter.mp h₁).2.1,h₂,fun h => hne ?_⟩
    exact (label_bijective (hk t)).2.1 h₁ (mem_filter.mp hv).1 (part_eq h).symm
  by_cases h : ∀ p ∈ L, u ∈ H.rays k r p.prior → v ∈ H.rays k r p.prior
  · exact hist.separate_projection (f:=fun T => u ∈ H.rays k r T) (fun p hp hu => point p hp hu (h p hp hu))
  push Not at h
  obtain ⟨p,hp,hu,hv⟩ := h
  apply hle.trans
  refine hist.separate_projection (f:=fun T => v ∈ H.rays k r T) ?_
  intro q hq hqv
  refine point q hq ?_ hqv
  obtain ⟨t,ht⟩ := hs.covers p hp
  obtain ⟨s,hs'⟩ := hs.covers q hq
  rw [← ht] at hu hv
  rw [← hs'] at hqv ⊢
  rcases le_total t s with h|h
  · exact (hv (ray_earlier hk (hs' ▸ ho q hq) h r hqv)).elim
  exact ray_earlier hk (ht ▸ ho p hp) h r hu

theorem Packed.ray_distance (hp : H.Packed k L c S)
    (hist : H.G.History H.x.total P c L) (n : R → D × Bool → ℝ)
    (hn : ∀ r u, n r u ≤ H.mass r u) :
    ∑ r, ∑ u ∈ S, n r u * H.shortfall c r (H.rayTime k L r) u ≤ A * (lam * H.widthTotal k L) := by
  have hh (r) : ∑ u ∈ S, n r u * H.shortfall c r (H.rayTime k L r) u ≤
      A * (lam * integrate L (H.heightP k r)) := by
    apply hp.distance_ambient hist r (n r) (hn r) (by norm_num [lam])
      (f:=fun u P => if u ∈ H.rays k r P then (1:ℝ) else 0)
      (fun u _ => ray_time_le hist k r u) (by intros;split <;> norm_num)
    intro u _ T h
    split at h
    next hu =>
      obtain ⟨hl,_,hsmall⟩ := mem_filter.mp hu
      obtain ⟨hU,he⟩ := (mem_filter.mp hl).2
      have h₀ : base (share H.x r) u.1 ≤ H.heightP k r T := by
        rw [← he]
        exact le_peak (i:=H.holder T u) hU
      exact (small_share (p:=share H.x r) (i:=u.1) (H.valid.p u.1 r) hsmall).trans
        (mul_le_mul_of_nonneg_left h₀ (by norm_num [lam]))
    · norm_num at h
  apply le_trans (sum_le_sum (fun r _ => hh r))
  rw [← mul_sum,← mul_sum,integrate_sum]
  exact le_rfl
end Pruning.Run
end ForestBCR

