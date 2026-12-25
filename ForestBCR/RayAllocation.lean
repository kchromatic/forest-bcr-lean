import ForestBCR.RayAttach

/-!
# Measures of grouped tokens

A token may be split across different groups. Within a group a label
occurs at most once. The bookkeeping below derives all the required
duration, excess and cost identities from the individual token masses.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Window Routing Params Restoration
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}

def Restored (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (D₀ : Finset (D × Bool)) (v : Ray.Tokens J T) :=
  ∃ (r : T → R) (u : T → D × Bool),
    (∀ t, (v.v t).l = H.rayTime k L (r t) (u t)) ∧
    (∀ t, u t ∈ D₀) ∧
    ∀ x j, j ∈ D₀ → 0 < H.rayTime k L x j →
      ∑ t with r t = x ∧ u t = j, v.mass t = H.mass x j

omit [Fintype G] in
lemma retained_total (hist : H.G.History H.x.total P c L)
    (h : Restored H k L D₀ v) :
    ∑ r, ∑ u ∈ D₀, H.mass r u * H.rayTime k L r u = v.duration := by
  obtain ⟨r,u,hd,hk,hm⟩ := h
  rw [Ray.Tokens.duration,← sum_fiberwise univ r]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_fiberwise _ u]
  refine Eq.trans ?_ (sum_subset (subset_univ D₀) ?_)
  case refine_2 =>
    intro j _ hj
    exact sum_eq_zero fun t ht => False.elim (hj ((mem_filter.mp ht).2 ▸ hk t))
  refine sum_congr rfl fun j hj => ?_
  rw [filter_filter]
  have he (t) (ht : t ∈ univ.filter (fun t => r t = x ∧ u t = j)) :
      v.mass t * (v.v t).l = v.mass t * H.rayTime k L x j := by
    obtain ⟨_,hr,hu⟩ := mem_filter.mp ht
    rw [hd,hr,hu]
  rw [sum_congr rfl he,← sum_mul]
  have hn : 0 ≤ H.rayTime k L x j := by
    have hh := hist.monotone (f:=fun _ => 0)
      (g:=fun A => if j ∈ H.rays k x A then 1 else 0) (by intro A; split <;> simp)
    simpa [integrate,rayTime] using hh
  rcases hn.eq_or_lt with hz|hp
  · rw [← hz,mul_zero,mul_zero]
  · rw [hm x j hj hp]

structure Allocation (d : H.Family G) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (v : Ray.Tokens J T) where
  token : G → D × Bool → Option T
  issued : ∀ t, ∑ i, d.mass i * (((d.labels i).filter (fun u => token i u = some t)).card:ℝ) = v.mass t
  duration : ∀ i, ∀ u ∈ d.labels i, ∃ t,
    token i u = some t ∧ (v.v t).l = H.rayTime k L (d.row i) u

namespace Allocation
variable (f : d.Allocation k L v)

def value (w : Token J → ℝ) (i : G) (u : D × Bool) :=
  (f.token i u).elim 0 (fun t => w (v.v t))

def full (i : G) (u : D × Bool) := ∃ t, f.token i u = some t ∧ (v.v t).full
def long (i : G) (u : D × Bool) := if f.full i u then H.rayTime k L (d.row i) u else 0
def short (i : G) (u : D × Bool) := if f.full i u then 0 else H.rayTime k L (d.row i) u
def surplus (i : G) (u : D × Bool) := f.value (fun t => if t.full then t.v else 0) i u

omit [Fintype T] in
lemma full_iff {i : G} {u : D × Bool} {t : T} (h : f.token i u = some t) :
    f.full i u ↔ (v.v t).full := by simp [full,h]

include f in
omit [Fintype T] in
lemma time_pos (i) (u) (hu : u ∈ d.labels i) : 0 < H.rayTime k L (d.row i) u := by
  obtain ⟨t,_,ht⟩ := f.duration i u hu
  exact ht ▸ (v.v t).pos

lemma split_sum (w : Token J → ℝ) :
    (∑ i, d.mass i * ∑ u ∈ d.labels i, f.value w i u) = ∑ t, v.mass t * w (v.v t) := by
  have he (i u) :
      f.value w i u = ∑ t, if f.token i u = some t then w (v.v t) else 0 := by
    cases h : f.token i u <;> simp [value,h]
  simp_rw [he]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← f.issued t,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]

lemma full_total :
    (∑ i, d.mass i * ∑ u ∈ d.labels i, f.long i u) = v.fullLength := by
  refine Eq.trans ?_ ((f.split_sum (fun t => if t.full then t.l else 0)).trans ?_)
  · refine sum_congr rfl fun i _ => congrArg (d.mass i * ·) (sum_congr rfl fun u hu => ?_)
    obtain ⟨t,ht,he⟩ := f.duration i u hu
    simp [long,value,ht,he,f.full_iff ht]
  · simp only [Ray.Tokens.fullLength,mul_ite,mul_zero]

lemma short_total :
    (∑ i, d.mass i * ∑ u ∈ d.labels i, f.short i u) = v.shortLength := by
  refine Eq.trans ?_ ((f.split_sum (fun t => if t.full then 0 else t.l)).trans ?_)
  · refine sum_congr rfl fun i _ => congrArg (d.mass i * ·) (sum_congr rfl fun u hu => ?_)
    obtain ⟨t,ht,he⟩ := f.duration i u hu
    simp [short,value,ht,he,f.full_iff ht]
  · simp only [Ray.Tokens.shortLength,mul_ite,mul_zero]

lemma surplus_total :
    (∑ i, d.mass i * ∑ u ∈ d.labels i, f.surplus i u) = v.excess := by
  rw [show (∑ i, d.mass i * ∑ u ∈ d.labels i, f.surplus i u) = _ from
    f.split_sum (fun t => if t.full then t.v else 0)]
  simp only [Ray.Tokens.excess,mul_ite,mul_zero]

include f in
lemma duration_total : d.T k L = v.duration := by
  rw [Ray.Tokens.duration_split,← f.short_total,← f.full_total,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_add,← sum_add_distrib]
  exact congrArg (d.mass i * ·) (sum_congr rfl fun u _ => by unfold long short;split <;> simp)

end Allocation
end ForestBCR.Pruning.Run.Family
end
