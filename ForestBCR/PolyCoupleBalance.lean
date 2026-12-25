import ForestBCR.PolyCoupleProof

/-! # The next transfer always fits -/
namespace ForestBCR.Poly.Couple.Coding
open Finset Ray
open scoped Classical
noncomputable section

variable {I U : Type} [Fintype U] {d : Matching I U}
    {a : Coding d} {A : Finset (U × U)} {x y : U} {s : Nodes} {l : Groups}

def children (d : Matching I U) (x y : U) :=
  univ.filter fun u => d.label u = d.label y ∧ 0 < d.take x u

variable (h : Step d A x y)
include h

theorem same_parent (hs : a.Good A s) (hx : x ∈ a.members s)
    {u : U} (hu : u ∈ a.members s) (hy : d.label u = d.label y) : 0 < d.take x u := by
  obtain ⟨hi,v,hv,ht,hp⟩ := hs.valid
  have ht' : height d u < height d x := by rw [height,hy];exact h.grows
  have hn : u ≠ v := by
    intro he
    subst v
    exact (hp x hx (fun h => ht'.ne (congrArg (height d) h.symm))).2.1.not_ge ht'.le
  obtain ⟨v',hv',he⟩ := (hp u hu hn).2.2
  have hl := (d.support _ _ he).2.1.trans
    ((congrArg d.successor hy).trans (d.support _ _ h.take).2.1.symm)
  rwa [← show v' = x from hi hv' hx hl]

theorem partition (hs : a.Good A s) :
    a.has x s = (if allowed (a.rule x y) s then 1 else 0) +
      ∑ u ∈ children d x y, a.both x u s := by
  rw [if_congr (allowed_iff h hs) rfl rfl]
  by_cases hx : x ∈ a.members s
  · by_cases hv : ∀ u ∈ a.members s, d.label u ≠ d.label y
    · have he (u) (hu : u ∈ children d x y) : u ∉ a.members s :=
        fun hm => hv _ hm (mem_filter.mp hu).2.1
      rw [sum_eq_zero (fun u hu => show a.both x u s = 0 by simp [both,he u hu])]
      rw [ite_eq_left ⟨hx,hv⟩,has,ite_eq_left hx,add_zero]
    push Not at hv
    obtain ⟨z,hz,hz'⟩ := hv
    have hc : z ∈ children d x y := mem_filter.mpr ⟨mem_univ _,hz',same_parent h hs hx hz hz'⟩
    rw [sum_eq_single_of_mem z hc]
    · have hn : ¬ ∀ u ∈ a.members s, d.label u ≠ d.label y := fun h => h _ hz hz'
      rw [ite_eq_right (fun h => hn h.2),has,ite_eq_left hx,both,ite_eq_left ⟨hx,hz⟩,zero_add]
    intro u hu hn
    have he : u ∉ a.members s :=
      fun hm => hn (hs.valid.1 hm hz ((mem_filter.mp hu).2.1.trans hz'.symm))
    simp [both,he]
  simp [has,both,hx]

theorem conservation (hl : a.Sound A l) :
    d.mass x = a.unit * (capacity l (a.rule x y) : ℝ) +
      ∑ u ∈ children d x y, part d A x u := by
  rw [← h.complete,← hl.one,capacity_eq,
    eval_congr (h:=fun s => (if allowed (a.rule x y) s then 1 else 0) +
      ∑ u ∈ children d x y, a.both x u s) (fun g hg => partition h (hl.good g hg)),
    eval_add,eval_sum l _ (a.both x),mul_add,mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun u hu => hl.pair _ _ (mem_filter.mp hu).2.2)

theorem fits (hl : a.Sound A l) : a.quota x y ≤ capacity l (a.rule x y) := by
  let B := children d x y
  have hu : ∑ u ∈ B, part d (insert (x,y) A) x u ≤ d.mass x := by
    calc
      _ ≤ ∑ u ∈ B, flow d x u := sum_le_sum fun u _ => by
        unfold part
        split
        · exact le_rfl
        exact mul_nonneg (d.amount x) (d.nn _ _)
      _ ≤ ∑ u with d.label u = d.label y, flow d x u :=
        sum_le_sum_of_subset_of_nonneg
          (fun u h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩)
          (fun u _ _ => mul_nonneg (d.amount x) (d.nn _ _))
      _ ≤ d.mass x := by
        unfold flow
        rw [← mul_sum]
        exact mul_le_of_le_one_right (d.amount x) (d.capacity _ _)
  have hy : y ∈ B := mem_filter.mpr ⟨mem_univ _,rfl,h.take⟩
  simp only [h.part_move,Prod.mk.injEq,true_and,sum_add_distrib,ite_mul,one_mul,zero_mul,
    sum_ite_eq',ite_eq_left hy] at hu
  rw [conservation h hl] at hu
  have he : a.unit * a.quota x y ≤ a.unit * (capacity l (a.rule x y) : ℝ) := by
    rw [a.amount]
    exact (add_le_add_iff_right _).mp ((add_comm _ _).trans_le hu)
  exact_mod_cast (le_of_mul_le_mul_left he a.pos)

end
end ForestBCR.Poly.Couple.Coding
