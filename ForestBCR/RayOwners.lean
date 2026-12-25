import ForestBCR.WinnerEstimate

/-!
# Conservation of paired-path costs under splitting

Tag each paired path by its row, demand and source list. The original
list has tag none. Summing by source list, then by individual path,
recovers exactly the unsplit price. This also supplies the two submass
conditions for the winner comparisons.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Window Routing Params
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {l : Lists H.G H.root H.x}

def supply (H : Run V E D R) (r : R) : Option (Fin Params.g) → D → ℝ
  | none => increment (share H.x r)
  | some t => Record.extra H.x r t

abbrev Supplements (H : Run V E D R) :=
  ∀ r t, Record.Pairs H.G H.root H.x r (Record.extra H.x r t)

def source (l : Lists H.G H.root H.x) (h : Supplements H) (r : R) :
    (t : Option (Fin Params.g)) → Record.Pairs H.G H.root H.x r (supply H r t)
  | none => Record.original l r
  | some t => h r t

structure Tags (d : H.Family G) (l : Lists H.G H.root H.x) where
  extra : Supplements H
  tag : G → Option (Fin Params.g)
  u : G → AP E
  w : G → AP E
  left : ∀ r a t T, ∑ i with (d.row i = r ∧ d.owner i = some a ∧ tag i = t) ∧ u i = T,
    d.mass i = (source l extra r t).u a T
  right : ∀ r a t T, ∑ i with (d.row i = r ∧ d.owner i = some a ∧ tag i = t) ∧ w i = T,
    d.mass i = (source l extra r t).w a T

namespace Tags
variable (z : d.Tags l)

def bill (c : E → ℝ) (i : G) : ℝ :=
  if d.owner i = none then 0 else price (arcCost c) (z.u i) + price (arcCost c) (z.w i)

def cost (c : E → ℝ) (L : List (Phase V E)) : ℝ :=
  ∑ i, d.mass i * (z.bill c i - d.income L i)

def winners (W : Finset G) (pick : G → D × Bool) (hr : ∀ i ∈ W, pick i ∈ d.labels i)
    (hk : ∀ i ∈ W, pick i ∈ D₀) (h : ∀ i ∈ W, d.owner i ≠ none → z.tag i = none) :
    d.Winners D₀ l where
  W := W
  pick := pick
  u := z.u
  w := z.w
  ray := hr
  kept := hk
  left r j T := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => d.nn _))
      (z.left r j none T).le
    intro i hi
    obtain ⟨hi,hr,ho,ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,⟨hr,ho,h _ hi (by simp [ho])⟩,ht⟩
  right r j T := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => d.nn _))
      (z.right r j none T).le
    intro i hi
    obtain ⟨hi,hr,ho,ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,⟨hr,ho,h _ hi (by simp [ho])⟩,ht⟩

def cell (r : R) (j : D) (t : Option (Fin Params.g)) :=
  univ.filter (fun i => d.row i = r ∧ d.owner i = some j ∧ z.tag i = t)

lemma mass (r j t) : ∑ i ∈ z.cell r j t, d.mass i = supply H r t j := by
  rw [← sum_fiberwise _ z.u,← (source l z.extra r t).hu.amount j]
  simp only [cell,filter_filter,z.left]

lemma amount (r j t) (c : E → ℝ) (L : List (Phase V E)) :
    ∑ i ∈ z.cell r j t, d.mass i * (z.bill c i - d.income L i) =
      Lists.cost c ((source l z.extra r t).u j) + Lists.cost c ((source l z.extra r t).w j) -
        Record.net H.G L j (H.root r) * supply H r t j := by
  have he (i) (hi : i ∈ z.cell r j t) :
      d.mass i * (z.bill c i - d.income L i) =
        price (arcCost c) (z.u i) * d.mass i + price (arcCost c) (z.w i) * d.mass i -
          Record.net H.G L j (H.root r) * d.mass i := by
    obtain ⟨_,hr,ho,_⟩ := mem_filter.mp hi
    simp [hr,ho,bill,income]
    ring
  have hh (f : G → AP E) (x : AP E → ℝ)
      (hx : ∀ T, ∑ i ∈ z.cell r j t with f i = T, d.mass i = x T) :
      ∑ i ∈ z.cell r j t, price (arcCost c) (f i) * d.mass i = Lists.cost c x := by
    rw [← sum_fiberwise _ f]
    refine sum_congr rfl fun T _ => ?_
    rw [← hx,mul_sum]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl he,sum_sub_distrib,sum_add_distrib,← mul_sum,z.mass]
  refine congrArg (· - _) (congrArg₂ (· + ·) (hh _ _ ?_) (hh _ _ ?_))
  · simp only [cell,filter_filter,z.left,forall_const]
  · simp only [cell,filter_filter,z.right,forall_const]

lemma total (c : E → ℝ) (L : List (Phase V E)) :
    z.cost c L = ∑ r, ((Record.original l r).amount c L + ∑ t, (z.extra r t).amount c L) := by
  rw [cost,← sum_fiberwise univ d.row]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_fiberwise _ z.tag]
  have he (t) :
      ∑ i ∈ univ.filter (fun i => d.row i = r) with z.tag i = t,
        d.mass i * (z.bill c i - d.income L i) = (source l z.extra r t).amount c L := by
    rw [← sum_fiberwise _ d.owner,Fintype.sum_option]
    have hn : ∀ i ∈ ((univ.filter (fun i => d.row i = r)).filter fun i => z.tag i = t).filter
        (fun i => d.owner i = none), d.mass i * (z.bill c i - d.income L i) = 0 := by
      intro i hi; simp [bill,income,(mem_filter.mp hi).2]
    rw [sum_eq_zero hn,zero_add]
    refine sum_congr rfl fun j _ => Eq.trans ?_ (z.amount r j t c L)
    refine sum_congr ?_ fun _ _ => rfl
    ext; simp [cell,and_assoc,and_comm]
  rw [sum_congr rfl (fun t _ => he t),Fintype.sum_option]
  rfl

theorem charged (hist : H.G.History H.x.total P c L) (ho : H.G.Ordered L) :
    let s := H.G.stats H.root H.x c L
    z.cost c L ≤ 2*(1+μ)*(H.thirdTotal L+s.F)+2*((Params.g:ℝ)+1)*s.excess :=
  (z.total c L).trans_le (Record.owner_cost hist H.valid ho l z.extra)

end Tags
end ForestBCR.Pruning.Run.Family
end
