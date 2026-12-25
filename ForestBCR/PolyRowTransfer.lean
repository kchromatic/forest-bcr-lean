import ForestBCR.PolyPairMenu

/-! # Row-dependent compression and deterministic selection of paired centers -/
namespace ForestBCR.Poly.Paired
open Selection Finset
open scoped Classical
noncomputable section

section Laws
variable {D X Y : Type} [Fintype X] [Fintype Y]

def push (μ : Law D X) (f : D → X → Y) : Law D Y where
  wt i y := ∑ x with f i x = y, μ.wt i x
  nn i _ := sum_nonneg fun x _ => μ.nn i x
  total i := (sum_fiberwise univ (f i) (μ.wt i)).trans (μ.total i)

def rowMap (f : D → X → Y) (s : D → X) := fun i => f i (s i)

theorem pullback {μ : Law D X} {f : D → X → Y} {s : D → Y}
    (h : ∀ i, 0 < (push μ f).wt i (s i)) :
    ∃ t, (∀ i, 0 < μ.wt i (t i)) ∧ rowMap f t = s := by
  have hh (i : D) : ∃ x, 0 < μ.wt i x ∧ f i x = s i := by
    by_contra! he
    exact (h i).not_ge (sum_nonpos (fun x hx => le_of_not_gt (fun hz => he x hz (mem_filter.mp hx).2)))
  choose t ht he using hh
  exact ⟨t,ht,funext he⟩

variable [Fintype D] [DecidableEq D]

theorem push_prob (μ : Law D X) (f : D → X → Y) (s : D → Y) :
    (push μ f).prob s = ∑ t with rowMap f t = s, μ.prob t := by
  let h (i : D) (x : X) : ℝ := if f i x = s i then 1 else 0
  have he (t : D → X) : (∏ i, h i (t i)) = if rowMap f t = s then 1 else 0 := by
    by_cases ht : rowMap f t = s
    · rw [ite_eq_left ht]
      exact prod_eq_one fun i _ => ite_eq_left (congrFun ht i)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    rw [ite_eq_right ht]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  have hc := μ.exp_prod h
  simp only [Law.exp,he,mul_ite,mul_one,mul_zero,← sum_filter] at hc
  rw [hc,Law.prob]
  exact prod_congr rfl fun i _ => by simp [push,h,sum_filter]

theorem push_exp (μ : Law D X) (f : D → X → Y) (g : (D → Y) → ℝ)
    (b : (D → X) → ℝ) (he : ∀ t, (∀ i, 0 < μ.wt i (t i)) → g (rowMap f t) = b t) :
    (push μ f).exp g = μ.exp b := by
  unfold Law.exp
  rw [← sum_fiberwise univ (rowMap f) (fun t => μ.prob t * b t)]
  refine sum_congr rfl ?_
  intro s _
  rw [push_prob,sum_mul]
  refine sum_congr rfl fun t ht => ?_
  by_cases hh : μ.prob t = 0
  · simp [hh]
  rw [← (mem_filter.mp ht).2,he t (fun i => lt_of_le_of_ne (μ.nn i _)
    (Ne.symm (prod_ne_zero_iff.mp hh i (mem_univ _))))]

end Laws

variable {d : ℕ} (a : Request) (l : Catalog)

def entry (l : Catalog) (j : Fin l.length) := l.getD j.val blank

def catalogScore (a : Request) (l : Catalog) (s : Fin d → Option (Fin l.length)) :=
  pairedScore
    (fun _ j => (fixed a (entry l j) : ℝ))
    (fun i j => (gain a (i.val,false) (entry l j) : ℝ))
    (fun i j => (gain a (i.val,true) (entry l j) : ℝ)) s

theorem nodeVector (f : Node → ℚ) :
    Vector (l.map f) (fun j => (f (entry l j) : ℝ)) := by
  refine ⟨List.length_map _,?_⟩
  intro j
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map];exact j.isLt),List.getElem_map,
    entry,List.getD_eq_getElem _ _ j.isLt]

theorem dual_correct (hd : a.1.1.2.length = d)
    {m : ProbMatrix} {μ : Law (Fin d) (Option (Fin l.length))} (hm : Distribution m μ) :
    ∃ s ν, Distribution (derandomize (dual a l) m) ν ∧
      (∀ i, ν.wt i = fun x => if x = s i then 1 else 0) ∧
      (∀ i, 0 < μ.wt i (s i)) ∧ μ.exp (catalogScore a l) ≤ catalogScore a l s := by
  refine derandomize_correct (b:=fun _ j => (fixed a (entry l j) : ℝ))
    (g:=fun i j => (gain a (i.val,false) (entry l j) : ℝ))
    (e:=fun i j => (gain a (i.val,true) (entry l j) : ℝ)) ?_ hm
  refine ⟨rfl,?_,?_,?_⟩ <;> intro i <;>
    simp only [dual,hd,List.map_range_eq_ofFn,List.getD_ofFn] <;> exact nodeVector l _

end
end ForestBCR.Poly.Paired
