import ForestBCR.PolyDual

/-! # Exact score of the two attachment maxima and the chosen rows -/
namespace ForestBCR.Poly.Paired
open Selection Finset
open scoped Classical
noncomputable section

variable {d n : ℕ} {a : Dual} {m : ProbMatrix} {μ : Law (Fin d) (Option (Fin n))}

def pairedScore (b g e : Fin d → Fin n → ℝ) (s : Fin d → Option (Fin n)) :=
  CenterScore b g s + ∑ i, Attach.best i (fun _ => e i) s

structure Entries (a : Dual) (b g e : Fin d → Fin n → ℝ) : Prop where
  cols : a.1 = n
  fixed : ∀ i : Fin d, Vector (a.2.1.getD i.val []) (b i)
  left : ∀ i : Fin d, Vector (a.2.2.1.getD i.val []) (g i)
  right : ∀ i : Fin d, Vector (a.2.2.2.getD i.val []) (e i)

variable {b g e : Fin d → Fin n → ℝ}

theorem dualMean_eq (hm : Distribution m μ) (ha : Entries a b g e) :
    (dualMean m a : ℝ) = μ.exp (pairedScore b g e) := by
  rw [dualMean,Rat.cast_add,mean_eq hm ha.fixed ha.left,hm.len,List.map_range_eq_ofFn,
    List.sum_ofFn,Rat.cast_sum]
  unfold pairedScore
  rw [Law.exp_add,Law.exp_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => bestMean_eq hm (ha.right i) i)

theorem safeOption_eq (ha : Entries a b g e) (hm : Distribution m μ) (i : Fin d)
    (x : Option (Fin n)) :
    safeOption a m i.val (col x) = true ↔
      0 < μ.wt i x ∧ μ.exp (pairedScore b g e) ≤ (μ.fix i x).exp (pairedScore b g e) := by
  rw [safeOption,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← Rat.cast_pos (K:=ℝ),hm.probAt,← Rat.cast_le (K:=ℝ),ha.cols,
    dualMean_eq hm ha,dualMean_eq (hm.update i x) ha]

theorem pick_safe (ha : Entries a b g e) (hm : Distribution m μ) (i : Fin d) :
    ∃ x, pick a m i.val = col x ∧ 0 < μ.wt i x ∧
      μ.exp (pairedScore b g e) ≤ (μ.fix i x).exp (pairedScore b g e) := by
  let L := (List.range (a.1+1)).filter (safeOption a m i.val)
  obtain ⟨j,hj,hnext⟩ := μ.step i (pairedScore b g e)
  have he : col j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (ha.cols.symm ▸ col_bound j),
    (safeOption_eq ha hm i j).mpr ⟨hj,hnext⟩⟩
  have h : L.getD 0 0 ∈ L := by
    cases hL : L with
    | nil => simp [hL] at he
    | cons => simp
  obtain ⟨hx,hh⟩ := List.mem_filter.mp h
  have hl := List.mem_range.mp hx
  rw [ha.cols] at hl
  obtain ⟨x,hx'⟩ := col_surjective hl
  exact ⟨x,hx'.symm,(safeOption_eq ha hm i x).mp (hx'.symm ▸ hh)⟩

theorem commit_safe (ha : Entries a b g e) (hm : Distribution m μ) (i : Fin d) :
    ∃ ν, Distribution (commit a m i.val) ν ∧
      μ.exp (pairedScore b g e) ≤ ν.exp (pairedScore b g e) ∧
      (∀ j x, 0 < ν.wt j x → 0 < μ.wt j x) ∧
      (∀ j, j = i ∨ Certain μ j → Certain ν j) := by
  obtain ⟨x,he,hx,hs⟩ := pick_safe ha hm i
  refine ⟨μ.fix i x,?_,hs,?_,?_⟩
  · rw [commit,he,ha.cols]
    exact hm.update i x
  · intro j y hy
    by_cases hj : j = i
    · subst j
      by_cases h : y = x
      · exact h.symm ▸ hx
      · simp [Law.fix,h] at hy
    simpa [Law.fix,hj] using hy
  · intro j hj
    by_cases he' : j = i
    · exact ⟨x,by funext y;simp [Law.fix,he']⟩
    obtain ⟨z,hz⟩ := hj.resolve_left he'
    exact ⟨z,by funext y;simp [Law.fix,he',hz]⟩

theorem fix_list (ha : Entries a b g e) (hm : Distribution m μ)
    (l : List ℕ) (hl : ∀ i ∈ l, i < d) :
    ∃ ν, Distribution (l.foldl (commit a) m) ν ∧
      μ.exp (pairedScore b g e) ≤ ν.exp (pairedScore b g e) ∧
      (∀ j x, 0 < ν.wt j x → 0 < μ.wt j x) ∧
      (∀ j : Fin d, j.val ∈ l ∨ Certain μ j → Certain ν j) := by
  induction l generalizing m μ with
  | nil => exact ⟨μ,hm,le_rfl,fun _ _ h => h,fun _ h => h.resolve_left (List.not_mem_nil)⟩
  | cons i l ih =>
    let j : Fin d := ⟨i,hl _ (List.mem_cons_self ..)⟩
    obtain ⟨ν,hν,hstep,hp,hcert⟩ := commit_safe ha hm j
    obtain ⟨ρ,hρ,hrest,hq,hl'⟩ := ih hν (fun i hi => hl _ (List.mem_cons_of_mem _ hi))
    refine ⟨ρ,hρ,hstep.trans hrest,fun k x h => hp _ _ (hq _ _ h),?_⟩
    intro k hk
    apply hl' k
    rcases hk with h|h
    · rcases List.mem_cons.mp h with h|h
      · exact .inr (hcert k (.inl (Fin.ext h)))
      · exact .inl h
    · exact .inr (hcert k (.inr h))

theorem derandomize_correct (ha : Entries a b g e) (hm : Distribution m μ) :
    ∃ s ν, Distribution (derandomize a m) ν ∧
      (∀ i, ν.wt i = fun x => if x = s i then 1 else 0) ∧
      (∀ i, 0 < μ.wt i (s i)) ∧ μ.exp (pairedScore b g e) ≤ pairedScore b g e s := by
  have hl : ∀ i ∈ List.range m.length, i < d := fun _ h => hm.len ▸ List.mem_range.mp h
  obtain ⟨ν,hν,hle,hp,hcertain⟩ := fix_list ha hm _ hl
  choose s hs using fun i => hcertain i (.inl (List.mem_range.mpr (by rw [hm.len];exact i.isLt)))
  have hh (t) : ν.prob t = if t=s then 1 else 0 := by
    rw [Law.prob]
    by_cases he : t=s
    · simp [he,hs]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      rw [ite_eq_right he]
      exact prod_eq_zero (mem_univ i) (by simp [hs,hi])
  have he : ν.exp (pairedScore b g e) = pairedScore b g e s := by simp [Law.exp,hh,ite_mul]
  exact ⟨s,ν,hν,hs,fun i => hp _ _ (by simp [hs]),hle.trans_eq he⟩

end
end ForestBCR.Poly.Paired
