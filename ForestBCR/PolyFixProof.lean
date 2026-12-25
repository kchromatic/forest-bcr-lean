import ForestBCR.PolyFix

/-! # The matrix produced by the deterministic loop realizes the expectation -/
namespace ForestBCR.Poly
open Selection Finset
open scoped Classical
noncomputable section

variable {d n : ℕ} {a : Table} {m : ProbMatrix} {μ : Law (Fin d) (Option (Fin n))}

def col : Option (Fin n) → ℕ
  | none => 0
  | some j => j.val+1

theorem col_bound (x : Option (Fin n)) : col x < n+1 := by
  cases x <;> simp [col]

theorem col_surjective {j : ℕ} (hj : j < n+1) : ∃ x : Option (Fin n), col x = j := by
  cases j with
  | zero => exact ⟨none,rfl⟩
  | succ j => exact ⟨some ⟨j,Nat.lt_of_succ_lt_succ hj⟩,rfl⟩

theorem Distribution.probAt (h : Distribution m μ) (i : Fin d) (x : Option (Fin n)) :
    (Poly.probAt m i.val (col x) : ℝ) = μ.wt i x := by
  cases x with
  | none => exact h.null i
  | some j => exact h.value i j

theorem Distribution.update (h : Distribution m μ) (i : Fin d) (x : Option (Fin n)) :
    Distribution (m.set i.val (pointRow n (col x))) (μ.fix i x) := by
  have he (j : Fin d) (r) : weightRow (m.set i.val r) j.val =
      if j = i then r else weightRow m j.val := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl,weightRow,List.getD_set_self (by rw [h.len];exact i.isLt)]
    rw [ite_eq_right hj]
    simp only [weightRow,List.getD_eq_getElem?_getD,List.getElem?_set_ne (Fin.val_ne_of_ne
      (Ne.symm hj))]
  refine ⟨by rw [List.length_set,h.len],?_,?_⟩
  · intro j
    rw [he,Law.fix]
    by_cases hj : j = i
    · cases x <;> simp [hj,pointRow,bitRat,col]
    · simp [hj,h.null]
  · intro j y
    rw [he,Law.fix]
    by_cases hj : j = i
    · simp only [hj,ite_true]
      simp only [pointRow,List.map_range_eq_ofFn,List.getD_ofFn,bitRat,decide_eq_true_eq]
      cases x <;> simp [col,Fin.val_inj,apply_ite Rat.cast]
    · simp only [hj,ite_false,h.value]

def CenterScore (b g : Fin d → Fin n → ℝ) :=
  Centers.score b id (fun i _ => g i)

structure Describes (a : Table) (b g : Fin d → Fin n → ℝ) : Prop where
  cols : a.1 = n
  fixed : ∀ i : Fin d, Vector (a.2.1.getD i.val []) (b i)
  gains : ∀ i : Fin d, Vector (a.2.2.getD i.val []) (g i)

variable {b g : Fin d → Fin n → ℝ}

theorem safeOption_eq (ha : Describes a b g) (hm : Distribution m μ) (i : Fin d)
    (x : Option (Fin n)) :
    safeOption a m i.val (col x) = true ↔
      0 < μ.wt i x ∧ μ.exp (CenterScore b g) ≤ (μ.fix i x).exp (CenterScore b g) := by
  rw [safeOption,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← Rat.cast_pos (K:=ℝ),hm.probAt,← Rat.cast_le (K:=ℝ),ha.cols,
    mean_eq hm ha.fixed ha.gains,mean_eq (hm.update i x) ha.fixed ha.gains]
  rfl

theorem pick_safe (ha : Describes a b g) (hm : Distribution m μ) (i : Fin d) :
    ∃ x, pick a m i.val = col x ∧ 0 < μ.wt i x ∧
      μ.exp (CenterScore b g) ≤ (μ.fix i x).exp (CenterScore b g) := by
  let L := (List.range (a.1+1)).filter (safeOption a m i.val)
  obtain ⟨j,hj,hnext⟩ := μ.step i (CenterScore b g)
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

def Certain (μ : Law (Fin d) (Option (Fin n))) (i : Fin d) :=
  ∃ x, μ.wt i = fun y => if y=x then 1 else 0

theorem commit_safe (ha : Describes a b g) (hm : Distribution m μ) (i : Fin d) :
    ∃ ν, Distribution (commit a m i.val) ν ∧
      μ.exp (CenterScore b g) ≤ ν.exp (CenterScore b g) ∧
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

theorem fix_list (ha : Describes a b g) (hm : Distribution m μ)
    (l : List ℕ) (hl : ∀ i ∈ l, i < d) :
    ∃ ν, Distribution (l.foldl (commit a) m) ν ∧
      μ.exp (CenterScore b g) ≤ ν.exp (CenterScore b g) ∧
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

theorem derandomize_correct (ha : Describes a b g) (hm : Distribution m μ) :
    ∃ s ν, Distribution (derandomize a m) ν ∧
      (∀ i, ν.wt i = fun x => if x = s i then 1 else 0) ∧
      (∀ i, 0 < μ.wt i (s i)) ∧ μ.exp (CenterScore b g) ≤ CenterScore b g s := by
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
  have he : ν.exp (CenterScore b g) = CenterScore b g s := by simp [Law.exp,hh,ite_mul]
  exact ⟨s,ν,hν,hs,fun i => hp _ _ (by simp [hs]),hle.trans_eq he⟩

end
end ForestBCR.Poly
