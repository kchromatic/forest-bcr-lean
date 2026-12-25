import ForestBCR.RayEntries
import ForestBCR.Identification

/-!
# Realization of the degree-two expectation and physical purchase

Given a table satisfying the incidence and mass identities, the
column choices fixed by the binary algorithm are a realization of
at least the initial expectation, and the actual output mask is
exactly the union of the corresponding physical purchases.
-/

noncomputable section
namespace ForestBCR.Poly.GroupTrial
open Selection Finset
open scoped Classical
variable {D G : Type} [Fintype D] [Fintype G] [DecidableEq D]
    {d n : ℕ} {l : D ≃ Fin d} {r : G ≃ Fin n} {a : Table} {m : ProbMatrix}
    {μ : Law D (Option G)} {u : Groups D G} {b : G → ℝ} {e : G → G → ℝ}

omit [Fintype D] [Fintype G] [DecidableEq D] in
lemma encode_surjective {j : ℕ} (hj : j < n+1) : ∃ x, encode r x = j := by
  obtain ⟨x,rfl⟩ := col_surjective hj
  cases x with
  | none => exact ⟨none,rfl⟩
  | some i => exact ⟨some (r.symm i),by simp [encode]⟩

def Certain (μ : Law D (Option G)) (i : D) :=
  ∃ x, μ.wt i = fun y => if y=x then 1 else 0

theorem safeOption_eq (ha : Entries l r a u b e) (hm : Weights l r m μ) (i : D)
    (x : Option G) :
    safeOption a m (l i).val (encode r x) = true ↔
      0 < μ.wt i x ∧ μ.exp (objective u b e) ≤ (μ.fix i x).exp (objective u b e) := by
  rw [safeOption,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← Rat.cast_pos (K:=ℝ),hm.probAt,← Rat.cast_le (K:=ℝ),ha.cols,
    expected_eq hm ha,expected_eq (hm.update i x) ha]

theorem pick_safe (ha : Entries l r a u b e) (hm : Weights l r m μ) (i : D) :
    ∃ x, pick a m (l i).val = encode r x ∧ 0 < μ.wt i x ∧
      μ.exp (objective u b e) ≤ (μ.fix i x).exp (objective u b e) := by
  let L := (List.range (a.1+1)).filter (safeOption a m (l i).val)
  obtain ⟨j,hj,hnext⟩ := μ.step i (objective u b e)
  have he : encode r j ∈ L := List.mem_filter.mpr ⟨List.mem_range.mpr (ha.cols.symm ▸ col_bound (j.map r)),
    (safeOption_eq ha hm i j).mpr ⟨hj,hnext⟩⟩
  have h : L.getD 0 0 ∈ L := by
    cases hL : L with
    | nil => simp [hL] at he
    | cons => simp
  obtain ⟨hx,hh⟩ := List.mem_filter.mp h
  have hl := List.mem_range.mp hx
  rw [ha.cols] at hl
  obtain ⟨x,hx'⟩ := encode_surjective (r:=r) hl
  exact ⟨x,hx'.symm,(safeOption_eq ha hm i x).mp (hx'.symm ▸ hh)⟩

theorem commit_safe (ha : Entries l r a u b e) (hm : Weights l r m μ) (i : D) :
    ∃ ν, Weights l r (commit a m (l i).val) ν ∧
      μ.exp (objective u b e) ≤ ν.exp (objective u b e) ∧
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

theorem fix_list (ha : Entries l r a u b e) (hm : Weights l r m μ)
    (w : List ℕ) (hl : ∀ i ∈ w, i < d) :
    ∃ ν, Weights l r (w.foldl (commit a) m) ν ∧
      μ.exp (objective u b e) ≤ ν.exp (objective u b e) ∧
      (∀ j x, 0 < ν.wt j x → 0 < μ.wt j x) ∧
      (∀ j : D, (l j).val ∈ w ∨ Certain μ j → Certain ν j) := by
  induction w generalizing m μ with
  | nil => exact ⟨μ,hm,le_rfl,fun _ _ h => h,fun _ h => h.resolve_left (List.not_mem_nil)⟩
  | cons i w ih =>
    let j : D := l.symm ⟨i,hl _ (List.mem_cons_self ..)⟩
    have he : (l j).val = i := by simp [j]
    obtain ⟨ν,hν,hstep,hp,hcert⟩ := commit_safe ha hm j
    rw [he] at hν
    obtain ⟨ρ,hρ,hrest,hq,hl'⟩ := ih hν (fun i hi => hl _ (List.mem_cons_of_mem _ hi))
    refine ⟨ρ,hρ,hstep.trans hrest,fun k x h => hp _ _ (hq _ _ h),?_⟩
    intro k hk
    apply hl' k
    rcases hk with h|h
    · rcases List.mem_cons.mp h with h|h
      · exact .inr (hcert k (.inl (l.injective (Fin.ext (h.trans he.symm)))))
      · exact .inl h
    · exact .inr (hcert k (.inr h))

theorem derandomize_correct (ha : Entries l r a u b e) (hm : Weights l r m μ) :
    ∃ s ν, Weights l r (derandomize a m) ν ∧
      (∀ i, ν.wt i = fun x => if x = s i then 1 else 0) ∧
      (∀ i, 0 < μ.wt i (s i)) ∧ μ.exp (objective u b e) ≤ objective u b e s := by
  have hl : ∀ i ∈ List.range m.length, i < d := fun _ h => hm.len ▸ List.mem_range.mp h
  obtain ⟨ν,hν,hle,hp,hcertain⟩ := fix_list ha hm _ hl
  choose s hs using fun i => hcertain i (.inl (List.mem_range.mpr (by rw [hm.len];exact (l i).isLt)))
  have hh (t) : ν.prob t = if t=s then 1 else 0 := by
    rw [Law.prob]
    by_cases he : t=s
    · simp [he,hs]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      rw [ite_eq_right he]
      exact prod_eq_zero (mem_univ i) (by simp [hs,hi])
  have he : ν.exp (objective u b e) = objective u b e s := by simp [Law.exp,hh,ite_mul]
  exact ⟨s,ν,hν,hs,fun i => hp _ _ (by simp [hs]),hle.trans_eq he⟩


def masks (r : G ≃ Fin n) (z : Data) (k : ℕ) (i : G) :=
  edges k (z.2.2.getD (r i).val [])

theorem realizes {z : Data} (ha : Entries l r z.1 u b e) (hw : Weights l r z.2.1 u.law)
    (k : ℕ) :
    ∃ s, u.law.exp (objective u b e) ≤ objective u b e s ∧
      edges k (purchase k z) = (u.selected s).biUnion (masks r z k) := by
  obtain ⟨s,ν,hν,hs,_,h⟩ := derandomize_correct ha hw
  refine ⟨s,h,?_⟩
  have he (i : G) :
      0 < prob (derandomize z.1 z.2.1) z.1 (r i).val ↔ s (u.block i) = some i := by
    rw [← Rat.cast_pos (K:=ℝ),single_eq hν ha,hs]
    dsimp only
    split
    · rename_i h; simp [h.symm]
    · rename_i h; simp [Ne.symm h]
  ext f
  simp only [purchase,ha.cols,List.map_range_eq_ofFn,edges,mem_filter,mem_univ,true_and,
    List.getD_ofFn,List.any_eq_true,List.mem_range,mem_biUnion,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,hpos,hb⟩
    obtain ⟨i,hi⟩ := r.surjective ⟨j,hj⟩
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,(he i).mp (by rw [hi];exact hpos)⟩,?_⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [hi];exact hb⟩
  · rintro ⟨i,hi,hb⟩
    exact ⟨_,(r i).isLt,(he _).mpr (mem_filter.mp hi).2,(mem_filter.mp hb).2⟩

end ForestBCR.Poly.GroupTrial
end

