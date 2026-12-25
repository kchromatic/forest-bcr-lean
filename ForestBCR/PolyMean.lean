import ForestBCR.PolyLevels

/-! # Exact expectation identities for a finite center menu -/
namespace ForestBCR.Poly
open Selection Finset
open scoped Classical
noncomputable section

variable {d n : ℕ} {m : ProbMatrix} {l : Costs} {μ : Law (Fin d) (Option (Fin n))}
    {g : Fin n → ℝ} {t : ℚ}

structure Distribution (m : ProbMatrix) (μ : Law (Fin d) (Option (Fin n))) : Prop where
  len : m.length = d
  null : ∀ i : Fin d, ((weightRow m i.val).1 : ℝ) = μ.wt i none
  value : ∀ (i : Fin d) (j : Fin n),
    ((weightRow m i.val).2.getD j.val 0 : ℝ) = μ.wt i (some j)

structure Vector (l : Costs) (g : Fin n → ℝ) : Prop where
  len : l.length = n
  get : ∀ j : Fin n, (l.getD j.val 0 : ℝ) = g j

theorem Vector.image (h : Vector l g) {x : ℝ} :
    (∃ i, g i = x) ↔ ∃ r ∈ l, (r : ℝ) = x := by
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < l.length := by rw [h.len];exact i.isLt
    refine ⟨_,?_,h.get i⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hr
    let j : Fin n := ⟨i,h.len ▸ hi⟩
    exact ⟨j,by rw [← h.get j,List.getD_eq_getElem _ _ (show j.val < l.length from hi),he]⟩

theorem levels_image (h : Vector l g) (i : Fin d) :
    Attach.levels (fun _ : Fin d => g) =
      (positiveLevels l).toFinset.image (fun r : ℚ => (r : ℝ)) := by
  ext x
  simp only [Attach.levels,mem_filter,mem_image,mem_univ,true_and,List.mem_toFinset,
    positiveLevels,List.mem_dedup,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨_,j⟩,he⟩,hx⟩
    obtain ⟨r,hr,rfl⟩ := h.image.mp (show ∃ j, g j = x from ⟨j,he⟩)
    exact ⟨r,⟨hr,Rat.cast_pos.mp hx⟩,rfl⟩
  · rintro ⟨r,⟨hr,hp⟩,rfl⟩
    obtain ⟨j,hj⟩ := h.image.mpr (show ∃ q ∈ l, (q:ℝ) = r from ⟨r,hr,rfl⟩)
    exact ⟨⟨(i,j),hj⟩,Rat.cast_pos.mpr hp⟩

theorem width_image (l : Costs) (t : ℚ) :
    (layerWidth l t : ℝ) =
    Levels.width ((positiveLevels l).toFinset.image (fun r : ℚ => (r:ℝ))) (t:ℝ) := by
  let S := (positiveLevels l).toFinset.image (fun r : ℚ => (r:ℝ))
  have h (b : ℝ) :
      (((l.filter fun v => decide (v < t)).foldl max 0 : ℚ) : ℝ) ≤ b ↔
      Levels.highest (S.filter (· < (t:ℝ))) ≤ b := by
    rw [fold_max_le,Rat.cast_zero]
    constructor
    · rintro ⟨hn,hh⟩
      apply Levels.highest_le hn
      intro x hx
      obtain ⟨hx,ht⟩ := mem_filter.mp hx
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
      simp only [List.mem_toFinset,positiveLevels,List.mem_dedup,List.mem_filter] at hr
      exact hh _ (List.mem_filter.mpr ⟨hr.1,decide_eq_true (Rat.cast_lt.mp ht)⟩)
    · intro h
      have hb := (Levels.highest_nn _).trans h
      refine ⟨hb,?_⟩
      intro r hr
      obtain ⟨hr,ht⟩ := List.mem_filter.mp hr
      by_cases hp : 0 < r
      · refine le_trans (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨?_,?_⟩))) h
        · exact mem_image.mpr ⟨r,List.mem_toFinset.mpr (List.mem_dedup.mpr
            (List.mem_filter.mpr ⟨hr,decide_eq_true hp⟩)),rfl⟩
        · exact Rat.cast_lt.mpr (of_decide_eq_true ht)
      exact le_trans (Rat.cast_nonpos.mpr (not_lt.mp hp)) hb
  rw [layerWidth,Levels.width,Rat.cast_sub]
  exact congrArg ((t:ℝ) - ·) (le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

theorem chance_eq (hm : Distribution m μ) (hl : Vector l g) (i : Fin d) (ht : 0 < t) :
    (chance l (weightRow m i.val).2 t : ℝ) =
      Attach.pass (fun _ : Fin d => g) μ (t:ℝ) i := by
  have hp : (0:ℝ) < t := Rat.cast_pos.mpr ht
  simp only [chance,hl.len,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,
    Attach.pass,Fintype.sum_option,Attach.value,not_le.mpr hp,ite_false,zero_add]
  refine sum_congr rfl ?_
  intro j _
  simp only [decide_eq_true_eq,apply_ite Rat.cast,hm.value,Rat.cast_zero]
  refine if_congr ?_ rfl rfl
  rw [← Rat.cast_le (K:=ℝ),hl.get,le_max_iff,or_iff_left (not_le.mpr hp)]

theorem success_eq (hm : Distribution m μ) (hl : Vector l g) (i : Fin d) (ht : 0 < t) :
    (success m i.val l t : ℝ) =
      Attach.hitProb i (fun _ : Fin d => g) μ (t:ℝ) := by
  simp only [success,hm.len,List.map_range_eq_ofFn,List.prod_ofFn,Rat.cast_mul,
    Rat.cast_sub,Rat.cast_one,Rat.cast_prod,hm.null,Attach.hitProb,← filter_ne',prod_filter]
  congr 2
  refine prod_congr rfl ?_
  intro j _
  simp only [decide_eq_true_eq,Fin.val_inj,apply_ite Rat.cast,Rat.cast_one,Rat.cast_sub,
    chance_eq hm hl j ht]
  split <;> simp_all

theorem bestMean_eq (hm : Distribution m μ) (hl : Vector l g) (i : Fin d) :
    (bestMean m i.val l : ℝ) =
      μ.exp (Attach.best i (fun _ : Fin d => g)) := by
  have hn : (positiveLevels l).Nodup := List.nodup_dedup _
  rw [bestMean,← List.sum_toFinset _ hn,Rat.cast_sum,Attach.best_exp,levels_image hl i,
    sum_image (by intro a _ b _ he;exact Rat.cast_injective (α:=ℝ) he)]
  refine sum_congr rfl ?_
  intro r hr
  have hpos : 0 < r := of_decide_eq_true (List.mem_filter.mp
    (List.mem_dedup.mp (List.mem_toFinset.mp hr))).2
  rw [Rat.cast_mul,width_image,success_eq hm hl i hpos]

theorem dot_eq (hm : Distribution m μ) (hl : Vector l g) (i : Fin d) :
    (dot l (weightRow m i.val).2 : ℝ) = ∑ x, μ.wt i (some x) * g x := by
  simp only [dot,hl.len,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,
    Rat.cast_mul,hm.value,hl.get]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem mean_eq {b a : List Costs} {v u : Fin d → Fin n → ℝ}
    (hm : Distribution m μ)
    (hb : ∀ i : Fin d, Vector (b.getD i.val []) (v i))
    (ha : ∀ i : Fin d, Vector (a.getD i.val []) (u i)) :
    (mean m b a : ℝ) = μ.exp (Centers.score v id (fun i _ => u i)) := by
  rw [mean,hm.len,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum,Centers.expected,
    ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  rw [Rat.cast_add,dot_eq hm (hb i),bestMean_eq hm (ha i),Attach.best_exp]
  rfl

end
end ForestBCR.Poly
