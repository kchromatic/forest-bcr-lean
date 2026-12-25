import ForestBCR.PolyPairScore

/-! # The selected paired-center catalog and the highest realized offer -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section

variable {d : ℕ} {X : Type} {l : Catalog} {f : Fin d → X → Fin l.length} {s : Fin d → Option X}
    {w : ProbMatrix} {ν : Law (Fin d) (Option (Fin l.length))}

def Picked (w : ProbMatrix) (f : Fin d → X → Fin l.length) (s : Fin d → Option X) : Prop :=
  ∃ ν, Distribution w ν ∧
    ∀ i, ν.wt i = fun x => if x = translated f s i then 1 else 0

theorem marked_iff (hw : Distribution w ν) (j : Fin l.length) :
    marked w j.val = true ↔ ∃ i, 0 < ν.wt i (some j) := by
  simp only [marked,List.any_eq_true,decide_eq_true_eq]
  have he (i : Fin d) : 0 < (weightRow w i.val).2.getD j.val 0 ↔
      0 < ν.wt i (some j) := by rw [← Rat.cast_pos (K:=ℝ),hw.value]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hx
    let a : Fin d := ⟨i,hw.len ▸ hi⟩
    refine ⟨a,(he a).mp ?_⟩
    rw [weightRow,List.getD_eq_getElem _ _ (show a.val < w.length from hi),hi']
    exact h
  · rintro ⟨i,h⟩
    refine ⟨_,?_,(he i).mpr h⟩
    rw [weightRow,List.getD_eq_getElem _ _ (by rw [hw.len];exact i.isLt)]
    exact List.getElem_mem _

theorem Picked.active_iff (h : Picked w f s) (y : Node) :
    y ∈ active l w ↔ ∃ i x, s i = some x ∧ entry l (f i x) = y := by
  obtain ⟨ν,hν,hp⟩ := h
  have he (j : Fin l.length) : marked w j.val = true ↔
      ∃ i x, s i = some x ∧ f i x = j := by
    rw [marked_iff hν]
    refine exists_congr fun i => ?_
    cases hi : s i <;> simp [hp,translated,rowMap,hi,eq_comm]; split <;> simp_all
  constructor
  · intro hm
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hj
    obtain ⟨i,x,hi,hx⟩ := (he ⟨j,List.mem_range.mp h₁⟩).mp h₂
    exact ⟨i,x,hi,by rw [hx];rfl⟩
  · rintro ⟨i,x,hi,rfl⟩
    exact List.mem_map.mpr ⟨(f i x).val,List.mem_filter.mpr
      ⟨List.mem_range.mpr (f i x).isLt,(he _).mpr ⟨i,x,hi,rfl⟩⟩,rfl⟩

theorem Picked.null (h : Picked w f s) (i : Fin d) :
    0 < (weightRow w i.val).1 ↔ s i = none := by
  obtain ⟨ν,hν,hp⟩ := h
  rw [← Rat.cast_pos (K:=ℝ),hν.null,hp]
  cases hi : s i <;> simp [translated,rowMap,hi]

theorem Picked.best_eq [Fintype X] (h : Picked w f s) (a : Request) (u : Fin d × Bool)
    {g : Fin d → X → ℝ}
    (hg : ∀ i x, s i = some x → (gain a (stamp u) (entry l (f i x)) : ℝ) = g i x) :
    (best a (active l w) w (stamp u) : ℝ) = Attach.best u.1 g s := by
  unfold best Attach.best
  simp only [show (stamp u).1 = u.1.val from rfl,decide_eq_true_eq,h.null]
  split
  · let b := active l w
    let L := b.map (gain a (stamp u))
    let S := univ.image (fun i => Attach.value g i (s i))
    have hh := (fold_max_le L 0 ((L.foldl max 0 : ℚ) : ℝ)).mp le_rfl
    apply le_antisymm
    · refine (fold_max_le L 0 (Levels.highest S)).mpr ⟨by rw [Rat.cast_zero];exact Levels.highest_nn _,?_⟩
      intro r hr
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,x,hi,rfl⟩ := (h.active_iff y).mp hy
      rw [hg i x hi]
      have h₁ : Attach.value g i (s i) ∈ S := mem_image_of_mem _ (mem_univ i)
      have h₂ : Attach.value g i (s i) ≤ Levels.highest S := le_max' _ _ (mem_insert_of_mem h₁)
      rw [hi,Attach.value] at h₂
      exact (le_max_left ..).trans h₂
    · rw [Rat.cast_zero] at hh
      refine Levels.highest_le hh.1 ?_
      intro r hr
      obtain ⟨i,_,rfl⟩ := mem_image.mp hr
      cases hi : s i with
      | none => exact hh.1
      | some x =>
        rw [Attach.value,← hg i x hi]
        exact max_le (hh.2 _ (List.mem_map.mpr
          ⟨_,(h.active_iff _).mpr ⟨i,x,hi,rfl⟩,rfl⟩)) hh.1
  · exact Rat.cast_zero

theorem realized (a : Request) (b : Catalog) (w : ProbMatrix) (u : Tip)
    (h : 0 < best a b w u) :
    ∃ y ∈ b, connection a b w u = cord a u y ∧ gain a u y = best a b w u := by
  let v := best a b w u
  let z := b.filter fun y => decide (gain a u y = v)
  have he : v = (b.map (gain a u)).foldl max 0 := by
    unfold v best
    split
    · rfl
    · rename_i hn
      simp [best,hn] at h
  have hm := fold_max_mem (b.map (gain a u)) 0
  rw [← he] at hm
  obtain ⟨y,hy,hv⟩ := List.mem_map.mp (hm.resolve_left h.ne')
  have hy' : y ∈ z := List.mem_filter.mpr ⟨hy,decide_eq_true hv⟩
  have hz : z.getD 0 blank ∈ z := by
    cases he' : z with
    | nil => simp [he'] at hy'
    | cons => simp
  exact ⟨_,(List.mem_filter.mp hz).1,ite_eq_left (decide_eq_true h),
    of_decide_eq_true (List.mem_filter.mp hz).2⟩

end
end ForestBCR.Poly.Paired
