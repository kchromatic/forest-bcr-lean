import ForestBCR.PolyMenu

/-! # Exact table semantics and the center masks selected by the machine -/
namespace ForestBCR.Poly
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section


variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) (l : List Mask) {L : List (Phase (Fin n) (Fin m))}

def bundle (m : ℕ) (l : List Mask) (x : Fin l.length) : Finset (Fin m) :=
  edges m (l.getD x.val [])

theorem map_vector (f : Mask → ℚ) (g : Fin l.length → ℝ)
    (h : ∀ x : Fin l.length, (f (l.getD x.val []) : ℝ) = g x) :
    Vector (l.map f) g := by
  refine ⟨List.length_map _,?_⟩
  intro j
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map];exact j.isLt),List.getElem_map]
  have h' := h j
  rw [List.getD_eq_getElem _ _ j.isLt] at h'
  exact h'

theorem tables_describe (hc : ∀ i, 0 ≤ c i) (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    Describes (tables (request G c p) l) (centerValue G (realWeights c) L (bundle m l))
      (fun i j => bid G (realWeights c) L i (bundle m l j)) := by
  let _ := priorityOrder (request G c p) d
  intro _
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  refine ⟨rfl,?_,?_⟩
  · intro i
    simp only [tables,len,List.map_range_eq_ofFn,List.getD_ofFn]
    refine map_vector l _ _ ?_
    intro x
    rw [netBid,Rat.cast_sub,bestBid_eq G c p _ _ hc hw,show (request G c p).1.2 = List.ofFn c
      from rfl,score_price]
    rfl
  · intro i
    simp only [tables,len,List.map_range_eq_ofFn,List.getD_ofFn]
    exact map_vector l _ _ (fun x => bestBid_eq G c p _ _ hc hw)

theorem centersMask_eq {w : ProbMatrix} {ν : Law (Fin d) (Option (Fin l.length))}
    (hw : Distribution w ν) {s : Fin d → Option (Fin l.length)}
    (hs : ∀ i, ν.wt i = fun x => if x = s i then 1 else 0) :
    edges m (centersMask (request G c p) l w) =
      univ.biUnion (fun i => paid (bundle m l) (s i)) := by
  have hm : (request G c p).1.2.length = m := by simp [request,config]
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have he (i : Fin d) (j : Fin l.length) :
      0 < (weightRow w i.val).2.getD j.val 0 ↔ s i = some j := by
    rw [← Rat.cast_pos (K:=ℝ),hw.value,hs]
    dsimp only
    split
    · rename_i h; simp [h.symm]
    · rename_i h; simp [Ne.symm h]
  ext e
  rw [centersMask,hm,hd,List.map_range_eq_ofFn]
  simp only [edges,mem_filter,mem_univ,true_and,List.getD_ofFn,List.any_eq_true,
    used,List.mem_range,mem_biUnion,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,hpos,hb⟩
    refine ⟨⟨i,hi⟩,?_⟩
    rw [(he ⟨i,hi⟩ ⟨j,hj⟩).mp hpos,paid]
    exact mem_filter.mpr ⟨mem_univ _,hb⟩
  · rintro ⟨i,hi⟩
    cases hx : s i with
    | none => simp [hx,paid] at hi
    | some j =>
      rw [hx,paid] at hi
      exact ⟨_,i.isLt,_,j.isLt,(he _ _).mpr hx,(mem_filter.mp hi).2⟩

theorem centers_choice (hc : ∀ i, 0 ≤ c i) (hw : observe (clock (request G c p)) = phases L)
    {w : ProbMatrix} {ν : Law (Fin d) (Option (Fin l.length))} (hd : Distribution w ν) :
    let _ := priorityOrder (request G c p) d
    let f := Centers.score (centerValue G (realWeights c) L (bundle m l)) id
      (linkValue G (realWeights c) L (bundle m l))
    ∃ s, (∀ i, 0 < ν.wt i (s i)) ∧ ν.exp f ≤ f s ∧
      edges m (chooseCenters (request G c p) l w) =
        univ.biUnion (fun i => paid (bundle m l) (s i)) := by
  let _ := priorityOrder (request G c p) d
  intro _ _
  obtain ⟨s,ρ,hρ,hs,hp,hle⟩ := derandomize_correct (tables_describe G c p l hc hw) hd
  exact ⟨s,hp,hle,centersMask_eq G c p l hρ hs⟩

end
end ForestBCR.Poly
