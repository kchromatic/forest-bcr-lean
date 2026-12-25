import ForestBCR.PolyPriority

/-! # Exact binary computation of owner masses, loads and variation distances -/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

def service (a : Request) (i r : ℕ) := (a.2.2.getD i []).getD r 0
def previous (a : Request) (i r : ℕ) :=
  ((List.range a.1.1.2.length).map fun j =>
    if earlier a j i then service a j r else 0).foldl max 0

def mass (a : Request) (i : ℕ) :=
  ((List.range a.1.1.1.1).map fun r =>
    service a i r - min (service a i r) (previous a i r)).sum

def variation (a : Request) (i j : ℕ) :=
  ((List.range a.1.1.1.1).map fun r => max (service a i r - service a j r) 0).sum

def armLoad (a : Request) (s : Mask) (v : ℕ) :=
  let z := a.1.1
  let A := flood z.1.1 z.1.2 s v
  score (project a.1.2.length a.2.1) (boundaryMask A z.1.2)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {i j r : I → ℕ}

theorem service_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => service (a z) (i z) (r z)) input encRat :=
  listGetDWithInput (listGetDWithInput ha.snd'.snd' hi []) hr 0

theorem previous_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => previous (a z) (i z) (r z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have b := earlier_time (ha.comp p) j (hi.comp p)
  have f := service_time (ha.comp p) j (hr.comp p)
  have vec := listTabulate (g := fun z l => if earlier (a z) l (i z) then service (a z) l (r z) else 0)
    (length_list' ha.fst'.fst'.snd') (b.ite f (const 0))
  exact rat_listMaxD.comp ((const 0).prod vec)

theorem mass_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => mass (a z) (i z)) input encRat := by
  let p := fst input encUnary
  let j := snd input encUnary
  have v := service_time (ha.comp p) (hi.comp p) j
  have w := previous_time (ha.comp p) (hi.comp p) j
  exact rat_sum.comp (listTabulate ha.fst'.fst'.fst'.fst' (rat_sub' v (rat_min.comp (v.prod w))))

theorem variation_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => variation (a z) (i z) (j z)) input encRat := by
  let p := fst input encUnary
  let r := snd input encUnary
  have v := service_time (ha.comp p) (hi.comp p) r
  have w := service_time (ha.comp p) (hj.comp p) r
  exact rat_sum.comp (listTabulate ha.fst'.fst'.fst'.fst' (rat_max.comp ((rat_sub' v w).prod (const 0))))

theorem armLoad_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => armLoad (a z) (s z) (i z)) input encRat := by
  have L := ha.fst'.fst'.fst'.snd'
  have A := flood_time ha.fst'.fst'.fst'.fst' L hs hi
  have proj := project_time.comp ((length_list' ha.fst'.snd').prod ha.snd'.fst')
  have v := mapWithInput (f := fun z e => boundary (flood (a z).1.1.1.1 (a z).1.1.1.2 (s z) (i z)) e)
    L (boundary_time.comp ((A.comp (fst _ _)).prod (snd _ _)))
  exact score_time.comp (proj.prod v)

end Time

theorem fold_max_le (l : List ℚ) (q : ℚ) (b : ℝ) :
    ((l.foldl max q : ℚ) : ℝ) ≤ b ↔ (q : ℝ) ≤ b ∧ ∀ x ∈ l, (x : ℝ) ≤ b := by
  induction l generalizing q with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    simp [Rat.cast_max,and_assoc]

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n)

theorem service_eq (i : Fin d) (r : Fin n) :
    service (request G c p) i.val r.val = p.share i r := by
  simp only [service,request,List.getD_ofFn]

theorem previous_eq (i : Fin d) (r : Fin n) :
    let _ := priorityOrder (request G c p) d
    (previous (request G c p) i.val r.val : ℝ) = before (share p.real r) i := by
  let a := request G c p
  let _ := priorityOrder a d
  let S := univ.filter (fun j => @LT.lt _ (priorityOrder a d).toLT j i)
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have h (b : ℝ) : (previous a i.val r.val : ℝ) ≤ b ↔ peak (share p.real r) S ≤ b := by
    unfold previous a
    rw [len,List.map_range_eq_ofFn,fold_max_le,Rat.cast_zero]
    constructor
    · rintro ⟨hb,hf⟩
      rcases peak_mem (share p.real r) S with he|⟨j,hj,he⟩
      · exact he.symm ▸ hb
      rw [← he]
      have htest := (earlier_eq a i j).mpr (mem_filter.mp hj).2
      have hh := hf _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
      simp only [a] at htest
      rw [ite_eq_left htest,service_eq] at hh
      exact hh
    · intro hb
      have hp := (peak_nonneg (share p.real r) S).trans hb
      refine ⟨hp,?_⟩
      rintro q hq
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
      rw [service_eq]
      split
      · rename_i htest
        exact (le_peak (p := share p.real r)
          (show j ∈ S from mem_filter.mpr ⟨mem_univ _,(earlier_eq a i j).mp htest⟩)).trans hb
      · simpa using hp
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem mass_eq (i : Fin d) :
    let _ := priorityOrder (request G c p) d
    (mass (request G c p) i.val : ℝ) = theta p.real i := by
  let _ := priorityOrder (request G c p) d
  have hn : (request G c p).1.1.1.1 = n := rfl
  rw [mass,hn,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum]
  unfold theta
  apply sum_congr rfl
  intro r _
  rw [service_eq,Rat.cast_sub,Rat.cast_min,previous_eq]
  rfl

theorem variation_eq (i j : Fin d) :
    (variation (request G c p) i.val j.val : ℝ) =
      ∑ r : Fin n, max (p.real.p i r - p.real.p j r) 0 := by
  have hn : (request G c p).1.1.1.1 = n := rfl
  rw [variation,hn,List.map_range_eq_ofFn,List.sum_ofFn,Rat.cast_sum]
  apply sum_congr rfl
  intro r _
  rw [service_eq,service_eq,Rat.cast_max,Rat.cast_sub,Rat.cast_zero]
  rfl

theorem armLoad_eq (s : Mask) (v : Fin n) :
    (armLoad (request G c p) s v.val : ℝ) =
      G.load p.real.total (G.part (edges m s) v) := by
  change (score (project (List.ofFn c).length p.rows)
    (boundaryMask (flood n (links G) s v.val) (links G)) : ℝ) = _
  rw [List.length_ofFn,project_eq,load_correct,total_eq]
  exact congrArg (G.load p.real.total) (reached_eq G s v)

end Correct
end ForestBCR.Poly
