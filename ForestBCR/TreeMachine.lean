import ForestBCR.PolyRayTime
import ForestBCR.ArcGrid

/-! # Exact binary prices and lengths in the growth tree -/
namespace ForestBCR.Poly.Chart
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Segments
open scoped Classical

def partRate (a : Request) (s : Mask) (u v : ℕ) :=
  rateAt ((a.1.1,List.replicate a.1.2.length 0),s) u v

def line (a : Request) (s : Mask) (u v : ℕ) : ℚ :=
  (if partRate a s u v then 1 else 0) + (if partRate a s v u then 1 else 0)

def sep (a : Request) (u v : ℕ) :=
  integralSum (clock a) fun s => line a s u v

def dist (a : Request) (M : ℚ) (u v : ℕ) :=
  if same a (full a) u v then score a.1.2 (spoke a u v) else M + sep a u v

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {u v : I → ℕ}
    {s : I → Mask} {M : I → ℚ}

theorem partRate_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input encUnary)
    (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => partRate (a z) (s z) (u z) (v z)) input encBool :=
  rateAt_time ((ha.fst'.fst'.prod (replicate (length_list' ha.fst'.snd') (const 0))).prod hs) hu hv

theorem sep_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => sep (a z) (u z) (v z)) input encRat := by
  let p := fst input maskEnc
  let q := snd input maskEnc
  have x := partRate_time (ha.comp p) q (hu.comp p) (hv.comp p)
  have y := partRate_time (ha.comp p) q (hv.comp p) (hu.comp p)
  exact integralSum_time (f := fun z s => line (a z) s (u z) (v z)) (clock_time.comp ha)
    (rat_add' (x.ite (const 1) (const 0)) (y.ite (const 1) (const 0)))

theorem dist_time (ha : ComputableInPolyTime a input requestEnc)
    (hM : ComputableInPolyTime M input encRat)
    (hu : ComputableInPolyTime u input encUnary) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => dist (a z) (M z) (u z) (v z)) input encRat :=
  (same_time ha (full_time ha) hu hv).ite
    (score_time.comp (ha.fst'.snd'.prod (spoke_time ha hu hv))) (rat_add' hM (sep_time ha hu hv))

end Time

section Correct
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}
  (hw : observe (clock (request G c p)) = phases L)

theorem partRate_correct (P : Finset (Fin m)) (u v : Fin n) :
    partRate (request G c p) (mask P) u.val v.val = true ↔
      G.part P u ∈ G.act P ∧ v ∉ G.part P u := by
  have h := rateAt_correct G (mask P) (fun _ => 0) u v
  rw [edges_mask,ordinary_active,List.ofFn_const] at h
  simpa only [partRate,request,config,List.length_ofFn] using h

theorem line_eq (P : Finset (Fin m)) (u v : Fin n) :
    (line (request G c p) (mask P) u.val v.val : ℝ) = G.cutDist P u v := by
  have ha : G.act P ⊆ G.parts P := filter_subset _ _
  have aux : G.cutDist P u v =
      (∑ U ∈ G.act P, if u ∈ U ∧ v ∉ U then (1:ℝ) else 0) +
      (∑ U ∈ G.act P, if v ∈ U ∧ u ∉ U then (1:ℝ) else 0) := by
    rw [← sum_add_distrib,cutDist]
    refine sum_congr rfl ?_
    intro U _
    by_cases h : u ∈ U <;> by_cases k : v ∈ U <;> simp [side,splits,h,k]
  rw [aux,rate_indicator G P _ ha, rate_indicator G P _ ha]
  simp only [line,Rat.cast_add,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  exact congrArg₂ (· + ·) (if_congr (partRate_correct G c p P _ _) rfl rfl)
    (if_congr (partRate_correct G c p P _ _) rfl rfl)

include hw in
theorem sep_eq (u v : Fin n) :
    (sep (request G c p) u.val v.val : ℝ) = G.phi L u v :=
  integralSum_correct hw fun _ _ => line_eq G c p _ u v

include hw in
theorem dist_eq (hc : ∀ i, 0 ≤ c i) (M : ℚ) (u v : Fin n) :
    (dist (request G c p) M u.val v.val : ℝ) = fee G (realWeights c) L M u v := by
  rw [dist,apply_ite Rat.cast]
  have hh := same_eq G c p (full (request G c p)) u v
  rw [full_eq] at hh
  by_cases h : G.part univ u = G.part univ v
  · rw [ite_eq_left (hh.mpr h)]
    change (score (List.ofFn c) _ : ℝ) = _
    rw [score_price]
    obtain ⟨S,hs,he⟩ := fee_real h (realWeights c) L M
    obtain ⟨hp,hl⟩ := spoke_correct G c p hc hs
    exact le_antisymm (hl.trans_eq he) (fee_le hp)
  have hn : ¬ (choices G u v).Nonempty := by
    rintro ⟨S,hs⟩
    simp only [choices,mem_filter] at hs
    exact h (same_grow hs.2 (subset_univ _))
  rw [ite_eq_right (mt hh.mp h),fee,dite_eq_right hn,Rat.cast_add,sep_eq G c p hw]

end Correct
end ForestBCR.Poly.Chart
