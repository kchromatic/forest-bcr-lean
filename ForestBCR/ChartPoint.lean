import ForestBCR.TreeMachine
import ForestBCR.ScanProfile

/-! # Pointwise evaluation of the two scans on the rational input -/
namespace ForestBCR.Poly.Chart
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Segments Pruning
open Deletion (labels labels_time)
open scoped Classical

def ceiling (a : Request) (r : ℕ) : ℚ :=
  1 + 2 * ((labels a.1.1.2.length).map (rayAge a r)).foldl max 0

def level (a : Request) (x y v : ℕ) (s : ℚ) : ℚ :=
  max (sep a v x - s * sep a x y) (sep a v y - (1-s) * sep a x y)

def point (a : Request) (x y r v : ℕ) (s : ℚ) : Scan.Point :=
  let u := level a x y v s
  let t := (sep a r v + u - level a x y r s) / 2
  (t,u-t,(1-s) * dist a (ceiling a r) v x + s * dist a (ceiling a r) v y)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {x y r v : I → ℕ} {s : I → ℚ}

theorem ceiling_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => ceiling (a z) (r z)) input encRat := by
  let p := fst input tipEnc
  have v := mapWithInput (f:=fun z => rayAge (a z) (r z))
    (labels_time.comp (length_list' ha.fst'.fst'.snd'))
    (rayAge_time (ha.comp p) (hr.comp p) (snd _ _))
  exact rat_add' (const 1) (rat_mul' (const 2) (rat_listMaxD.comp ((const 0).prod v)))

theorem level_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hv : ComputableInPolyTime v input encUnary) (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun z => level (a z) (x z) (y z) (v z) (s z)) input encRat := by
  have d := sep_time ha hx hy
  exact rat_max.comp ((rat_sub' (sep_time ha hv hx) (rat_mul' hs d)).prod
    (rat_sub' (sep_time ha hv hy) (rat_mul' (rat_sub' (const 1) hs) d)))

theorem point_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary)
    (hr : ComputableInPolyTime r input encUnary)
    (hv : ComputableInPolyTime v input encUnary) (hs : ComputableInPolyTime s input encRat) :
    ComputableInPolyTime (fun z => point (a z) (x z) (y z) (r z) (v z) (s z)) input Scan.pointEnc := by
  have u := level_time ha hx hy hv hs
  have t := rat_div' (rat_sub' (rat_add' (sep_time ha hr hv) u) (level_time ha hx hy hr hs)) (const 2)
  have w := ceiling_time ha hr
  have q := rat_add' (rat_mul' (rat_sub' (const 1) hs) (dist_time ha w hv hx))
    (rat_mul' hs (dist_time ha w hv hy))
  exact t.prod ((rat_sub' u t).prod q)
end Time

section Correct
open Subdivision
attribute [local instance 5000] LinearOrder.toDecidableEq
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}
  (hw : observe (clock (request G c p)) = phases L)

include hw in
theorem level_eq (x y v : Fin n) (s : ℚ) :
    (level (request G c p) x.val y.val v.val s : ℝ) = altitude G L x y v s := by
  simp only [level,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,sep_eq G c p hw,altitude]

variable {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)

include hw hg hx hr in
theorem ceiling_eq (r : Fin n) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (ceiling (request G c p) r.val : ℝ) = Run.Previous.cap H k L r := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  let a := request G c p
  let b := ((labels d).map (rayAge a r.val)).foldl max 0
  have h (z : ℝ) : (b : ℝ) ≤ z ↔ peak (H.rayTime k L r) univ ≤ z := by
    unfold b
    rw [fold_max_le,Rat.cast_zero]
    constructor
    · rintro ⟨hl,hu⟩
      rcases peak_mem (H.rayTime k L r) univ with he|⟨u,_,he⟩
      · rwa [he]
      rw [← he,← rayAge_eq G c p hg hx hr hw r u hs hk]
      exact hu _ (List.mem_map.mpr ⟨_,(Deletion.mem_labels _).mpr ⟨u,rfl⟩,rfl⟩)
    · intro hz
      refine ⟨(peak_nonneg ..).trans hz,?_⟩
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      obtain ⟨v,rfl⟩ := (Deletion.mem_labels _).mp hu
      unfold a
      rw [rayAge_eq G c p hg hx hr hw r v hs hk]
      exact (le_peak (mem_univ _)).trans hz
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [ceiling,len,Run.Previous.cap,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat]
  exact congrArg (fun z => 1 + 2 * z) (le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

include hw hg hx hr in
theorem point_eq (hc : ∀ i, 0 ≤ c i) (x y r v : Fin n) (s : ℚ) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
    let z := point (request G c p) x.val y.val r.val v.val s
    (z.1 : ℝ) = progress G L x y r v s ∧
    (z.2.1 : ℝ) = off G L x y r v s ∧
    (z.2.2 : ℝ) = travel G (realWeights c) L (Run.Previous.cap H k L r) x y v s := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  simp only [point,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_ofNat,
    level_eq G c p hw,sep_eq G c p hw,dist_eq G c p hw hc,ceiling_eq G c p hw hg hx hr r hs hk,
    off,progress,travel,mix,and_self]

end Correct
end ForestBCR.Poly.Chart
