import ForestBCR.AtlasPlace
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime Pruning Network Finset
open scoped Classical

open Chart (subsetR mem_subsetR back back_time sep sep_time sep_eq)
open Pruning.Run.Sheet.Refine (cuts ticks)

def splitAt (a : Request) (b : Mask) (v r : ℕ) (z : ℚ) : Costs :=
  [z - height a b v, sep a r v - height a b r - z]

def preimages (a : Request) (l : Costs) (b : Mask) : Costs :=
  (List.range a.1.1.1.1).flatMap fun v =>
  (List.range a.1.1.1.1).flatMap fun r =>
  l.flatMap (splitAt a b v r)

def points (a : Request) (l : Costs) (b : Mask) :=
  (spanQ a b :: preimages a l b).filter fun z => decide (0 < z) && decide (z ≤ spanQ a b)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → Costs}
    {b : I → Mask} {v r : I → ℕ} {z : I → ℚ}

theorem splitAt_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hv : ComputableInPolyTime v input encUnary)
    (hr : ComputableInPolyTime r input encUnary) (hz : ComputableInPolyTime z input encRat) :
    ComputableInPolyTime (fun i => splitAt (a i) (b i) (v i) (r i) (z i)) input costsEnc :=
  (rat_sub' hz (height_time ha hb hv)).cons'
    ((rat_sub' (rat_sub' (sep_time ha hr hv) (height_time ha hb hr)) hz).cons' (const []))


theorem preimages_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input costsEnc) (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun i => preimages (a i) (l i) (b i)) input costsEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  let t := fst (encProd (encProd input encUnary) encUnary) encRat
  have u := splitAt_time (ha.comp t.fst'.fst') (hb.comp t.fst'.fst')
    t.fst'.snd' t.snd' (snd _ _)
  have f := flatMapWithInput (f:=fun i : (I × ℕ) × ℕ =>
    splitAt (a i.1.1) (b i.1.1) i.1.2 i.2) (hl.comp q.fst') u
  have vs := range.comp ha.fst'.fst'.fst'.fst'
  have h := flatMapWithInput (f:=fun i : I × ℕ => fun r =>
    (l i.1).flatMap (splitAt (a i.1) (b i.1) i.2 r)) (vs.comp p) f
  exact flatMapWithInput (f:=fun i v =>
    (List.range (a i).1.1.1.1).flatMap fun r => (l i).flatMap (splitAt (a i) (b i) v r)) vs h

theorem points_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input costsEnc) (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun i => points (a i) (l i) (b i)) input costsEnc := by
  have x := spanQ_time ha hb
  let y := snd input encRat
  have test := bool_and.comp ((rat_lt' (const 0) y).prod (rat_le' y (x.comp (fst _ _))))
  exact filterWith test id' (x.cons' (preimages_time ha hl hb))
end Time


variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    {L : List (Phase (Fin n) (Fin m))} (hw : observe (clock (request G c p)) = phases L)
local notation "A" => request G c p
include hw
attribute [local instance 5000] Deletion.Spine.klassSpine

theorem preimages_eq (P : Finset (Fin m)) (l : Costs) :
    subsetR (preimages A l (mask P)) = cuts G L (subsetR l) P := by
  ext x
  rw [mem_subsetR,preimages,show A.1.1.1.1 = n from rfl,cuts]
  simp only [List.mem_flatMap,List.mem_range,mem_biUnion,mem_univ,true_and,mem_union,mem_image]
  constructor
  · rintro ⟨z,⟨v,hv,r,hr,y,hy,h⟩,rfl⟩
    refine ⟨⟨v,hv⟩,⟨r,hr⟩,?_⟩
    have hm := (mem_subsetR l _).mpr ⟨y,hy,rfl⟩
    simp only [splitAt,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .inl ⟨_,hm,by rw [Rat.cast_sub,← height_eq G c p hw]⟩
    · exact .inr ⟨_,hm,by rw [Rat.cast_sub,Rat.cast_sub,← height_eq G c p hw,
        ← sep_eq G c p hw]⟩
  · rintro ⟨v,r,h|h⟩ <;> obtain ⟨z,hz,rfl⟩ := h <;>
      obtain ⟨y,hy,rfl⟩ := (mem_subsetR ..).mp hz
    · refine ⟨y - height A (mask P) v.val,⟨v,v.isLt,r,r.isLt,y,hy,by simp [splitAt]⟩,?_⟩
      rw [Rat.cast_sub,height_eq G c p hw]
    · refine ⟨sep A r.val v.val - height A (mask P) r.val - y,
        ⟨v,v.isLt,r,r.isLt,y,hy,by simp [splitAt]⟩,?_⟩
      rw [Rat.cast_sub,Rat.cast_sub,sep_eq G c p hw,height_eq G c p hw]


theorem points_eq (P : Finset (Fin m)) (l : Costs) :
    subsetR (points A l (mask P)) = Run.Sheet.Refine.ticks G L (subsetR l) P := by
  ext x
  rw [points,mem_subsetR,Run.Sheet.Refine.ticks,mem_filter,mem_insert,← spanQ_eq G c p hw,
    ← preimages_eq G c p hw,mem_subsetR]
  simp only [List.mem_filter,List.mem_cons,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨z,⟨h,h₁,h₂⟩,rfl⟩
    refine ⟨h.imp (congrArg _) (fun hz => ⟨_,hz,rfl⟩),Rat.cast_pos.mpr h₁,Rat.cast_le.mpr h₂⟩
  rintro ⟨rfl|⟨z,hz,rfl⟩,h₁,h₂⟩
  · exact ⟨_,⟨Or.inl rfl,Rat.cast_pos.mp h₁,le_rfl⟩,rfl⟩
  exact ⟨_,⟨Or.inr hz,Rat.cast_pos.mp h₁,Rat.cast_le.mp h₂⟩,rfl⟩

omit hw
open Selection.Levels

theorem back_real (l : Costs) (t : ℚ) :
    (back l t : ℝ) = highest ((subsetR l).filter (· < (t:ℝ))) := by
  have he (b : ℝ) : (back l t : ℝ) ≤ b ↔ highest ((subsetR l).filter (· < (t:ℝ))) ≤ b := by
    rw [Chart.back,fold_max_le,Rat.cast_zero]
    constructor
    · rintro ⟨hl,hu⟩
      apply highest_le hl
      intro v hv
      obtain ⟨hv,ht⟩ := mem_filter.mp hv
      obtain ⟨u,hu',rfl⟩ := (mem_subsetR ..).mp hv
      exact hu _ (List.mem_filter.mpr ⟨hu',decide_eq_true (Rat.cast_lt.mp ht)⟩)
    · intro he
      refine ⟨(highest_nn _).trans he,?_⟩
      intro u hu
      obtain ⟨hl,ht⟩ := List.mem_filter.mp hu
      have hm : (u:ℝ) ∈ (subsetR l).filter (· < (t:ℝ)) := mem_filter.mpr
        ⟨(mem_subsetR l _).mpr ⟨u,hl,rfl⟩,Rat.cast_lt.mpr (of_decide_eq_true ht)⟩
      exact le_trans (le_max' _ _ (mem_insert_of_mem hm)) he
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
