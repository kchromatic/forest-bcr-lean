import ForestBCR.Atlas
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime Pruning Network Finset
open scoped Classical

def above (a : Request) (b t : Mask) (v : ℕ) :=
  decide (merge a.1.2.length b t = t) && !decide (b = t) &&
    activated a.1.1 (List.replicate a.1.2.length 0) (flood a.1.1.1.1 a.1.1.1.2 b v)

def height (a : Request) (t : Mask) (v : ℕ) :=
  integralSum (clock a) fun b => if above a b t v then 1 else 0

def spanQ (a : Request) (t : Mask) :=
  integralSum (clock a) fun b => if decide (t = b) then 1 else 0

variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {t : I → Mask} {v : I → ℕ}

theorem height_time (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input maskEnc) (hv : ComputableInPolyTime v input encUnary) :
    ComputableInPolyTime (fun z => height (a z) (t z) (v z)) input encRat := by
  let p := fst input maskEnc
  let b := snd input maskEnc
  have x := ha.comp p
  have m := length_list' x.fst'.snd'
  have r := ht.comp p
  have q := (merge_time m b r).decide_eq' r
  have g := flood_time x.fst'.fst'.fst'.fst' x.fst'.fst'.fst'.snd' b (hv.comp p)
  have vs := activated_time.comp ((x.fst'.fst'.prod (replicate m (const 0))).prod g)
  have o := bool_and.comp ((bool_and.comp (q.prod (bool_not.comp (b.decide_eq' r)))).prod vs)
  exact integralSum_time (f:=fun z b => if above (a z) b (t z) (v z) then 1 else 0)
    (clock_time.comp ha) (o.ite (const 1) (const 0))

theorem spanQ_time (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input maskEnc) :
    ComputableInPolyTime (fun z => spanQ (a z) (t z)) input encRat := by
  exact integralSum_time (f:=fun z b => if decide (t z = b) then 1 else 0)
    (clock_time.comp ha) (((ht.comp (fst _ _)).decide_eq' (snd _ _)).ite (const 1) (const 0))
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  (hw : observe (clock (request G c p)) = phases L)
local notation "A" => request G c p


theorem mask_eq {S T : Finset (Fin m)} : mask S = mask T ↔ S = T :=
  ⟨fun h => by simpa using congrArg (edges m) h, congrArg _⟩

theorem above_eq (S T : Finset (Fin m)) (v : Fin n) :
    above A (mask S) (mask T) v.val = true ↔ S ⊂ T ∧ G.part S v ∈ G.act S := by
  have ht := activated_correct G (fun _ => 0) (flood n (links G) (mask S) v.val)
  rw [show edges n (flood n (links G) (mask S) v.val) = G.part (edges m (mask S)) v from reached_eq G (mask S) v,edges_mask,List.ofFn_const] at ht
  have he : G.part S v ∈ G.act S ↔ G.separates (G.part S v) ∨
      (7:ℝ) / 5 < G.load (realWeights fun _ => 0) (G.part S v) := by
    rw [← ordinary_active,growing,mem_filter,and_iff_right (G.mem_parts _ _)]
  have len : A.1.2.length = m := by simp [request,config]
  rw [above,len,merge_mask,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not,mask_eq,mask_eq,Finset.union_eq_right,he,← ht]
  rw [Finset.ssubset_iff_subset_ne]
  rfl

attribute [local instance 5000] Deletion.Spine.klassSpine
include hw in
theorem height_eq (T : Finset (Fin m)) (v : Fin n) :
    (height A (mask T) v.val : ℝ) = G.climb L T v := by
  apply integralSum_correct hw
  intro P _
  rw [apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  exact if_congr (above_eq G c p _ _ _) rfl rfl

attribute [local instance 5000] Deletion.Spine.klassSpine
include hw in
theorem spanQ_eq (T : Finset (Fin m)) :
    (spanQ A (mask T) : ℝ) = observed L T := by
  apply integralSum_correct hw
  intro P _
  rw [apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  exact if_congr (by rw [decide_eq_true_eq,mask_eq]) rfl rfl

