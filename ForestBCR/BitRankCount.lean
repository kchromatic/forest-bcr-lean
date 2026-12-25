import ForestBCR.PolyRayTags

/-! # Counting the components of a purchased graph that contain active vertices -/
namespace ForestBCR.Poly.BitRank
open Turing.MultiTapeTM ComputableInPolyTime Network Finset RayIndex

def awake (a : Request) (s : Mask) (i : ℕ) :=
  activated a.1.1 (project a.1.2.length a.2.1) (flood a.1.1.1.1 a.1.1.1.2 s i)

def reprOf (a : Request) (b : Mask) (i : ℕ) : PathKey :=
  ((0,0,false),merge a.1.1.1.1 (flood a.1.1.1.1 a.1.1.1.2 b i) [])

def ids (a : Request) (s b : Mask) :=
  (((List.range a.1.1.1.1).filter (awake a s)).map (reprOf a b)).dedup

def count (a : Request) (s b : Mask) : ℚ := (List.replicate (ids a s b).length (1:ℚ)).sum

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s b : I → Mask}
    {i : I → ℕ}
theorem awake_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => awake (a z) (s z) (i z)) input encBool := by
  have x := project_time.comp ((length_list' ha.fst'.snd').prod ha.snd'.fst')
  have f := flood_time ha.fst'.fst'.fst'.fst' ha.fst'.fst'.fst'.snd' hs hi
  have hf := activated_time.comp ((ha.fst'.fst'.prod x).prod f)
  exact hf

theorem reprOf_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => reprOf (a z) (b z) (i z)) input pathKeyEnc := by
  have n := ha.fst'.fst'.fst'.fst'
  have f := flood_time n ha.fst'.fst'.fst'.snd' hb hi
  exact (const (0,0,false)).prod (merge_time n f (const []))

theorem count_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun z => count (a z) (s z) (b z)) input encRat := by
  let p := fst input encUnary
  have l := filterWith (awake_time (ha.comp p) (hs.comp p) (snd _ _)) id'
    (range.comp ha.fst'.fst'.fst'.fst')
  have r := mapWithInput (f:=fun z => reprOf (a z) (b z)) l
    (reprOf_time (ha.comp p) (hb.comp p) (snd _ _))
  exact rat_sum.comp (replicate (length_list' (RayIndex.dedup_time.comp r)) (const 1))

end Time

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
local notation "A" => request G c p

def mark (U : Finset (Fin n)) : PathKey := ((0,0,false),mask U)

theorem inject : Function.Injective (mark (n:=n)) := by
  intro U V h
  have he : mask U = mask V := congrArg Prod.snd h
  simpa only [edges_mask] using congrArg (edges n) he

theorem awake_eq (s : Mask) (i : Fin n) :
    awake A s i.val = true ↔ G.part (edges m s) i ∈ G.growing p.real.total (edges m s) := by
  have hn : A.1.2.length = m := List.length_ofFn
  have he : edges n (flood n (links G) s i.val) = G.part (edges m s) i := reached_eq G s i
  have ha := activated_correct G p.total (flood n (links G) s i.val)
  rw [he,total_eq] at ha
  rw [awake,hn,show A.2.1 = p.rows from rfl, project_eq,growing,mem_filter,and_iff_right (G.mem_parts _ _)]
  exact ha

theorem reprOf_eq (b : Mask) (i : Fin n) :
    reprOf A b i.val = mark (G.part (edges m b) i) := by
  have he : edges n (flood n (links G) b i.val) = G.part (edges m b) i := reached_eq G b i
  rw [reprOf,normalize,← he]
  rfl


noncomputable local instance (priority := 5000) klassRank {i : ℕ} : DecidableEq (Fin i) :=
  fun a b => Classical.propDecidable (a = b)
local notation "active" => G.growing p.real.total

theorem ids_eq (s b : Mask) :
    (ids A s b).toFinset = (G.blocks (edges m b) (active (edges m s))).image mark := by
  ext j
  rw [ids,List.mem_toFinset,List.mem_dedup,List.mem_map,Network.blocks,Finset.image_image,mem_image]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨hi,h⟩ := List.mem_filter.mp hi
    let x : Fin n := ⟨i,List.mem_range.mp hi⟩
    have hu := (awake_eq G c p s x).mp h
    exact ⟨x,mem_biUnion.mpr ⟨_,hu,G.self_part _ _⟩,(reprOf_eq G c p b x).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨U,hu,hx⟩ := mem_biUnion.mp hx
  have he := (mem_part_iff_eq (mem_filter.mp hu).1 x).mp hx
  exact ⟨x.val,List.mem_filter.mpr ⟨List.mem_range.mpr x.isLt,
    (awake_eq G c p s x).mpr (he.symm ▸ hu)⟩,reprOf_eq G c p b x⟩

theorem count_eq (s b : Mask) :
    (count A s b:ℝ) = (G.blocks (edges m b) (active (edges m s))).card := by
  have hh : (ids A s b).Nodup := List.nodup_dedup _
  rw [count,List.sum_replicate,nsmul_eq_mul,mul_one,Rat.cast_natCast,
    ← List.toFinset_card_of_nodup hh,ids_eq,card_image_of_injective _ inject]

end Correct
end ForestBCR.Poly.BitRank
