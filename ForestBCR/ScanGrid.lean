import ForestBCR.ScanVisit
import ForestBCR.ChartBatch

/-! # Computing the common grid of exact crossing coordinates -/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime RayIndex

def breaks (a : Request) (s : Slot) (t : PathKey) :=
  let v := ray a (ordered a s) t
  let l := rayAge a t.1.1 t.1.2
  0 :: v.2.1 :: l :: (1188/1000*l) :: v.2.2.1 :: v.2.2.2.map Prod.fst

def grid (a : Request) (s : Slot) := (tags a s).flatMap (breaks a s)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {t : I → PathKey}

theorem breaks_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => breaks (a z) (s z) (t z)) input costsEnc := by
  have v := ray_time ha (ordered_time ha hs) ht
  have l := rayAge_time ha ht.fst'.fst' ht.fst'.snd'
  have e := (map (fst encRat encUnary)).comp v.snd'.snd'.snd'
  exact (const 0).cons' (v.snd'.fst'.cons' (l.cons' ((rat_mul' (const (1188/1000)) l).cons'
    (v.snd'.snd'.fst'.cons' e))))

theorem grid_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) :
    ComputableInPolyTime (fun z => grid (a z) (s z)) input costsEnc := by
  let p := fst input pathKeyEnc
  exact flatMapWithInput (f:=fun z => breaks (a z) (s z)) (tags_time ha hs)
    (breaks_time (ha.comp p) (hs.comp p) (snd _ _))

end Time
end ForestBCR.Poly.Scan

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Pruning Pruning.Run Restoration Segments Chart RayIndex
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} (u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v)
local notation "A" => request G c p

def tagOf (t : T) := named G c p (u.row t) (u.loc t) (u.path t)

structure Logged : Prop where
  keys : ∀ b, b ∈ tags A s ↔ ∃ t, tagOf G c p u t = b
  inj : Function.Injective (tagOf G c p u)
  duration : ∀ t, (rayAge A (tagOf G c p u t).1.1 (tagOf G c p u t).1.2 : ℝ) = (v.v t).l
  mass : ∀ t, (RayIndex.mass A (tagOf G c p u t) : ℝ) = v.mass t
  read : ∀ t, ValidVisit H.G c p (ray A (ordered A s) (tagOf G c p u t)) (v.v t) (u.visit t)

variable {u G c p} (h : Logged G c p u)

theorem levels_eq (r : Log) : subsetR (r.map Prod.fst) = levels r := by
  ext i
  simp [subsetR,levels]

include h
omit [Fintype J] in
theorem Logged.breaks_eq (t : T) :
    subsetR (breaks A s (tagOf G c p u t)) = u.breaks t := by
  have hc : ∀ a l, subsetR (a::l) = insert (a:ℝ) (subsetR l) := by
    intro a l; simp [subsetR]
  have hv := h.read t
  have he : (1188:ℝ) / 1000 = Params.a := by norm_num [Params.a,Params.ε]
  simp only [breaks,hc,Rat.cast_zero,hv.initial,h.duration,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,
    he,hv.final,levels_eq,← hv.events.cuts]
  rfl

omit [Fintype J] in
theorem Logged.grid_eq : subsetR (grid A s) = u.grid := by
  ext x
  rw [Traffic.grid,mem_biUnion,mem_subsetR]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨b,hb,hb'⟩ := List.mem_flatMap.mp hy
    obtain ⟨t,rfl⟩ := (h.keys _).mp hb
    exact ⟨t,mem_univ _,h.breaks_eq t ▸ (mem_subsetR ..).mpr ⟨_,hb',rfl⟩⟩
  rintro ⟨t,_,ht⟩
  rw [← h.breaks_eq] at ht
  obtain ⟨y,hy,rfl⟩ := (mem_subsetR ..).mp ht
  exact ⟨y,List.mem_flatMap.mpr ⟨_,(h.keys _).mpr ⟨t,rfl⟩,hy⟩,rfl⟩

end ForestBCR.Poly.Scan
end
