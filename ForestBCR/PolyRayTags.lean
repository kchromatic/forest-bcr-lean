import ForestBCR.PolyArcProof
import ForestBCR.PolyRayRegister

/-!
# Listing the positive-weight paths for the ray register

Enumeration uses one single-label flow per retained row-label pair.
The canonical mask uses exactly one bit per directed arc. Equal masks
from the same flow are coalesced and their weights are added, so the
machine list has one entry for each tag of the mathematical register.
-/
namespace ForestBCR.Poly.RayIndex
open Turing.MultiTapeTM ComputableInPolyTime Flow

abbrev PathKey := Key × Mask
abbrev pathKeyEnc := encProd keyEnc maskEnc
abbrev poolEnc := encList pathKeyEnc

def canonical (n : ℕ) (w : Mask) : Mask :=
  (List.range n).map fun i => w.getD i false

def pool (a : Request) (j : Key) :=
  (parcels a j.1 j.2).map fun v => (j,canonical (oriented a).length v.1)

def share (a : Request) (t : PathKey) (v : Parcel) :=
  if decide (canonical (oriented a).length v.1 = t.2) then v.2 else 0

def mass (a : Request) (t : PathKey) :=
  ((parcels a t.1.1 t.1.2).map (share a t)).sum

def tags (a : Request) (s : Slot) :=
  ((names a s).flatMap (pool a)).dedup.filter fun t => decide (0 < mass a t)

def travel (a : Request) (t : PathKey) :=
  ArcOrder.arcs a t.1.1 t.1.2 t.2

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    {j : I → Key} {t : I → PathKey} {v : I → Parcel} {n : I → ℕ} {w : I → Mask}

theorem canonical_time (hn : ComputableInPolyTime n input encUnary)
    (hw : ComputableInPolyTime w input maskEnc) :
    ComputableInPolyTime (fun z => canonical (n z) (w z)) input maskEnc :=
  listTabulate hn (listGetDWithInput (hw.comp (fst _ _)) (snd _ _) false)

theorem pool_time (ha : ComputableInPolyTime a input requestEnc)
    (hj : ComputableInPolyTime j input keyEnc) :
    ComputableInPolyTime (fun z => pool (a z) (j z)) input poolEnc := by
  let p := fst input parcelEnc
  let v := snd input parcelEnc
  have n := length_list' (oriented_time ha)
  have f := (hj.comp p).prod (canonical_time (n.comp p) v.fst')
  exact mapWithInput (f:=fun z (v : Parcel) => (j z,canonical (oriented (a z)).length v.1))
    (parcels_time ha hj.fst' hj.snd') f

theorem share_time (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc)
    (hv : ComputableInPolyTime v input parcelEnc) :
    ComputableInPolyTime (fun z => share (a z) (t z) (v z)) input encRat := by
  have k := canonical_time (length_list' (oriented_time ha)) hv.fst'
  exact (k.decide_eq' ht.snd').ite hv.snd' (const 0)

theorem mass_time (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => mass (a z) (t z)) input encRat := by
  let p := fst input parcelEnc
  have l := parcels_time ha ht.fst'.fst' ht.fst'.snd'
  exact rat_sum.comp (mapWithInput (f:=fun z => share (a z) (t z)) l
    (share_time (ha.comp p) (ht.comp p) (snd _ _)))

def keepNew (s : List PathKey) (x : PathKey) :=
  if s.any (fun y => decide (x = y)) then s else x :: s

theorem keepNew_correct (l : List PathKey) : l.reverse.foldl keepNew [] = l.dedup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp [keepNew,List.dedup_cons]

theorem dedup_time : ComputableInPolyTime (@List.dedup PathKey _) poolEnc poolEnc := by
  have h : ComputableInPolyTime (fun z : List PathKey × PathKey => keepNew z.1 z.2)
      (encProd poolEnc pathKeyEnc) poolEnc := by
    let x := snd poolEnc pathKeyEnc
    let y := fst poolEnc pathKeyEnc
    exact (anyWith ((fst pathKeyEnc pathKeyEnc).decide_eq' (snd _ _)) x y).ite y (x.cons' y)
  have he : (@List.dedup PathKey _) = fun l : List PathKey => l.reverse.foldl keepNew [] :=
    funext fun l => (keepNew_correct l).symm
  rw [he]
  have rev := listReverse pathKeyEnc
  refine foldlWith_of_bounded_growth (step := fun (_ : List PathKey) => keepNew)
    id' rev (const []) (h.comp (by
      let p := fst (encProd poolEnc poolEnc) pathKeyEnc
      exact p.snd'.prod (snd _ _))) (((PolyBounded.const 2).mul rev.polyBounded_length).add
      (PolyBounded.const 1)) ?_
  intro x state a ha
  have hl := length_le_encList_of_mem pathKeyEnc ha
  unfold keepNew
  split
  · omega
  · simp only [poolEnc,encList_cons,List.length_append,length_delimit]
    omega

theorem tags_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) :
    ComputableInPolyTime (fun z => tags (a z) (s z)) input poolEnc := by
  let p := fst input keyEnc
  have l := flatMapWithInput (f:=fun z => pool (a z)) (names_time ha hs)
    (pool_time (ha.comp p) (snd _ _))
  have ok := rat_lt' (const 0) (mass_time (ha.comp (fst input pathKeyEnc)) (snd _ _))
  exact filterWith ok id' (dedup_time.comp l)

theorem travel_time (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => travel (a z) (t z)) input (encList encUnary) :=
  ArcOrder.arcs_time ha ht.fst'.fst' ht.fst'.snd' ht.snd'

end Time
end ForestBCR.Poly.RayIndex
