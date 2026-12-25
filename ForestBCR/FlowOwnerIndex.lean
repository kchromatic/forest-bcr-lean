import ForestBCR.FlowSupplement
import ForestBCR.PolyRayMass
import ForestBCR.PortPair

/-!
# Enumerating paired owners

A key records a row, demand, source list, and two directed masks. Source
zero is the original list. The others are the large-record classes, offset
by one. Coalesce occurrences on each side before taking the product
and discard keys of zero mass.
-/
namespace ForestBCR.Poly.OwnerIndex
open Flow Turing.MultiTapeTM ComputableInPolyTime Params
open RayIndex (canonical canonical_time)

abbrev Key := ℕ × ℕ × ℕ × Mask × Mask
abbrev keyEnc := encProd encUnary (encProd encUnary (encProd encUnary (encProd maskEnc maskEnc)))
abbrev listEnc := encList keyEnc

def item (a : Request) (rev : Bool) (z r k : ℕ) :=
  if decide (z = 0) then entry a rev r k else Supplement.entry a rev (z-1) r k

def coin (a : Request) (z r : ℕ) :=
  if decide (z = 0) then unit a r else Supplement.unit a (z-1) r

def quota (a : Request) (z r i : ℕ) :=
  if decide (z = 0) then service a i r - min (service a i r) (previous a i r)
  else Supplement.amount a (z-1) r i

def payment (a : Request) (z r i : ℕ) (s : Mask) (v : Flow.Record) :=
  if decide (v.1.1 = i) && decide (canonical (oriented a).length v.1.2 = s)
  then (v.2:ℚ) / coin a z r else 0

def side (a : Request) (rev : Bool) (z r i : ℕ) (s : Mask) :=
  ((List.range (Flow.width a)).map fun k => payment a z r i s (item a rev z r k)).sum

def weight (a : Request) (x : Key) :=
  let r := x.1
  let i := x.2.1
  let z := x.2.2.1
  side a false z r i x.2.2.2.1 * side a true z r i x.2.2.2.2 / quota a z r i

def candidates (a : Request) (rev : Bool) (z r : ℕ) :=
  (List.range (Flow.width a)).map fun k => canonical (oriented a).length (item a rev z r k).1.2

def cross (a : Request) (z r i : ℕ) :=
  (candidates a false z r).flatMap fun P =>
    (candidates a true z r).map fun Q => (r,i,z,P,Q)

def pool (a : Request) :=
  (List.range a.1.1.1.1).flatMap fun r =>
    (List.range a.1.1.2.length).flatMap fun i =>
      (List.range (g+1)).flatMap fun z => cross a z r i

def tags (a : Request) := (pool a).dedup.filter fun x => decide (0 < weight a x)

section Time
variable {X : Type} {input : X ↪ List Bool} {a : X → Request} {z r i k : X → ℕ}
    {s : X → Mask} {v : X → Flow.Record} {x : X → Key}

theorem item_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hk : ComputableInPolyTime k input encUnary) :
    ComputableInPolyTime (fun j => item (a j) rev (z j) (r j) (k j)) input recordEnc :=
  (hz.decide_eq' (const 0)).ite (entry_time ha rev hr hk)
    (Supplement.entry_time ha rev (unary_sub' hz (const 1)) hr hk)

theorem coin_time (ha : ComputableInPolyTime a input requestEnc)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun j => coin (a j) (z j) (r j)) input encNat :=
  (hz.decide_eq' (const 0)).ite (unit_time ha hr)
    (Supplement.unit_time ha (unary_sub' hz (const 1)) hr)

theorem quota_time (ha : ComputableInPolyTime a input requestEnc)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun j => quota (a j) (z j) (r j) (i j)) input encRat := by
  have b := service_time ha hi hr
  have w := rat_min.comp (b.prod (previous_time ha hi hr))
  exact (hz.decide_eq' (const 0)).ite (rat_sub' b w)
    (Supplement.amount_time ha (unary_sub' hz (const 1)) hr hi)

theorem payment_time (ha : ComputableInPolyTime a input requestEnc)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hs : ComputableInPolyTime s input maskEnc)
    (hv : ComputableInPolyTime v input recordEnc) :
    ComputableInPolyTime (fun j => payment (a j) (z j) (r j) (i j) (s j) (v j)) input encRat := by
  have b := canonical_time (length_list' (oriented_time ha)) hv.fst'.snd'
  have test := bool_and.comp ((hv.fst'.fst'.decide_eq' hi).prod (b.decide_eq' hs))
  exact test.ite (rat_div' (rat_natCast.comp hv.snd')
    (rat_natCast.comp (coin_time ha hz hr))) (const 0)

theorem width_time (ha : ComputableInPolyTime a input requestEnc) :
    ComputableInPolyTime (fun j => Flow.width (a j)) input encUnary :=
  unary_add' (length_list' (oriented_time ha)) (length_list' ha.fst'.fst'.snd')

theorem side_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hi : ComputableInPolyTime i input encUnary) (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun j => side (a j) rev (z j) (r j) (i j) (s j)) input encRat := by
  let p := fst input encUnary
  have u := item_time (ha.comp p) rev (hz.comp p) (hr.comp p) (snd _ _)
  have f := payment_time (ha.comp p) (hz.comp p) (hr.comp p) (hi.comp p) (hs.comp p) u
  exact rat_sum.comp (listTabulate (width_time ha) f)

theorem weight_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input keyEnc) :
    ComputableInPolyTime (fun j => weight (a j) (x j)) input encRat := by
  have z := hx.snd'.snd'.fst'
  have i := hx.snd'.fst'
  have b := side_time ha false z hx.fst' i hx.snd'.snd'.snd'.fst'
  have c := side_time ha true z hx.fst' i hx.snd'.snd'.snd'.snd'
  exact rat_div' (rat_mul' b c) (quota_time ha z hx.fst' i)

theorem candidates_time (ha : ComputableInPolyTime a input requestEnc) (rev : Bool)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun j => candidates (a j) rev (z j) (r j)) input (encList maskEnc) := by
  let p := fst input encUnary
  have u := item_time (ha.comp p) rev (hz.comp p) (hr.comp p) (snd _ _)
  exact listTabulate (width_time ha) (canonical_time (length_list' (oriented_time (ha.comp p)))
    u.fst'.snd')

theorem cross_time (ha : ComputableInPolyTime a input requestEnc)
    (hz : ComputableInPolyTime z input encUnary) (hr : ComputableInPolyTime r input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun j => cross (a j) (z j) (r j) (i j)) input listEnc := by
  let p := fst input maskEnc
  let q := fst (encProd input maskEnc) maskEnc
  have f := (hr.comp q.fst').prod ((hi.comp q.fst').prod
    ((hz.comp q.fst').prod (q.snd'.prod (snd _ _))))
  have y := mapWithInput
    (f:=fun (j : X × Mask) Q => (r j.1,i j.1,z j.1,j.2,Q))
    ((candidates_time ha true hz hr).comp p) f
  exact flatMapWithInput (f:=fun j P => (candidates (a j) true (z j) (r j)).map
    fun Q => (r j,i j,z j,P,Q)) (candidates_time ha false hz hr) y

theorem pool_time : ComputableInPolyTime pool requestEnc listEnc := by
  let a := id' (encIn:=requestEnc)
  let p := fst requestEnc encUnary
  let u := fst (encProd (encProd requestEnc encUnary) encUnary) encUnary
  have f := cross_time u.fst'.fst' (snd _ _) u.fst'.snd' u.snd'
  have k := flatMapWithInput
    (f:=fun (j : (Request × ℕ) × ℕ) z => cross j.1.1 z j.1.2 j.2)
    (range.comp (const (g+1) (encIn:=encProd (encProd requestEnc encUnary) encUnary))) f
  have m := flatMapWithInput (f:=fun (j : Request × ℕ) i =>
    (List.range (g+1)).flatMap fun z => cross j.1 z j.2 i)
    (range.comp (length_list' p.fst'.fst'.snd')) k
  exact flatMapWithInput (f:=fun (j : Request) r => (List.range j.1.1.2.length).flatMap fun i =>
    (List.range (g+1)).flatMap fun z => cross j z r i)
    (range.comp a.fst'.fst'.fst'.fst') m

end Time

section Generic
variable {A : Type} [DecidableEq A] (enc : A ↪ List Bool)

private def keep (s : List A) (x : A) :=
  if s.any (fun y => decide (x = y)) then s else x :: s

private theorem keep_correct (l : List A) : l.reverse.foldl keep [] = l.dedup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons,List.foldl_append,ih]
    simp [keep,List.dedup_cons]

theorem dedup_time : ComputableInPolyTime (@List.dedup A _) (encList enc) (encList enc) := by
  have h : ComputableInPolyTime (fun z : List A × A => keep z.1 z.2)
      (encProd (encList enc) enc) (encList enc) := by
    let x := snd (encList enc) enc
    let y := fst (encList enc) enc
    exact (anyWith ((fst enc enc).decide_eq' (snd _ _)) x y).ite y (x.cons' y)
  have he : (@List.dedup A _) = fun l : List A => l.reverse.foldl keep [] :=
    funext fun l => (keep_correct l).symm
  rw [he]
  have rev := listReverse enc
  refine foldlWith_of_bounded_growth (step := fun (_ : List A) => keep)
    id' rev (const []) (h.comp (by
      let p := fst (encProd (encList enc) (encList enc)) enc
      exact p.snd'.prod (snd _ _))) (((PolyBounded.const 2).mul rev.polyBounded_length).add
      (PolyBounded.const 1)) ?_
  intro x state a ha
  have hl := length_le_encList_of_mem enc ha
  unfold keep
  split
  · omega
  · simp only [encList_cons,List.length_append,length_delimit]
    omega
end Generic

theorem tags_time : ComputableInPolyTime tags requestEnc listEnc := by
  have b := rat_lt' (const 0) (weight_time (fst requestEnc keyEnc) (snd _ _))
  exact filterWith b id' ((dedup_time keyEnc).comp pool_time)

theorem tags_nodup (a : Request) : (tags a).Nodup := (List.nodup_dedup _).filter _

end ForestBCR.Poly.OwnerIndex
