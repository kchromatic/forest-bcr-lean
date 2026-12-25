import ForestBCR.RayMachine

/-!
# Computing a physical group's credit and collision charges

An item specifies a root index, a block number, a pair of label masks,
an edge mask and a rational mass. The first d blocks encode the owners.
Every group with no owner has its own block, numbered from d onwards.
The machine computes all score coefficients from the original history
and these five fields. No durations or collision estimates are supplied.
-/
namespace ForestBCR.Poly.RayChoice
open Turing.MultiTapeTM ComputableInPolyTime
open Deletion (labels labels_time flagged flagged_time)

abbrev Item := ((ℕ × ℕ) × Slot) × Mask × ℚ
abbrev itemEnc := encProd (encProd linkEnc slotEnc) (encProd maskEnc encRat)
abbrev Family := List Item
abbrev familyEnc := encList itemEnc
def item (l : Family) (i : ℕ) := l.getD i (((0,0),([],[])),[],0)

def ray (a : Request) (b : Mask) (x : Item) (u : Tip) : ℚ :=
  let r := x.1.1.1
  if (flagged x.1.2 u && primary a b u) &&
      (!(same a b (address a u) r) && decide (service a u.1 r ≤ 7/5 * previous a u.1 r))
  then 1 else 0

def own (a : Request) (b : Mask) (x : Item) (u : Tip) : ℚ :=
  if decide (x.1.1.2 = u.1) && primary a b u then 1 else 0

def total (a : Request) (f : Tip → ℚ) : ℚ :=
  ((labels a.1.1.2.length).map f).sum

def earned (a : Request) (x : Item) (b : Mask) : ℚ :=
  max (2 * (total a (fun u => ray a b x u + own a b x u) - 1)) 0 -
    2 * total a (fun u => ray a b x u * own a b x u)

def charge (a : Request) (x y : Item) (b : Mask) : ℚ :=
  total a (fun u => ray a b x u * (ray a b y u + 2 * own a b y u))

def net (a : Request) (x : Item) : ℚ :=
  integralSum (clock a) (earned a x) - score a.1.2 x.2.1

def collision (a : Request) (x y : Item) : ℚ :=
  integralSum (clock a) (charge a x y)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → Family} {b : I → Mask}
    {x y : I → Item} {u : I → Tip} {i : I → ℕ}

theorem item_time (hl : ComputableInPolyTime l input familyEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun z => item (l z) (i z)) input itemEnc :=
  listGetDWithInput hl hi (((0,0),([],[])),[],0)

theorem ray_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hx : ComputableInPolyTime x input itemEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => ray (a z) (b z) (x z) (u z)) input encRat := by
  let r := hx.fst'.fst'.fst'
  have test := bool_and.comp ((flagged_time hx.fst'.snd' hu).prod (primary_time ha hb hu))
  have b := bool_not.comp (same_time ha hb (address_time ha hu) r)
  have f := rat_le' (service_time ha hu.fst' r) (rat_mul' (const (7/5)) (previous_time ha hu.fst' r))
  exact (bool_and.comp (test.prod (bool_and.comp (b.prod f)))).ite (const 1) (const 0)

theorem own_time (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input maskEnc) (hx : ComputableInPolyTime x input itemEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => own (a z) (b z) (x z) (u z)) input encRat :=
  (bool_and.comp ((hx.fst'.fst'.snd'.decide_eq' hu.fst').prod (primary_time ha hb hu))).ite
    (const 1) (const 0)

theorem total_time {f : I → Tip → ℚ} (ha : ComputableInPolyTime a input requestEnc)
    (hf : ComputableInPolyTime (fun z : I × Tip => f z.1 z.2)
      (encProd input tipEnc) encRat) :
    ComputableInPolyTime (fun z => total (a z) (f z)) input encRat :=
  rat_sum.comp (mapWithInput (f:=f) (labels_time.comp (length_list' ha.fst'.fst'.snd')) hf)

theorem earned_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input itemEnc) (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun z => earned (a z) (x z) (b z)) input encRat := by
  let p := fst input tipEnc
  let u := snd input tipEnc
  have r := ray_time (ha.comp p) (hb.comp p) (hx.comp p) u
  have o := own_time (ha.comp p) (hb.comp p) (hx.comp p) u
  have n := total_time (f:=fun z u => ray (a z) (b z) (x z) u + own (a z) (b z) (x z) u)
    ha (rat_add' r o)
  have t := total_time (f:=fun z u => ray (a z) (b z) (x z) u * own (a z) (b z) (x z) u)
    ha (rat_mul' r o)
  exact rat_sub' (rat_max.comp ((rat_mul' (const 2) (rat_sub' n (const 1))).prod (const 0)))
    (rat_mul' (const 2) t)

theorem charge_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input itemEnc) (hy : ComputableInPolyTime y input itemEnc)
    (hb : ComputableInPolyTime b input maskEnc) :
    ComputableInPolyTime (fun z => charge (a z) (x z) (y z) (b z)) input encRat := by
  let p := fst input tipEnc
  let u := snd input tipEnc
  have r := ray_time (ha.comp p) (hb.comp p) (hx.comp p) u
  have s := ray_time (ha.comp p) (hb.comp p) (hy.comp p) u
  have o := own_time (ha.comp p) (hb.comp p) (hy.comp p) u
  exact total_time (f:=fun z u => ray (a z) (b z) (x z) u *
      (ray (a z) (b z) (y z) u + 2 * own (a z) (b z) (y z) u))
    ha (rat_mul' r (rat_add' s (rat_mul' (const 2) o)))

theorem net_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input itemEnc) :
    ComputableInPolyTime (fun z => net (a z) (x z)) input encRat := by
  let p := fst input maskEnc
  exact rat_sub' (integralSum_time (f:=fun z => earned (a z) (x z)) (clock_time.comp ha)
    (earned_time (ha.comp p) (hx.comp p) (snd _ _))) (score_time.comp (ha.fst'.snd'.prod hx.snd'.fst'))

theorem collision_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input itemEnc) (hy : ComputableInPolyTime y input itemEnc) :
    ComputableInPolyTime (fun z => collision (a z) (x z) (y z)) input encRat := by
  let p := fst input maskEnc
  exact integralSum_time (f:=fun z => charge (a z) (x z) (y z)) (clock_time.comp ha)
    (charge_time (ha.comp p) (hx.comp p) (hy.comp p) (snd _ _))

end Time
end ForestBCR.Poly.RayChoice
