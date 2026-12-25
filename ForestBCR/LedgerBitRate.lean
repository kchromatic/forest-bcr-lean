import ForestBCR.LedgerBitWindow
import ForestBCR.FlowSeatTotal

/-! # The finite contribution of a single parent to a child -/
namespace ForestBCR.Poly.LedgerBit
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Atlas

def single (a : Request) (s : Slot) (x : ℚ) (t : PathKey) (i : Row) (e : ℕ) (ready : Bool) : ℚ :=
  if active a x i t && ready then
    (if decide (Scan.cq a s i t = e + 1) then RayIndex.mass a t else (0 : ℚ)) /
      OwnerIndex.capacity a i.1.1 i.1.2.2 i.1.2.1 e
  else 0

def account (a : Request) (s : Slot) (ws : List Row) (x : ℚ) (up : Row → ℕ → Bool) (t : PathKey) : ℚ :=
  (ws.map fun i => ((List.range (Flow.oriented a).length).map fun e =>
    single a s x t i e (up i e)).sum).sum

def admitted (a : Request) (o : OwnerIndex.Key) (i : Row) (e : ℕ) : Bool :=
  OwnerIndex.present a i.1.1 i.1.2.2 i.1.2.1 o e

def crossed (a : Request) (s : Slot) (r : PathKey) (i : Row) (e : ℕ) : Bool :=
  decide (Scan.pq a s i r = e+1)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {t r : I → PathKey}
  {i : I → Row} {x : I → ℚ} {ws : I → List Row}

variable {e : I → ℕ} {o : I → OwnerIndex.Key}

theorem single_time {ready : I → Bool} (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hx : ComputableInPolyTime x input encRat) (ht : ComputableInPolyTime t input pathKeyEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc) (he : ComputableInPolyTime e input encUnary)
    (hr : ComputableInPolyTime ready input encBool) :
    ComputableInPolyTime (fun j => single (a j) (s j) (x j) (t j) (i j) (e j) (ready j))
      input encRat := by
  have act := bool_and.comp ((active_time ha hx hi ht).prod hr)
  have ok := (Scan.cq_time ha hs hi ht).decide_eq' (unary_add' he (const 1))
  have cap := OwnerIndex.capacity_time ha hi.fst'.fst' hi.fst'.snd'.snd' hi.fst'.snd'.fst' he
  exact act.ite (rat_div' (ok.ite (RayIndex.mass_time ha ht) (const 0)) cap) (const 0)

theorem admitted_time (ha : ComputableInPolyTime a input requestEnc)
    (ho : ComputableInPolyTime o input OwnerIndex.keyEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => admitted (a j) (o j) (i j) (e j)) input encBool :=
  OwnerIndex.present_time ha hi.fst'.fst' hi.fst'.snd'.snd' hi.fst'.snd'.fst' ho he

theorem crossed_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (hr : ComputableInPolyTime r input pathKeyEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc) (he : ComputableInPolyTime e input encUnary) :
    ComputableInPolyTime (fun j => crossed (a j) (s j) (r j) (i j) (e j)) input encBool :=
  (Scan.pq_time ha hs hi hr).decide_eq' (unary_add' he (const 1))

theorem account_time {up : I → Row → ℕ → Bool}
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat) (ht : ComputableInPolyTime t input pathKeyEnc)
    (hu : ComputableInPolyTime (fun j : (I × Row) × ℕ => up j.1.1 j.1.2 j.2)
      (encProd (encProd input Atlas.rowEnc) encUnary) encBool) :
    ComputableInPolyTime (fun j => account (a j) (s j) (ws j) (x j) (up j) (t j)) input encRat := by
  let p := fst input Atlas.rowEnc
  let q := fst (encProd input Atlas.rowEnc) encUnary
  have r := single_time (ha.comp q.fst') (hs.comp q.fst') (hx.comp q.fst') (ht.comp q.fst')
    q.snd' (snd _ _) hu
  let f (z : I × Row) (e : ℕ) :=
    single (a z.1) (s z.1) (x z.1) (t z.1) z.2 e (up z.1 z.2 e)
  have g := rat_sum.comp (mapWithInput (f:=f)
    (range.comp (length_list' (Flow.oriented_time (ha.comp p)))) r)
  exact rat_sum.comp (mapWithInput (f:=fun j i => ((List.range (Flow.oriented (a j)).length).map
    (f (j,i))).sum) hw g)

end Time
end ForestBCR.Poly.LedgerBit

