import ForestBCR.PolyGroupItem

/-! # Constructing the block law, selecting groups and purchasing their union -/
namespace ForestBCR.Poly.RayChoice
open Turing.MultiTapeTM ComputableInPolyTime

def weight (l : Family) (i j : ℕ) :=
  if decide ((item l j).1.1.2 = i) then (1/1000) * (item l j).2.2 else 0

def probabilities (d : ℕ) (l : Family) : ProbMatrix :=
  (List.range (d+l.length)).map fun i =>
    let w := (List.range l.length).map (weight l i)
    (1 - w.sum,w)

def table (a : Request) (l : Family) : GroupTrial.Data :=
  let ids := List.range l.length
  ((l.length,ids.map (fun i => (item l i).1.1.2),ids.map (fun i => net a (item l i)),
     ids.map (fun i => ids.map fun j => collision a (item l i) (item l j))),
     probabilities a.1.1.2.length l,ids.map fun i => (item l i).2.1)

def buy (a : Request) (l : Family) : Mask :=
  GroupTrial.purchase a.1.2.length (table a l)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {l : I → Family} {d i j : I → ℕ}

theorem weight_time (hl : ComputableInPolyTime l input familyEnc)
    (hi : ComputableInPolyTime i input encUnary) (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => weight (l z) (i z) (j z)) input encRat := by
  have x := item_time hl hj
  exact (x.fst'.fst'.snd'.decide_eq' hi).ite (rat_mul' (const (1/1000)) x.snd'.snd') (const 0)

theorem probabilities_time (hd : ComputableInPolyTime d input encUnary)
    (hl : ComputableInPolyTime l input familyEnc) :
    ComputableInPolyTime (fun z => probabilities (d z) (l z)) input probEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  have n := length_list' hl
  have row := listTabulate (g:=fun z : I × ℕ => weight (l z.1) z.2)
    (n.comp p) (weight_time (hl.comp q.fst') q.snd' (snd _ _))
  exact listTabulate (unary_add' hd n) ((rat_sub' (const 1) (rat_sum.comp row)).prod row)

theorem table_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input familyEnc) :
    ComputableInPolyTime (fun z => table (a z) (l z)) input GroupTrial.dataEnc := by
  let p := fst input encUnary
  let q := fst (encProd input encUnary) encUnary
  have x := item_time (hl.comp p) (snd _ _)
  have f := net_time (ha.comp p) x
  have y := item_time (hl.comp q.fst') (snd _ _)
  have g := collision_time (ha.comp q.fst') (x.comp q) y
  have n := length_list' hl
  have c : ComputableInPolyTime (fun z => (table (a z) (l z)).1) input GroupTrial.tableEnc :=
    n.prod ((listTabulate n x.fst'.fst'.snd').prod
    ((listTabulate n f).prod (listTabulate n (listTabulate (n.comp p) g))))
  have m := probabilities_time (length_list' ha.fst'.fst'.snd') hl
  exact c.prod (m.prod (listTabulate n x.snd'.fst'))

theorem buy_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input familyEnc) :
    ComputableInPolyTime (fun z => buy (a z) (l z)) input maskEnc :=
  GroupTrial.purchase_time (length_list' ha.fst'.snd') (table_time ha hl)

theorem buy_bits :
    BitTime (fun z : Request × Family => buy (unpack z.1) z.2) (encProd binaryRequest familyEnc) :=
  bit_time (buy_time (unpack_time.comp (fst _ _)) (snd _ _))

end Time

abbrev Builder := Request × Slot → Family
def Fast (Q : Builder) := ComputableInPolyTime Q (encProd requestEnc slotEnc) familyEnc
def build (Q : Builder) : GroupTrial.Builder := fun z => table z.1 (Q z)

theorem build_time {Q : Builder} (hq : Fast Q) : GroupTrial.Fast (build Q) :=
  table_time (fst _ _) hq

end ForestBCR.Poly.RayChoice
