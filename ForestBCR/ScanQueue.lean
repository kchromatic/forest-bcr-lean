import ForestBCR.ScanPort

/-!
# Ordering the actual contact positions on a restored path

Each row gives a lower coordinate and an arc code. Code zero denotes
an absent child contact. Sorting the remaining rows by coordinate
orders them by time on the restored path, including ties.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Chart

def queue (l : Log) : Log :=
  (l.filter (fun m => decide (0 < m.2))).insertionSort (fun i j => i.1 ≤ j.1)

def position (a : Request) (x : PathKey) (m : Mark) :=
  locatePort a x.1.1 (address a x.1.2) (m.2-1) m.1

def walkOf (a : Request) (x : PathKey) (l : Log) : List Anchor :=
  home (address a x.1.2) :: (queue l).map (position a x)

abbrev QueueBuilder := (Request × Slot) × PathKey → Log
def FastQueue (f : QueueBuilder) :=
  ComputableInPolyTime f (encProd (encProd requestEnc slotEnc) pathKeyEnc) logEnc

def arranged (f : QueueBuilder) : WalkBuilder :=
  fun u => (tags u.1 u.2).map fun x => walkOf u.1 x (f (u,x))

theorem queue_time : ComputableInPolyTime queue logEnc logEnc := by
  let p := fst (encProd logEnc markEnc) markEnc
  let i := snd logEnc markEnc
  let v := filterWith (unary_lt' (const 0) i.snd') id' (id' (encIn:=logEnc))
  exact insertionSortWithInput (r:=fun _ i j => i.1 ≤ j.1) v
    (rat_le' p.snd'.fst' (snd _ _).fst')

theorem walkOf_time {I : Type} {input : I ↪ List Bool} {a : I → Request} {t : I → PathKey}
    {l : I → Log} (ha : ComputableInPolyTime a input requestEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) (hl : ComputableInPolyTime l input logEnc) :
    ComputableInPolyTime (fun z => walkOf (a z) (t z) (l z)) input walkEnc := by
  let p := fst input markEnc
  let q := snd input markEnc
  have i := address_time ha ht.fst'.snd'
  have y := locatePort_time (ha.comp p) (ht.comp p).fst'.fst' (i.comp p)
    (unary_sub' q.snd' (const 1)) q.fst'
  exact (i.prod (i.prod (const 0))).cons'
    (mapWithInput (f:=fun z => position (a z) (t z)) (queue_time.comp hl) y)

theorem arranged_time {f : QueueBuilder} (hf : FastQueue f) : FastWalk (arranged f) := by
  let p := fst (encProd requestEnc slotEnc) pathKeyEnc
  exact mapWithInput (f:=fun (u : Request × Slot) x => walkOf u.1 x (f (u,x)))
    (tags_time (fst _ _) (snd _ _)) (walkOf_time p.fst' (snd _ _) hf)

theorem in_queue (w : Mark) (l : Log) : w ∈ queue l ↔ w ∈ l ∧ 0 < w.2 := by
  rw [queue,List.mem_insertionSort,List.mem_filter,decide_eq_true_eq]

theorem queue_order (l : Log) : (queue l).Pairwise (fun i j => i.1 ≤ j.1) := by
  let R (i j : Mark) := i.1 ≤ j.1
  let : Std.Total R := ⟨fun i j => le_total _ _⟩
  let : IsTrans Mark R := ⟨fun _ _ _ hij hjk => le_trans hij hjk⟩
  exact List.pairwise_insertionSort R _

end ForestBCR.Poly.Scan
