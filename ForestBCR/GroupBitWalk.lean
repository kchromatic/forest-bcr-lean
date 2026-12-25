import ForestBCR.GroupBitTickets
import ForestBCR.LedgerBitWindow

/-! # Machine walk of a single ray at the common offset -/
namespace ForestBCR.Poly.GroupBit
open RayIndex Scan Atlas LedgerBit Turing.MultiTapeTM ComputableInPolyTime

def level (a : Request) (θ : ℚ) (t : PathKey) :=
  (1 + θ) * rayAge a t.1.1 t.1.2

def visit (a : Request) (s : Slot) (x : ℚ) (t : PathKey) (i : Row) :=
  active a x i t && decide (0 < cq a s i t)

def accepts (a : Request) (s : Slot) (x : ℚ) (u : PathKey) (i : Row) (t : PathKey) :=
  visit a s x t i && decide (pq a s i u = cq a s i t)

def ticket (a : Request) (s : Slot) (θ : ℚ) (u : PathKey) (i : Row) (t : PathKey) : Ticket :=
  let r := lo a i u.1.2 + (level a θ t - lo a i t.1.2)
  (mid a i u.1.2 + r,locatePort a u.1.1 (address a u.1.2) (pq a s i u - 1) r)

def pile (a : Request) (s : Slot) (x θ : ℚ) (u : PathKey) (i : Row) :=
  ((tags a s).filter (accepts a s x u i)).map (ticket a s θ u i)

def deck (a : Request) (s : Slot) (ws : List Row) (x θ : ℚ) (u : PathKey) :=
  ws.flatMap (pile a s x θ u)

def heads (a : Request) (s : Slot) (ws : List Row) (x θ : ℚ) (u : PathKey) :=
  (ws.filter (visit a s x u)).map fun i =>
    locatePort a u.1.1 (address a u.1.2) (cq a s i u - 1) (level a θ u)

def failed (a : Request) (s : Slot) (ws : List Row) (x : ℚ) (u : PathKey) :=
  ws.any fun i => active a x i u && child a s i u

def back (a : Request) (s : Slot) (ws : List Row) (x : ℚ) (u : PathKey) :=
  (ray a (ordered a s) u).1 && !(failed a s ws x u)

def last (a : Request) (s : Slot) (ws : List Row) (x θ : ℚ) (u : PathKey) :=
  let l := heads a s ws x θ u
  if decide (l = []) then
    if back a s ws x u then [Chart.home u.1.1] else []
  else [l.getD 0 (Chart.home 0)]

def stroll (a : Request) (s : Slot) (ws : List Row) (x θ : ℚ) (u : PathKey) :=
  Chart.home (address a u.1.2) :: (stations (deck a s ws x θ u) ++ last a s ws x θ u)

def info (a : Request) (s : Slot) (ws : List Row) (x θ : ℚ) (u : PathKey) : Bundle.Meta :=
  (u.1,false,[],stroll a s ws x θ u)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {w : I → List Row}
    {x θ : I → ℚ} {t u : I → PathKey} {i : I → Row}
theorem level_time (ha : ComputableInPolyTime a input requestEnc)
    (hθ : ComputableInPolyTime θ input encRat)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun j => level (a j) (θ j) (t j)) input encRat := 
  rat_mul' (rat_add' (const 1) hθ) (rayAge_time ha ht.fst'.fst' ht.fst'.snd')

theorem visit_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun j => visit (a j) (s j) (x j) (t j) (i j)) input encBool := 
  bool_and.comp ((active_time ha hx hi ht).prod (unary_lt' (const 0) (cq_time ha hs hi ht)))

theorem accepts_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun j => accepts (a j) (s j) (x j) (u j) (i j) (t j)) input encBool := 
  bool_and.comp ((visit_time ha hs hx hi ht).prod
    ((pq_time ha hs hi hu).decide_eq' (cq_time ha hs hi ht)))

theorem ticket_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hθ : ComputableInPolyTime θ input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun j => ticket (a j) (s j) (θ j) (u j) (i j) (t j)) input ticketEnc := by
  have r := rat_add' (lo_time ha hi hu.fst'.snd')
    (rat_sub' (level_time ha hθ ht) (lo_time ha hi ht.fst'.snd'))
  exact (rat_add' (mid_time ha hi hu.fst'.snd') r).prod
    (locatePort_time ha hu.fst'.fst' (address_time ha hu.fst'.snd')
      (unary_sub' (pq_time ha hs hi hu) (const 1)) r)

theorem pile_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hθ : ComputableInPolyTime θ input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc) :
    ComputableInPolyTime (fun j => pile (a j) (s j) (x j) (θ j) (u j) (i j)) input deckEnc := by
  let p := fst input pathKeyEnc
  let q := snd input pathKeyEnc
  have b := accepts_time (ha.comp p) (hs.comp p) (hx.comp p) (hu.comp p) (hi.comp p) q
  exact mapWithInput (f:=fun j => ticket (a j) (s j) (θ j) (u j) (i j))
    (filterWith b id' (tags_time ha hs))
    (ticket_time (ha.comp p) (hs.comp p) (hθ.comp p) (hu.comp p) (hi.comp p) q)

theorem deck_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime w input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hθ : ComputableInPolyTime θ input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc) :
    ComputableInPolyTime (fun j => deck (a j) (s j) (w j) (x j) (θ j) (u j)) input deckEnc := by
  let p := fst input Atlas.rowEnc
  exact flatMapWithInput (f:=fun j => pile (a j) (s j) (x j) (θ j) (u j)) hw
    (pile_time (ha.comp p) (hs.comp p) (hx.comp p) (hθ.comp p) (hu.comp p) (snd _ _))


theorem heads_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime w input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hθ : ComputableInPolyTime θ input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc) :
    ComputableInPolyTime (fun j => heads (a j) (s j) (w j) (x j) (θ j) (u j)) input walkEnc := by
  let p := fst input Atlas.rowEnc
  let q := snd input Atlas.rowEnc
  have b := visit_time (ha.comp p) (hs.comp p) (hx.comp p) q (hu.comp p)
  exact mapWithInput (f:=fun j i => locatePort (a j) (u j).1.1 (address (a j) (u j).1.2)
      (cq (a j) (s j) i (u j) - 1) (level (a j) (θ j) (u j)))
    (filterWith b id' hw)
    (locatePort_time (ha.comp p) (hu.comp p).fst'.fst' ((address_time ha hu.fst'.snd').comp p)
      (unary_sub' (cq_time (ha.comp p) (hs.comp p) q (hu.comp p)) (const 1))
      ((level_time ha hθ hu).comp p))

theorem back_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime w input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc) :
    ComputableInPolyTime (fun j => back (a j) (s j) (w j) (x j) (u j)) input encBool := by
  let p := fst input Atlas.rowEnc
  let q := snd input Atlas.rowEnc
  have b := bool_and.comp ((active_time (ha.comp p) (hx.comp p) q (hu.comp p)).prod
    (child_time (ha.comp p) (hs.comp p) q (hu.comp p)))
  exact bool_and.comp ((ray_time ha (ordered_time ha hs) hu).fst'.prod
    (bool_not.comp (anyWith b id' hw)))

theorem last_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime w input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hθ : ComputableInPolyTime θ input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc) :
    ComputableInPolyTime (fun j => last (a j) (s j) (w j) (x j) (θ j) (u j)) input walkEnc := by
  have k := hu.fst'.fst'
  have r := k.prod (k.prod (const (encOut:=encRat) 0))
  have b := heads_time ha hs hw hx hθ hu
  exact (b.decide_eq' (const [])).ite
    ((back_time ha hs hw hx hu).ite (r.cons' (const [])) (const []))
    ((listGetDWithInput b (const 0) (Chart.home 0)).cons' (const []))

theorem info_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime w input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hθ : ComputableInPolyTime θ input encRat)
    (hu : ComputableInPolyTime u input pathKeyEnc) :
    ComputableInPolyTime (fun j => info (a j) (s j) (w j) (x j) (θ j) (u j)) input Bundle.metaEnc := by
  have k := address_time ha hu.fst'.snd'
  have r := k.prod (k.prod (const (encOut:=encRat) 0))
  exact hu.fst'.prod ((const false).prod ((const []).prod
    (r.cons' (listAppend' (stations_time.comp (deck_time ha hs hw hx hθ hu))
      (last_time ha hs hw hx hθ hu)))))

end Time
end ForestBCR.Poly.GroupBit
