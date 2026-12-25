import ForestBCR.LedgerBitRate
import ForestBCR.FlowOwnerMeta
import ForestBCR.PolyLedgerMatrix
/-! # Constructing the full two-source table of an offset -/
namespace ForestBCR.Poly.LedgerBit
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Atlas

def seat (a : Request) (s : Slot) (ws : List Row) (x : ℚ) (o : OwnerIndex.Key) :
    Ledger.Source :=
  ((OwnerIndex.directory a o,0),(OwnerIndex.weight a o,0),
    (RayIndex.tags a s).map (account a s ws x (admitted a o)))

def station (a : Request) (s : Slot) (ws : List Row) (x : ℚ)
    (info : PathKey → Bundle.Meta) (r : PathKey) : Ledger.Source :=
  ((info r,(allKeys a).idxOf r.1 + 1),(RayIndex.mass a r,rayAge a r.1.1 r.1.2),
    (RayIndex.tags a s).map (account a s ws x (crossed a s r)))

def data (a : Request) (s : Slot) (ws : List Row) (x : ℚ) (info : PathKey → Bundle.Meta) :
    Ledger.Data :=
  ((OwnerIndex.tags a).map (seat a s ws x),
    (RayIndex.tags a s).map (station a s ws x info))

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {t r : I → PathKey}
  {i : I → Row} {x : I → ℚ} {ws : I → List Row}

variable {info : I → PathKey → Bundle.Meta}

theorem seat_time {o : I → OwnerIndex.Key}
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat) (ho : ComputableInPolyTime o input OwnerIndex.keyEnc) :
    ComputableInPolyTime (fun j => seat (a j) (s j) (ws j) (x j) (o j)) input Ledger.sourceEnc := by
  let p := fst input pathKeyEnc
  let q := fst (encProd (encProd input pathKeyEnc) Atlas.rowEnc) encUnary
  have l := account_time (up:=fun z : I × PathKey => admitted (a z.1) (o z.1))
    (ha.comp p) (hs.comp p) (hw.comp p) (hx.comp p) (snd _ _)
    (admitted_time (ha.comp q.fst'.fst') (ho.comp q.fst'.fst') q.snd' (snd _ _))
  have g := mapWithInput (f:=fun j => account (a j) (s j) (ws j) (x j) (admitted (a j) (o j)))
    (RayIndex.tags_time ha hs) l
  exact ((OwnerIndex.directory_time ha ho).prod (const 0)).prod
    (((OwnerIndex.weight_time ha ho).prod (const 0)).prod g)

theorem station_time
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat) (hr : ComputableInPolyTime r input pathKeyEnc)
    (hm : ComputableInPolyTime (fun j => info j (r j)) input Bundle.metaEnc) :
    ComputableInPolyTime (fun j => station (a j) (s j) (ws j) (x j) (info j) (r j))
      input Ledger.sourceEnc := by
  let p := fst input pathKeyEnc
  let q := fst (encProd (encProd input pathKeyEnc) Atlas.rowEnc) encUnary
  have l := account_time (up:=fun z : I × PathKey => crossed (a z.1) (s z.1) (r z.1))
    (ha.comp p) (hs.comp p) (hw.comp p) (hx.comp p) (snd _ _)
    (crossed_time (ha.comp q.fst'.fst') (hs.comp q.fst'.fst') (hr.comp q.fst'.fst') q.snd' (snd _ _))
  have g := mapWithInput (f:=fun j => account (a j) (s j) (ws j) (x j) (crossed (a j) (s j) (r j)))
    (RayIndex.tags_time ha hs) l
  exact (hm.prod (unary_add' (idxOfWithInput (allKeys_time ha) hr.fst') (const 1))).prod
    (((RayIndex.mass_time ha hr).prod (rayAge_time ha hr.fst'.fst' hr.fst'.snd')).prod g)

theorem data_time
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime ws input Atlas.rowsEnc)
    (hx : ComputableInPolyTime x input encRat)
    (hm : ComputableInPolyTime (fun j : I × PathKey => info j.1 j.2)
      (encProd input pathKeyEnc) Bundle.metaEnc) :
    ComputableInPolyTime (fun j => data (a j) (s j) (ws j) (x j) (info j)) input Ledger.dataEnc := by
  let p := fst input OwnerIndex.keyEnc
  let q := fst input pathKeyEnc
  have g := mapWithInput (f:=fun j => seat (a j) (s j) (ws j) (x j))
    (OwnerIndex.tags_time.comp ha)
    (seat_time (ha.comp p) (hs.comp p) (hw.comp p) (hx.comp p) (snd _ _))
  have h := mapWithInput (f:=fun j => station (a j) (s j) (ws j) (x j) (info j))
    (RayIndex.tags_time ha hs)
    (station_time (info:=fun z : I × PathKey => info z.1)
      (ha.comp q) (hs.comp q) (hw.comp q) (hx.comp q) (snd _ _) hm)
  exact g.prod h
end Time
end ForestBCR.Poly.LedgerBit

