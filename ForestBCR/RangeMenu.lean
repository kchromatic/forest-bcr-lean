import ForestBCR.AtlasRows
import ForestBCR.AtlasAxis
import ForestBCR.GroupBitFinal
import ForestBCR.PolyGroupBuy

/-! # The polynomial-time list of group trials at the axis offsets -/
namespace ForestBCR.Poly.RangeTrial
open Turing.MultiTapeTM ComputableInPolyTime

def menu (a : Request) (s : Slot) : List GroupTrial.Data :=
  let w := Atlas.table a s
  (Atlas.portfolio (Atlas.allMarks a s w)).map fun b =>
    RayChoice.table a (GroupBit.groups a s w b.1 b.2)

set_option maxHeartbeats 100000 in
theorem menu_time {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc) :
    ComputableInPolyTime (fun j => menu (a j) (s j)) input (encList GroupTrial.dataEnc) := by
  let p := fst input Atlas.offsetEnc
  let b := snd input Atlas.offsetEnc
  have hw : ComputableInPolyTime (fun j => Atlas.table (a j) (s j)) input Atlas.rowsEnc :=
    Atlas.rowset_time ha (Scan.grid_time ha hs)
  have hl : ComputableInPolyTime (fun j => Atlas.portfolio (Atlas.allMarks (a j) (s j)
      (Atlas.table (a j) (s j)))) input (encList Atlas.offsetEnc) :=
    by simpa only [Function.comp_def] using Atlas.portfolio_time.comp (Atlas.allMarks_time ha hs hw)
  have g := GroupBit.groups_time (ha.comp p) (hs.comp p) (hw.comp p) b.fst' b.snd'
  simp only [Function.comp_def] at g
  unfold menu
  exact mapWithInput (f:=fun i (b : ℚ × ℚ) =>
    RayChoice.table (a i) (GroupBit.groups (a i) (s i) (Atlas.table (a i) (s i)) b.1 b.2)) hl
    (RayChoice.table_time (ha.comp p) g)

end ForestBCR.Poly.RangeTrial

