import ForestBCR.ScanLogged
import ForestBCR.ChartPair

/-!
# The report of the chosen trace on a positive path

The Boolean records whether the full walk passes its charge test.
The two rational lengths are the initial window and final progress.
The log contains the retained or jumping steps in the selected walk.
-/

namespace ForestBCR.Poly.Scan
open Chart RayIndex Turing.MultiTapeTM ComputableInPolyTime

abbrev RayData := Bool × ℚ × ℚ × Log
abbrev rayEnc := encProd encBool (encProd encRat (encProd encRat logEnc))

def ray (a : Request) (keys : List Key) (x : PathKey) : RayData :=
  let g := crop a false keys x
  let f := crop a true keys x
  let i := address a x.1.2
  let l := rayAge a x.1.1 x.1.2
  let q := (readPoint a x.1.1 i (readAt i f f.length)).1
  let b := decide (clipGap a false x.1 keys g ≤ 0)
  (b,if b then l else q,if b then min (1188/1000*l) (sep a x.1.1 i) else q,
    if b then log a false x keys g else log a true x keys f)

theorem ray_time {I : Type} {input : I ↪ List Bool} {a : I → Request}
    {keys : I → List Key} {x : I → PathKey}
    (ha : ComputableInPolyTime a input requestEnc)
    (hk : ComputableInPolyTime keys input (encList keyEnc)) (hx : ComputableInPolyTime x input pathKeyEnc) :
    ComputableInPolyTime (fun z => ray (a z) (keys z) (x z)) input rayEnc := by
  have g := crop_time ha (const false) hk hx
  have f := crop_time ha (const true) hk hx
  have i := address_time ha hx.fst'.snd'
  have l := rayAge_time ha hx.fst'.fst' hx.fst'.snd'
  have q := (readPoint_time ha hx.fst'.fst' i (readAt_time i f (length_list' f))).fst'
  have b := rat_le' (clipGap_time ha (const false) hx.fst' hk g) (const 0)
  have last := rat_min.comp ((rat_mul' (const (1188/1000)) l).prod (sep_time ha hx.fst'.fst' i))
  have events := b.ite (log_time ha (const false) hx hk g) (log_time ha (const true) hx hk f)
  exact b.prod ((b.ite l q).prod ((b.ite last q).prod events))

end ForestBCR.Poly.Scan
