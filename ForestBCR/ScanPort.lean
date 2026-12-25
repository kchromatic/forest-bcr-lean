import ForestBCR.ScanTraffic
import ForestBCR.ScanWindows

/-! # Evaluating the selected arc and the painted position at a port -/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Chart

def locatePort (a : Request) (r i e : ℕ) (u : ℚ) : Anchor :=
  let v := (Flow.oriented a).getD e (0,0)
  nodeAt a e ((sep a r v.1 - (sep a r i - u)) / sep a v.1 v.2)

def passage (a : Request) (s : Slot) (t : PathKey) (x : ℚ) : ℕ :=
  select (ray a (ordered a s) t).2.2.2 x

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {t : I → PathKey}
    {r i e : I → ℕ} {u : I → ℚ}

theorem locatePort_time (ha : ComputableInPolyTime a input requestEnc)
    (hr : ComputableInPolyTime r input encUnary) (hi : ComputableInPolyTime i input encUnary)
    (he : ComputableInPolyTime e input encUnary) (hu : ComputableInPolyTime u input encRat) :
    ComputableInPolyTime (fun z => locatePort (a z) (r z) (i z) (e z) (u z)) input anchorEnc := by
  have v := listGetDWithInput (Flow.oriented_time ha) he (0,0)
  exact nodeAt_time ha he (rat_div' (rat_sub' (sep_time ha hr v.fst') (rat_sub' (sep_time ha hr hi) hu))
    (sep_time ha v.fst' v.snd'))

theorem passage_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc) (ht : ComputableInPolyTime t input pathKeyEnc)
    (hu : ComputableInPolyTime u input encRat) :
    ComputableInPolyTime (fun z => passage (a z) (s z) (t z) (u z)) input encUnary :=
  select_time (ray_time ha (ordered_time ha hs) ht).snd'.snd'.snd' hu

end Time
end ForestBCR.Poly.Scan

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Pruning Pruning.Run Restoration Segments Chart RayIndex
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} (u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v)
local notation "A" => request G c p
variable (hw : observe (clock (request G c p)) = phases L)

omit [LinearOrder (Fin d)] in
include hw in
theorem paints_locate (r i : Fin n) (e : Fin m ⊕ Fin m) (x : ℚ) :
    paints (locatePort A r.val i.val (Flow.number G c p e).val x) (place G L r i e x) := by
  intro t
  simp only [locatePort,Flow.oriented_eq,nodeAt,ends_eq,param_eq,Rat.cast_div,Rat.cast_sub,
    sep_eq G c p hw,place,portPoint,Segments.fraction,atEdge]
  exact (apply_ite Fin.val _ _ _).symm

variable {u G c p} (h : Logged G c p u)
    {C : Type} [Fintype C] {q : H.Sheet k L C} (μ : q.Mosaic u.grid)
    {t : T} {i : C} {x : ℚ}

include h
omit [Fintype J] in
lemma Logged.passage_eq (hx : (x : ℝ) = μ.mid i (u.loc t)) (hn : 0 ≤ (x : ℝ)) :
    passage A s (tagOf G c p u t) x = encodeArc H.G c p (u.pick μ i t) := by
  have ha := (h.read t).events.port x (by rw [(u.visit t).init];exact hn)
  rw [hx] at ha
  exact ha

variable (hg : H.G = G) (hr : H.root = id)
include hw hg hr
omit h [Fintype J] in
lemma Logged.paints_at (t : T) (e : Fin m ⊕ Fin m) (x : ℚ) :
    let b := tagOf G c p u t
    paints (locatePort A b.1.1 (address A b.1.2) (Flow.number G c p e).val x)
      (u.paint t e x) := by
  intro b
  have hv : address A b.1.2 = (H.loc (u.loc t)).val := address_eq G c p hg (u.loc t)
  have he : b.1.1 = (H.root (u.row t)).val := by rw [hr];rfl
  subst G
  rw [he,hv]
  exact paints_locate H.G c p hw _ _ _ _

end ForestBCR.Poly.Scan
end
