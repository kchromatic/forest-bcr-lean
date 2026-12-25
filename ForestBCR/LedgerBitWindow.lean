import ForestBCR.ScanPorts
import ForestBCR.AtlasPlace
import ForestBCR.ChildTraffic

/-! # Exact window tests in the rational representation -/
namespace ForestBCR.Poly.LedgerBit
open Turing.MultiTapeTM ComputableInPolyTime RayIndex Atlas

def insideBand (a : Request) (i : Row) (t : PathKey) :=
  let l := rayAge a t.1.1 t.1.2
  decide (0 < l) && inside a i t.1.1 t.1.2 l (1188/1000*l)
def winLo (a : Request) (i : Row) (t : PathKey) :=
  if insideBand a i t then lo a i t.1.2 / rayAge a t.1.1 t.1.2 - 1 else 0
def winHi (a : Request) (i : Row) (t : PathKey) :=
  if insideBand a i t then hi a i t.1.2 / rayAge a t.1.1 t.1.2 - 1 else 0
def active (a : Request) (x : ℚ) (i : Row) (t : PathKey) :=
  decide (winLo a i t < x) && decide (x < winHi a i t)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot} {t r : I → PathKey}
  {i : I → Row} {x : I → ℚ} {ws : I → List Row}

theorem insideBand_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => insideBand (a z) (i z) (t z)) input encBool := by
  have l := rayAge_time ha ht.fst'.fst' ht.fst'.snd'
  exact bool_and.comp ((rat_lt' (const 0) l).prod
    (inside_time ha hi ht.fst'.fst' ht.fst'.snd' l (rat_mul' (const (1188/1000)) l)))

theorem winLo_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => winLo (a z) (i z) (t z)) input encRat := by
  have l := rayAge_time ha ht.fst'.fst' ht.fst'.snd'
  exact (insideBand_time ha hi ht).ite
    (rat_sub' (rat_div' (lo_time ha hi ht.fst'.snd') l) (const 1)) (const 0)

theorem winHi_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => winHi (a z) (i z) (t z)) input encRat := by
  have l := rayAge_time ha ht.fst'.fst' ht.fst'.snd'
  exact (insideBand_time ha hi ht).ite
    (rat_sub' (rat_div' (hi_time ha hi ht.fst'.snd') l) (const 1)) (const 0)

theorem active_time (ha : ComputableInPolyTime a input requestEnc)
    (hx : ComputableInPolyTime x input encRat) (hi : ComputableInPolyTime i input rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => active (a z) (x z) (i z) (t z)) input encBool :=
  bool_and.comp ((rat_lt' (winLo_time ha hi ht) hx).prod (rat_lt' hx (winHi_time ha hi ht)))

end Time

noncomputable section
open Network Finset Pruning Pruning.Run Restoration Segments
open scoped Classical
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T C : Type} [LinearOrder J] [Fintype J] [Fintype T] [Fintype C] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {q : H.Sheet k L C} {μ : q.Mosaic u.grid} {ws : List Row} {f : C → Row}
  (h : Scan.Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Atlas.Represents μ ws f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
local notation "φ" => Scan.tagOf G c p u
local notation "b" => u.children hist hs ho hk μ


include h hw hg hr hf
omit [Fintype J] in
theorem insideBand_eq (i : C) (t : T) :
    insideBand A (f i) (φ t) = true ↔
      0 < (v.v t).l ∧ μ.Inside i (u.row t) (u.loc t) (v.v t).l (Params.a*(v.v t).l) := by
  have he : (1188:ℝ) / 1000 = Params.a := by norm_num [Params.a,Params.ε]
  let l := rayAge A (φ t).1.1 (φ t).1.2
  change (decide (0 < l) && Atlas.inside A (f i) (u.row t).val (stamp (u.loc t)) l (1188/1000*l)) = true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),Rat.cast_zero,
    Atlas.inside_eq G c p hg hr hw hf,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,
    he,show (l:ℝ) = _ from h.duration t]

include hist hs ho hk

omit [Fintype J] in
theorem winLo_eq (i : C) (t : T) :
    (winLo A (f i) (φ t) : ℝ) = (b).lo i ((b).name t) := by
  change _ = μ.winLo i (u.row t) (u.loc t) ((b).dur ((b).name t))
  rw [(b).term,Sheet.Mosaic.winLo,winLo,apply_ite Rat.cast,
    Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_zero,h.duration,
    show (φ t).1.2 = stamp (u.loc t) from rfl,Atlas.lo_eq G c p hg hr hw hf]
  exact if_congr (insideBand_eq h hw hg hr hf i t) rfl rfl

omit [Fintype J] in
theorem winHi_eq (i : C) (t : T) :
    (winHi A (f i) (φ t) : ℝ) = (b).hi i ((b).name t) := by
  change _ = μ.winHi i (u.row t) (u.loc t) ((b).dur ((b).name t))
  rw [(b).term,Sheet.Mosaic.winHi,winHi,apply_ite Rat.cast,
    Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_zero,h.duration,
    show (φ t).1.2 = stamp (u.loc t) from rfl,Atlas.hi_eq G c p hg hr hw hf]
  exact if_congr (insideBand_eq h hw hg hr hf i t) rfl rfl

omit [Fintype J] in
theorem active_eq (x : ℚ) (i : C) (t : T) :
    active A x (f i) (φ t) = true ↔ (b).Active x i t := by
  rw [active,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,Sheet.Children.Active,
    ← winLo_eq h hw hg hr hf hist hs ho hk,← winHi_eq h hw hg hr hf hist hs ho hk,
    Rat.cast_lt,Rat.cast_lt]

omit [Fintype J] in
theorem present_eq (i : C) (t : T) :
    Scan.child A s (f i) (φ t) = true ↔ (u.marks hist hs ho hk μ).present i t := by
  rw [h.child_eq hw hg hr hf]
  by_cases hh : u.Child μ i t
  · cases h' : u.pick μ i t <;>
      simp [Sheet.Children.Marks.present,Traffic.children,Traffic.marks,Traffic.miss,hh,h']
  simp [Sheet.Children.Marks.present,Traffic.children,Traffic.marks,Traffic.miss,hh]
end
end ForestBCR.Poly.LedgerBit

