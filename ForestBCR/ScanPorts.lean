import ForestBCR.AtlasPlace
import ForestBCR.ScanQueue

/-! # Computing the two contact masks on the common location grid -/
namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime RayIndex

def parent (a : Request) (s : Slot) (i : Atlas.Row) (t : PathKey) :=
  Atlas.inside a i t.1.1 t.1.2 0 (ray a (ordered a s) t).2.1

def child (a : Request) (s : Slot) (i : Atlas.Row) (t : PathKey) :=
  let u := rayAge a t.1.1 t.1.2
  (ray a (ordered a s) t).1 && Atlas.inside a i t.1.1 t.1.2 u (1188/1000*u)

def pq (a : Request) (s : Slot) (i : Atlas.Row) (t : PathKey) :=
  if parent a s i t then passage a s t (Atlas.mid a i t.1.2) else 0

def cq (a : Request) (s : Slot) (i : Atlas.Row) (t : PathKey) :=
  if child a s i t then passage a s t (Atlas.mid a i t.1.2) else 0

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
  {i : I → Atlas.Row} {t : I → PathKey}

theorem parent_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => parent (a z) (s z) (i z) (t z)) input encBool :=
  Atlas.inside_time ha hi ht.fst'.fst' ht.fst'.snd' (const 0) (ray_time ha (ordered_time ha hs) ht).snd'.fst'

theorem child_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => child (a z) (s z) (i z) (t z)) input encBool := by
  have r := ht.fst'.fst'
  have u := ht.fst'.snd'
  have e := rayAge_time ha r u
  exact bool_and.comp ((ray_time ha (ordered_time ha hs) ht).fst'.prod
    (Atlas.inside_time ha hi r u e (rat_mul' (const (1188/1000)) e)))

theorem pq_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => pq (a z) (s z) (i z) (t z)) input encUnary :=
  (parent_time ha hs hi ht).ite (passage_time ha hs ht (Atlas.mid_time ha hi ht.fst'.snd')) (const 0)

theorem cq_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input slotEnc)
    (hi : ComputableInPolyTime i input Atlas.rowEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => cq (a z) (s z) (i z) (t z)) input encUnary :=
  (child_time ha hs hi ht).ite (passage_time ha hs ht (Atlas.mid_time ha hi ht.fst'.snd')) (const 0)

end Time
open Network Finset Pruning Pruning.Run Restoration Segments Chart RayIndex
open scoped Classical
noncomputable section
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ} {p : RatPoint m d n}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  {J T : Type} [LinearOrder J] [Fintype J] [Fintype T] {s : Slot}
  {v : Ray.Tokens J T} {u : H.Traffic k L (realWeights c) (Deletion.survivors d s) v}
  {C : Type} [Fintype C] {q : H.Sheet k L C} {μ : q.Mosaic u.grid}
  {w : List Atlas.Row} {f : C → Atlas.Row}
  (h : Logged G c p u) (hw : observe (clock (request G c p)) = phases L)
  (hg : H.G = G) (hr : H.root = id) (hf : Atlas.Represents μ w f)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "A" => request G c p
local notation "keyT" => tagOf G c p u


include h hw hg hr hf
omit [Fintype J] in
theorem Logged.parent_eq (i : C) (t : T) :
    parent A s (f i) (keyT t) = true ↔ u.Parent μ i t := by
  rw [parent,show (keyT t).1.1 = (u.row t).val from rfl,show (keyT t).1.2 = stamp (u.loc t) from rfl,
    Atlas.inside_eq G c p hg hr hw hf,Rat.cast_zero,(h.read t).initial]
  rfl

omit [Fintype J] in
theorem Logged.child_eq (i : C) (t : T) :
    child A s (f i) (keyT t) = true ↔ u.Child μ i t := by
  have he : (1188:ℝ) / 1000 = Params.a := by norm_num [Params.a,Params.ε]
  let l := rayAge A (keyT t).1.1 (keyT t).1.2
  change (_ && Atlas.inside A (f i) (u.row t).val (stamp (u.loc t)) l (1188/1000*l)) = true ↔ _
  rw [Bool.and_eq_true,(h.read t).full,Atlas.inside_eq G c p hg hr hw hf,
    Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,he,show (l:ℝ) = _ from h.duration t]
  rfl

include hist hs ho hk
omit [Fintype J] in
theorem Logged.pq_eq (i : C) (t : T) :
    pq A s (f i) (keyT t) = encodeArc G c p ((u.parents hist hs ho hk μ).cross i t) := by
  simp only [pq,h.parent_eq hw hg hr hf,Traffic.parents]
  split
  next hp =>
    subst G
    exact h.passage_eq μ (Atlas.mid_eq _ _ _ rfl hr hw hf i (u.loc t)) (by
      change 0 ≤ (Atlas.mid (request H.G c p) (f i) (stamp (u.loc t)):ℝ)
      rw [Atlas.mid_eq _ _ _ rfl hr hw hf]
      exact hp.2.1.le)
  rfl

omit [Fintype J] in
theorem Logged.cq_eq (i : C) (t : T) :
    cq A s (f i) (keyT t) = encodeArc G c p ((u.children hist hs ho hk μ).hit i t) := by
  simp only [cq,h.child_eq hw hg hr hf,Traffic.children]
  split
  next hp =>
    subst G
    exact h.passage_eq μ (Atlas.mid_eq _ _ _ rfl hr hw hf i (u.loc t)) (by
      change 0 ≤ (Atlas.mid (request H.G c p) (f i) (stamp (u.loc t)):ℝ)
      rw [Atlas.mid_eq _ _ _ rfl hr hw hf]
      exact ((v.v t).pos.trans hp.2.2.1).le)
  rfl

end
end ForestBCR.Poly.Scan
