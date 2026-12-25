import ForestBCR.ScanPorts

/-! # The queue of all live child contacts, sorted by lower endpoints -/
namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime RayIndex

def records (a : Request) (s : Slot) (w : List Atlas.Row) (t : PathKey) : Log :=
  w.map fun i => (Atlas.lo a i t.1.2,cq a s i t)

theorem records_time {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Slot}
    {w : I → List Atlas.Row} {t : I → PathKey}
    (ha : ComputableInPolyTime a input requestEnc) (hs : ComputableInPolyTime s input slotEnc)
    (hw : ComputableInPolyTime w input Atlas.rowsEnc)
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => records (a z) (s z) (w z) (t z)) input logEnc := by
  let a' := fst input Atlas.rowEnc
  let i := snd input Atlas.rowEnc
  exact mapWithInput (f:=fun z i => (Atlas.lo (a z) i (t z).1.2,cq (a z) (s z) i (t z))) hw
    ((Atlas.lo_time (ha.comp a') i (ht.comp a').fst'.snd').prod
      (cq_time (ha.comp a') (hs.comp a') i (ht.comp a')))

theorem pull_list {X Y : Type} {F : X → Y} {S : Finset X} {l : List Y}
    (hm : ∀ y, y ∈ l ↔ ∃ x ∈ S, F x = y) (hi : Set.InjOn F S) :
    ∃ r : List X, l = r.map F ∧ ∀ x, x ∈ r ↔ x ∈ S := by
  have lift (z : List Y) (hz : ∀ y ∈ z, y ∈ l) :
      ∃ r : List X, z = r.map F ∧ ∀ x ∈ r, x ∈ S := by
    induction z with
    | nil => exact ⟨[],rfl,by simp⟩
    | cons y z ih =>
      obtain ⟨x,hx,rfl⟩ := (hm y).mp (hz _ List.mem_cons_self)
      obtain ⟨r,rfl,hr⟩ := ih (fun y hy => hz _ (List.mem_cons_of_mem _ hy))
      exact ⟨x::r,rfl,by simpa using And.intro hx hr⟩
  obtain ⟨r,he,hr⟩ := lift l (fun _ => id)
  refine ⟨r,he,fun x => ⟨hr x,fun hx => ?_⟩⟩
  have hx' := (hm (F x)).mpr ⟨x,hx,rfl⟩
  rw [he] at hx'
  obtain ⟨y,hy,hxy⟩ := List.mem_map.mp hx'
  exact hi (hr y hy) hx hxy ▸ hy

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

def contactCode (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    (f : C → Atlas.Row) (y : PathKey) (i : Traffic.Index C (Fin m)) : Mark :=
  (Atlas.lo (request G c p) (f i.1) y.1.2,encodeArc G c p (some i.2))

local notation "cc" => contactCode G c p f
local notation "K" => Traffic.Index C (Fin m)
attribute [local instance 5000] Deletion.Spine.klassSpine
include h hw hg hr hf hist hs ho hk
omit [Fintype J] in
theorem Logged.record_mem (t : T) (y : Mark) :
    y ∈ queue (records A s w (keyT t)) ↔ ∃ i ∈ u.childList μ t, cc (keyT t) i = y := by
  rw [in_queue,records,List.mem_map]
  constructor
  · rintro ⟨⟨b,hb,rfl⟩,hp⟩
    obtain ⟨i,rfl⟩ := (hf.mem b).mp hb
    dsimp only at hp
    rw [h.cq_eq hw hg hr hf hist hs ho hk] at hp
    cases he : (u.children hist hs ho hk μ).hit i t with
    | none => rw [he,encodeArc] at hp;exact (lt_irrefl _ hp).elim
    | some e =>
      refine ⟨(i,e),mem_filter.mpr ⟨mem_univ _,(u.hit hist hs ho hk μ).mp he⟩,?_⟩
      rw [h.cq_eq hw hg hr hf hist hs ho hk,he]
      rfl
  rintro ⟨⟨i,e⟩,he,rfl⟩
  have hb := (u.hit hist hs ho hk μ (i:=i) (t:=t) (e:=e)).mpr (mem_filter.mp he).2
  refine ⟨⟨f i,(hf.mem _).mpr ⟨_,rfl⟩,?_⟩,Nat.succ_pos _⟩
  rw [h.cq_eq hw hg hr hf hist hs ho hk,hb]
  rfl

end
end ForestBCR.Poly.Scan
