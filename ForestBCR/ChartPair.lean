import ForestBCR.ChartProcess
/-! # The short and full paths with proofs for the common register -/

namespace ForestBCR.Poly.Chart
open Turing.MultiTapeTM ComputableInPolyTime RayIndex

def crop (a : Request) (b : Bool) (keys : List Key) (t : PathKey) :=
  pass (address a t.1.2) (Scan.margin a b t.1 keys) []
    (uncropped a t.1.1 keys.length (RayIndex.travel a t))

theorem crop_time {I : Type} {input : I ↪ List Bool} {a : I → Request} {b : I → Bool}
    {keys : I → List Key} {t : I → PathKey}
    (ha : ComputableInPolyTime a input requestEnc)
    (hb : ComputableInPolyTime b input encBool) (hk : ComputableInPolyTime keys input (encList keyEnc))
    (ht : ComputableInPolyTime t input pathKeyEnc) :
    ComputableInPolyTime (fun z => crop (a z) (b z) (keys z) (t z)) input pathEnc := by
  let p := fst input pathEnc
  exact pass_time (g:=fun z => Scan.margin (a z) (b z) (t z).1 (keys z))
    (address_time ha ht.fst'.snd')
    (Scan.margin_time (ha.comp p) (hb.comp p) (ht.fst'.comp p) (hk.comp p) (snd _ _))
    (const []) (uncropped_time ha ht.fst'.fst' (length_list' hk) (RayIndex.travel_time ha ht))

end ForestBCR.Poly.Chart

namespace ForestBCR.Poly.Chart
open Network Finset Pruning Pruning.Run Restoration Segments RayIndex
open Deletion.Spine (index Inspected Catalog)
open scoped Classical
noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) (hc : ∀ e, 0 ≤ c e)
  {J : Type} [LinearOrder J] [Fintype J] {s : Slot}
  {e : H.Register k L (Deletion.survivors d s) J} {j : J}
  {keys : List Key} {rk : J ≃ Fin keys.length}
  (hA : Scan.Assignment (request G c p) e keys rk)
  {Q : Catalog} (hgood : Deletion.Spine.Good H k L (realWeights c) (Deletion.survivors d s)
    (index (Scan.catalog Scan.paths Q) m (request G c p) s))
local notation "A" => request G c p
local notation "D" => Register.earlier e j
local notation "V" => H.rayTime k L (e.row j) (e.label j)
local notation "N" => Fintype.card J
local notation "M" => Scan.name e j
local notation "X" => index (Scan.catalog Scan.paths Q) m A s

local notation "R" => H.root (e.row j)
local notation "Z" => partition H.G c p R N
local notation "pt" => H.loc (e.label j)

variable {l : List ℕ} {B : Finset (Fin m ⊕ Fin m)}
local notation "W" => uncropped (request H.G c p) (Fin.val R) N l

include hord hg hx hr hw hist hs ho hk hc hA hgood
theorem pair
    (hp : ∀ b w, w ∈ Scan.menu A b M keys W → Scan.assemble A b M keys w ∈ Scan.paths (A,s))
    (h : ArcOrder.Sequence (Flow.number H.G c p) H.G.src H.G.dst R pt B l) :
    ∃ y : (D).Pair hist hs ho hk N Z B, y.examined X ∧
      Matches (pass (pt).val (Scan.margin A true M keys) [] W) y.f ∧
      Matches (pass (pt).val (Scan.margin A false M keys) [] W) y.g := by
  obtain ⟨f,⟨hf,hu,hw'⟩,hf',mf,if'⟩ := process G c p hord hg hx hr hw hist hs ho hk hc hA hgood
    true (j:=j) ((D).partialTest hist hs ho hk N) rfl rfl (one_mul _).symm (one_mul _).symm
    (hp true) h
  obtain ⟨g,⟨hg',hv,hz⟩,hg'',mg,ig⟩ := process G c p hord hg hx hr hw hist hs ho hk hc hA hgood
    false (j:=j) ((D).fullTest hist hs ho hk) rfl rfl rfl rfl (hp false) h
  have he : f.last.pt.along pt + ((D).scan hist hs ho hk f).discounted
      (firstRule N) (D).active = V := by
    simp only [Trace.Test.Reached,Trace.Test.score,Previous.partialTest,one_mul] at hu hf'
    rcases hf' with hh|hh
    · exact hh.1
    apply le_antisymm hu
    apply le_add_of_le_of_nonneg _ (Prefix.discounted_nonneg ..)
    rw [hh,Trace.along_end]
    exact ray_start hist k (e.row j) (e.label j)
  simp only [Trace.Test.Reached,Trace.Test.score,Previous.fullTest,zero_mul,add_zero,ne_eq,
    not_true_eq_false,false_or] at hv hg''
  have hw'' : ((D).scan hist hs ho hk f).discounted (firstRule N) (D).active ≤ V := by
    rw [← he]
    exact le_add_of_nonneg_left (f.progress_nn hist _)
  exact ⟨⟨f,g,hf,hg',he,hv,hg'',(min_eq_left hw'').ge.trans hw',hz⟩,⟨if',ig⟩,mf,mg⟩

end
end ForestBCR.Poly.Chart
