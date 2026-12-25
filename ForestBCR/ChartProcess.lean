import ForestBCR.ChartChecked
/-! # Processing one ray by the explicit binary machine -/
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

open Subdivision (Partition Regular)
variable {l : List ℕ} {B : Finset (Fin m ⊕ Fin m)}
local notation "R" => H.root (e.row j)
local notation "Z" => partition H.G c p R N
local notation "W" => uncropped (request H.G c p) (Fin.val R) N l
local notation "pt" => H.loc (e.label j)

include hord hg hx hr hw hist hs ho hk hc hA hgood
theorem process (b : Bool)
    (t : Trace.Test hist Previous.cap_pos ((D).prior hist hs ho hk) (Scan.rule b N))
    (h₀ : t.l = V)
    (h₁ : t.scale = if b then 1 else 0)
    (h₂ : t.target = (if b then 1 else Params.a) * V)
    (h₃ : t.clip = (if b then 1 else Params.dstar) * V)
    (hp : ∀ w ∈ Scan.menu A b M keys W, Scan.assemble A b M keys w ∈ Scan.paths (A,s))
    (h : ArcOrder.Sequence (Flow.number H.G c p) H.G.src H.G.dst R pt B l) :
    ∃ f, t.Ready B f ((D).amount hist hs ho hk (Scan.rule b N) Z B) ∧
      (t.Reached f ∨ f.last = Sample.vertex hist R R) ∧
      Matches (pass (pt).val (Scan.margin A b M keys) [] W) f ∧
      Inspected D hist hs ho hk f (Scan.rule b N) X := by
  have he := Scan.evaluates G c p hord hg hx hr hw hist hs ho hk hc b hA (t:=t) h₁ h₂
  have ht := checked G c p hord hg hx hr hw hist hs ho hk hc hA hgood b W t h₀ h₁ h₂ h₃ hp
  have hz : Previous.clean H k L (realWeights c) (e.row j) N Z := by
    subst G
    rw [hr,id_eq]
    subst ord
    let _ := priorityOrder (request H.G c p) d
    exact regular H.G c p hw rfl hx hr hc (e.row j) N hs hk
  have hg' (u) (y) (hy : y ∈ (Z u).ticks) : Subdivision.Good t u (Z u) y := by
    have hu : Subdivision.Fits (Scan.rule b N) N := by
      cases b
      · exact .inr rfl
      exact .inl rfl
    exact (hz u).good hy hu (e.label j) rfl h₀.symm (fun i _ => ⟨e.label i,rfl,rfl⟩)
  obtain ⟨f,hf,hs',hm⟩ := stop H.G c p he ht h hg'
  have hu : pass (pt).val (Scan.margin A b M keys) [] W ∈ Scan.menu A b M keys W := by
    rw [← Scan.location G c p hg e j]
    exact List.mem_append_left _ (List.mem_cons_self ..)
  refine ⟨f,?_,hs',hm,inspection G c p hord hg hx hr hw hist hs ho hk hc hA b hm (hp _ hu)⟩
  have ha : (∑ u ∈ B, Subdivision.charge t u (Z u)) = (D).amount hist hs ho hk (Scan.rule b N) Z B := by
    unfold Subdivision.charge Subdivision.bill Previous.amount
    rw [h₀]
  rwa [← ha]

end
end ForestBCR.Poly.Chart
