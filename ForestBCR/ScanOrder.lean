import ForestBCR.ScanAnchor
import ForestBCR.PolyRayOrder
import ForestBCR.ScanCharge

/-! # The trace machine on the canonical finite register -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Pruning Pruning.Run Restoration Segments Subdivision Chart RayIndex
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))} {P : Finset (Fin m)}
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hist : H.G.History H.x.total P (realWeights c) L)
  (hs : H.Sync L) (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t))) (hc : ∀ e, 0 ≤ c e)
  {r i : Fin n} {u : Anchor} {y : Sample H.G L (H.root r)}
  {J : Type} [LinearOrder J] [Fintype J] {S : Finset (Fin d × Bool)}
  {e : H.Register k L S J} {j : J}
  {l : PathData} {f : Trace H.G (realWeights c) L (H.root (e.row j)) (H.loc (e.label j))}
variable {keys : List Key} {rk : J ≃ Fin keys.length} (b : Bool) (a : Assignment (request G c p) e keys rk)
    (z : Matches l f)
local notation "A" => request G c p
local notation "T" => assemble A b (name e j) keys l
local notation "scan" => Previous.scan (Register.earlier e j) hist hs ho hk f
local notation "sites" => home (Fin.val (Run.loc H (Register.label e j))) :: l.map Prod.snd

omit [Fintype J] in
lemma of_data {v : TraceData} {n' : ℕ} {R : J ≃ Fin n'} {g : Prefix J} {I : Finset J}
    {x : ℕ → ℝ → Fin n} {loc : J → Fin n} {pool : List TraceData} (hv : v ∈ pool)
    (hd : DescribesProfile R v.1.2 g)
    (hp : pending R v.2.1 I) (hl : Placement R v.2.2 x loc g.n) :
    ListedTrace pool x loc I g (rule v.1.1 n') := by
  obtain rfl := hd.rows
  exact ⟨v,hv,R,rfl,hd,hp,hl⟩

include hord hg hx hr hw hist hs ho hk hc a z
theorem listed_assembled {pool : List TraceData} (hp : (T) ∈ pool) :
    ListedTrace pool (fun t => (f.p t).paint) (fun i => H.loc (e.label i)) (e.earlier j).active
      (scan) (rule b (Fintype.card J)) := by
  have hh : Fintype.card J = keys.length := by simpa using Fintype.card_congr rk
  rw [hh]
  exact of_data hp (described G c p hord hg hx hr hw hist hs ho hk hc b a z) (a.pend j)
    (placed G c p hg b a z)

theorem charge_assembled :
    (charge b (T).1.2 (T).2.1 : ℝ) = (scan).discounted (rule b (Fintype.card J))
      (e.earlier j).active := by
  have hh : Fintype.card J = keys.length := by simpa using Fintype.card_congr rk
  rw [hh]
  exact charge_eq (described G c p hord hg hx hr hw hist hs ho hk hc b a z) b (a.pend j)

omit hist ho hc a z
open Flow
variable (s : Slot)
local notation "reg" => register G c p k L s hord hg hx hr hw hs hk
local notation "tab" => feed G c p reg
local notation "orderJ" => RayIndex.order G c p k L s H
local notation "perm" => RayIndex.rank G c p k L s hord hg hx hr hw hs hk

attribute [local instance 5000] Deletion.Spine.klassSpine
theorem assigned_feed : let _ := orderJ
    Assignment A (tab) (ordered A s) (perm) := by
  let _ := orderJ
  intro _
  refine ⟨rank_mono G c p k L s hord hg hx hr hw hs hk,rank_get G c p k L s hord hg hx hr hw hs hk,
    ?_⟩
  intro j i
  rw [rank_map G c p k L s hord hg hx hr hw hs hk]
  change active A (label k L s j) (label k L s i) = true ↔ _
  rw [active,Bool.and_eq_true,RayIndex.before_eq,decide_eq_true_eq]
  exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h.1,Fin.ext h.2⟩,
    fun h => ⟨(mem_filter.mp h).2.1,congrArg Fin.val (mem_filter.mp h).2.2⟩⟩

end ForestBCR.Poly.Scan
end
