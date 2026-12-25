import ForestBCR.ScanRay

/-! # Exact incidence between the report and the restored walk -/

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
  {J : Type} [LinearOrder J] [Fintype J] {S : Finset (Fin d × Bool)}
  {e : H.Register k L S J} {j : J}
  {l : PathData} {f : Trace H.G (realWeights c) L (H.root (e.row j)) (H.loc (e.label j))}
variable {keys : List Key} {rk : J ≃ Fin keys.length} (b : Bool) (a : Assignment (request G c p) e keys rk)
    (z : Matches l f)
local notation "A" => request G c p
local notation "T" => assemble A b (name e j) keys l
local notation "scan" => Previous.scan (Register.earlier e j) hist hs ho hk f
local notation "sites" => home (Fin.val (Run.loc H (Register.label e j))) :: l.map Prod.snd
variable {B : Finset (Fin m ⊕ Fin m)}
    (hb : Routing.Route H.G.src H.G.dst (H.root (e.row j)) (H.loc (e.label j)) B)
local notation "tag" => (name e j,pack (Flow.number G c p) B)
local notation "D" => Register.earlier e j
local notation "N" => Fintype.card J
local notation "startAt" => H.root (e.row j)
local notation "pt" => H.loc (e.label j)

variable {Z : Fin m ⊕ Fin m → Partition} {X : Finset (Finset (Fin m))}
    (u : (e.earlier j).Pair hist hs ho hk (Fintype.card J) Z B)
    (hp : Deletion.Spine.Good H k L (realWeights c) S X)
    (hu : u.examined X)
    (zf : Matches (crop (request G c p) true keys (name e j,pack (Flow.number G c p) B)) u.f)
    (zg : Matches (crop (request G c p) false keys (name e j,pack (Flow.number G c p) B)) u.g)
local notation "v" => (Previous.Pair.restored (J:=J) u hp hu)
local notation "Y" => ray A keys (tag)

structure ValidVisit (g : RayData) (u : Token J)
    {r i : Fin n} {B : Finset (Fin m ⊕ Fin m)}
    (y : Visits G (realWeights c) L r i B u) : Prop where
  full : g.1 = true ↔ u.full
  initial : (g.2.1 : ℝ) = u.initial
  final : (g.2.2.1 : ℝ) = u.lastCoord (G.phi L r i)
  events : Reports G c p g.2.2.2 y.steps

include hord hg hx hr hw hist hs ho hk hc a hp hu zg
theorem ray_full : (Y).1 = true ↔ (v).full := by
  let l := crop A false keys (tag)
  change decide (clipGap A false (name e j) keys l ≤ 0) = true ↔ _
  rw [decide_eq_true_eq,← Rat.cast_le (K:=ℝ),Rat.cast_zero,
    clipGap_eq G c p hord hg hx hr hw hist hs ho hk hc false a zg,sub_nonpos]
  rfl

include zf
theorem ray_lengths :
    ((Y).2.1 : ℝ) = (v).initial ∧ ((Y).2.2.1 : ℝ) = (v).lastCoord (H.G.phi L (startAt) (pt)) := by
  have he := ray_full G c p hord hg hx hr hw hist hs ho hk hc a u hp hu zg
  have h₁ := progress_last G c p hord hg hx hr hw hist hs hk hc zf
  have h₂ : (rayAge A (name e j).1 (name e j).2 : ℝ) = (v).l :=
    age G c p k L hord hg hx hr hw hs hk (e.row j,e.label j)
  have h₃ : (sep A (name e j).1 (address A (name e j).2) : ℝ) = H.G.phi L (startAt) (pt) := by
    rw [location G c p hg]
    change (sep A (e.row j).val _ : ℝ) = _
    rw [sep_eq G c p hw,hr,id_eq,hg]
  have h₄ : u.f.progress u.f.n = (v).t * (v).l :=
    (div_mul_cancel₀ _ (v).pos.ne').symm
  dsimp only [ray] at he ⊢
  simp only [he,Token.initial,Token.lastCoord,apply_ite Rat.cast,Rat.cast_min,Rat.cast_mul,h₁,h₂,h₃,h₄,
    Rat.cast_div,Rat.cast_ofNat]
  split <;> norm_num [Params.a,Params.ε]


include hb
theorem ray_visit :
    ∃ y : Visits H.G (realWeights c) L (startAt) (pt) B (v), ValidVisit H.G c p (Y) (v) y := by
  have he := ray_full G c p hord hg hx hr hw hist hs ho hk hc a u hp hu zg
  obtain ⟨hl,ht⟩ := ray_lengths G c p hord hg hx hr hw hist hs ho hk hc a u hp hu zf zg
  have hu' : (Y).2.2.2 = if (v).full then log A false (tag) keys (crop A false keys (tag))
      else log A true (tag) keys (crop A true keys (tag)) := by
    dsimp only [ray] at he ⊢
    simp only [he]
  by_cases hf : (v).full
  · let f := u.g
    have HZ : ∃ s : Crossing H.G (realWeights c) L (startAt) (pt) B (f.p 0) f.last
        ((v).long.cost secondRule (v).V) (if (v).full then (v).missed else 0),
        Reports H.G c p (Y).2.2.2 s := by
      rw [hu',ite_eq_left hf,ite_eq_left hf]
      exact logged_scan G c p hord hg hx hr hw hist hs ho hk hc false a zg hb u.sg
    obtain ⟨s,hz⟩ := HZ
    refine ⟨⟨f.p 0,f.last,_,s,f.start,f.init,f.initial hist,?_,?_,?_,
      fun h => (h hf).elim⟩,he,hl,ht,hz⟩
    · rw [Token.lastCoord,ite_eq_left hf]
      rcases u.destination with ⟨h₀,h₁⟩|h₀
      · exact h₀.trans (min_eq_left h₁.le).symm
      have hh := u.endpoint
      change f.last.pt.along (pt) ≤ Params.a * (v).l at hh
      change f.last = _ at h₀
      rw [h₀,Trace.along_end] at hh ⊢
      exact (min_eq_right hh).symm
    · intro _ hle
      rcases u.destination with ⟨_,h₁⟩|h₀
      · exact (h₁.not_ge hle).elim
      change f.last = _ at h₀
      rw [h₀,Sample.vertex_paint]
    intro _
    have hh : (v).long.drop = H.G.phi L (startAt) (pt) - f.last.pt.z := by
      change (f.p 0).pt.z - f.last.pt.z = _
      rw [f.init]
    rw [Token.v,hh,sub_add_cancel]
  let f := u.f
  have HZ : ∃ s : Crossing H.G (realWeights c) L (startAt) (pt) B (f.p 0) f.last
      ((v).short.cost (firstRule (v).N) (v).V) (if (v).full then (v).missed else 0),
      Reports H.G c p (Y).2.2.2 s := by
    rw [hu',ite_eq_right hf,ite_eq_right hf,← (v).short_spec.2.2]
    exact logged_scan G c p hord hg hx hr hw hist hs ho hk hc true a zf hb u.sf
  obtain ⟨s,hz⟩ := HZ
  refine ⟨⟨f.p 0,f.last,_,s,f.start,f.init,f.initial hist,?_,fun h => (hf h).elim,fun h => (hf h).elim,
    fun _ => (v).short_spec.2.1⟩,he,hl,ht,hz⟩
  rw [Token.lastCoord,ite_eq_right hf]
  exact (div_mul_cancel₀ _ (v).pos.ne').symm

end ForestBCR.Poly.Scan
end
