import ForestBCR.PassageScan

/-! # The retained offers of the chosen walk for each raw path -/
noncomputable section
namespace ForestBCR
open Network Finset Restoration Params Segments
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] {G : Network V E D}
    {L : List (Phase V E)} {P : Finset E} {c : E → ℝ} {Q : Finset (E ⊕ E)}
    [LinearOrder J] {i r : V} {v : Token J}

def Restoration.Token.initial (v : Token J) := if v.full then v.l else v.t*v.l
def Restoration.Token.lastCoord (v : Token J) (distance : ℝ) :=
  if v.full then min (a*v.l) distance else v.t*v.l

structure Visits (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (r i : V) (Q : Finset (E ⊕ E)) (v : Token J) where
  start : Sample G L r
  last : Sample G L r
  cost : ℝ
  steps : Crossing G c L r i Q start last cost (if v.full then v.missed else 0)
  first : start.paint = site i
  high : start.pt.z = G.phi L r i
  init : start.pt.along i = 0
  stop : last.pt.along i = v.lastCoord (G.phi L r i)
  direct : v.full → G.phi L r i ≤ a*v.l → last.paint = site r
  long : v.full → cost = v.v + (G.phi L r i - last.pt.z)
  short : ¬v.full → cost ≤ B' * v.l

namespace Visits
variable (p : Visits G c L r i Q v)

theorem cost_bound (hf : v.full) : p.cost ≤ a*v.l + v.v := by
  have hh := p.stop
  rw [Token.lastCoord,ite_eq_left hf,Node.along] at hh
  have hu : p.last.pt.shared i ≤ p.last.pt.z := min_le_left ..
  linarith only [hh,hu,p.long hf,min_le_left (a*v.l) (G.phi L r i)]

theorem full_target (hf : v.full) (hl : v.l ≤ G.phi L r i) : v.l ≤ p.last.pt.along i := by
  rw [p.stop,Token.lastCoord,ite_eq_left hf]
  exact le_min (le_mul_of_one_le_left v.pos.le (by norm_num [a,ε])) hl

theorem low (hl : v.l ≤ G.phi L r i) : v.initial ≤ p.last.pt.along i := by
  by_cases hf : v.full
  · rw [Token.initial,ite_eq_left hf];exact p.full_target hf hl
  simp [p.stop,Token.initial,Token.lastCoord,hf]

theorem time_bounds {u x : ℝ} {e : E ⊕ E} (hf : v.full)
    (hu : window p.steps.cuts 0 (v.lastCoord (G.phi L r i)) x u)
    (he : p.steps.pick x = some e) :
    u ≤ p.steps.time x u ∧ p.steps.time x u ≤ u + v.v := by
  have hw : window p.steps.cuts (p.start.pt.along i) (p.last.pt.along i) x u := by
    rw [p.init,p.stop];exact hu
  have ha := (p.steps.pre _ _ _ hw he).2
  have hb := (p.steps.post _ _ _ hw he).2
  constructor <;> linarith only [ha,hb,p.high,p.long hf]
end Visits

namespace Pruning.Run
open Previous
variable [Fintype D] [Fintype R] [LinearOrder D] {H : Run V E D R}
    {k : Finset E → Finset V → D} {S : Finset (D × Bool)}
    {u : D × Bool} {j : R} {d : H.Previous k L j S u J}
    {hist : H.G.History H.x.total P c L} {hs : H.Sync L} {ho : H.G.Ordered L}
    {hk : ∀ t, H.Primary t (k (H.edges t))} (hp : H.Packed k L c S)
    {N : ℕ} {Z : E ⊕ E → ForestBCR.Subdivision.Partition}
    (p : d.Pair hist hs ho hk N Z Q)

theorem Previous.Pair.visits :
    Nonempty (Visits H.G c L (H.root j) (H.loc u) Q (p.tokenize hp)) := by
  let v := p.tokenize hp
  let r := H.root j
  let i := H.loc u
  let h := d.prior hist hs ho hk
  by_cases hf : v.full
  · let f := p.g
    have hg := f.passage hist cap_pos h secondRule p.sg Trace.bounded_second
    have ht : f.last.pt.along i = v.lastCoord (H.G.phi L r i) := by
      rw [Token.lastCoord,ite_eq_left hf]
      rcases p.destination with ⟨he,hl⟩|he
      · exact he.trans (min_eq_left hl.le).symm
      have hh := p.endpoint
      change f.last.pt.along i ≤ a * v.l at hh
      change f.last = _ at he
      rw [he,Trace.along_end] at hh ⊢
      exact (min_eq_right hh).symm
    refine ⟨f.p 0,f.last,v.long.cost secondRule v.V,?_,f.start,f.init,f.initial hist,
      ht,?_,?_,fun h => (h hf).elim⟩
    · change Crossing _ _ _ _ _ _ _ _ _ (if v.full then v.missed else 0)
      rw [ite_eq_left hf];exact hg
    · intro _ hle
      rcases p.destination with ⟨_,hl⟩|he
      · exact (hl.not_ge hle).elim
      change f.last = _ at he
      rw [he,Sample.vertex_paint]
    · intro _
      have hh : v.long.drop = H.G.phi L r i - f.last.pt.z := by
        change (f.p 0).pt.z - f.last.pt.z = _
        rw [f.init]
      change _ = v.v + _
      rw [Token.v,hh,sub_add_cancel]
  let f := p.f
  have hg := f.passage hist cap_pos h (firstRule N) p.sf (Trace.bounded_first N)
  refine ⟨f.p 0,f.last,v.short.cost (firstRule v.N) v.V,?_,f.start,f.init,f.initial hist,
    ?_,fun h => (hf h).elim,fun h => (hf h).elim,fun _ => v.short_spec.2.1⟩
  · change Crossing _ _ _ _ _ _ _ _ _ (if v.full then v.missed else 0)
    rw [ite_eq_right hf,← v.short_spec.2.2];exact hg
  · change _ = v.lastCoord _
    rw [Token.lastCoord,ite_eq_right hf]
    exact (div_mul_cancel₀ _ d.positive.ne').symm

namespace Register
variable [Fintype J] (b : H.Register k L S J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

include hp in
def visits (t : b.Tag) :
    Visits H.G c L (H.root (b.xrow t)) (H.loc (b.name t)) (b.path t)
      ((b.tokens hist hs ho hk hp).v t) :=
  Classical.choice ((b.pair hist hs ho hk hp t).visits hp)
end Register
end Pruning.Run
end ForestBCR
