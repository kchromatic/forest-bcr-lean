import ForestBCR.RayTrial

/-!
# Traces and passages from the finite shortcut tests

A pair is a short and a full trace with the stopping identities, path
incidence and the two local allocation checks for the original mesh.
Checking the spines of these traces pays every shortcut used by the
resulting token. These are all the packing comparisons made after the
raw traces have been produced.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Previous
open Network Finset Restoration Params Segments
open Poly.Deletion.Spine
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    {u : D × Bool} {j : R} [LinearOrder J]
    {d : H.Previous k L j S u J}
    {hist : H.G.History H.x.total P c L} {hs : H.Sync L} {ho : H.G.Ordered L}
    {hk : ∀ t, H.Primary t (k (H.edges t))}
    {N : ℕ} {Z : E ⊕ E → ForestBCR.Subdivision.Partition}
    {Q : Finset (E ⊕ E)} (p : d.Pair hist hs ho hk N Z Q)
    {X : Finset (Finset E)}

def Pair.examined (X : Finset (Finset E)) :=
  Inspected d hist hs ho hk p.f (firstRule N) X ∧
  Inspected d hist hs ho hk p.g secondRule X

lemma Pair.masks :
    ∃ B C, ∀ X, B ∈ X → C ∈ X → p.examined X := by
  obtain ⟨B,hB⟩ := one_inspection d hist hs ho hk p.f _ (Trace.bounded_first N)
  obtain ⟨C,hC⟩ := one_inspection d hist hs ho hk p.g _ Trace.bounded_second
  obtain ⟨b,hb,hb'⟩ := hB
  obtain ⟨e,he,he'⟩ := hC
  exact ⟨B,C,fun _ h k => ⟨⟨b,(mem_singleton.mp hb).symm ▸ h,hb'⟩,
    ⟨e,(mem_singleton.mp he).symm ▸ k,he'⟩⟩⟩

variable (hp : Poly.Deletion.Spine.Good H k L c S X) (hx : p.examined X)
include hp hx
def Pair.restored : Token J where
  N := N
  V := d.active
  l := H.rayTime k L j u
  pos := d.positive
  t := p.f.progress p.f.n / H.rayTime k L j u
  t_nn := div_nonneg (p.f.progress_nn hist _) d.positive.le
  wT := (d.scan hist hs ho hk p.f).discounted (firstRule N) d.active
  event := by rw [div_mul_cancel₀ _ d.positive.ne'];exact p.event
  short := d.scan hist hs ho hk p.f
  long := d.scan hist hs ho hk p.g
  short_stop := by
    rw [div_mul_cancel₀ _ d.positive.ne']
    exact p.f.drop_le hist cap_pos (d.prior hist hs ho hk)
  first_visit := le_rfl
  long_stop := (p.g.drop_le hist cap_pos (d.prior hist hs ho hk)).trans p.endpoint
  packShort := check _ _ _ _ _ _ _ hp hx.1
  packLong := check _ _ _ _ _ _ _ hp hx.2

theorem Pair.surplus : 0 ≤ (p.restored hp hx).v :=
  sub_nonneg.mpr (p.g.cost_height hist cap_pos (d.prior hist hs ho hk) _ Trace.bounded_second)

theorem Pair.visits_tested :
    Nonempty (Visits H.G c L (H.root j) (H.loc u) Q (p.restored hp hx)) := by
  let v := p.restored hp hx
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


end ForestBCR.Pruning.Run.Previous
end

