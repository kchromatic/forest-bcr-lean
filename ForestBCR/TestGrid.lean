import ForestBCR.Walk

/-! # Both tests on a single mesh -/
noncomputable section
namespace ForestBCR.Subdivision
open Network Finset Segments Params Restoration
open scoped Classical
variable {V E D I J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {s t M : ℝ} {e : E ⊕ E}
    {hist : G.History x P c L} {hm : 0 ≤ M} {d : Trace.Earlier G L r i J M} {q : Rule}
    {a : Trace.Test hist hm d q} {Q : Finset (E ⊕ E)} {z : Partition}

theorem Stable.on_units {f g : ℝ → Prop} (h : Stable f s t)
    (hs : Blend s) (ht : Blend t) (hx : ∀ u, Blend u → (g u ↔ f u)) : Stable g s t := by
  intro u hu hu'
  rw [hx u ⟨hs.1.trans hu.le,hu'.le.trans ht.2⟩,hx s hs,hx t ht]
  exact h u hu hu'

variable {N : ℕ} (ht : t ∈ z.ticks) {loc : I → V} {l : I → ℝ}

theorem hit_small (u : V) (w : ℝ) (hs : Blend s) :
    hit hist hm (firstRule N) r e i u w s ↔
      small G c L M (G.left (und e)) (G.right (und e)) r u N w (start e s) :=
  (hit_iff hs).trans (interior_tests hist hm (und e) (start_mem e hs) r i u N w).1

theorem hit_big (u : V) (w : ℝ) (hs : Blend s) :
    hit hist hm secondRule r e i u w s ↔
      big G c L M (G.left (und e)) (G.right (und e)) r u w (start e s) :=
  (hit_iff hs).trans (interior_tests hist hm (und e) (start_mem e hs) r i u 0 w).2

def Fits (q : Rule) (N : ℕ) := q = firstRule N ∨ q = secondRule

theorem Fits.indep (hq : Fits q N) (u : V) (w : ℝ) (v : ℝ) :
    hit hist hm q r e i u w v ↔ hit hist hm q r e u u w v := by
  by_cases hv : Blend v
  · rcases hq with rfl|rfl
    · exact (hit_small _ _ hv).trans (hit_small _ _ hv).symm
    exact (hit_big _ _ hv).trans (hit_big _ _ hv).symm
  simp [hit,hv]

theorem Regular.stable (hz : Regular G c L M e r loc N l z)
    (ht : t ∈ z.ticks) (hq : Fits q N) (j : I) :
    Stable (hit hist hm q r e i (loc j) (l j)) (z.lo t) t := by
  have hl := z.valid _ (z.left ht).1
  have hr := z.valid _ (mem_filter.mp ht).1
  have hu := (hz t ht j).2.2
  rcases hq with rfl|rfl
  · exact hu.1.on_units hl hr (fun _ hs => hit_small _ _ hs)
  exact hu.2.on_units hl hr (fun _ hs => hit_big _ _ hs)

theorem Regular.good (hz : Regular G c L M e r loc N l z)
    (ht : t ∈ z.ticks) (hq : Fits q N)
    (u : I) (hu : loc u = i) (hl : l u = a.l)
    (hj : ∀ j ∈ d.active, ∃ v, loc v = d.loc j ∧ l v = d.dur j) :
    Good a e z t := by
  refine ⟨(hz _ ht u).1,hu ▸ (hz _ ht u).2.1,?_,?_,fun _ _ _ => hq.indep ..⟩
  · have hh := hz.stable (hist:=hist) (hm:=hm) (i:=i) ht hq u
    rwa [hu,hl] at hh
  intro j hj'
  obtain ⟨v,hv,hl'⟩ := hj _ hj'
  have hh := hz.stable (hist:=hist) (hm:=hm) (i:=i) ht hq v
  rwa [hv,hl'] at hh
end ForestBCR.Subdivision

namespace ForestBCR.Pruning.Run.Previous
open Network Finset Restoration Params Segments Subdivision
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    {u : D × Bool} {r : R} [LinearOrder J]
    (d : H.Previous k L r S u J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c S)
    {N : ℕ} (hn : d.active.card ≤ N)

def partialTest (N : ℕ) :
    Trace.Test hist cap_pos (d.prior hist hs ho hk) (firstRule N) where
  l := H.rayTime k L r u
  scale := 1
  target := H.rayTime k L r u
  clip := H.rayTime k L r u
  pos := d.positive

include hp hn in
theorem partialContains : (d.partialTest hist hs ho hk N).Contains := by
  intro f h _
  exact d.partial_region hist hs ho hk hp f hn (by
    simp only [Trace.Test.score,partialTest,one_mul] at h; exact h)

def fullTest :
    Trace.Test hist cap_pos (d.prior hist hs ho hk) secondRule where
  l := H.rayTime k L r u
  scale := 0
  target := a * H.rayTime k L r u
  clip := dstar * H.rayTime k L r u
  pos := mul_pos (by norm_num [a,ε]) d.positive

include hp in
theorem fullContains : (d.fullTest hist hs ho hk).Contains := by
  intro f h hw
  exact d.full_region hist hs ho hk hp f (by
    simp only [Trace.Test.score,fullTest,zero_mul,add_zero] at h; exact h) hw

end ForestBCR.Pruning.Run.Previous
