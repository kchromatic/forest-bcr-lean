import ForestBCR.TestGrid

/-! # The short and full walks of a token on its given raw path -/
noncomputable section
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
    {Z : E ⊕ E → Partition} {B : Finset (E ⊕ E)}

def amount (q : Rule) (Z : E ⊕ E → Partition) (B : Finset (E ⊕ E)) :=
  ∑ e ∈ B, ∑ t ∈ (Z e).ticks,
    if mark hist (cap_pos (H:=H) (k:=k) (r:=r) (L:=L)) q (H.root r) e (H.loc u) (H.rayTime k L r u) (Z e) t
    then rate hist cap_pos q (d.prior hist hs ho hk) e (Z e) t else 0

def clean (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (r : R) (N : ℕ) (Z : E ⊕ E → Partition) :=
  ∀ e, Regular H.G c L (cap H k L r) e (H.root r) H.loc N (H.rayTime k L r) (Z e)

omit [LinearOrder J] in
theorem process (hz : clean H k L c r N Z)
    (h : Routing.Route H.G.src H.G.dst (H.root r) (H.loc u) B) {q : Rule} (hq : Fits q N)
    (a : Trace.Test hist cap_pos (d.prior hist hs ho hk) q) (hl : a.l = H.rayTime k L r u) (ha : a.Contains) :
    ∃ f, a.Ready B f (d.amount hist hs ho hk q Z B) ∧ (a.Reached f ∨
      f.last = Sample.vertex hist (H.root r) (H.root r)) := by
  have hh (e) (t) (ht : t ∈ (Z e).ticks) : Subdivision.Good a e (Z e) t :=
    (hz e).good ht hq u rfl hl.symm (fun j _ => ⟨d.label j,rfl,rfl⟩)
  have he : (∑ e ∈ B, charge a e (Z e)) = d.amount hist hs ho hk q Z B := by
    unfold charge Subdivision.bill amount
    rw [hl]
  rw [← he]
  exact stop ha h hh

structure Pair (d : H.Previous k L r S u J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (N : ℕ) (Z : E ⊕ E → Partition)
    (B : Finset (E ⊕ E)) where
  f : Trace H.G c L (H.root r) (H.loc u)
  g : Trace H.G c L (H.root r) (H.loc u)
  sf : f.followsPath hist B
  sg : g.followsPath hist B
  event : f.progress f.n + (d.scan hist hs ho hk f).discounted (firstRule N) d.active =
      H.rayTime k L r u
  endpoint : g.progress g.n ≤ a * H.rayTime k L r u
  destination : (g.progress g.n = a * H.rayTime k L r u ∧
    a * H.rayTime k L r u < H.G.phi L (H.root r) (H.loc u)) ∨
    g.last = Sample.vertex hist (H.root r) (H.root r)
  first : (d.scan hist hs ho hk f).discounted (firstRule N) d.active ≤
    d.amount hist hs ho hk (firstRule N) Z B
  second : min ((d.scan hist hs ho hk g).discounted secondRule d.active)
    (dstar * H.rayTime k L r u) ≤ d.amount hist hs ho hk secondRule Z B

include hp hn in
theorem pair_exists (hz : clean H k L c r N Z)
    (h : Routing.Route H.G.src H.G.dst (H.root r) (H.loc u) B) :
    Nonempty (d.Pair hist hs ho hk N Z B) := by
  obtain ⟨f,⟨hf,hu,hw⟩,hf'⟩ := d.process hist hs ho hk hz h (Or.inl rfl)
    (d.partialTest hist hs ho hk N) rfl (d.partialContains hist hs ho hk hp hn)
  obtain ⟨g,⟨hg,hv,hz'⟩,hg'⟩ := d.process hist hs ho hk hz h (Or.inr rfl)
    (d.fullTest hist hs ho hk) rfl (d.fullContains hist hs ho hk hp)
  have he : f.last.pt.along (H.loc u) + (d.scan hist hs ho hk f).discounted
      (firstRule N) d.active = H.rayTime k L r u := by
    simp only [Trace.Test.Reached,Trace.Test.score,partialTest,one_mul] at hu hf'
    rcases hf' with hh|hh
    · exact hh.1
    apply le_antisymm hu
    apply le_add_of_le_of_nonneg _ (Prefix.discounted_nonneg ..)
    rw [hh,Trace.along_end]
    exact ray_start hist k r u
  simp only [Trace.Test.Reached,Trace.Test.score,fullTest,zero_mul,add_zero,ne_eq,
    not_true_eq_false,false_or] at hv hg'
  refine ⟨f,g,hf,hg,he,hv,hg',?_,hz'⟩
  have hw' : (d.scan hist hs ho hk f).discounted (firstRule N) d.active ≤ H.rayTime k L r u := by
    rw [← he]
    exact le_add_of_nonneg_left (f.progress_nn hist _)
  exact (min_eq_left hw').ge.trans hw

variable {d hist hs ho hk}
include hp in
def Pair.tokenize (b : d.Pair hist hs ho hk N Z B) : Token J :=
  d.token hist hs ho hk hp b.f b.g N b.event b.endpoint

end ForestBCR.Pruning.Run.Previous
