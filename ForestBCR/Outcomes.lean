import ForestBCR.Kept
import ForestBCR.DirectChoice

/-! # The common offset, including all endpoint cases -/
noncomputable section
namespace ForestBCR.Pruning.Run.Traffic
open Network Finset Restoration Params Segments ForestBCR.Window
open scoped Classical
variable {V E D R J T C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] [Fintype T] [Fintype C]
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
variable (d : H.Traffic k L c S v)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (m : s.Mosaic d.grid) {i : C} {t : T} {e : E ⊕ E}

variable {l : Lists H.G H.root H.x} {h : Family.Supplements H}
    (z : s.Owners l h) {axis : Ray.Axis} {n : ℕ}

omit [Fintype J] in
theorem ends (hd : (d.marks hist hs ho hk m).fits axis) (hn : n < axis.n) :
    ∃ a : Sheet.Children.EndsAt (d.marks hist hs ho hk m) c (axis.point n) (axis.cut n),
      Sheet.Children.OnOwners z a := by
  have hz : d.Chosen hist hs ho hk m (axis.point n) (axis.cut n) :=
    fun _ _ _ => d.selected hist hs ho hk m hd hn
  have hθ : 0 ≤ axis.cut n := (axis.bounds ⟨n,hn.le,rfl⟩).1
  choose p w hw hp hd' hh using d.finish hist hs ho hk m hz hθ (d.direct hist hs ho hk m hd hn)
  let a : Sheet.Children.EndsAt (d.marks hist hs ho hk m) c (axis.point n) (axis.cut n) :=
    { stop := p
      offer := d.offers hist hs ho hk m (axis.point n) (axis.cut n)
      cost := w
      price := hw
      piece := hp
      direct := hd'
      parent := fun i t e u ha he hu => by
        rw [hh t i e ha he]
        exact d.serve hist hs ho hk m hz ha he hu }
  refine ⟨a,m.onOwners hist hs hk z a ?_⟩
  intro i t e ha he
  have hc := ((d.hit hist hs ho hk m).mp he).1
  have hf := hz i t e ha he
  exact ⟨hc.2.1,m.include_lo (d.low t) hc.2.2.1,_,hf.2.2.1,hf.2.2.2,hh t i e ha he⟩

theorem subdivision {E₁ E₂ : Type} [Fintype E₁] [Fintype E₂]
    (hp : H.Packed k L c S)
    (hr : Family.Restored H k L S v)
    (f : Account J T E₁ pT v.mass (fun t => (v.v t).wT))
    (g : Account J T E₂ pF v.mass (fun t => (v.v t).wF))
    (h₁ : ∑ p, f.c p = (H.G.stats H.root H.x c L).excess)
    (h₂ : ∑ p, g.c p = (H.G.stats H.root H.x c L).excess)
    (hd : (d.marks hist hs ho hk m).fits axis) :
    Nonempty (H.Subdivision k L c S v (axis.windows ((d.marks hist hs ho hk m).loss z))
      J T (Ray.Chart.Cell C (E ⊕ E) J T) E₁ E₂) :=
  ⟨(d.marks hist hs ho hk m).subdivision z hist hs hk hr hp f g h₁.le h₂.le
    (d.walks hist hs ho hk m z) rfl hd⟩

end ForestBCR.Pruning.Run.Traffic
