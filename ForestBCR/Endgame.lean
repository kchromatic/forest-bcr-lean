import ForestBCR.Outcomes
import ForestBCR.PortRoutes

/-! # Choosing the offset and integrating the purchase estimates -/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Restoration Params Segments ForestBCR.Window Sheet Sheet.Children
open scoped Classical
variable {V E D R J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] {t : ℝ}

theorem Register.duration (b : H.Register k L S J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c S)
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t)
    (hdel : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t / (2-A)) :
    H.DurationBound k L c t S := by
  let v := b.tokens hist hs ho hk hp
  let d := b.traffic hist hs ho hk hp
  obtain ⟨l,hl⟩ := Lists.orientation hist H.valid
  let h : Family.Supplements H := fun r j => (Record.supplements H.valid l r j).choose
  obtain ⟨C,hC,s,⟨m⟩⟩ := mosaic_exists hist k d.grid
  obtain ⟨z⟩ := s.owners_exist l h ho hl
  have inv : Inventory (d.parents hist hs ho hk m) S :=
    ⟨d.unit,fun t => b.survives t.1,b.amount,fun t _ => d.nn t⟩
  let o := d.marks hist hs ho hk m
  obtain ⟨axis,hd⟩ := o.axis
  let off := axis.windows (o.loss z)
  have hn : off.optimum v.fullLength < axis.n := mem_range.mp
    ((range off.n).exists_min_image (off.objective v.fullLength) off.nonempty).choose_spec.1
  obtain ⟨e,he⟩ := d.ends hist hs ho hk m z hd hn
  obtain ⟨G,hG,F,p,hp'⟩ := make_pieces inv z e he hist.cost_nonneg
  obtain ⟨f,hf⟩ := b.first_account hist hs ho hk hp
  obtain ⟨g,hg⟩ := b.second_account hist hs ho hk hp
  obtain ⟨sub⟩ := d.subdivision hist hs ho hk m z hp inv.restored f g hf hg hd
  exact duration_of_subdivision hist hs ho hk hp ht hdel sub p hp'


theorem duration_bound (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hp : H.Packed k L c S)
    (ht : ∀ F, 2 * H.G.savedRank F L - price c F ≤ t)
    (hdel : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t / (2-A)) :
    H.DurationBound k L c t S := by
  let _ := Register.ordering H k L S
  exact (Register.canonical H k L S).duration hist hs ho hk hp ht hdel

end ForestBCR.Pruning.Run
