import ForestBCR.SpineBatch

/-!
# Finite inputs for the duration comparison

The final pass supplies raw paths, traces with local charges, a finite
walk list and the group table. A witness contains no optimization
statement about any trial output. In particular it contains neither a
universal packing condition nor a lower bound on the resulting score.
-/

noncomputable section
namespace ForestBCR.Poly.Deletion.Spine
open Network Finset Pruning Pruning.Run Restoration Params Segments ForestBCR.Window
open Sheet Sheet.Children
open scoped Classical
variable {V D R J T C G : Type} [Fintype V] [Fintype R] [Fintype D] [LinearOrder D]
    {m : ℕ} {H : Run V (Fin m) D R} {k : Finset (Fin m) → Finset V → D}
    {L : List (Phase V (Fin m))} {c : Fin m → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] [Fintype T] [Fintype C] [Fintype G]
    {X : Finset (Finset (Fin m))} {y : GroupTrial.Data} {v : Ray.Tokens J T}
    {t : ℝ} {P : Finset (Fin m)}

def GroupsReady (H : Run V (Fin m) D R) (k : Finset (Fin m) → Finset V → D)
    (L : List (Phase V (Fin m))) (c : Fin m → ℝ) (S : Finset (D × Bool))
    (v : Ray.Tokens J T) (off : Ray.Windows) (y : GroupTrial.Data) :=
  ∃ (l : Lists H.G H.root H.x) (G : Type) (_ : Fintype G) (f : H.Family G)
    (p : f.Pieces l k L c S v (off.chosen v.fullLength)),
      p.failures = off.loss (off.optimum v.fullLength) ∧ GroupTrial.Prepared y f k L c p.bill

variable (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))

def Decorated (d : H.Traffic k L c S v) (X : Finset (Finset (Fin m))) (y : GroupTrial.Data) :=
  ∃ (C : Type) (_ : Fintype C) (s : H.Sheet k L C) (m₀ : s.Mosaic d.grid)
    (l : Lists H.G H.root H.x) (h : Family.Supplements H) (z : s.Owners l h)
    (axis : Ray.Axis),
      (d.marks hist hs ho hk m₀).fits axis ∧
      ListedWalks (d.walks hist hs ho hk m₀ z) X ∧
      GroupsReady H k L c S v (axis.windows ((d.marks hist hs ho hk m₀).loss z)) y

def Witness (X : Finset (Finset (Fin m))) (S : Finset (D × Bool))
    (hp : Good H k L c S X) (y : GroupTrial.Data) :=
  ∃ (J : Type) (_ : LinearOrder J) (_ : Fintype J) (b : H.Register k L S J)
    (r : b.Batch hist hs ho hk) (hx : r.Listed X)
    (d : H.Traffic k L c S (r.tokens hp hx)), Decorated hist hs ho hk d X y

variable [LinearOrder (Triple D)]

theorem duration (hp : Good H k L c S X) (hw : Witness hist hs ho hk X S hp y)
    (hd : DistanceTests H k L c S)
    (hdel : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t/(2-A))
    (hq : let F := edges m (GroupTrial.purchase m y)
          2*H.G.savedRank F L - price c F ≤ t)
    (ht : ∑ i ∈ H.picked k L c, (H.tripleTrial k L c).score i ≤ t) :
    H.DurationBound k L c t S := by
  obtain ⟨J,instJ,hJ,b,r,hx,d,C,hC,s,m₀,l,h,z,axis,ha,hp',l',G,hG,f,p,hfail,hready⟩ := hw
  obtain ⟨f₁,hf₁⟩ := r.first_account hp hx
  obtain ⟨f₂,hf₂⟩ := r.second_account hp hx
  let sub := (d.marks hist hs ho hk m₀).subdivision_tested z hist hs hk
    (r.restored hp hx) hp f₁ f₂ hf₁.le hf₂.le (d.walks hist hs ho hk m₀ z) hp' rfl ha
  exact duration_tested hist hs ho hk hd ht hdel sub p
    ((hready.prediction hist hs hk).trans hq) hfail

end ForestBCR.Poly.Deletion.Spine
end

