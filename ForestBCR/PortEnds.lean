import ForestBCR.RayAssembly

/-! # Local walk data used for the winning offset -/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R C T J I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    [LinearOrder I] [Fintype I] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {c : E → ℝ}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {S : Finset (D × Bool)}

abbrev OTag := Option (Fin Params.g)
abbrev Owners (R D E : Type) := R × D × OTag × AP E × AP E

def OPath (o : Owners R D E) (side : Bool) : AP E :=
  if side then o.2.2.2.1 else o.2.2.2.2

namespace Sheet.Children
variable {b : Sheet.Children w I} {m : b.Marks} {x θ : ℝ}

def Active (b : Sheet.Children w I) (x : ℝ) (i : C) (t : T) :=
  b.lo i (b.name t) < x ∧ x < b.hi i (b.name t)

structure EndsAt (m : b.Marks) (c : E → ℝ) (x θ : ℝ) where
  stop : T → ℝ → V
  offer : T → Set (ℝ → V)
  cost : T → ℝ
  price : ∀ t, cost t ≤ if (v.v t).full then (1+θ)*(v.v t).l + (v.v t).v else B'*(v.v t).l
  piece : ∀ t, funds c (cost t) (fun u N =>
    H.holder N (w.label t) = H.G.part N (stop t u) ∧
    ∀ f ∈ offer t, H.G.part N (f u) = H.G.part N (stop t u))
  direct : ∀ t, (v.v t).full → (∀ i, b.Active x i t → ¬ m.present i t) →
    stop t = site (H.root (w.row t))
  parent : ∀ i t e u, b.Active x i t → b.hit i t = some e → w.cross i u = some e →
    stop t ∈ offer u ∧ (v.v t).l < (v.v u).l

structure OnOwners (a : s.Owners l h) (z : EndsAt m c x θ) : Prop where
  onPath : ∀ i t e j Q, b.Active x i t → b.hit i t = some e → (a i).traffic (j,Q) e ≠ 0 →
    ∀ q, 0 < q → q ≤ 1 → H.G.part (Q.image und) (z.stop t q) =
      H.G.part (Q.image und) (H.root (s.row i))
  wins : ∀ i t e j Q, b.Active x i t → b.hit i t = some e → (a i).traffic (j,Q) e ≠ 0 →
    H.G.meetTime L j < (v.v t).l →
    (a i).tag = none ∧ (a i).side = true ∧
      link H.G c (H.G.meetTime L j + H.excessPrice L (s.row i) c Q) (z.stop t)
        (site (H.root (s.row i)))

end Sheet.Children
end ForestBCR.Pruning.Run
end
