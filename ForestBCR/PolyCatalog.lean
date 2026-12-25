import ForestBCR.PolyRowTransfer

/-! # The finite data required from the paired path-list producer -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section

variable {n m d : ℕ} {X : Type} [Fintype X] {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}

def Names (D : H.Original X) (l : Catalog) (f : Fin d → X → Fin l.length) :=
  ∀ i x, 0 < D.centers.choose.wt i (some x) →
    let y := entry l (f i x)
    y.1.1 = i.val ∧ y.1.2 = (H.root (D.row x)).val ∧ edges m y.2 = D.path i x

def Represents (D : H.Original X) (z : DataSet) :=
  ∃ f, Names D z.1 f ∧ Distribution z.2
    (push D.centers.choose (fun i => Option.map (f i)))

def CatalogWitness [LinearOrder (Fin d)] (H : Run (Fin n) (Fin m) (Fin d) (Fin n))
    (L : List (Phase (Fin n) (Fin m))) (z : DataSet) :=
  ∃ u : Window.Lists H.G H.root H.x, (∀ a ∈ L, u.outside a.prior) ∧
    Represents (Ext.original (H:=H) u) z

end
end ForestBCR.Poly.Paired
