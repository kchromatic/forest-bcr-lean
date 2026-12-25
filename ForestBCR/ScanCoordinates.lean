import ForestBCR.ScanAssemble

/-! # Exact binary coordinates at every rational sample of an encoded path -/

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
  {r i : Fin n} {u : Anchor} {y : Sample H.G L (H.root r)}
  {J : Type} [LinearOrder J] [Fintype J] {S : Finset (Fin d × Bool)}
  {e : H.Register k L S J} {j : J}
  {l : PathData} {f : Trace H.G (realWeights c) L (H.root (e.row j)) (H.loc (e.label j))}

omit [LinearOrder (Fin d)] in
lemma anchor_paints (h : At u y) : paints u y.paint := by
  intro t
  rw [h.left,h.right,h.coord]
  simp only [Sample.paint,between]
  split <;> rfl

include hg hw hr in
omit [LinearOrder (Fin d)] in
lemma level_anchor (h : At u y) :
    (level (request G c p) u.1 u.2.1 r.val u.2.2 : ℝ) = y.pt.z := by
  rw [h.left,h.right,level_eq G c p hw,h.coord,← hg]
  have hh : y.pt.z = altitude H.G L y.a y.b (H.root r) y.t := h.geodesic.height
  exact (congrArg (fun x => altitude H.G L y.a y.b x y.t) (congrFun hr r).symm).trans hh.symm

include hord hg hx hr hw hist hs hk hc in
lemma point_anchor (h : At u y) (v : Fin n) :
    let w := readPoint (request G c p) r.val v.val u
    (w.1 : ℝ) = y.pt.along v ∧ (w.2.1 : ℝ) = y.pt.z - y.pt.shared v ∧
    (w.2.2 : ℝ) = Sample.distance (realWeights c) (Previous.cap H k L r) y v := by
  subst ord
  have hh := point_eq G c p hw hg hx hr hc y.a y.b r v u.2.2 hs hk
  have hd := Subdivision.project hist h.geodesic v
  dsimp only [readPoint] at hh ⊢
  rw [h.left,h.right]
  rw [h.coord,← hg] at hh
  rw [← hg,hd.1,hd.2,congrArg (fun z => progress H.G L y.a y.b z v y.t) (congrFun hr r),
    congrArg (fun z => off H.G L y.a y.b z v y.t) (congrFun hr r)]
  exact ⟨hh.1,hh.2.1,hh.2.2⟩

lemma sample_get {α β : Type} (l : List α) (F : α → β) (u : α) (v : β) {t : ℕ}
    (ht : t < l.length) :
    (l.map F).getD t v = F (l.getD t u) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map];exact ht),List.getElem_map,
    List.getD_eq_getElem _ _ ht]

end ForestBCR.Poly.Scan
end
