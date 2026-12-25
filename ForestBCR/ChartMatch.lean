import ForestBCR.ChartTrace
/-! # Exact matching under appending a vertex or an edge coordinate -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning Subdivision
open Scan (Anchor anchorEnc)
open scoped Classical
noncomputable section
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {L : List (Phase (Fin n) (Fin m))}
  {c x : Fin m → ℝ} {i r : Fin n} {P : Finset (Fin m)} {l : PathData} {f : Trace G c L r i}
  {y : Sample G L r} {w : ℝ} {b : Anchor} {v : ℚ}

theorem home_at (hist : G.History x P c L) (r i : Fin n) :
    At (home i.val) (Sample.vertex hist r i) := by
  refine ⟨rfl,rfl,by simp [home,Sample.vertex],⟨(Sample.vertex hist r i).short,?_,Or.inl ⟨rfl,?_⟩⟩⟩
  · simp [Sample.vertex,phi_root]
  simp [Sample.vertex]

theorem beginning (hist : G.History x P c L) (r i : Fin n) :
    Matches [] (Trace.beginAt hist r i) := by
  refine ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
  rintro t ht
  obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
  exact home_at hist r i

theorem read_next (l : PathData) (i : ℕ) (u : Piece) :
    readAt i (l ++ [u]) (l.length+1) = u.2 := by
  simp only [readAt,List.map_append,List.map_singleton,← List.cons_append]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

theorem Matches.push (h : Matches l f) (s : f.Step y w) (ha : At b y) (hv : (v:ℝ) = w) :
    Matches (l ++ [(v,b)]) (f.push s) := by
  refine ⟨by simp [Trace.push,h.cells],?_,?_⟩
  · intro j hj
    change j < f.n+1 at hj
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hs
    · simp only [Trace.push,lt_self_iff_false,ite_false]
      rw [List.getD_append_right _ _ _ _ (by rw [h.cells]),h.cells,Nat.sub_self]
      exact hv
    · simp only [Trace.push,hs,ite_true]
      rw [List.getD_append _ _ _ _ (by rwa [h.cells])]
      exact h.payment j hs
  intro j hj
  change j ≤ f.n+1 at hj
  rcases Nat.eq_or_lt_of_le hj with rfl|hs
  · simp only [Trace.push,Nat.not_succ_le_self,ite_false]
    rw [← h.cells, read_next]
    exact ha
  have ht := Nat.le_of_lt_succ hs
  simp only [Trace.push,ht,ite_true,readAt,List.map_append,← List.cons_append]
  rw [List.getD_append _ _ _ _ (by simp [h.cells,hs])]
  exact h.samples _ ht

def nodeAt (a : Request) (j : ℕ) (s : ℚ) : Anchor :=
  ((ends a j).1,(ends a j).2,param a j s)

theorem node_at (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    (hist : G.History x P (realWeights c) L) (r : Fin n) (e : Fin m ⊕ Fin m) (s : ℚ)
    (hs : Blend (s:ℝ)) :
    At (nodeAt (request G c p) (Flow.number G c p e).val s)
      (Subdivision.point hist r e hs) := by
  rw [nodeAt,ends_eq]
  exact ⟨rfl,rfl,param_eq G c p _ _,(Node.edge_node hist (G.left (und e))
    (G.right (und e)) r (start_mem e hs)).choose_spec⟩

end
end ForestBCR.Poly.Chart
