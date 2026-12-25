import ForestBCR.ScanChain

/-! # Rounded threshold shared by an ordered walk and all its branches -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Segments Deletion.Spine
open scoped Classical
attribute [local instance 5000] klassSpine
variable {n m k : ℕ} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
    (w : RatPoint m k n)


variable {R : Type} {S : Finset R} {point : R → ℝ → Fin n} {time : R → ℝ}
    {u : ℝ → Fin n} {l h : ℝ} {s : List R}
    {a : Anchor} {z : List Anchor}
    {J : Type} {I : Finset J} {cost : J → ℝ} {loc : J → Fin n}

lemma in_unit {w : ℝ} {P : ℝ → Finset (Fin m) → Prop} (hp : funds (realWeights c) w P) :
    funds (realWeights c) w (fun t S => t ≤ 1 ∧ P t S) := by
  obtain ⟨S,hS,h⟩ := hp
  refine ⟨S,hS,fun T hT hs => ?_⟩
  obtain ⟨F,hF,hf⟩ := h T hT hs
  exact ⟨F,hF,fun t ht => ⟨(hT.2 t ht).2,hf t ht⟩⟩

theorem joined (hc : ∀ i, 0 ≤ c i) (hp : OrderedLinks G (realWeights c) S time point)
    (he : ∀ i ∈ S, time i ≤ h)
    (hl : l ≤ h) (hs : ∀ i ∈ s, i ∈ S)
    (ha : ∀ i ∈ s, link G (realWeights c) (time i - l) u (point i))
    (ho : s.Pairwise (fun i j => time i ≤ time j))
    (hb : paints a u) (hz : List.Forall₂ paints z (s.map point))
    (hf : ∀ j ∈ I, funds (realWeights c) (cost j) (fun t N =>
      ∃ x ∈ u::s.map point, G.part N (loc j) = G.part N (x t))) :
    ∃ B ∈ walkMasks (request G c w) (a::z), ∃ t,
      View G (realWeights c) (u t) loc I (h-l + ∑ j ∈ I, cost j) (edges m B) := by
  have hw := chain_bound G c w hc hp he hl hs ha ho
  obtain ⟨t,B,N,⟨ht,rfl,hB⟩,hN,hp⟩ := same_threshold
    (Q:=fun j t N => ∃ x ∈ u::s.map point, G.part N (loc j) = G.part N (x t))
    (in_unit c hw) hf
  obtain ⟨b,hb',he'⟩ := walk_round G c w hb hz ht
  refine ⟨b,hb',t,?_⟩
  rw [he']
  refine ⟨N,fun j hj => ?_,hp⟩
  obtain ⟨x,hx,hx'⟩ := hN _ hj
  rcases List.mem_cons.mp hx with rfl|hx
  · exact enlarge hx' subset_union_right
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact (enlarge hx' subset_union_right).trans (enlarge (hB i hi).symm subset_union_left)

end ForestBCR.Poly.Scan
end
