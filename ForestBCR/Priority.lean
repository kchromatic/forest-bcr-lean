import ForestBCR.Owners
/-! # A priority order common to the entire finite history -/
noncomputable section
namespace ForestBCR.Network
open scoped Classical
open Finset
variable {V E D R : Type} [Fintype V] [Fintype E] {G : Network V E D}
    {P Q : Finset E} {L : List (Phase V E)} {c x : E → ℝ}

theorem History.prefix (h : G.History x P c L) {p : Phase V E} (hp : p ∈ L) :
    P ⊆ p.prior := by
  induction h with
  | done => contradiction
  | @next P c t e L ht _ _ _ ih =>
    rcases List.mem_cons.mp hp with he|hl
    · rw [he]
    · exact (subset_insert _ _).trans (ih hl)

theorem History.chain (h : G.History x P c L) {p q : Phase V E} (hp : p ∈ L) (hq : q ∈ L) :
    p.prior ⊆ q.prior ∨ q.prior ⊆ p.prior := by
  induction h with
  | done => contradiction
  | next ht hpos hz tail ih =>
    rcases List.mem_cons.mp hp with rfl|hp
    · exact Or.inl ((History.next ht hpos hz tail).prefix hq)
    rcases List.mem_cons.mp hq with rfl|hq
    · exact Or.inr ((subset_insert _ _).trans (tail.prefix hp))
    exact ih hp hq

variable [Fintype D]
omit [Fintype E] in
theorem separated_anti (h : P ⊆ Q) : G.separated Q ⊆ G.separated P := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hi).2 ?_⟩
  apply part_eq
  exact part_grow h _ ((mem_part_iff_eq (G.mem_parts P (G.second i)) _).mpr he)

/-- Number of phases already past the meeting of i. This breaks
zero-duration ties in merger order. -/
def past (G : Network V E D) (L : List (Phase V E)) (i : D) :=
  L.toFinset.filter fun p => i ∉ G.separated p.prior

omit [Fintype E] in
theorem mem_past {i : D} {p : Phase V E} : p ∈ G.past L i ↔ p ∈ L ∧ i ∉ G.separated p.prior := by simp [past]

@[instance_reducible]
def priority (G : Network V E D) (L : List (Phase V E)) : LinearOrder D :=
  LinearOrder.lift' (fun i => toLex ((G.past L i).card,Fintype.equivFin D i))
    (fun _ _ h => (Fintype.equivFin D).injective (congrArg (fun z => (ofLex z).2) h))

theorem History.ordered (h : G.History x P c L) :
    letI := G.priority L
    G.Ordered L := by
  let := G.priority L
  intro p hp i hi j hj
  by_contra hn
  have hh : G.past L i ⊂ G.past L j := by
    refine ⟨?_,fun sub => (mem_past.mp (sub (mem_past.mpr ⟨hp,hn⟩))).2 hi⟩
    intro q hq
    obtain ⟨hl,hm⟩ := mem_past.mp hq
    refine mem_past.mpr ⟨hl,fun hjs => ?_⟩
    rcases h.chain hp hl with he|he
    · exact hn (separated_anti he hjs)
    · exact hm (separated_anti he hi)
  have he : i < j := Prod.Lex.left _ _ (card_lt_card hh)
  exact (not_lt_of_ge he.le) hj

theorem History.ordered_paths [Fintype R] {root : R → V} {z : Point E D R}
    (h : G.History z.total P c L) (hv : G.Valid root z) :
    letI := G.priority L
    ∃ u w : R → D → Finset (E ⊕ E) → ℝ,
      (∀ r, Routing.Packing G.src G.dst (arcs z r) (root r) G.first (increment (share z r)) (u r)) ∧
      (∀ r, Routing.Packing G.src G.dst (arcs z r) (root r) G.second (increment (share z r)) (w r)) ∧
      bill c u + bill c w + 2 * integrate L (G.NEphase root z) ≤
        integrate L (G.maxCharge z) + 2 * integrate L (G.Dphase root z) +
          2 * integrate L (G.fCharge root z) + 2 * (G.stats root z c L).excess := by
  let := G.priority L
  choose u hu using fun r => hv.owner_routes r G.first (fun i => Or.inl rfl)
  choose w hw using fun r => hv.owner_routes r G.second (fun i => Or.inr rfl)
  exact ⟨u,w,hu,hw,h.owner_cost hv h.ordered hu hw⟩
end ForestBCR.Network
