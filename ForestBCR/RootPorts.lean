import ForestBCR.Window

/-! # The two lists and the total loss of matches at a root part -/
noncomputable section
namespace ForestBCR.Window
open Finset Network Routing
open scoped Classical

abbrev AP (E : Type) := Finset (E ⊕ E)

structure Lists {V E D R : Type} [Fintype E] [Fintype D] [LinearOrder D]
    (G : Network V E D) (root : R → V) (x : Point E D R) where
  a : R → D → V
  b : R → D → V
  ends : ∀ r i, Ends G i (a r i) (b r i)
  u : R → D → AP E → ℝ
  w : R → D → AP E → ℝ
  hu : ∀ r, Packing G.src G.dst (arcs x r) (root r) (a r) (increment (share x r)) (u r)
  hw : ∀ r, Packing G.src G.dst (arcs x r) (root r) (b r) (increment (share x r)) (w r)

variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D]
    {G : Network V E D} {root : R → V} {x : Point E D R} {L : List (Phase V E)}
    {c : E → ℝ} {P : Finset E}

namespace Lists
variable (d : Lists G root x)
def outside (P : Finset E) :=
  ∀ r, ∀ i ∈ G.separated P, d.a r i ∉ G.part P (root r)

theorem orientation [Fintype R] (hist : G.History x.total P c L) (hv : G.Valid root x) :
    ∃ d : Lists G root x, ∀ a ∈ L, d.outside a.prior := by
  let first (r : R) (i : D) := ∀ a ∈ L, i ∈ G.separated a.prior →
    G.first i ∉ G.part a.prior (root r)
  have both (r i) (h : ¬first r i) (a) (ha : a ∈ L) (hi : i ∈ G.separated a.prior) :
      G.second i ∉ G.part a.prior (root r) := by
    unfold first at h
    push Not at h
    obtain ⟨b,hb,hb',hv⟩ := h
    intro hs
    rcases hist.chain ha hb with h|h
    · exact (mem_filter.mp hb').2 ((part_eq hv).trans (part_eq (part_grow h _ hs)).symm)
    exact (mem_filter.mp hi).2 ((part_eq (part_grow h _ hv)).trans (part_eq hs).symm)
  let a (r i) := if first r i then G.first i else G.second i
  let b (r i) := if first r i then G.second i else G.first i
  choose u hu using fun r => hv.owner_routes r (a r) (by intro i;unfold a;split <;> simp)
  choose w hw using fun r => hv.owner_routes r (b r) (by intro i;unfold b;split <;> simp)
  have he (r i) : Ends G i (a r i) (b r i) := by by_cases h : first r i <;> simp [Ends,a,b,h]
  refine ⟨⟨a,b,he,u,w,hu,hw⟩,?_⟩
  intro t ht r i hi
  change a r i ∉ _
  unfold a
  split
  next h => exact h t ht hi
  next h => exact both r i h t ht hi

def shore (G : Network V E D) (root : R → V) (r : R) (P : Finset E) :=
  (G.part P (root r))ᶜ
def visitors (r : R) (P : Finset E) :=
  univ.filter fun i => d.b r i ∈ shore G root r P
def arrivals (r : R) (P : Finset E) :=
  traffic G.src G.dst (shore G root r P) (d.w r) (d.visitors r P)
def seats (r : R) (P : Finset E) :=
  traffic G.src G.dst (shore G root r P) (d.u r) (G.separated P)
def doors (G : Network V E D) (root : R → V) (x : Point E D R) (r : R) (P : Finset E)
    (e : E ⊕ E) :=
  Pruning.leaves (shore G root r P) (G.src e) (G.dst e) * arcs x r e
def matched (r : R) (P : Finset E) (i : D) (B : AP E) (j : D) (A : AP E) :=
  Ports.couple (doors G root x r P) (d.arrivals r P) (d.seats r P) (i,B) (j,A)

theorem positive (r P i B j A) : 0 ≤ d.matched r P i B j A :=
  Ports.nonneg ((d.hw r).traffic_load _ _) ((d.hu r).traffic_load _ _) _ _

theorem uses {r i B j A} (h : d.matched r P i B j A ≠ 0) :
    d.w r i B ≠ 0 ∧ d.u r j A ≠ 0 ∧
      ∃ e ∈ B, e ∈ A ∧ G.src e ∉ G.part P (root r) := by
  obtain ⟨e,he,hf⟩ := Ports.support h
  obtain ⟨hw,h₁,h₂,_⟩ := traffic_support he
  obtain ⟨hu,h₃,_⟩ := traffic_support hf
  exact ⟨hw,hu,e,h₁,h₃,mem_compl.mp h₂⟩

omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem free (G : Network V E D) (root : R → V) (r P) : root r ∉ shore G root r P := by
  exact fun h => mem_compl.mp h (G.self_part ..)

theorem row (r P i B) : ∑ j, ∑ A, d.matched r P i B j A ≤ d.w r i B := by
  have hh := Ports.row ((d.hw r).traffic_load (d.visitors r P) (shore G root r P))
    ((d.hu r).traffic_load (G.separated P) _) (i,B)
  rw [Fintype.sum_prod_type,(d.hw r).traffic_amount (S:=d.visitors r P) (free G root r P)
    (fun j hj => (mem_filter.mp hj).2)] at hh
  exact hh.trans (by split;exact le_rfl;exact (d.hw r).nn ..)

theorem col (r P j A) : ∑ i, ∑ B, d.matched r P i B j A ≤ d.u r j A := by
  have hh := Ports.col ((d.hw r).traffic_load (d.visitors r P) (shore G root r P))
    ((d.hu r).traffic_load (G.separated P) _) (j,A)
  rw [Fintype.sum_prod_type] at hh
  apply hh.trans
  by_cases hu : d.u r j A = 0
  · simp [traffic,hu]
  by_cases h : ∃ f, Port G.src G.dst (shore G root r P) A f
  · have hh (e) : ticket G.src G.dst (shore G root r P) A e ↔ e = h.choose :=
      ⟨fun ⟨_,he⟩ => he,fun he => ⟨h,he⟩⟩
    by_cases hj : j ∈ G.separated P
    · simp [traffic,hh,hj]
    · simpa [traffic,hj] using (d.hu r).nn j A
  have hh (e) : ¬ticket G.src G.dst (shore G root r P) A e := fun ⟨he,_⟩ => h he
  simpa [traffic,hh] using (d.hu r).nn j A

def unused (r : R) (i : D) (P : Finset E) :=
  if G.part P (root r) ∈ G.act P then
    ∑ B, ((∑ e, d.arrivals r P (i,B) e) - ∑ j, ∑ A, d.matched r P i B j A)
  else 0

theorem unused_nn (r i P) : 0 ≤ d.unused r i P := by
  unfold unused
  split
  · apply sum_nonneg
    intro B _
    have hh := Ports.row ((d.hw r).traffic_load (d.visitors r P) (shore G root r P))
      ((d.hu r).traffic_load (G.separated P) _) (i,B)
    rw [Fintype.sum_prod_type] at hh
    exact sub_nonneg.mpr hh
  · exact le_rfl

theorem conservation {r i} (h : allowance G i (root r) P) :
    d.unused r i P = increment (share x r) i - ∑ B, ∑ j, ∑ A, d.matched r P i B j A := by
  have hi : i ∈ d.visitors r P := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,mem_compl.mpr (fun hm => ?_)⟩
    have hh := part_eq hm
    rcases d.ends r i with ⟨_,he⟩|⟨he,_⟩
    · rw [he] at hh; exact h.2.2.2 hh.symm
    · rw [he] at hh; exact h.2.2.1 hh.symm
  rw [unused,ite_eq_left h.2.1,sum_sub_distrib]
  simp only [arrivals,(d.hw r).traffic_amount (free G root r P)
    (S:=d.visitors r P) (fun j hj => (mem_filter.mp hj).2),ite_eq_left hi,(d.hw r).amount]


variable [Fintype R]
theorem root_loss (hv : G.Valid root x) (hd : d.outside P) (ho : G.PrefixAt P)
    {r} (ha : G.part P (root r) ∈ G.act P) :
    ∑ i, d.unused r i P ≤ G.toward root x (G.part P (root r)) r -
      peak (share x r) (G.separated P) := by
  have hh := Ports.deficit ((d.hw r).traffic_load (d.visitors r P) (shore G root r P))
      ((d.hu r).traffic_load (G.separated P) _)
  rw [(d.hu r).traffic_mass (free G root r P) (S:=G.separated P)
    (fun i hi => mem_compl.mpr (hd r i hi)), sum_increment (p:=share x r) (fun i => hv.p i r) ho] at hh
  simp only [Fintype.sum_prod_type] at hh
  rw [toward,ite_eq_left (G.self_part ..),← arcs_out]
  simpa only [unused,ite_eq_left ha] using! hh

theorem phase_loss (hv : G.Valid root x) (hd : d.outside P) (ho : G.PrefixAt P) :
    ∑ r, ∑ i, d.unused r i P ≤ G.fCharge root x P := by
  have hx (U) (hu : U ∈ G.act P) :
      ∑ r, (if G.part P (root r) = U then ∑ i, d.unused r i P else 0) ≤
          G.forward root x U - 1 := by
    obtain ⟨hm,k,hk⟩ := mem_filter.mp hu
    have hl : k ∈ G.separated P := mem_filter.mpr ⟨mem_univ _,fun he =>
      hk (by rw [mem_part_iff_eq hm,mem_part_iff_eq hm,he])⟩
    rw [← hv.mass k,forward,← sum_sub_distrib]
    apply sum_le_sum
    intro r _
    split
    next ht =>
      subst U
      exact (d.root_loss hv hd ho hu).trans (sub_le_sub le_rfl (le_peak hl))
    next => exact sub_nonneg.mpr (hv.fwd_opposite (split_opposite hk _))
  apply le_trans _ (sum_le_sum hx)
  rw [sum_comm (s:=G.act P)]
  apply sum_le_sum
  intro r _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  next h => simp [unused,h]

theorem total_loss (hv : G.Valid root x) (hist : G.History x.total P c L)
    (hd : ∀ a ∈ L, d.outside a.prior) (ho : G.Ordered L) :
    ∑ r, ∑ i, integrate L (d.unused r i) ≤ integrate L (G.fCharge root x) := by
  induction hist with
  | done => simp [integrate]
  | next ht _ _ _ ih =>
    have hh := d.phase_loss hv (hd _ (List.mem_cons_self ..)) (ho _ (List.mem_cons_self ..))
    have hj := ih (fun a ha => hd a (List.mem_cons_of_mem _ ha))
      (fun a ha => ho a (List.mem_cons_of_mem _ ha))
    simp only [integrate,List.map_cons,List.sum_cons,sum_add_distrib,← mul_sum] at hj ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left hh ht) hj

end Lists
end ForestBCR.Window

