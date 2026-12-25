import ForestBCR.LocationClock
import ForestBCR.PortPosition

/-!
Physical suffixes on owner paths. An arc e on a directed route
contains every port of the corresponding separating locations, up
to and including their one-sided limits. Continuing from such a
port costs at most its depth plus the excess of the entire route.
-/
noncomputable section
namespace ForestBCR
open Network Finset Segments Routing
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {x c : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r a b v : V} {A : Finset (E ⊕ E)} {e : E ⊕ E}

namespace Network.Location
variable (d : Location G L) (hist : G.History x P c L)

include hist in
lemma whole (ha : splits d.part a r) (hb : ¬splits d.part b r) :
    G.routeHi L d.phase.prior d.part r a ≤ G.phi L a b := by
  have hh : G.projection L r a b ≤ G.phi L a b := by
    have hu := hist.stem_upper r b a
    rw [stem_comm G L r b a] at hu
    unfold projection; linarith [G.sep_identity L r a b]
  apply le_trans _ hh
  rw [routeHi,routeLo,hist.seen_exact d.onList]
  split
  next hr =>
    have ha' : a ∉ d.part := fun h => ha (iff_of_true h hr)
    have hb' : b ∈ d.part := (not_not.mp hb).mpr hr
    linarith only [G.projection_swap L r a b,d.before hist hr ha' hb']
  next hr =>
    have ha' : a ∈ d.part := by by_contra hn;exact ha (iff_of_false hn hr)
    have hb' : b ∉ d.part := fun h => hr ((not_not.mp hb).mp h)
    exact d.after hist ha' hr hb'

include hist in
lemma within (ha : splits d.part a r) (hv : splits d.part v r) (hb : ¬splits d.part b r)
    {t} (hl : G.routeLo L d.phase.prior d.part r v ≤ t)
    (hu : t ≤ G.routeHi L d.phase.prior d.part r v) :
    0 ≤ G.phi L r a - (G.phi L r v - t) ∧ G.phi L r a - (G.phi L r v - t) ≤ G.phi L a b := by
  have he := d.depth_eq hist ha hv
  have hm := hist.route_bounds d.active ha
  have hh := d.whole hist ha hb
  obtain ⟨hl',_⟩ := hm
  rw [depth,depth,d.position,d.position] at he
  simp only [routeHi,routeLo] at hl hu hh hl'
  by_cases hr : r ∈ d.part <;> simp only [hr,ite_true,ite_false] at he hl hu hh hl' <;>
    constructor <;> linarith

end Network.Location

omit [Fintype V] [Fintype E] in
lemma Routing.Route.after_edge (h : Route G.src G.dst r v A) (he : e ∈ A) :
    ∃ B, Route G.src G.dst r (G.dst e) B ∧ e ∉ B ∧ B ⊆ A := by
  let _ : DecidableEq (E ⊕ E) := fun _ _ => Classical.propDecidable _
  induction h with
  | stop => contradiction
  | @cons f Q tail nr fresh ih =>
    rcases mem_insert.mp he with h|h
    · subst f;exact ⟨Q,tail,fun h => fresh e h rfl,subset_insert _ _⟩
    obtain ⟨B,h₁,h₂,h₃⟩ := ih h
    exact ⟨B,h₁,h₂,h₃.trans (subset_insert _ _)⟩

namespace Segments

omit [Fintype E] in
lemma owner_paint (h : Route G.src G.dst r v A) (he : e ∈ A) (L : List (Phase V E))
    (depth q) :
    G.part (A.image und) (portPoint G L r e depth q) = G.part (A.image und) r := by
  obtain ⟨S,hs,hS⟩ := h.suffix he
  have hh := hS.part (image_mono _ hs)
  have hc : G.part (A.image und) (G.src e) = G.part _ (G.dst e) :=
    arc_eq (mem_image_of_mem und he)
  unfold portPoint atEdge
  rcases e with e|e <;> split
  · exact hc.symm.trans hh
  · exact hh
  · exact hh
  exact hc.symm.trans hh

omit [Fintype E] in
lemma to_head (G : Network V E D) (c : E → ℝ) (e : E ⊕ E) {s} (hs : Blend s) :
    link G c ((1-s)*arcCost c e) (atEdge G (und e) (Subdivision.start e s)) (site (G.dst e)) := by
  cases e with
  | inl e =>
    have h := link.edge G c e hs.1 hs.2 (le_refl 1)
    obtain ⟨S,hs',hx⟩ := h
    refine ⟨S,hs',fun T ht hS => ?_⟩
    obtain ⟨F,hF,hh⟩ := hx T ht hS
    refine ⟨F,hF,fun t hm => ?_⟩
    have hu := hh t hm
    simp only [atEdge,(ht.2 t hm).2,ite_true] at hu
    exact hu
  | inr e =>
    have h := (link.edge G c e le_rfl (sub_nonneg.mpr hs.2) (sub_le_self 1 hs.1)).symm
    rw [sub_zero] at h
    obtain ⟨S,hs',hx⟩ := h
    refine ⟨S,hs',fun T ht hS => ?_⟩
    obtain ⟨F,hF,hh⟩ := hx T ht hS
    refine ⟨F,hF,fun t hm => ?_⟩
    have hu := hh t hm
    simp only [atEdge,not_le.mpr (ht.2 t hm).1,ite_false] at hu
    exact hu

lemma owner_suffix (hist : G.History x P c L) (h : Route G.src G.dst r v A) (he : e ∈ A)
    {depth t : ℝ} (hd : depth ≤ t) (hφ : 0 < G.phi L (G.src e) (G.dst e))
    (hf : 0 ≤ G.phi L r (G.src e) - depth ∧
      G.phi L r (G.src e) - depth ≤ G.phi L (G.src e) (G.dst e)) :
    link G c (t + price (G.toll L r c) A) (portPoint G L r e depth) (site r) := by
  let z := fraction G L r e depth
  have hz : Blend z := ⟨div_nonneg hf.1 hφ.le,(div_le_one hφ).mpr hf.2⟩
  have hz' : z * G.phi L (G.src e) (G.dst e) = G.phi L r (G.src e) - depth :=
    div_mul_cancel₀ _ hφ.ne'
  obtain ⟨B,hB,hn,hs⟩ := h.after_edge he
  have hh : link G c (price (arcCost c) B) (site (G.dst e)) (site r) :=
    funds.base (B.image und) (ForestBCR.arc_price hist.cost_nonneg B)
      (fun _ _ _ => hB.part Subset.rfl)
  refine funds.modify (link.trans hist.cost_nonneg (to_head G c e hz) hh) ?_ (fun _ _ h => h)
  have he' := price_mono (hist.toll_nn r) (show insert e B ⊆ A from insert_subset he hs)
  rw [price,sum_insert hn] at he'
  have ht := hB.telescope (G.phi L r)
  rw [phi_root,sub_zero] at ht
  simp only [toll,sum_sub_distrib,ht] at he'
  have hu := mul_le_mul_of_nonneg_left (Segments.arc_price hist e) hz.1
  unfold price at he' ⊢
  linarith only [hu,hz',hd,he']

end Segments
end ForestBCR
