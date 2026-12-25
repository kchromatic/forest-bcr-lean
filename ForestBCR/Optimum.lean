import ForestBCR.Cap
import ForestBCR.Gap

/-!
Cost minima and ratios for the original LP. Capping the capacities
allows optimization in a compact box. This is an existence argument
over the reals, independent of any algorithmic LP theorem.
-/
noncomputable section
namespace ForestBCR
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype E] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R} {c : E → ℝ}

namespace LP
abbrev Box (E D R : Type) := (R × (E ⊕ E) ⊕ D × R) → ℝ
def vec (x : Point E D R) : Box E D R := Sum.elim (fun p => arcs x p.1 p.2) (fun p => x.p p.1 p.2)
def pt (v : Box E D R) : Point E D R :=
  ⟨fun i e => v (.inl (i,.inl e)),fun i e => v (.inl (i,.inr e)),fun i r => v (.inr (i,r))⟩

lemma bounded (hx : G.Valid root x) : vec x.capped ∈ Set.Icc (0:Box E D R) 1 := by
  constructor
  · rintro (⟨r,e⟩|⟨i,r⟩)
    · exact hx.capped.arc_nn r e
    · exact hx.p i r
  · rintro (⟨r,e|e⟩|⟨i,r⟩)
    · exact min_le_right _ _
    · exact min_le_right _ _
    · exact hx.max_p i r

omit [Fintype R] in
lemma cont_out (G : Network V E D) (r : R) (U) :
    Continuous (fun v : Box E D R => G.outgoing ((pt v).fwd r) ((pt v).rev r) U) := by
  refine continuous_finsetSum _ fun e _ => ?_
  by_cases hl : G.left e ∈ U <;> by_cases hr : G.right e ∈ U <;>
    simp [hl,hr,pt] <;> first | exact continuous_const | exact continuous_apply _

lemma feasible_closed (G : Network V E D) (root : R → V) :
    IsClosed {v : Box E D R | G.Valid root (pt v)} := by
  let L : Set (Box E D R) := (⋂ r, ⋂ e, {v | 0 ≤ (pt v).fwd r e}) ∩
    (⋂ r, ⋂ e, {v | 0 ≤ (pt v).rev r e}) ∩ (⋂ i, ⋂ r, {v | 0 ≤ (pt v).p i r}) ∩
    (⋂ i, {v | ∑ r, (pt v).p i r = 1}) ∩
    (⋂ r, ⋂ i, ⋂ U : Finset V, ⋂ (_ : root r ∉ U), ⋂ (_ : G.meet U i),
      {v | (pt v).p i r ≤ G.outgoing ((pt v).fwd r) ((pt v).rev r) U})
  have he : {v : Box E D R | G.Valid root (pt v)} = L := by
    ext z
    simp only [Set.mem_ofPred_eq,L,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨⟨⟨h.fwd,h.rev⟩,h.p⟩,h.mass⟩,h.cut⟩,
      fun ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩ => ⟨ha,hb,hc,hd,he⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_apply _)
  · exact isClosed_iInter fun _ => isClosed_eq (continuous_finsetSum _ fun _ _ =>
      continuous_apply _) continuous_const
  · exact isClosed_iInter fun r => isClosed_iInter fun _ => isClosed_iInter fun U =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (cont_out G r U)

lemma cont_cost (c : E → ℝ) :
    Continuous (fun v : Box E D R => budget c (pt v).total) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (continuous_apply _).add (continuous_apply _))

end LP

theorem Network.Valid.attains (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e) :
    ∃ z, G.Valid root z ∧ ∀ y, G.Valid root y → budget c z.total ≤ budget c y.total := by
  let L := Set.Icc (0:LP.Box E D R) 1 ∩ {v | G.Valid root (LP.pt v)}
  have hm : IsCompact L := isCompact_Icc.inter_right (LP.feasible_closed G root)
  obtain ⟨z,hz,hmin⟩ := hm.exists_isMinOn ⟨LP.vec x.capped,LP.bounded hv,hv.capped⟩
    (LP.cont_cost c).continuousOn
  exact ⟨_,hz.2,fun y hy =>
    (hmin (show LP.vec y.capped ∈ L from ⟨LP.bounded hy,hy.capped⟩)).trans (y.cap_value hc)⟩

omit [Fintype R] in
theorem Network.feasible.attains {S : Finset E} (hs : G.feasible S) (hc : ∀ e, 0 ≤ c e) :
    ∃ F, G.feasible F ∧ G.forest F ∧ ∀ T, G.feasible T → price c F ≤ price c T := by
  let L := univ.filter G.feasible
  obtain ⟨T,ht,hmin⟩ := L.exists_min_image (price c) ⟨S,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  obtain ⟨F,hF,hg,hh⟩ := prune_cost hc (mem_filter.mp ht).2
  exact ⟨F,hF,hg,fun Z hz => hh.trans (hmin Z (mem_filter.mpr ⟨mem_univ _,hz⟩))⟩

omit [Fintype R] in
theorem Network.integrality_gap [Fintype V] [Fintype D]
    (hs : G.feasible univ) (hc : ∀ e, 0 ≤ c e) :
    ∃ (F : Finset E) (x : Point E D V), G.feasible F ∧ G.forest F ∧ G.Valid id x ∧
      (∀ T, G.feasible T → price c F ≤ price c T) ∧
      (∀ y, G.Valid id y → budget c x.total ≤ budget c y.total) ∧
      budget c x.total ≤ price c F ∧ price c F ≤ (2 - (1:ℝ)/114847) * budget c x.total ∧
      (0 < budget c x.total → price c F / budget c x.total ≤ 2 - (1:ℝ)/115000) := by
  obtain ⟨F,hF,hg,hmin⟩ := hs.attains hc
  obtain ⟨y,hy,_,hp⟩ := hF.integral hc
  obtain ⟨x,hx,hopt⟩ := hy.attains hc
  obtain ⟨T,ht,_,hb⟩ := hx.sharp hc
  have hh := (hmin T ht).trans hb
  exact ⟨F,x,hF,hg,hx,hmin,hopt,(hopt y hy).trans hp,hh,
    fun hp => (div_le_iff₀ hp).mpr (by linarith)⟩
end ForestBCR
