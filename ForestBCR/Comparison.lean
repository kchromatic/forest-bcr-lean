import ForestBCR.Optimum

/-!
# Comparing the three optimum values in Section 1.1

The undirected cut relaxation has a nonnegative variable per edge.
Capping the variables at one preserves every cut inequality. In particular
the minimum exists even with zero-cost edges and unbounded feasible sets.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype E] {G : Network V E D} {c : E → ℝ}

def Undirected (G : Network V E D) (u : E → ℝ) : Prop :=
  (∀ e, 0 ≤ u e) ∧ G.covers ∅ u

theorem Undirected.attains {u : E → ℝ} (hu : G.Undirected u) (hc : ∀ e, 0 ≤ c e) :
    ∃ z, G.Undirected z ∧ ∀ v, G.Undirected v → budget c z ≤ budget c v := by
  let L := Set.Icc (0 : E → ℝ) 1 ∩ {v | G.covers ∅ v}
  have cap (v : E → ℝ) (hv : G.Undirected v) : (fun e => min (v e) 1) ∈ L := by
    refine ⟨⟨fun e => le_min (hv.1 e) zero_le_one, fun e => min_le_right _ _⟩, ?_⟩
    intro U hU hsep
    let w (e : E) := if G.crosses U e then v e else 0
    have hw (e) : 0 ≤ w e := by
      unfold w
      split
      · exact hv.1 e
      · exact le_rfl
    apply (cap_sum w hw le_rfl (hv.2 U hU hsep)).trans_eq
    refine sum_congr rfl fun e _ => ?_
    unfold w
    split <;> simp
  have closed : IsClosed {v | G.covers ∅ v} := by
    have eq : {v | G.covers ∅ v} =
        ⋂ U : Finset V, ⋂ (_ : G.closed ∅ U), ⋂ (_ : G.separates U), {v | 1 ≤ G.load v U} := by
      ext v
      simp only [Set.mem_ofPred, Set.mem_iInter, covers]
    rw [eq]
    refine isClosed_iInter fun U => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_finsetSum _ fun e _ => ?_)
    by_cases h : G.crosses U e
    · simp only [h, ↓reduceIte]
      exact continuous_apply _
    · simp only [h, ↓reduceIte]
      exact continuous_const
  have compact : IsCompact L := isCompact_Icc.inter_right closed
  have cont : Continuous (budget c) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)
  obtain ⟨z,hz,hmin⟩ := compact.exists_isMinOn ⟨_,cap u hu⟩ cont.continuousOn
  refine ⟨z,⟨hz.1.1,hz.2⟩,fun v hv => (hmin (cap v hv)).trans ?_⟩
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hc e)

/-- Witnesses for U*, B* and OPT, with the two comparisons of Section 1.1. -/
theorem compare_optima [Fintype V] [Fintype D]
    (hs : G.feasible univ) (hc : ∀ e, 0 ≤ c e) :
    ∃ (u : E → ℝ) (x : Point E D V) (F : Finset E),
      G.Undirected u ∧ (∀ v, G.Undirected v → budget c u ≤ budget c v) ∧
      G.Valid id x ∧ (∀ y, G.Valid id y → budget c x.total ≤ budget c y.total) ∧
      G.feasible F ∧ G.forest F ∧ (∀ T, G.feasible T → price c F ≤ price c T) ∧
      budget c u ≤ budget c x.total ∧ budget c x.total ≤ price c F := by
  obtain ⟨F,hF,hg,hmin⟩ := hs.attains hc
  obtain ⟨y,hy,_,hp⟩ := hF.integral hc
  obtain ⟨x,hx,hopt⟩ := hy.attains hc
  have hu : G.Undirected x.total := ⟨hx.total_nonneg, hx.project ∅⟩
  obtain ⟨u,hv,hbest⟩ := hu.attains hc
  exact ⟨u,x,F,hv,hbest,hx,hopt,hF,hg,hmin,hbest _ hu,(hopt y hy).trans hp⟩

end ForestBCR.Network
