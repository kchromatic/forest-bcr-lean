import ForestBCR.Optimum

/-!
# Forest-BCR ratios with positive LP optimum

The two optima, the graph, and the witness for the LP are quantified
together. A single edge of cost one realizes the ratio one.
-/
noncomputable section
namespace ForestBCR
open Finset Network
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]

def Optima (G : Network V E D) (c : E → ℝ) (x : Point E D V) (F : Finset E) :=
  (∀ e, 0 ≤ c e) ∧ G.Valid id x ∧ 0 < budget c x.total ∧
  (∀ y, G.Valid id y → budget c x.total ≤ budget c y.total) ∧
  G.feasible F ∧ G.forest F ∧ ∀ T, G.feasible T → price c F ≤ price c T

def forestRatios : Set ℝ := {z |
  ∃ (V E D : Type) (_ : Fintype V) (_ : Fintype E) (_ : Fintype D)
    (G : Network V E D) (c : E → ℝ) (x : Point E D V) (F : Finset E),
    Optima G c x F ∧ z = price c F / budget c x.total}

theorem forest_upper : (2 - (1:ℝ)/114847) ∈ upperBounds forestRatios := by
  rintro _ ⟨V,E,D,hV,hE,hD,G,c,x,F,⟨hc,hx,hb,_,_,_,hl⟩,rfl⟩
  obtain ⟨T,ht,_,hp⟩ := hx.sharp hc
  exact (div_le_iff₀ hb).mpr ((hl _ ht).trans hp)

/-- A unit-cost edge and the demand joining its endpoints witness nonemptiness. -/
theorem one_mem_forestRatios : (1:ℝ) ∈ forestRatios := by
  let G : Network Bool Unit Unit := ⟨fun _ => false, fun _ => true, fun _ => false, fun _ => true⟩
  let c : Unit → ℝ := fun _ => 1
  have hc : ∀ e, 0 ≤ c e := fun _ => zero_le_one
  have hs : G.feasible univ := by
    intro U hU hsep
    obtain ⟨i,hi⟩ := hsep
    exact hi (hU () (mem_univ _))
  obtain ⟨F,x,hf,hg,hx,hmin,hopt,hub,_,_⟩ := Network.integrality_gap hs hc
  have hcov := hx.project ∅ {false} (by simp [Network.closed])
    (show G.separates {false} from ⟨(),by simp [splits,G]⟩)
  have hlo : (1:ℝ) ≤ budget c x.total := by
    simpa [Network.load, budget, G, c, Network.crosses, splits] using hcov
  have hhi : price c F ≤ 1 := (hmin _ hs).trans (by simp [price,c])
  have hp := lt_of_lt_of_le zero_lt_one hlo
  refine ⟨Bool,Unit,Unit,inferInstance,inferInstance,inferInstance,G,c,x,F,
    ⟨hc,hx,hp,hopt,hf,hg,hmin⟩,?_⟩
  symm
  rw [div_eq_iff hp.ne',one_mul]
  exact le_antisymm (hhi.trans hlo) hub

/-- The supremum over all finite feasible instances with positive LP optimum. -/
theorem forest_bcr_gap :
    IsLUB forestRatios (sSup forestRatios) ∧
    sSup forestRatios ≤ 2 - (1:ℝ)/114847 ∧
    sSup forestRatios ≤ 2 - (1:ℝ)/115000 ∧ sSup forestRatios < 2 := by
  have hn : forestRatios.Nonempty := ⟨_,one_mem_forestRatios⟩
  have hu := isLUB_csSup hn ⟨_,forest_upper⟩
  have hl := hu.2 forest_upper
  exact ⟨hu,hl,hl.trans (by norm_num),hl.trans_lt (by norm_num)⟩

end ForestBCR
