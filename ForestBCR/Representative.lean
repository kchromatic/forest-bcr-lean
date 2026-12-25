import ForestBCR.Model

/-!
# Transfer from representative rows to Forest-BCR

Section 1.1 uses only the assignment, outward cut and aggregate edge
inequalities below. Rows are indexed by vertices, with zero rows available
for unused representatives. This formalizes the implication from those
inequalities, independently of the external LP's indexing conventions.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical

variable {V E D : Type} (G : Network V E D) [Fintype V] [Fintype D]

/-- Take the demands themselves as edges when forming terminal sets. -/
def demandGraph : Network V D D := ⟨G.first, G.second, G.first, G.second⟩

def demandComponent (i : D) : Finset V :=
  G.demandGraph.part univ (G.first i)

theorem endpoints_in_component (i : D) :
    G.first i ∈ G.demandComponent i ∧ G.second i ∈ G.demandComponent i := by
  have h := G.demandGraph.self_part univ (G.first i)
  exact ⟨h, (G.demandGraph.part_closed univ (G.first i) i (mem_univ i)).mp h⟩

variable [Fintype E]

/-- Only components containing a demand need assignments. In an outward
cut, the shore contains the representative and misses some terminal. -/
structure Representatives where
  fwd : V → E → ℝ
  rev : V → E → ℝ
  share : Finset V → V → ℝ
  paid : E → ℝ
  fwd_nn : ∀ r e, 0 ≤ fwd r e
  rev_nn : ∀ r e, 0 ≤ rev r e
  share_nn : ∀ i r, 0 ≤ share (G.demandComponent i) r
  mass : ∀ i, ∑ r, share (G.demandComponent i) r = 1
  outward : ∀ i r S, r ∈ S → ¬ G.demandComponent i ⊆ S →
    share (G.demandComponent i) r ≤ G.outgoing (fwd r) (rev r) S
  edge : ∀ e, ∑ r, (fwd r e + rev r e) ≤ paid e

namespace Representatives
variable {G} (a : G.Representatives)

/-- Reverse each row and copy the assignment of the entire component. -/
def point : Point E D V where
  fwd := a.rev
  rev := a.fwd
  p i := a.share (G.demandComponent i)

theorem valid : G.Valid id a.point := by
  refine ⟨a.rev_nn, a.fwd_nn, a.share_nn, a.mass, ?_⟩
  intro r i U hr hu
  have missing : ¬ G.demandComponent i ⊆ Uᶜ := by
    intro h
    obtain ⟨hf, hs⟩ := G.endpoints_in_component i
    exact hu.elim (mem_compl.mp (h hf)) (mem_compl.mp (h hs))
  apply (a.outward i r Uᶜ (mem_compl.mpr hr) missing).trans_eq
  refine sum_congr rfl fun e _ => ?_
  simp only [point, mem_compl, not_not, and_comm, add_comm]

theorem edge_bound (e : E) : a.point.total e ≤ a.paid e := by
  simpa only [point, Point.total, add_comm] using a.edge e

theorem toForestBCR {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) :
    G.Valid id a.point ∧ budget c a.point.total ≤ budget c a.paid :=
  ⟨a.valid, sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (a.edge_bound e) (hc e)⟩

end Representatives
end ForestBCR.Network
