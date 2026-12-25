import ForestBCR.Accounting

/-!
# Shared cuts and a third part (Section 1.2)

The excess on the shared cut pays for the variation of the two assignments.
The load left after accounting for a maximizing demand pays for the overlap.
Both estimates hold in an individual phase, with no choice of tie breaking.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R}
    {U S T : Finset V} {i j : D}

omit [Fintype V] in
theorem Valid.share_identities (h : G.Valid root x) (i j : D) :
    (∑ r, max (x.p i r) (x.p j r)) = 1 + (∑ r, |x.p i r - x.p j r|) / 2 ∧
    (∑ r, min (x.p i r) (x.p j r)) = 1 - (∑ r, |x.p i r - x.p j r|) / 2 := by
  have mx (a b : ℝ) : max a b = (a + b + |a - b|)/2 := by
    rcases le_total a b with hab|hab
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]; ring
    · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]; ring
  have mn (a b : ℝ) : min a b = a + b - max a b := by
    linarith [max_add_min a b]
  simp only [mn, mx, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, sum_add_distrib, h.mass]
  constructor <;> ring

theorem Valid.shared_cut (h : G.Valid root x)
    (hi : splits U (G.first i) (G.second i)) (hj : splits U (G.first j) (G.second j)) :
    1 + (∑ r, |x.p i r - x.p j r|) / 2 ≤ G.load x.total U := by
  rw [← (h.share_identities i j).1, ← G.rows x U]
  exact sum_le_sum fun r _ => max_le (h.row U i hi r) (h.row U j hj r)

variable [Fintype D] {P : Finset E}

/-- U is shared and the other ends lie in different parts S and T. Even
if a third demand maximizes the share, its two parts miss one of U,S,T. -/
theorem Valid.third_part (h : G.Valid root x)
    (hu : U ∈ G.act P) (hs : S ∈ G.act P) (ht : T ∈ G.act P)
    (hus : U ≠ S) (hut : U ≠ T) (hst : S ≠ T)
    (hi : splits U (G.first i) (G.second i)) (hj : splits U (G.first j) (G.second j))
    (hsi : splits S (G.first i) (G.second i)) (htj : splits T (G.first j) (G.second j)) :
    let extra := (∑ A ∈ G.act P, G.load x.total A) - G.maxCharge x P
    1 - (∑ r, |x.p i r - x.p j r|) / 2 ≤ extra ∧
      1 ≤ (G.load x.total U - 1) + extra := by
  intro extra
  have bound (r : R) : 2 * peak (share x r) (G.separated P) + min (x.p i r) (x.p j r)
      ≤ ∑ A ∈ G.act P, G.rowLoad x r A := by
    have nn (A) : 0 ≤ G.rowLoad x r A := by
      refine sum_nonneg fun e _ => ?_
      split
      · exact add_nonneg (h.fwd r e) (h.rev r e)
      · exact le_rfl
    have u := (min_le_left (x.p i r) (x.p j r)).trans (h.row U i hi r)
    have s := (min_le_left (x.p i r) (x.p j r)).trans (h.row S i hsi r)
    have t := (min_le_right (x.p i r) (x.p j r)).trans (h.row T j htj r)
    rcases peak_mem (share x r) (G.separated P) with h0|⟨k,hk,hmax⟩
    · rw [h0,mul_zero,zero_add]
      exact u.trans (single_le_sum (f:=G.rowLoad x r) (fun A _ => nn A) hu)
    have hne := (mem_filter.mp hk).2
    let A := G.part P (G.first k)
    let B := G.part P (G.second k)
    have ha := G.mem_parts P (G.first k)
    have hb := G.mem_parts P (G.second k)
    have h1 : splits A (G.first k) (G.second k) := by
      simp only [A,splits,mem_part_iff_eq ha]; simp [Ne.symm hne]
    have h2 : splits B (G.first k) (G.second k) := by
      simp only [B,splits,mem_part_iff_eq hb]; simp [hne]
    obtain ⟨C,hc,hca,hcb,hload⟩ : ∃ C ∈ G.act P, C ≠ A ∧ C ≠ B ∧
        min (x.p i r) (x.p j r) ≤ G.rowLoad x r C := by
      by_cases hU : U ≠ A ∧ U ≠ B
      · exact ⟨U,hu,hU.1,hU.2,u⟩
      by_cases hS : S ≠ A ∧ S ≠ B
      · exact ⟨S,hs,hS.1,hS.2,s⟩
      exact ⟨T,ht,by grind,by grind,t⟩
    have sub : insert C ({A,B} : Finset (Finset V)) ⊆ G.act P := by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hc,mem_filter.mpr ⟨ha,k,h1⟩,mem_filter.mpr ⟨hb,k,h2⟩⟩
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun W _ _ => nn W))
    rw [sum_insert (by simp [hca,hcb]),sum_pair (show A ≠ B from hne),← hmax,two_mul,add_comm]
    exact add_le_add hload (add_le_add (h.row A k h1 r) (h.row B k h2 r))
  have b := sum_le_sum (s:=univ) (fun r _ => bound r)
  rw [sum_add_distrib, sum_comm (f:=fun r A => G.rowLoad x r A)] at b
  simp only [G.rows, (h.share_identities i j).2] at b
  change G.maxCharge x P + _ ≤ _ at b
  unfold extra
  constructor <;> linarith [h.shared_cut hi hj]

end ForestBCR.Network
