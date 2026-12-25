import ForestBCR.PolyBidProof
import ForestBCR.PolyBinary

/-!
# Realizing all attachments in the first center trial

Given an arbitrary mask of centers already purchased, the deterministic
machine computes every best bid, chooses physical attachments, and realizes
the sum of bids less the price of the centers. This isolates the remaining
work for that trial: constructing the center list from the LP and making
the conditional-expectation selection on that list.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Run
open scoped Classical

theorem center_bits {A : Request → Mask} (ht : ComputableInPolyTime A requestEnc maskEnc) :
    BitTime ((fun a => buyAttachments a (A a)) ∘ unpack) binaryRequest :=
  bit_time ((buyAttachments_time id' ht).comp unpack_time)

noncomputable section

local instance (priority := 5000) klassCenter {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) (s : Mask) {L : List (Phase (Fin n) (Fin m))}
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}

def attachment (i : Fin d) : Finset (Fin m) :=
  edges m (attach (request G c p) s i.val)

theorem buyAttachments_eq :
    edges m (buyAttachments (request G c p) s) =
      edges m s ∪ univ.biUnion (attachment G c p s) := by
  have hm : (request G c p).1.2.length = m := by simp [request,config]
  have hd : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  ext e
  rw [buyAttachments,hm,hd,List.map_range_eq_ofFn]
  simp only [edges,mem_filter,mem_univ,true_and,List.getD_ofFn,List.any_eq_true,
    mem_union,List.mem_range,Bool.or_eq_true,mem_biUnion,attachment]
  refine or_congr_right ?_
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨_,i.isLt,h⟩⟩

theorem computed_bids [Nonempty (Fin d)] (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (hw : observe (clock (request G c p)) = phases L)
    (hist : G.History p.real.total ∅ (realWeights c) L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L →
    let F := edges m (buyAttachments (request G c p) s)
    (∑ i, bid G (realWeights c) L i (edges m s)) - price (realWeights c) (edges m s) ≤
      2 * G.savedRank F L - price (realWeights c) F := by
  let _ := priorityOrder (request G c p) d
  intro _ hs
  let T := attachment G c p s
  let B := edges m s
  let S := B ∪ univ.biUnion T
  let b i := bid G (realWeights c) L i B
  let paid (i : Fin d) (v : Fin n) :=
    reaches G (B ∪ T i) i v ∧ b i = rootCredit G L i v - price (realWeights c) (T i)
  let J := univ.filter (fun i => ∃ v, paid i v)
  have ex (i) : ∃ v, i ∈ J → paid i v := by
    by_cases h : i ∈ J
    · obtain ⟨v,hv⟩ := (mem_filter.mp h).2
      exact ⟨v,fun _ => hv⟩
    exact ⟨G.first i,fun h' => (h h').elim⟩
  choose v hv using ex
  have hhist : H.G.History p.real.total ∅ (realWeights c) L := by rw [hg];exact hist
  have hreach (i) (hi : i ∈ J) : reaches H.G S i (v i) := by
    rw [hg]
    exact (hv i hi).1.mono (union_subset_union_right (subset_biUnion_of_mem T (mem_univ i)))
  have hr := integrated_rank (H:=H) (S:=S) hhist hs.covers v J hreach
  rw [hg] at hr
  have hsum : ∑ i, b i + ∑ i, price (realWeights c) (T i) =
      ∑ i ∈ J, rootCredit G L i (v i) := by
    rw [← sum_add_distrib,show J = univ.filter (fun i => ∃ v, paid i v) from rfl,sum_filter]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : ∃ u, paid i u
    · rw [ite_eq_left h]
      exact eq_sub_iff_add_eq.mp (hv i (mem_filter.mpr ⟨mem_univ _,h⟩)).2
    · have h₀ : b i = 0 ∧ T i = ∅ := (attach_spec G c p s i hc hw).resolve_right h
      rw [ite_eq_right h,h₀.1,h₀.2]
      simp [price]
  have hcost : price (realWeights c) S ≤ price (realWeights c) B +
      ∑ i, price (realWeights c) (T i) :=
    (price_union hist.cost_nonneg B (univ.biUnion T)).trans
      (add_le_add le_rfl (union_price (A:=T) hist.cost_nonneg univ))
  rw [buyAttachments_eq]
  change ∑ i, b i - price (realWeights c) B ≤ _ - price (realWeights c) S
  linarith only [hsum,hcost,hr]

end
end ForestBCR.Poly
