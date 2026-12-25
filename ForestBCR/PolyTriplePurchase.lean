import ForestBCR.PolyGreedyProof
import ForestBCR.WidthEstimate

/-!
# Certification of the computed triple trial

The machine uses lexicographic tie breaking among triples and any cheapest
connection returned by the deterministic three-terminal algorithm. The
choice of a cheapest connection need not agree with the abstract choice in
the existence proof. We transfer scores, then bound their sum by the gain of
the **actual** edge mask.
-/
namespace ForestBCR.Poly
open Network Finset Pruning Run Triples
open scoped Classical
noncomputable section

local instance (priority := 5000) klassTrip {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

theorem chosen_eq (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    let _ := lexTriples d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      Represents code (chosen (request G c p)) (H.picked k L (realWeights c)) := by
  let _ := priorityOrder (request G c p) d
  let _ := lexTriples d
  intro _ _ hs hk
  let σ := H.tripleTrial k L (realWeights c)
  have hc' (i j) : overlap (code i) (code j) = true ↔ σ.clashes i j := by
    simp only [overlap,Bool.or_eq_true,decide_eq_true_eq]
    simp only [code,stamp,Fin.val_inj]
    rfl
  have hv : Values code (request G c p) σ H.tests :=
    fun _ hu => profit_eq G c p hg hc hw hs hk hu
  exact chosen_rep code_injective before_eq hc' hv (candidates_eq G c p hg)

theorem purchase3_eq (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    let _ := lexTriples d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      edges m (purchase3 (request G c p)) =
        (H.picked k L (realWeights c)).biUnion (network3 G c p) := by
  let _ := priorityOrder (request G c p) d
  let _ := lexTriples d
  intro _ _ hs hk
  have hm : (request G c p).1.2.length = m := by simp [request,config]
  have hc' := chosen_eq G c p hg hc hw hs hk
  ext e
  rw [purchase3,hm,List.map_range_eq_ofFn]
  simp only [edges,mem_filter,mem_univ,true_and,List.getD_ofFn,List.any_eq_true,
    mem_biUnion,network3]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨u,hu,rfl⟩ := (hc' _).mp hi
    exact ⟨u,hu,he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨_,(hc' _).mpr ⟨u,hu,rfl⟩,he⟩

theorem computed_triple_gain (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    (hw : observe (clock (request G c p)) = phases L)
    (hist : G.History p.real.total ∅ (realWeights c) L) :
    let _ := priorityOrder (request G c p) d
    let _ := lexTriples d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      let S := edges m (purchase3 (request G c p))
      ∑ u ∈ H.picked k L (realWeights c), (H.tripleTrial k L (realWeights c)).score u ≤
        2 * G.savedRank S L - price (realWeights c) S := by
  let _ := priorityOrder (request G c p) d
  let _ := lexTriples d
  intro _ _ hs hk
  have hhist : H.G.History p.real.total ∅ (realWeights c) L := by rw [hg]; exact hist
  let σ := H.tripleTrial k L (realWeights c)
  have hv := σ.greedy_valid H.tests.card H.tests
  have hb := integrated_group_gain hhist hs.covers hk (triple_disjoint hv.2)
    (network3 G c p) (fun u hu => (network3_eq G c p hg hc (hv.1 hu)).1)
  rw [hg] at hb
  dsimp only
  rw [purchase3_eq G c p hg hc hw hs hk]
  refine Eq.trans_le (sum_congr rfl ?_) hb
  intro u hu
  rw [(network3_eq G c p hg hc (hv.1 hu)).2]
  rfl

end
end ForestBCR.Poly
