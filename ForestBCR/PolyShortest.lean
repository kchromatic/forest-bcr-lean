import ForestBCR.PolyTrials
import ForestBCR.Distance

/-!
# Shortest paths without a separate shortest-path machine

With a single demand the degree charging proof always has factor one.
Applying ordinary growth to a single demand therefore finds a shortest
connection, even in a multigraph with zero costs.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

def singletonData (z : Data) (i : ℕ) : Data := (z.1,[z.2.getD i (0,0)])
def shortest (z : Data) (c : Costs) (i : ℕ) := ordinary (singletonData z i) c []

theorem shortest_time {I : Type} {input : I ↪ List Bool} {z : I → Data}
    {c : I → Costs} {i : I → ℕ}
    (hz : ComputableInPolyTime z input dataEnc)
    (hc : ComputableInPolyTime c input costsEnc)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun a => shortest (z a) (c a) (i a)) input maskEnc :=
  ordinary_time (hz.fst'.prod ((listGetDWithInput hz.snd' hi (0,0)).cons' (const []))) hc (const [])

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (i : Fin d)

def forDemand : Network (Fin n) (Fin m) (Fin 1) :=
  ⟨G.left,G.right,fun _ => G.first i,fun _ => G.second i⟩

theorem single_encode : encode (forDemand G i) = singletonData (encode G) i.val := by
  simp only [encode,forDemand,singletonData,List.getD_ofFn,List.ofFn_succ,List.ofFn_zero,links]

theorem single_feasible (T : Finset (Fin m)) :
    (forDemand G i).feasible T ↔ G.Path T (G.first i) (G.second i) := by
  constructor
  · intro h
    apply Network.mem_part.mp
    by_contra hn
    exact h _ (G.part_closed T (G.first i)) ⟨0,fun h' => hn (h'.mp (G.self_part _ _))⟩
  · rintro h U hu ⟨_,hs⟩
    exact hs (h.stays U hu)

theorem indicator_covers (T : Finset (Fin m)) (hf : G.feasible T) :
    G.covers ∅ (fun e => if e ∈ T then (1:ℝ) else 0) := by
  intro U _ hu
  obtain ⟨e,he,hc⟩ := Network.feasible_hit hf hu
  unfold Network.load
  have pos (f : Fin m) (_ : f ∈ (univ : Finset (Fin m))) :
      (0:ℝ) ≤ if G.crosses U f then (if f ∈ T then (1:ℝ) else 0) else 0 := by
    split_ifs <;> norm_num
  apply le_trans _ (single_le_sum pos (mem_univ e))
  simp [hc,he]

theorem shortest_correct (hc : ∀ i, 0 ≤ c i)
    (hf : ∃ T, G.Path T (G.first i) (G.second i)) :
    G.Shortest (realWeights c) i (edges m (shortest (encode G) (List.ofFn c) i.val)) := by
  let A := forDemand G i
  have cap (S : Finset (Fin m)) (_ : edges m [] ⊆ S) :
      2 * ((A.act S).card : ℝ) - 2 ≤ 1 * (A.act S).card := by
    have hu := (A.act_terminals S).trans A.terminals_le
    simp only [Fintype.card_fin,mul_one] at hu
    have h : ((A.act S).card : ℝ) ≤ 2 := by exact_mod_cast hu
    linarith
  let F := edges m (ordinary (encode A) (List.ofFn c) [])
  have h (T) (ht : G.Path T (G.first i) (G.second i)) :
      G.Path F (G.first i) (G.second i) ∧ price (realWeights c) F ≤ price (realWeights c) T := by
    let x := fun e => if e ∈ T then (1:ℝ) else 0
    have hcov : A.covers (edges m []) x := by
      rw [edges_nil]
      exact indicator_covers A T ((single_feasible G i T).mpr ht)
    have hbudget : budget (realWeights c) x = price (realWeights c) T := by
      simp only [budget,x,mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,price]
    obtain ⟨hv,_,hb⟩ := ordinary_correct [] hc (fun e => by unfold x; split <;> norm_num)
      hcov (r := 1) (by norm_num) cap
    rw [hbudget,edges_nil,one_mul] at hb
    exact ⟨(single_feasible G i F).mp hv,by simpa [price] using hb⟩
  obtain ⟨U,hu⟩ := hf
  rw [shortest,← single_encode]
  exact ⟨(h U hu).1,fun T ht => (h T ht).2⟩

end Correct
end ForestBCR.Poly
