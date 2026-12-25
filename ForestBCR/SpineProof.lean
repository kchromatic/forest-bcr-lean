import ForestBCR.Spine

/-! # Exact prices and supports of the computed branch lists -/

namespace ForestBCR.Poly.Deletion.Spine
open Network Finset Pruning
open Params (A)
open scoped Classical
noncomputable section
local instance (priority := 5000) klassSpine {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)


variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

def branch (m : ℕ) (a : Request) (b : Mask) (v : Fin n) (u : Fin d × Bool) :=
  edges m (arm a b v.val (stamp u))

def line (a : Request) (s : Slot) (b : Mask) (v : Fin n) (t : Fin d × Bool) :=
  univ.filter fun u : Fin d × Bool => use a s b v.val (stamp t) (stamp u)

theorem listed {Q : Catalog} {s : Slot} {b : Mask} (hb : b ∈ Q (request G c p,s))
    (v : Fin n) (t : Fin d × Bool) :
    let a := request G c p
    let J := line a s b v t
    Listed (tests Q) a s J (edges m b ∪ J.biUnion (branch m a b v)) := by
  intro a J
  have hm : a.1.2.length = m := by simp [a,request,config]
  have hd : a.1.1.2.length = d := by simp [a,request,config,encode]
  refine ⟨test a s b v.val (stamp t),List.mem_flatMap.mpr ⟨b,hb,?_⟩,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨v.val,List.mem_range.mpr v.isLt,List.mem_map.mpr ⟨stamp t,?_,rfl⟩⟩
    change stamp t ∈ labels a.1.1.2.length
    rw [hd]; exact (mem_labels _).mpr ⟨t,rfl⟩
  · ext u
    rw [show J = line a s b v t from rfl,line,mem_filter,and_iff_right (mem_univ _)]
    obtain ⟨i,e⟩ := u
    cases e <;> simp only [mem_deleted,test,hd,flagged,stamp,Bool.false_eq_true,
      ite_false,ite_true,List.map_range_eq_ofFn,List.getD_ofFn]
  · ext e
    simp only [test,hm,hd,merge,Bool.or_eq_true,mem_union,List.map_range_eq_ofFn,List.getD_ofFn,
      edges,mem_filter,mem_univ,true_and,List.any_eq_true,exists_labels,Bool.and_eq_true,
      mem_biUnion,J,line,branch]

theorem toll_eq (b : Mask) (v : Fin n) (u : Fin d × Bool) :
    (toll (request G c p) b v.val (stamp u) : ℝ) =
      price (realWeights c) (branch m (request G c p) b v u) := score_price c _

theorem mem_line (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L)
    (s : Slot) (b : Mask) (v : Fin n) (t u : Fin d × Bool) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      let B := branch m (d:=d) (request G c p) b v
      let f := fun w => price (realWeights c) (B w)
      u ∈ line (request G c p) s b v t ↔
        (u ∈ survivors d s ∧ H.G.part (edges m b ∪ B u) (H.loc u) = H.G.part (edges m b ∪ B u) v) ∧
        (f u ≤ A * H.lifetime k L u ∧ f u ≤ f t) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk B f
  have hm : (request G c p).1.2.length = m := by simp [request,config]
  simp only [line,mem_filter,mem_univ,true_and,use,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,survivors,mem_compl,mem_deleted,address_eq G c p hg,
    same_eq,decide_eq_true_eq,hg,hm,edges_merge]
  rw [← Rat.cast_le (K:=ℝ),← Rat.cast_le (K:=ℝ) (p:=toll (request G c p) b v.val (stamp u))
    (q:=toll (request G c p) b v.val (stamp t)),toll_eq,toll_eq,
    Rat.cast_mul,life_eq G c p hg hw _ hs hk]
  have hh : ((1985/1000:ℚ):ℝ) = A := by norm_num [A]
  rw [hh]
  rfl

theorem branch_correct (hg : H.G = G) (hc : ∀ i, 0 ≤ c i)
    {v : Fin n} {u : Fin d × Bool} {b : Mask} {T : Finset (Fin m)}
    (ht : H.G.part (edges m b ∪ T) (H.loc u) = H.G.part (edges m b ∪ T) v) :
    let N := branch m (request G c p) b v u
    H.G.part (edges m b ∪ N) (H.loc u) = H.G.part (edges m b ∪ N) v ∧
      price (realWeights c) N ≤ price (realWeights c) T := by
  have hw (j) : 0 ≤ waived c b j := by unfold waived;split;exact le_rfl;exact hc _
  rw [hg] at ht
  obtain ⟨h₁,hcost⟩ := spoke_correct G (waived c b) p hw ht
  rw [waived_price,waived_price] at hcost
  dsimp only [branch,arm]
  rw [hg,discounted_eq,address_eq G c p hg,strip_eq]
  refine ⟨same_grow h₁ ?_,hcost.trans (price_mono (fun j => Rat.cast_nonneg.mpr (hc j)) ?_)⟩
  · intro j hj
    by_cases h : j ∈ edges m b
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  intro j hj
  exact (mem_union.mp (mem_sdiff.mp hj).1).resolve_left (mem_sdiff.mp hj).2

end
end ForestBCR.Poly.Deletion.Spine
