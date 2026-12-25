import ForestBCR.PolyStars

/-! # Exact binary star tests at every vertex -/
namespace ForestBCR.Poly.Deletion
open Network Finset Pruning
open scoped Classical
noncomputable section

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

def spokeSet (m : ℕ) (a : Request) (v : Fin n) (u : Fin d × Bool) :=
  edges m (link a v.val (stamp u))

def prefixSet (a : Request) (s : Slot) (v : Fin n) (t : Fin d × Bool) :=
  univ.filter fun u : Fin d × Bool => included a s v.val (stamp t) (stamp u)

theorem listed_star {T : Tests} (s : Slot) (v : Fin n) (t : Fin d × Bool) :
    let a := request G c p
    let J := prefixSet a s v t
    Listed (addStars T) a s J (J.biUnion (spokeSet m a v)) := by
  intro a J
  
  have hm : a.1.2.length = m := by simp [a,request,config]
  have hd : a.1.1.2.length = d := by simp [a,request,config,encode]
  refine ⟨starTest a s v.val (stamp t),List.mem_append_left _ ?_,?_,?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨v.val,List.mem_range.mpr v.isLt,List.mem_map.mpr ⟨stamp t,?_,rfl⟩⟩
    change stamp t ∈ labels a.1.1.2.length
    rw [hd]; exact (mem_labels _).mpr ⟨t,rfl⟩
  · ext u
    rw [show J = prefixSet a s v t from rfl,prefixSet, mem_filter,and_iff_right (mem_univ _)]
    obtain ⟨i,b⟩ := u
    cases b <;> simp only [mem_deleted,starTest,hd,flagged,stamp,Bool.false_eq_true,
      ite_false,ite_true,List.map_range_eq_ofFn,List.getD_ofFn]
  · ext e
    simp only [starTest,hm,hd,List.map_range_eq_ofFn,List.getD_ofFn,edges,mem_filter,mem_univ,
      true_and,List.any_eq_true,exists_labels,Bool.and_eq_true,mem_biUnion,J,prefixSet,spokeSet]

theorem lengthTo_eq (v : Fin n) (u : Fin d × Bool) :
    (lengthTo (request G c p) v.val (stamp u) : ℝ) =
      price (realWeights c) (spokeSet m (request G c p) v u) := score_price c _

theorem prefixSet_eq (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L)
    (s : Slot) (v : Fin n) (t u : Fin d × Bool) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      let B := spokeSet m (d:=d) (request G c p) v
      let f := fun w => price (realWeights c) (B w)
      u ∈ prefixSet (request G c p) s v t ↔
        (u ∈ survivors d s ∧ H.G.part (B u) (H.loc u) = H.G.part (B u) v) ∧
        (f u ≤ Params.A * H.lifetime k L u ∧ f u ≤ f t) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk B f
  simp only [prefixSet,mem_filter,mem_univ,true_and,included,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,survivors,mem_compl,mem_deleted,address_eq G c p hg,
    same_eq,decide_eq_true_eq,hg]
  rw [← Rat.cast_le (K:=ℝ),← Rat.cast_le (K:=ℝ) (p:=lengthTo (request G c p) v.val (stamp u))
    (q:=lengthTo (request G c p) v.val (stamp t)),lengthTo_eq,lengthTo_eq,
    Rat.cast_mul,life_eq G c p hg hw _ hs hk]
  have hh : ((1985/1000:ℚ):ℝ) = Params.A := by norm_num [Params.A]
  rw [hh]
  rfl

theorem spoke_shortfall (hg : H.G = G) (hr : H.root = id) (hc : ∀ i, 0 ≤ c i)
    {v : Fin n} {u : Fin d × Bool} {l : Fin d × Bool → ℝ}
    (hu : 0 < H.shortfall (realWeights c) v l u) :
    let B := spokeSet m (request G c p) v u
    H.G.part B (H.loc u) = H.G.part B v ∧
      price (realWeights c) B ≤ Params.A * l u - H.shortfall (realWeights c) v l u := by
  obtain ⟨N,hn,hh⟩ := Run.shortfall_test (fun i => Rat.cast_nonneg.mpr (hc i)) hu
  rw [hg,hr,id_eq] at hn
  obtain ⟨h₁,h₂⟩ := spoke_correct G c p hc hn
  dsimp only [spokeSet,link]
  rw [hg,address_eq G c p hg]
  exact ⟨h₁,h₂.trans hh⟩

end
end ForestBCR.Poly.Deletion
