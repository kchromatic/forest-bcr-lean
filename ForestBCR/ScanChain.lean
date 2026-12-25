import ForestBCR.ScanWalk

/-! # Exact shortest-path masks for any ordered list of contact points -/

noncomputable section
namespace ForestBCR.Poly.Scan
open Network Finset Segments Deletion.Spine
open scoped Classical
attribute [local instance 5000] klassSpine
variable {n m k : ℕ} (G : Network (Fin n) (Fin m) (Fin k)) (c : Fin m → ℚ)
    (w : RatPoint m k n)


lemma walk_eq {z : ℚ} {t : ℝ} {a : Anchor} {u : ℝ → Fin n} {l : List Anchor}
    {s : List (ℝ → Fin n)} (h : spot z a = (u t).val)
    (hs : List.Forall₂ (fun v y => spot z v = (y t).val) l s) :
    edges m (walk (request G c w) (a::l) z) = chain G c w t u s := by
  induction hs generalizing a u with
  | nil =>
    ext i
    have hm : (request G c w).1.2.length = m := by simp [request,config]
    simp [walk,hm,chain,edges]
  | cons hv _ ih =>
    rw [walk_cons,h,hv,chain,ih hv]
    rfl

theorem walk_round {t : ℝ} {a : Anchor} {u : ℝ → Fin n} {l : List Anchor}
    {s : List (ℝ → Fin n)} (h : paints a u) (hs : List.Forall₂ paints l s)
    (ht : t ≤ 1) :
    ∃ B ∈ walkMasks (request G c w) (a::l), edges m B = chain G c w t u s := by
  let L : Layout := (a::l,[])
  let T := (thresholds L).toFinset.filter (fun y : ℚ => t ≤ y)
  have hn : T.Nonempty := ⟨1,mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_self ..),
    by simpa using ht⟩⟩
  let z := T.min' hn
  have hh : z ∈ T := min'_mem _ _
  have aux (x) (hx : x ∈ a::l) (y : ℝ → Fin n) (hy : paints x y) : spot z x = (y t).val := by
    have he : z ≤ x.2.2 ↔ t ≤ x.2.2 := by
      refine ⟨fun h => (mem_filter.mp hh).2.trans (Rat.cast_le.mpr h),fun h => min'_le _ _ ?_⟩
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨_,hx,rfl⟩)),h⟩
    simp only [spot,decide_eq_true_eq,he,hy t]
  refine ⟨_,List.mem_map.mpr ⟨z,List.mem_toFinset.mp (mem_filter.mp hh).1,rfl⟩,
    walk_eq G c w (aux a (List.mem_cons_self ..) u h) ?_⟩
  have haux x (hx : x ∈ l) := aux x (List.mem_cons_of_mem _ hx)
  generalize z = b at haux ⊢
  clear h aux hh z hn T L
  induction hs with
  | nil => exact .nil
  | cons hp _ ih =>
    exact .cons (haux _ (List.mem_cons_self ..) _ hp)
      (ih fun x hx => haux _ (List.mem_cons_of_mem _ hx))

variable {R : Type} {S : Finset R} {point : R → ℝ → Fin n} {time : R → ℝ}
    {u : ℝ → Fin n} {l h : ℝ} {s : List R}

theorem chain_bound (hc : ∀ i, 0 ≤ c i) (hp : OrderedLinks G (realWeights c) S time point)
    (he : ∀ i ∈ S, time i ≤ h)
    (hl : l ≤ h) (hs : ∀ i ∈ s, i ∈ S)
    (ha : ∀ i ∈ s, link G (realWeights c) (time i - l) u (point i))
    (ho : s.Pairwise (fun i j => time i ≤ time j)) :
    funds (realWeights c) (h-l) (fun t N => N = chain G c w t u (s.map point) ∧
      ∀ i ∈ s, G.part N (u t) = G.part N (point i t)) := by
  have hc' (i) : 0 ≤ realWeights c i := Rat.cast_nonneg.mpr (hc i)
  induction s generalizing l u with
  | nil =>
    exact funds.base ∅ (by simpa [ForestBCR.price] using sub_nonneg.mpr hl) (by simp [chain])
  | cons i s ih =>
    have hi := hs i (List.mem_cons_self ..)
    have ht (j) (hj : j ∈ s) := hs _ (List.mem_cons_of_mem _ hj)
    obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
    have hb := ih (he i hi) ht (fun j hj => hp.joins i hi j (ht j hj) (ho j hj)) ho'
    refine funds.join hc' (canonical G c w hc (ha i (List.mem_cons_self ..))) hb (by linarith) ?_
    rintro t X Y ⟨rfl,hx⟩ ⟨rfl,hy⟩
    refine ⟨by rw [List.map_cons,chain],fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact enlarge hx subset_union_left
    exact (enlarge hx subset_union_left).trans (enlarge (hy j hj) subset_union_right)

end ForestBCR.Poly.Scan
end
