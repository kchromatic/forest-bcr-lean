import ForestBCR.ChartMesh

/-! # The machine's list is sufficient simultaneously for all raw paths -/
namespace ForestBCR.Poly.Chart
open Network Finset Segments Pruning
open Aff Subdivision
open scoped Classical
noncomputable section
attribute [local instance 5000] LinearOrder.toDecidableEq
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {L : List (Phase (Fin n) (Fin m))}
  (hw : observe (clock (request G c p)) = phases L)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id) (hc : ∀ i, 0 ≤ c i)

include hw hg hx hr hc

theorem chamber (e : Fin m ⊕ Fin m) (r : Fin n) (N : ℕ) (u : Fin d × Bool)
    (s t : ℝ) (hst : s < t) (hl : 0 ≤ s) (hu : t ≤ 1) (h : Gap (cutsOf G c p e r N) s t) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ j, H.Primary j (k (H.edges j))) →
    let x := G.left (und e)
    let y := G.right (und e)
    let M := Run.Previous.cap H k L r
    let l := H.rayTime k L r u
    Fixed (altitude G L x y r) s t ∧ Fixed (progress G L x y r (H.loc u)) s t ∧
      Stable (small G (realWeights c) L M x y r (H.loc u) N l) s t ∧
      Stable (big G (realWeights c) L M x y r (H.loc u) l) s t := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  let a := request G c p
  have hh := clear_of_gap hl hu h
  have hm : stamp u ∈ Deletion.labels a.1.1.2.length := by
    rw [show a.1.1.2.length = d by simp [a,request,config,encode]]
    exact (Deletion.mem_labels _).mpr ⟨_,rfl⟩
  have he := limits_eq G c p hw hc (G.left (und e)) (G.right (und e)) r (H.loc u) N
    (rayAge a r.val (stamp u)) s t hst (by
      intro q hq
      apply hh
      refine List.mem_flatMap.mpr ⟨_,hm,?_⟩
      rw [address_eq G c p hg]
      exact hq)
  unfold a at he
  rw [rayAge_eq G c p hg hx hr hw r u hs hk,ceiling_eq G c p hw hg hx hr r hs hk] at he
  exact he

omit hw hg hx hr hc in
theorem orient {M : ℝ} {e : Fin m ⊕ Fin m} {r : Fin n} {loc : Fin d × Bool → Fin n}
    {N : ℕ} {l : Fin d × Bool → ℝ} {z : Partition} {S : Finset ℝ}
    (he : z.cuts = S.image (start e))
    (hf : ∀ u s t, s < t → 0 ≤ s → t ≤ 1 → Gap S s t →
      let x := G.left (und e)
      let y := G.right (und e)
      Fixed (altitude G L x y r) s t ∧ Fixed (progress G L x y r (loc u)) s t ∧
        Stable (small G (realWeights c) L M x y r (loc u) N (l u)) s t ∧
        Stable (big G (realWeights c) L M x y r (loc u) (l u)) s t) :
    Regular G (realWeights c) L M e r loc N l z := by
  intro t ht u
  obtain ⟨hlo,hlt,hg'⟩ := z.left ht
  have hl := (z.valid _ hlo).1
  have hu := (z.valid _ (mem_filter.mp ht).1).2
  rw [he] at hg'
  cases e with
  | inl i =>
    exact hf u _ _ hlt hl hu (fun v hv hv' h => hg' v hv hv' (mem_image_of_mem _ h))
  | inr i =>
    have hgap : Gap S (1-t) (1-z.lo t) := by
      intro v hv hv' h
      exact hg' (1-v) (by linarith) (by linarith) (mem_image_of_mem _ h)
    obtain ⟨ha,hb,hc,hd⟩ := hf u _ _ (sub_lt_sub_left hlt _) (sub_nonneg.mpr hu)
      (sub_le_self _ hl) hgap
    exact ⟨rev_fixed ha,rev_fixed hb,rev_stable hc,rev_stable hd⟩

theorem regular (r : Fin n) (N : ℕ) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ j, H.Primary j (k (H.edges j))) →
    Run.Previous.clean H k L (realWeights c) r N (partition G c p r N) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk e
  rw [hg,hr,id_eq]
  exact orient G c (S:=cutsOf G c p e r N) rfl fun u s t hst hl hu h =>
    chamber G c p hw hg hx hr hc e r N u s t hst hl hu h hs hk

end
end ForestBCR.Poly.Chart
