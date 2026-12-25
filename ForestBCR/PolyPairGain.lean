import ForestBCR.PolyPairRealize

/-! # The computed paired network earns every selected offer -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run Selection
open scoped Classical
noncomputable section
local instance (priority := 5000) klassGain {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m d : ℕ} {X : Type} [Fintype X] {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    {l : Catalog} {f : Fin d → X → Fin l.length} {D : H.Original X}
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
    {w : ProbMatrix} {s : Fin d → Option X}

def cable (m : ℕ) (a : Request) (l : Catalog) (w : ProbMatrix) (u : Fin d × Bool) :=
  edges m (connection a (active l w) w (stamp u))

theorem physical_mem (hn : Names D l f) (hw : Picked w f s)
    (hpos : ∀ i, 0 < D.centers.choose.wt i (s i)) (e : Fin m) :
    let a := request G c p
    e ∈ edges m (physical a l w) ↔
      (∃ i ∈ Original.selected s, e ∈ D.bundle s i) ∨ ∃ u : Fin d × Bool, e ∈ cable m a l w u := by
  intro a
  have hm : a.1.2.length = m := by simp [a,request,config]
  have hd : a.1.1.2.length = d := by simp [a,request,config,encode]
  have h (y : Node) : y.2.getD e.val false = true ↔ e ∈ edges m y.2 := by simp [edges]
  simp only [physical,hm,hd,List.map_range_eq_ofFn,edges,mem_filter,mem_univ,true_and,
    List.getD_ofFn,List.any_eq_true,Bool.or_eq_true,Deletion.exists_labels,cable]
  refine or_congr_left ?_
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨i,x,hi,rfl⟩ := (hw.active_iff y).mp hy
    refine ⟨i,by simp [Original.selected,hi],?_⟩
    simp only [Original.bundle,hi,← (hn i x (hi ▸ hpos i)).2.2]
    exact (h _).mp he
  · rintro ⟨i,hi,he⟩
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp (mem_filter.mp hi).2
    refine ⟨_,(hw.active_iff _).mpr ⟨i,x,hx,rfl⟩,(h _).mpr ?_⟩
    rw [Original.bundle,hx] at he
    rw [(hn _ _ (hx ▸ hpos i)).2.2]
    exact he

theorem gain_of_physical [Nonempty (Fin d)]
    (hg : H.G = G) (hc : ∀ i, 0 ≤ c i) (hn : Names D l f)
    (hw : observe (clock (request G c p)) = phases L)
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hp : Picked w f s) (hpos : ∀ i, 0 < D.centers.choose.wt i (s i)) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      let F := edges m (physical (request G c p) l w)
      result D k L (realWeights c) s ≤ 2 * G.savedRank F L - price (realWeights c) F := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk F
  let a := request G c p
  let B := cable (d:=d) m a l w
  let b := active l w
  have hhist : H.G.History p.real.total ∅ (realWeights c) L := by rw [hg];exact hist
  have hb (u : Fin d × Bool) :
      (best a b w (stamp u) : ℝ) = D.best k L (realWeights c) s u := by
    refine hp.best_eq _ u ?_
    intro i x hi
    obtain ⟨h₁,_,he⟩ := hn i x (hi ▸ hpos i)
    have h := (gain_exact G c p i u (entry l (f i x)) hg h₁ hc hw hs hk).1
    rw [he] at h
    exact h
  have hnz (u : Fin d × Bool) (hz : D.best k L (realWeights c) s u ≠ 0) :
      ∃ i, s u.1 = none ∧ i ∈ Original.selected s ∧
        H.G.part (D.bundle s i ∪ B u) (H.loc u) = H.G.part (D.bundle s i ∪ B u) (H.G.first i) ∧
        D.best k L (realWeights c) s u = 2 * H.together k L i u - price (realWeights c) (B u) := by
    have hu : 0 < D.best k L (realWeights c) s u := by
      refine lt_of_le_of_ne ?_ (Ne.symm hz)
      unfold Original.best Attach.best
      split
      · exact Levels.highest_nn _
      · exact le_rfl
    have hu' := Rat.cast_pos.mp (hu.trans_eq (hb u).symm)
    obtain ⟨y,hy,he,hg'⟩ := realized a b w (stamp u) hu'
    obtain ⟨i,x,hi,rfl⟩ := (hp.active_iff y).mp hy
    obtain ⟨h₁,_,hB⟩ := hn i x (hi ▸ hpos i)
    obtain ⟨hbid,hcord⟩ := gain_exact G c p i u (entry l (f i x)) hg h₁ hc hw hs hk
    have heq := (congrArg (fun z : ℚ => (z:ℝ)) hg').trans (hb u)
    have hl := heq.symm.trans hbid
    have hsel : s u.1 = none := by
      by_contra hn
      simp [Original.best,Attach.best,hn] at hz
    refine ⟨i,hsel,by simp [Original.selected,hi],?_⟩
    have hc' := hcord (hu.trans_eq hl)
    have eq : B u = edges m (cord a (stamp u) (entry l (f i x))) := congrArg (edges m) he
    simp only [eq,Original.bundle,hi,← hB]
    exact ⟨hc'.1,hl.trans hc'.2⟩
  have h₀ (u) (hz : D.best k L (realWeights c) s u = 0) : B u = ∅ := by
    have ht := Rat.cast_eq_zero.mp ((hb u).trans hz)
    change edges m (connection a b w (stamp u)) = ∅
    simp [connection,ht,edges_nil]
  have h := D.realized_purchase hhist hs hk B hnz h₀ F (physical_mem G c p hn hp hpos) hpos
  rw [hg] at h
  exact h

end
end ForestBCR.Poly.Paired
