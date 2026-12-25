import ForestBCR.PolyGood

/-! # Exact equivalence between the finite tests and isolated-pair certificates -/
namespace ForestBCR.Poly
open Network Finset Pruning
open scoped Classical

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {s : Mask} {t : ℕ}

theorem arm_iff (i : Fin d) (S : Finset (Fin n)) :
    H.arm t i S ↔ H.block t (H.G.first i) = S ∨ H.block t (H.G.second i) = S := by
  simp [Run.arm,Run.tip,Bool.exists_bool]

theorem met_live (hg : H.G = G) (he : H.edges t = edges m s) (i : Fin d) :
    met (request G c p) i.val s = true ↔ ¬ H.live t i := by
  rw [met_eq]
  simp [Run.live,Run.block,hg,he,Network.separated]

theorem touches_arm (hg : H.G = G) (he : H.edges t = edges m s) (i : Fin d) (v : Fin n) :
    touches (request G c p) s i.val v.val = true ↔ H.arm t i (H.block t v) := by
  rw [touches,endpoint_eq,Bool.or_eq_true,same_eq,same_eq,arm_iff]
  simp only [Run.block,hg,he]

theorem outside_iff (i j : Fin d) :
    H.outside t i j ↔ ¬ (H.arm t i (H.block t (H.G.first j)) ∨
      H.arm t i (H.block t (H.G.second j))) := by
  constructor
  · intro hn h
    rcases h with h | h
    · exact hn _ h ⟨false,rfl⟩
    · exact hn _ h ⟨true,rfl⟩
  · intro h A hA hB
    rcases (arm_iff _ _).mp hB with rfl | rfl
    · exact h (Or.inl hA)
    · exact h (Or.inr hA)

theorem linked_iff (i j : Fin d) :
    H.linked t j i ↔ (H.arm t i (H.block t (H.G.first j)) ∧
      H.arm t i (H.block t (H.G.second j))) := by
  constructor
  · intro h
    exact ⟨h _ ⟨false,rfl⟩,h _ ⟨true,rfl⟩⟩
  · intro h A hA
    rcases (arm_iff _ _).mp hA with rfl|rfl
    · exact h.1
    · exact h.2

theorem variation_test (hx : H.x = p.real) (i j : Fin d) :
    3/40 < variation (request G c p) i.val j.val ↔ 3/40 < H.tv i j := by
  rw [← Rat.cast_lt (K:=ℝ),variation_eq,Run.tv,hx]
  norm_num

theorem compatible_eq (hg : H.G = G) (hx : H.x = p.real) (he : H.edges t = edges m s)
    (i j : Fin d) :
    compatible (request G c p) s i.val j.val = true ↔
      (H.live t j → ¬H.outside t i j →
        H.linked t j i ∧ ¬ @LT.lt _ (priorityOrder (request G c p) d).toLT j i) ∧
      (H.live t j → H.outside t i j → 3/40 < H.tv i j) := by
  have ep : endpoint (request G c p) j.val = ((H.G.first j).val,(H.G.second j).val) := by
    rw [hg,endpoint_eq]
  simp only [compatible,ep]
  split
  · rename_i h
    simp only [Bool.or_eq_true,touches_arm G c p hg he] at h
    simp only [Bool.or_eq_true,met_live G c p hg he, Bool.and_eq_true,touches_arm G c p hg he,
      Bool.not_eq_true', ← Bool.not_eq_true, earlier_eq, outside_iff,linked_iff,h]
    tauto
  · rename_i h
    simp only [Bool.or_eq_true,touches_arm G c p hg he] at h
    simp only [Bool.or_eq_true,met_live G c p hg he,decide_eq_true_eq,
      variation_test G c p hx, outside_iff,h]
    tauto

theorem armLoad_test (hg : H.G = G) (hx : H.x = p.real) (he : H.edges t = edges m s)
    (v : Fin n) :
    armLoad (request G c p) s v.val ≤ 1 + 3/40 ↔
      (∑ r, H.q r (H.block t v)) ≤ 1 + 3/40 := by
  rw [← Rat.cast_le (K:=ℝ),armLoad_eq]
  simp only [Run.q,Run.block,he,hg,hx]
  rw [← Network.rows G p.real]
  norm_num [rowLoad]

theorem good_eq (hg : H.G = G) (hx : H.x = p.real) (he : H.edges t = edges m s)
    (i : Fin d) (ho : H.owner i = (mass (request G c p) i.val : ℝ)) :
    let _ := priorityOrder (request G c p) d
    good (request G c p) s i.val = true ↔ H.Good t i := by
  let _ := priorityOrder (request G c p) d
  have ep : endpoint (request G c p) i.val = ((H.G.first i).val,(H.G.second i).val) := by
    rw [hg,endpoint_eq]
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have hm : 3/20 ≤ mass (request G c p) i.val ↔ 3/20 ≤ H.owner i := by
    rw [ho,← Rat.cast_le (K:=ℝ)]
    norm_num
  have hcomp :
      (∀ j < d, compatible (request G c p) s i.val j = true) ↔
      ∀ j : Fin d, (H.live t j → ¬H.outside t i j →
        H.linked t j i ∧ @LE.le _ (priorityOrder (request G c p) d).toLE i j) ∧
        (H.live t j → H.outside t i j → 3/40 < H.tv i j) := by
    have h (j : Fin d) := compatible_eq G c p hg hx he i j
    have hlt (j : Fin d) :
        (¬ @LT.lt _ (priorityOrder (request G c p) d).toLT j i) ↔
          @LE.le _ (priorityOrder (request G c p) d).toLE i j :=
      @not_lt _ (priorityOrder (request G c p) d) j i
    simp only [hlt] at h
    exact ⟨fun h₁ j => (h j).mp (h₁ _ j.isLt),fun h₂ j hj => (h ⟨j,hj⟩).mpr (h₂ _)⟩
  simp only [good,len,ep,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',← Bool.not_eq_true,met_live G c p hg he,not_not,hm,hcomp,armLoad_test G c p hg hx he]
  constructor
  · rintro ⟨⟨⟨⟨hl,ha⟩,hb⟩,hm'⟩,hc⟩
    refine ⟨hl,fun j => (hc j).1,?_,hm',fun j => (hc j).2⟩
    intro S h
    rcases (arm_iff _ _).mp h with rfl|rfl
    · exact ha
    · exact hb
  · intro h
    exact ⟨⟨⟨⟨h.live,h.slack _ ⟨false,rfl⟩⟩,h.slack _ ⟨true,rfl⟩⟩,h.threshold⟩,
      fun j => ⟨h.isolated j,h.far j⟩⟩

theorem wanted_eq {L : List (Phase (Fin n) (Fin m))} (hg : H.G = G) (hx : H.x = p.real)
    (hl : history (request G c p) = schedule L) (i : Fin d) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (wanted (request G c p) i.val = true ↔ i ∈ H.purchased) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs
  have ho : H.owner i = (mass (request G c p) i.val : ℝ) := by
    rw [hs.hθ,hx,mass_eq]
  rw [wanted,hl,List.any_eq_true,Run.buys]
  constructor
  · rintro ⟨a,ha,hgood⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj⟩ := hs.covers _ hb
    exact ⟨j,(good_eq G c p hg hx (hj.trans (edges_mask _).symm) i ho).mp hgood⟩
  · rintro ⟨j,hgood⟩
    rcases hs.only j with ⟨b,hb,hj⟩|hz
    · refine ⟨_,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
      exact (good_eq G c p hg hx (hj.trans (edges_mask _).symm) i ho).mpr hgood
    · have hmem := hs.hg j _ (hgood.live.acts false)
      rw [hz] at hmem
      exact False.elim (notMem_empty _ hmem)

end ForestBCR.Poly
