import ForestBCR.PolyDeleteProof

/-!
# Termination and lifetime control for the computed deletion purchase

Independently of the proposal generator the output passes a fixed-point
test. Its survivor set admits representatives at every phase, with the
total lifetime of the deleted labels charged once to the measured gain
of the union of the physical purchases.
-/
namespace ForestBCR.Poly.Deletion
open Network Finset Pruning
open scoped Classical

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}

def Safe (f : Fin d × Bool → ℝ) (c : Fin m → ℚ) (s : Step) :=
  price (realWeights c) (edges m s.2) ≤ Params.A * ∑ u ∈ deleted d s.1, f u

theorem progress {f : Fin d × Bool → ℝ} {s r : Step}
    (hc : ∀ i, 0 ≤ realWeights c i) (hs : Safe f c s)
    (ht : price (realWeights c) (edges m r.2) <
      Params.A * ∑ u ∈ deleted d r.1 \ deleted d s.1, f u) :
    Safe f c (extend (request G c p) s r) ∧
      (deleted d s.1).card < (deleted d (extend (request G c p) s r).1).card := by
  unfold Safe at hs ⊢
  let T := deleted d r.1 \ deleted d s.1
  have hn : T.Nonempty := by
    by_contra he
    have hh := not_nonempty_iff_eq_empty.mp he
    change price (realWeights c) (edges m r.2) < Params.A * ∑ u ∈ T, f u at ht
    rw [hh,sum_empty,mul_zero] at ht
    exact (not_lt.mpr (sum_nonneg fun i _ => hc i)) ht
  rw [deleted_extend,network_extend]
  have hu : deleted d s.1 ∪ deleted d r.1 = deleted d s.1 ∪ T := by ext; simp [T]
  rw [hu]
  constructor
  · rw [sum_union (by exact disjoint_sdiff_self_right),mul_add]
    refine le_trans ?_ ((price_union hc (edges m s.2) (edges m r.2)).trans (add_le_add hs ht.le))
    apply le_of_eq
    congr 1
    ext; simp only [mem_union]
  · obtain ⟨u,hu⟩ := hn
    exact card_lt_card ((ssubset_iff_of_subset subset_union_left).mpr
      ⟨u,mem_union_right _ hu,(mem_sdiff.mp hu).2⟩)

theorem arithmetic {f : Fin d × Bool → ℝ} {s : Step} {t v : ℝ} (hs : Safe f c s)
    (hr : ∑ u ∈ deleted d s.1, f u ≤ v)
    (ht : 2*v - price (realWeights c) (edges m s.2) ≤ t) :
    ∑ u ∈ deleted d s.1, f u ≤ t/(2-Params.A) := by
  unfold Safe at hs
  rw [le_div_iff₀ (by norm_num [Params.A] : 0 < 2 - Params.A)]
  linarith only [hs,hr,ht]

theorem loop (P : Producer) (hg : H.G = G) (hc : ∀ i, 0 ≤ realWeights c i)
    (hlog : history (request G c p) = schedule L)
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
    let a := request G c p
    ∀ j s, 2*d ≤ (deleted d s.1).card + j →
      Safe (H.lifetime k L) c s → H.Represents k (deleted d s.1)ᶜ (edges m s.2) →
      let z := (advance P a)^[j] s
      Safe (H.lifetime k L) c z ∧ H.Represents k (deleted d z.1)ᶜ (edges m z.2) ∧
      accept a z (P (a,z)) ≠ true := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk a j
  induction j with
  | zero =>
    intro s hj h₁ h₂
    refine ⟨h₁,h₂,?_⟩
    intro ht
    have hh := (accept_iff G c p hg hlog hw s (P (a,s)) hs hk).mp ht
    have h := (progress G c p hc h₁ hh.2).2.trans_le (card_le_univ _)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
    omega
  | succ j ih =>
    intro s hj h₁ h₂
    by_cases ht : accept a s (P (a,s)) = true
    · have hh := (accept_iff G c p hg hlog hw s (P (a,s)) hs hk).mp ht
      obtain ⟨h₃,hlt⟩ := progress G c p hc h₁ hh.2
      have he : advance P a s = extend a s (P (a,s)) := ite_eq_left ht
      dsimp only
      rw [Function.iterate_succ_apply,he]
      exact ih _ (by unfold a at *; omega) h₃ hh.1
    have he : advance P a s = s := ite_eq_right ht
    simp only [Function.iterate_fixed he]
    exact ⟨h₁,h₂,ht⟩

theorem final_correct (P : Producer) (hg : H.G = G) (hx : H.x = p.real) (hc : ∀ i, 0 ≤ c i)
    (hp : G.Valid id p.real) (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
    let a := request G c p
    let s := finalState P a
    let B := edges m s.2
    let S := (deleted d s.1)ᶜ
    accept a s (P (a,s)) ≠ true ∧ H.Represents k S B ∧
      ∀ t : ℝ, 2*G.savedRank B L - price (realWeights c) B ≤ t →
        ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t / (2-Params.A) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk a s B S
  have hw := clock_of_schedule G c p hp hc hist hlog
  have h₀ : H.Represents k (deleted d start.1)ᶜ (edges m start.2) :=
    fun t u hu => ⟨u,by simp,hu,rfl⟩
  have hi : Safe (H.lifetime k L) c start := by simp [Safe,start,deleted,flagged,price,edges]
  have hh : 2*d ≤ (deleted d start.1).card + 2 * a.1.1.2.length := by
    simp [a,request,config,encode]
  obtain ⟨hsafe,hr,ht⟩ := loop G c p P hg hist.cost_nonneg hlog hw hs hk _ _ hh hi h₀
  refine ⟨ht,hr,?_⟩
  intro t hb
  have hist' : H.G.History H.x.total ∅ (realWeights c) L := by rw [hx,hg];exact hist
  have hv := hr.rank hist' hs.covers hk
  unfold S
  rw [compl_compl]
  rw [hg] at hv
  refine arithmetic c hsafe (le_trans ?_ hv) hb
  apply le_of_eq
  exact sum_congr (by ext; simp only [mem_compl,not_not]; rfl) (fun _ _ => rfl)

end ForestBCR.Poly.Deletion
