import ForestBCR.PolyPairBid

/-! # Exact costs of paired centers and the realization of positive offers -/
namespace ForestBCR.Poly.Paired
open Network Finset Pruning Run
open scoped Classical
noncomputable section

local instance (priority := 5000) klassPair {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  (s : Mask) (i : Fin d) (v : Fin n) (u : Fin d × Bool) (y : Node)

theorem ownerPhase_eq :
    let _ := priorityOrder (request G c p) d
    (ownerPhase (request G c p) s i.val v.val : ℝ) =
      G.delay (edges m s) i - G.missed (edges m s) i v := by
  let _ := priorityOrder (request G c p) d
  intro _
  simp only [ownerPhase,endpoint_eq,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    same_eq,met_eq,delay,missed]
  by_cases hi : i ∈ G.separated (edges m s)
  · rw [lost_three hi v]
    simp only [hi,not_true_eq_false,ite_false,ite_true,Rat.cast_sub,Rat.cast_add,
      Rat.cast_one,apply_ite Rat.cast,Rat.cast_zero,priorAt_eq G c p]
  · simp [hi]

theorem fixed_eq (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L)
    (hi : y.1.1 = i.val) (hv : y.1.2 = v.val) :
    let _ := priorityOrder (request G c p) d
    (fixed (request G c p) y : ℝ) =
      H.ownerPart L i v - price (realWeights c) (edges m y.2) := by
  let _ := priorityOrder (request G c p) d
  intro _
  rw [fixed,hi,hv,ownerPart,hg,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,
    show (request G c p).1.2 = List.ofFn c from rfl,score_price]
  refine congrArg (fun z => 2 * z - _) (integralSum_correct hw ?_)
  intro P _
  rw [ownerPhase_eq,edges_mask]

theorem common_eq (hg : H.G = G) (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (common (request G c p) (stamp u) i.val : ℝ) = 2 * H.together k L i u := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  rw [common,together,Rat.cast_mul,Rat.cast_ofNat]
  refine congrArg (2 * ·) (integralSum_correct hw ?_)
  intro e he
  obtain ⟨t,ht⟩ := hs.covers _ he
  rw [← ht,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero,joint]
  have h := primary_eq G c p hg (edges_mask _).symm u (hk t)
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,met_eq,edges_mask,
    not_not,h,hg]

theorem cord_correct (hg : H.G = G) (hi : y.1.1 = i.val) (hc : ∀ j, 0 ≤ c j)
    {T : Finset (Fin m)}
    (ht : H.G.part (edges m y.2 ∪ T) (H.loc u) = H.G.part (edges m y.2 ∪ T) (H.G.first i)) :
    let B := edges m (cord (request G c p) (stamp u) y)
    H.G.part (edges m y.2 ∪ B) (H.loc u) = H.G.part (edges m y.2 ∪ B) (H.G.first i) ∧
      price (realWeights c) B ≤ price (realWeights c) T := by
  have hw (j) : 0 ≤ waived c y.2 j := by unfold waived;split;exact le_rfl;exact hc _
  rw [hg] at ht
  obtain ⟨h₁,h₂⟩ := spoke_correct G (waived c y.2) p hw ht
  rw [waived_price,waived_price,union_sdiff_left] at h₂
  dsimp only [cord]
  rw [hg,discounted_eq,hi,endpoint_eq,address_eq G c p hg,strip_eq,union_sdiff_self_eq_union]
  exact ⟨same_grow h₁ subset_union_right,
    h₂.trans (price_mono (fun j => Rat.cast_nonneg.mpr (hc j)) sdiff_subset)⟩

theorem gain_exact (hg : H.G = G) (hi : y.1.1 = i.val) (hc : ∀ j, 0 ≤ c j)
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
    let a := request G c p
    let B := edges m (cord a (stamp u) y)
    let b := H.extBid k L (realWeights c) u i (edges m y.2)
    (gain a (stamp u) y : ℝ) = b ∧
      (0 < b → H.G.part (edges m y.2 ∪ B) (H.loc u) =
        H.G.part (edges m y.2 ∪ B) (H.G.first i) ∧
        b = 2 * H.together k L i u - price (realWeights c) B) := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk a B b
  let M := edges m y.2 ∪ B
  let ok := H.G.part M (H.loc u) = H.G.part M (H.G.first i)
  let val := 2 * H.together k L i u - price (realWeights c) B
  have h : (gain a (stamp u) y : ℝ) = if ok then max val 0 else 0 := by
    have hm : a.1.2.length = m := by simp [a,request,config]
    rw [gain,hm,hi,endpoint_eq,address_eq G c p hg,apply_ite Rat.cast,Rat.cast_max,
      Rat.cast_sub,Rat.cast_zero,common_eq G c p i u hg hw hs hk,
      show a.1.2 = List.ofFn c from rfl,score_price]
    refine if_congr ?_ rfl rfl
    rw [same_eq,edges_merge]
    unfold ok M
    rw [hg]
  have hn : 0 ≤ b := H.extBid_nn ..
  have hab : b ≠ 0 → ok ∧ b ≤ val := by
    intro hb
    obtain ⟨T,ht,he⟩ := extBid_realized hb
    obtain ⟨hco,hcost⟩ := cord_correct G c p i u y hg hi hc ht
    exact ⟨hco,he.trans_le (sub_le_sub le_rfl hcost)⟩
  have hle (hok : ok) : val ≤ b := extBid_offer hok
  rw [h]
  by_cases h₀ : b = 0
  · rw [h₀]
    simp only [lt_self_iff_false,false_implies,and_true]
    split
    · exact max_eq_right ((hle ‹_›).trans_eq h₀)
    · rfl
  obtain ⟨hok,hv⟩ := hab h₀
  rw [ite_eq_left hok,max_eq_left (hn.trans hv),le_antisymm (hle hok) hv]
  exact ⟨rfl,fun _ => ⟨hok,hv.antisymm (hle hok)⟩⟩

end
end ForestBCR.Poly.Paired
