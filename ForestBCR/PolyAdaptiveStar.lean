import ForestBCR.PolyAdaptive
import ForestBCR.PolySix

/-!
# An unconditional binary rounding machine with distance tests

The explicit algorithm combines ordinary growth, the empty, triple and
isolated-pair trials, and deletion with universal root-distance tests.
It needs only the rational input point. There are no assumptions about
unimplemented purchase or path-list procedures.

In particular it gives the manuscript factor if any of the following hold.

* There are at most 230000 distinct terminals.
* The sum 10D + Z + G is at most 4B/27.
* The deleted labels have total lifetime at least B/1725.

The same history and the same output serve all these bounds. There is
no claim that one of these conditions must hold in every instance.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning
open Deletion (Tests solve addStars survivors DistanceTests)

def rootTests := addStars (fun _ => [])
def rootPurchase := Deletion.purchase rootTests

def starRound (x : Request) : Mask :=
  let a := unpack x
  champion a.1.2 (baseline a.1) [threeway x,timed a (rootPurchase a)]

theorem rootTests_time : Deletion.FastTests rootTests :=
  Deletion.addStars_time (const [])

theorem starRound_time : BitTime starRound binaryRequest := by
  have p := Deletion.purchase_time rootTests_time
  have h := finish_time.comp ((unpack_time.fst'.fst'.prod (p.comp unpack_time)).prod
    (history_time.comp unpack_time))
  have g : ComputableInPolyTime threeway binaryRequest maskEnc := by
    refine (portfolio_time (P:=justThree) ?_ buy_time).comp unpack_time
    intro i
    unfold justThree
    split
    · exact purchase3_time
    · exact const []
  exact bit_time (champion_time unpack_time.fst'.snd' (baseline_time.comp unpack_time.fst')
    (g.cons' (h.cons' (const []))))

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n)

theorem star_selection :
    let a := request G c p
    let l := [baseline a.1,threeway a,timed a (rootPurchase a)]
    starRound a ∈ l ∧
      ∀ y ∈ l, price (realWeights c) (edges m (starRound a)) ≤ price (realWeights c) (edges m y) := by
  intro a l
  have he : starRound a = champion (List.ofFn c) (baseline a.1)
      [threeway a,timed a (rootPurchase a)] := by
    unfold starRound a;rw [unpack_eq];rfl
  rw [he]
  obtain ⟨h,hh⟩ := champion_spec (List.ofFn c) (baseline a.1) [threeway a,timed a (rootPurchase a)]
  refine ⟨h,fun y hy => ?_⟩
  rw [← score_price,← score_price]
  exact Rat.cast_le.mpr (hh _ hy)

theorem star_adaptive (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) :
    let a := request G c p
    let F := edges m (starRound a)
    let U := price (realWeights c) F
    let B := budget (realWeights c) p.real.total
    G.feasible F ∧ G.forest F ∧ U ≤ 2*B ∧
    (∀ k : ℝ, 1 ≤ k → G.terminals.card ≤ 2*k → U ≤ (2-1/k)*B) ∧
    (G.terminals.card ≤ 230000 → U ≤ (2 - 1/115000) * B) ∧
    ∃ L, ∃ hist : G.History p.real.total ∅ (realWeights c) L, history a = schedule L ∧
      let _ := priorityOrder a d
      let H := Run.mkRun hist hp
      let s := G.stats id p.real (realWeights c) L
      let S := survivors d (solve rootTests a).1
      ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
        (∀ t, H.Primary t (k (H.edges t))) →
        let D := H.thirdTotal L
        let W := H.exteriorTotal k L
        let C := ∑ u ∈ Sᶜ, H.lifetime k L u
        DistanceTests H k L (realWeights c) S ∧
        U ≤ 2*s.Y - (2-Params.A)*C ∧
        U ≤ 2*B - max 0 (B - 20/3 * (10*D + s.Z + W)) / 1400 ∧
        (10*D + s.Z + W ≤ 4*B/27 ∨ B/1725 ≤ C → U ≤ (2 - 1/115000) * B) := by
  intro a F U B
  obtain ⟨hf,hforest,h₂,L,hh,hlog,her⟩ := adaptive G c p hc hp
  obtain ⟨hm,hmin⟩ := star_selection G c p
  have h₀ : U ≤ price (realWeights c) (edges m (baseline a.1)) := hmin _ (by simp [a])
  have h₃ : U ≤ price (realWeights c) (edges m (threeway a)) := hmin _ (by simp [a])
  have h₄ : U ≤ price (realWeights c) (edges m (timed a (rootPurchase a))) := hmin _ (by simp [a])
  have hbase := baseline_bound G c hc hp (r:=2) (by norm_num) (fun _ => by linarith)
  have htimed : G.feasible (edges m (timed a (rootPurchase a))) ∧
      G.forest (edges m (timed a (rootPurchase a))) ∧
      price (realWeights c) (edges m (timed a (rootPurchase a))) ≤
        timedBound G c L (rootPurchase a) := by
    have he : timed a (rootPurchase a) = finish ((encode G,rootPurchase a),schedule L) := by
      unfold timed;rw [show history a = schedule L from hlog];rfl
    rw [he];exact finish_correct hh _
  have hok : G.feasible F ∧ G.forest F := by
    change starRound a ∈ [baseline a.1,threeway a,timed a (rootPurchase a)] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    unfold F
    rcases hm with he|he|he <;> rw [he]
    · exact ⟨hbase.1,hbase.2.1⟩
    · exact ⟨hf,hforest⟩
    · exact ⟨htimed.1,htimed.2.1⟩
  have ht (k : ℝ) (hk : 1 ≤ k) (hle : G.terminals.card ≤ 2*k) : U ≤ (2-1/k)*B :=
    h₀.trans (baseline_terminals G c hc hp hk hle).2.2
  refine ⟨hok.1,hok.2,h₃.trans h₂,ht,fun h => ht _ (by norm_num) (by norm_num;exact_mod_cast h),
    L,hh,hlog,?_⟩
  let _ := priorityOrder a d
  intro _ H s S k hk D W C
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have hw := clock_of_schedule G c p hp hc hh hlog
  obtain ⟨hpack,hprice⟩ := Deletion.solve_correct G c p rootTests hc hp hh hlog hk
  have hd : DistanceTests H k L (realWeights c) S :=
    Deletion.stars_shortfall G c p (H:=H) rfl rfl hc hw hs hk hpack
  have hcost : U ≤ timedBound G c L (rootPurchase a) := h₄.trans htimed.2.2
  have hL : C ≤ (2 * s.Y - U)/(2-Params.A) := by
    apply hprice
    change 2 * G.savedRank (edges m (rootPurchase a)) L -
      price (realWeights c) (edges m (rootPurchase a)) ≤ 2 * charged L - U
    unfold timedBound at hcost
    linarith only [hcost]
  have hsave : U ≤ 2*s.Y - (2-Params.A)*C := by
    rw [le_div_iff₀ (by norm_num [Params.A] : 0 < 2-Params.A)] at hL
    linarith only [hL]
  have hr := her k hk
  refine ⟨hd,hsave,h₃.trans hr.1,?_⟩
  rintro (he|he)
  · exact h₃.trans (hr.2 he)
  · obtain ⟨hf0,hw',_,hd0,hl,_,_,_,heq⟩ := hh.accounting hp
    have hB : s.Y ≤ B := by
      change s.Y ≤ s.B
      unfold Stats.Ds at heq
      unfold s
      linarith only [hf0,hw',hd0,hl,heq]
    unfold Params.A at hsave
    linarith only [hsave,hB,he]

end Correct
end ForestBCR.Poly
