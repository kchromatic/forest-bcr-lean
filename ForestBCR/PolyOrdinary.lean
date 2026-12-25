import ForestBCR.PolyDriver

/-!
# Ordinary growth after any purchases

The algorithm receives no residual capacities. Its single answer works for
every nonnegative real vector covering the still-separated cuts. In particular
this implements the final completion in the isolated-pair algorithm.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime

def ordinary (z : Data) (c : Costs) (s : Mask) : Mask :=
  let m := z.1.2.length
  let L := generate z (List.replicate m 0) c s
  reduce z (merge m s (replay z [] L))

theorem ordinary_time {I : Type} {input : I ↪ List Bool} {z : I → Data}
    {c : I → Costs} {s : I → Mask}
    (hz : ComputableInPolyTime z input dataEnc)
    (hc : ComputableInPolyTime c input costsEnc)
    (hs : ComputableInPolyTime s input maskEnc) :
    ComputableInPolyTime (fun x => ordinary (z x) (c x) (s x)) input maskEnc := by
  have hm := length_list' hz.fst'.snd'
  have hl := generate_time hz (replicate hm (const 0)) hc hs
  have hr := replay_time.comp ((hz.prod (const [])).prod hl)
  exact reduce_time.comp (hz.prod (merge_time hm hs hr))

section Correct
open Network Finset
open scoped Classical
noncomputable local instance (priority := 5000) klassOrdinary {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)}
  {P : Finset (Fin m)} {x c : Fin m → ℝ} {L : List (Phase (Fin n) (Fin m))}

theorem ordinary_active (G : Network (Fin n) (Fin m) (Fin d)) (P : Finset (Fin m)) :
    G.growing (realWeights (fun _ => 0)) P = G.act P := by
  ext U
  norm_num [growing,Network.act,Network.load,realWeights]

theorem ordinary_replay (h : G.History (realWeights (fun _ => 0)) P c L)
    (hx : ∀ i, 0 ≤ x i) (hcov : G.covers P x)
    {r : ℝ} (hr : 0 ≤ r)
    (cap : ∀ T : Finset (Fin m), P ⊆ T → 2 * ((G.act T).card : ℝ) - 2 ≤ r * (G.act T).card) :
    let T := edges m (replay (encode G) [] (schedule L))
    G.feasible (P ∪ T) ∧ price c T ≤ r * budget c x := by
  induction h with
  | @done P c hc hdone =>
    have hp : G.feasible P := by
      by_contra hn
      obtain ⟨U,hu⟩ := act_exists hn
      rw [ordinary_active] at hdone
      simp [hdone] at hu
    change G.feasible (P ∪ edges m []) ∧ price c (edges m []) ≤ _
    rw [edges_nil,union_empty]
    have hbudget : 0 ≤ budget c x := sum_nonneg fun i _ => mul_nonneg (hc i) (hx i)
    exact ⟨hp,by simpa [price] using mul_nonneg hr hbudget⟩
  | @next P c t e L ht _ hz tail ih =>
    let A := G.act P
    let l := replay (encode G) [] (schedule L)
    let T := edges m (unwind (encode G) [] l (mask P,mask {e}))
    have hc := tail.cost_nonneg
    have sub : P ⊆ insert e P := subset_insert _ _
    obtain ⟨hf,hd⟩ := ih (hcov.mono sub) (fun U hu => cap U (sub.trans hu))
    obtain ⟨hsub,hT,hte⟩ := unwind_correct (G := G) [] l P e
      (by simpa only [edges_nil, empty_union, union_insert,insert_union,l] using hf)
    simp only [edges_nil,empty_union] at hT hte
    rw [ordinary_active] at hc hz hd
    have hb : price (debit c (G.rate A) t) T ≤ r * budget (debit c (G.rate A) t) x := by
      refine (price_mono hc hsub).trans ?_
      have b := price_union hc {e} (edges m l)
      rw [singleton_union] at b
      exact b.trans (by simpa only [price,sum_singleton,hz,zero_add,l] using hd)
    rw [price_debit,budget_debit] at hb
    have hq : price (G.rate A) T ≤ r * A.card := by
      rcases T.eq_empty_or_nonempty with h0 | hne
      · rw [h0]; simpa [price] using mul_nonneg hr (Nat.cast_nonneg (α:=ℝ) A.card)
      have deg := degree_bound hT hte (show A ⊆ G.parts P from filter_subset _ _)
        Subset.rfl hne
      change price (G.rate A) T + 2 ≤ 2 * A.card at deg
      change price (G.rate A) T ≤ r * (G.act P).card
      unfold A at *
      linarith only [deg,cap P Subset.rfl]
    simp only [schedule, List.map_cons, replay_cons]
    refine ⟨hT, ?_⟩
    change price c T ≤ _
    have hq' := mul_le_mul_of_nonneg_left hq ht
    unfold A at *
    linarith only [hb,hq',mul_le_mul_of_nonneg_left hcov.budget (mul_nonneg hr ht)]

theorem ordinary_correct (s : Mask) {c : Fin m → ℚ} (hc : ∀ i, 0 ≤ c i)
    (hx : ∀ i, 0 ≤ x i) (hcov : G.covers (edges m s) x)
    {r : ℝ} (hr : 0 ≤ r)
    (cap : ∀ T : Finset (Fin m), edges m s ⊆ T →
      2 * ((G.act T).card : ℝ) - 2 ≤ r * (G.act T).card) :
    let F := edges m (ordinary (encode G) (List.ofFn c) s)
    G.feasible F ∧ G.forest F ∧ price (realWeights c) F ≤
      price (realWeights c) (edges m s) + r * budget (realWeights c) x := by
  have act : ∀ T : Finset (Fin m), edges m s ⊆ T →
      ∀ U ∈ G.growing (realWeights (fun _ => 0)) T, ∃ e, G.crosses U e := by
    intro T hs U hU
    rw [ordinary_active] at hU
    obtain ⟨hp,hd⟩ := mem_filter.mp hU
    have hl := (hcov.mono hs) U (closed_of_part hp) hd
    by_contra! h
    have hz : G.load x U = 0 := by simp only [Network.load,h,ite_false,sum_const_zero]
    linarith
  obtain ⟨H,hh,hlog⟩ := generate_history G _ c s hc act
  obtain ⟨hf,hb⟩ := ordinary_replay hh hx hcov hr cap
  have he : List.ofFn (fun _ : Fin m => (0:ℚ)) = List.replicate m 0 := by simp
  rw [he] at hlog
  let l := replay (encode G) [] (schedule H)
  have hc' := hh.cost_nonneg
  have len : (encode G).1.2.length = m := by simp [encode,links]
  have hvalid : G.feasible (edges m (merge m s l)) := by rw [edges_merge]; exact hf
  obtain ⟨hs,hg,ht⟩ := reduce_correct G _ hvalid
  simp only [ordinary,len,hlog]
  refine ⟨hg,ht,(price_mono hc' hs).trans ?_⟩
  rw [edges_merge]
  exact (price_union hc' _ _).trans (add_le_add_right hb _)

end Correct
end ForestBCR.Poly
