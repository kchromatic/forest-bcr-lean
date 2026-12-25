import ForestBCR.PolyBid
import ForestBCR.PolyOwner

/-! # The finite maximum equals the abstract best bid over all networks -/
namespace ForestBCR.Poly
open Network Finset Pruning.Run
open scoped Classical
noncomputable section

local instance (priority := 5000) klassBid {m : ℕ} : DecidableEq (Fin m) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) (s : Mask) (i : Fin d) (v : Fin n)
  {L : List (Phase (Fin n) (Fin m))}

def waived (c : Fin m → ℚ) (s : Mask) (j : Fin m) :=
  if s.getD j.val false then 0 else c j

theorem discounted_eq :
    discounted (request G c p) s = request G (waived c s) p := by
  simp only [discounted,request,config,List.length_ofFn,List.map_range_eq_ofFn,
    List.getD_ofFn]
  rfl

theorem waived_price (T : Finset (Fin m)) :
    price (realWeights (waived c s)) T = price (realWeights c) (T \ edges m s) := by
  rw [price,price,←filter_notMem_eq_sdiff,sum_filter]
  refine sum_congr rfl ?_
  intro e _
  simp only [realWeights,waived,edges,mem_filter,mem_univ,true_and]
  split <;> simp_all

theorem strip_eq (t : Mask) :
    edges m (strip (request G c p) s t) = edges m t \ edges m s := by
  ext j
  simp only [strip,request,config,List.length_ofFn,List.map_range_eq_ofFn,edges,
    mem_filter,mem_univ,true_and,mem_sdiff,List.getD_ofFn,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true]

theorem branches_correct (hc : ∀ j, 0 ≤ c j) {T : Finset (Fin m)}
    (hr : reaches G (edges m s ∪ T) i v) :
    let a := request G c p
    reaches G (edges m (branches a s i.val v.val)) i v ∧
      price (realWeights c) (edges m (incrementPath a s i.val v.val)) ≤
        price (realWeights c) T := by
  have hw (j) : 0 ≤ waived c s j := by unfold waived;split;exact le_rfl;exact hc _
  obtain ⟨h₁,h₂,hcost⟩ :=
    steiner_correct G (waived c s) p hw (hr.1.trans hr.2.symm) hr.1
  rw [waived_price,waived_price,union_sdiff_left] at hcost
  dsimp only [incrementPath,branches]
  rw [discounted_eq,endpoint_eq,strip_eq]
  exact ⟨⟨h₂,h₁.symm.trans h₂⟩,
    hcost.trans (price_mono (fun j => Rat.cast_nonneg.mpr (hc j)) sdiff_subset)⟩

theorem bidAt_eq (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    let a := request G c p
    let b := edges m (branches a s i.val v.val)
    let T := edges m (incrementPath a s i.val v.val)
    (bidAt a s i.val v.val : ℝ) =
      if reaches G b i v then rootCredit G L i v - price (realWeights c) T else 0 := by
  let _ := priorityOrder (request G c p) d
  intro _
  dsimp only
  rw [bidAt,endpoint_eq,apply_ite Rat.cast,Rat.cast_sub,Rat.cast_zero,rootValue_eq G c p _ _ hw,
    show (request G c p).1.2 = List.ofFn c from rfl,score_price]
  refine if_congr ?_ rfl rfl
  rw [spans_eq,reaches]
  exact ⟨fun h => ⟨h.2,h.1.symm.trans h.2⟩,fun h => ⟨h.1.trans h.2.symm,h.1⟩⟩

theorem incrementPath_reaches (hr : reaches G
    (edges m (branches (request G c p) s i.val v.val)) i v) :
    reaches G (edges m s ∪ edges m (incrementPath (request G c p) s i.val v.val)) i v := by
  rw [incrementPath,strip_eq,union_sdiff_self_eq_union]
  exact hr.mono subset_union_right

theorem bestBid_eq (hc : ∀ j, 0 ≤ c j)
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    (bestBid (request G c p) s i.val : ℝ) = bid G (realWeights c) L i (edges m s) := by
  let _ := priorityOrder (request G c p) d
  intro _
  let a := request G c p
  have h (b : ℝ) : (bestBid a s i.val : ℝ) ≤ b ↔
      0 ≤ b ∧ ∀ u : Fin n, (bidAt a s i.val u.val : ℝ) ≤ b := by
    rw [bestBid,show a.1.1.1.1 = n from rfl,List.map_range_eq_ofFn,fold_max_le,Rat.cast_zero]
    refine and_congr_right (fun _ => ?_)
    exact ⟨fun h' u => h' _ (List.mem_ofFn.mpr ⟨u,rfl⟩),by
      intro h' x hx; obtain ⟨u,rfl⟩ := List.mem_ofFn.mp hx; exact h' u⟩
  apply le_antisymm
  · refine (h _).mpr ⟨bid_nn ..,?_⟩
    intro u
    rw [bidAt_eq G c p s i u hw]
    split
    · exact bid_offer (incrementPath_reaches G c p s i u ‹_›)
    · exact bid_nn ..
  · obtain ⟨hn,hm⟩ := (h _).mp le_rfl
    by_cases hz : bid G (realWeights c) L i (edges m s) = 0
    · rw [hz]; exact hn
    obtain ⟨u,T,hr,he⟩ := bid_realized hz
    obtain ⟨hr',ht⟩ := branches_correct G c p s i u hc hr
    rw [he]
    refine le_trans ?_ (hm u)
    rw [bidAt_eq G c p s i u hw,ite_eq_left hr']
    exact sub_le_sub le_rfl ht

theorem fold_max_mem (l : List ℚ) (r : ℚ) : l.foldl max r = r ∨ l.foldl max r ∈ l := by
  induction l generalizing r with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [List.foldl_cons]
    rcases ih (max r a) with h|h
    · rw [h]; rcases le_total r a with hh|hh
      · exact .inr (by rw [max_eq_right hh];simp)
      · exact .inl (max_eq_left hh)
    exact .inr (List.mem_cons_of_mem _ h)

theorem winner_exists_bid (a : Request) (s : Mask) (i : ℕ) (h : 0 < bestBid a s i) :
    let v := (bestVertices a s i).getD 0 0
    v < a.1.1.1.1 ∧ bidAt a s i v = bestBid a s i := by
  have hm := (fold_max_mem ((List.range a.1.1.1.1).map (bidAt a s i)) 0).resolve_left h.ne'
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  have hh : v ∈ bestVertices a s i := List.mem_filter.mpr ⟨hv,decide_eq_true he⟩
  have h' : (bestVertices a s i).getD 0 0 ∈ bestVertices a s i := by
    cases he' : bestVertices a s i with
    | nil => simp [he'] at hh
    | cons => simp
  exact ⟨List.mem_range.mp (List.mem_filter.mp h').1,
    of_decide_eq_true (List.mem_filter.mp h').2⟩

theorem attach_spec (hc : ∀ j, 0 ≤ c j)
    (hw : observe (clock (request G c p)) = phases L) :
    let _ := priorityOrder (request G c p) d
    let a := request G c p
    let b := bid G (realWeights c) L i (edges m s)
    let T := edges m (attach a s i.val)
    (b = 0 ∧ T = ∅) ∨ ∃ u, reaches G (edges m s ∪ T) i u ∧
      b = rootCredit G L i u - price (realWeights c) T := by
  let _ := priorityOrder (request G c p) d
  intro _
  let a := request G c p
  have hb := bestBid_eq G c p s i hc hw
  dsimp only
  simp only [attach,decide_eq_true_eq]
  by_cases h : 0 < bestBid a s i.val
  · obtain ⟨hv,he⟩ := winner_exists_bid a s i.val h
    let u : Fin n := ⟨_,hv⟩
    have hu : (bidAt a s i.val u.val : ℝ) = (bestBid a s i.val : ℝ) := congrArg Rat.cast he
    rw [bidAt_eq G c p s i u hw] at hu
    split at hu
    · rename_i hr
      rw [ite_eq_left h]
      exact .inr ⟨u,incrementPath_reaches G c p s i u hr,hb.symm.trans hu.symm⟩
    · exact False.elim (((Rat.cast_pos (K:=ℝ)).mpr h).ne hu)
  · rw [ite_eq_right h,edges_nil]
    exact .inl ⟨le_antisymm (hb ▸ Rat.cast_nonpos.mpr (not_lt.mp h)) (bid_nn ..),rfl⟩

end
end ForestBCR.Poly
