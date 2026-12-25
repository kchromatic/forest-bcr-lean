import ForestBCR.WidthMatch

/-!
# Five simultaneous path lists and their excess budgets

Four owner lists (indexed by side and alternating block color) and
one child list are constructed by the disjoint-interval routing lemma.
An owner's two list prices are debited by disjoint increments. The
child prices are paid in full.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Width Routing
open scoped Classical
variable {V E D R I J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype I] [Fintype J]
    {H : Run V E D R} {r : R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E}

def rowBudget (H : Run V E D R) (L : List (Phase V E)) (r : R) (c : E → ℝ) :=
  budget (H.G.toll L (H.root r) c) (arcs H.x r)

abbrev TripPath (E : Type) := Finset (E ⊕ E)

omit [Fintype D] [LinearOrder D] in
lemma path_sums {s : I → V} {d : I → ℝ} {w : I → TripPath E → ℝ}
    (hist : H.G.History x P c L)
    (hw : Packing H.G.src H.G.dst (arcs H.x r) (H.root r) s d w) :
    (∑ i, ∑ Q, w i Q * H.excessPrice L r c Q) ≤ H.rowBudget L r c := by
  refine le_trans (le_of_eq ?_) (hw.cost (hist.toll_nn (H.root r)))
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype D] [LinearOrder D] in
lemma excess_nn (hist : H.G.History x P c L) (r Q) : 0 ≤ H.excessPrice L r c Q :=
  sum_nonneg fun _ _ => hist.toll_nn _ _

omit [Fintype D] [LinearOrder D] in
def pathList {s : V} {d : ℝ} {w : TripPath E → ℝ}
    (hist : H.G.History x P c L)
    (hp : Single H.G.src H.G.dst (arcs H.x r) (H.root r) s d w) (hd : 0 < d) :
    ListCost (TripPath E) where
  w := w
  price := H.excessPrice L r c
  weight := hp.nn
  nn := excess_nn hist r
  support := by
    obtain ⟨Q,_,hQ⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ Q, w Q) ≠ 0 from
      hp.amount.symm ▸ hd.ne')
    exact ⟨Q,lt_of_le_of_ne (hp.nn _) hQ.symm⟩

namespace Probes
variable (d : H.Probes k L r I J)

def supply (i : I) := d.level i - d.level i/5
def allowance (j : J) (z : Bool) := d.shareOf j - d.start z j

omit [Fintype I] [Fintype J] in
lemma supply_pos (i) : 0 < d.supply i := by unfold supply; linarith only [d.pos i]

omit [Fintype J] in
lemma children :
    ∃ w, Packing H.G.src H.G.dst (arcs H.x r) (H.root r) (H.loc ∘ d.v) d.supply w := by
  apply H.valid.levels r (fun i => (d.v i).1) _ _ (fun i => d.level i/5) d.level
  · exact fun i j h _ _ => d.sep i j h
  · exact fun i => by linarith only [d.pos i]
  · exact fun i => by linarith only [d.pos i]
  · exact fun i => (d.role i).2
  · intro i
    simp only [Function.comp_apply,loc,tip]
    split <;> simp

lemma color_list (b z : Bool) :
    ∃ w, Packing H.G.src H.G.dst (arcs H.x r) (H.root r)
      (fun j => H.tip (d.name j) b) (fun j => d.allowance j z) w := by
  refine H.valid.levels r d.name _ ?_ (d.start z) d.shareOf (d.owners_disjoint z) ?_ ?_ ?_
  · intro j; unfold tip; split <;> simp
  · intro j
    rw [start]
    split
    · exact div_nonneg (d.pos _).le (by norm_num)
    · exact H.valid.p _ _
  · intro j
    rw [start]
    split
    · exact sub_nonneg.mp (d.size_pos j).le
    · exact le_rfl
  · exact fun _ => le_rfl

lemma side_list (hist : H.G.History x P c L) (b : Bool) :
    ∃ w : J → TripPath E → ℝ,
      (∀ j, Single H.G.src H.G.dst (arcs H.x r) (H.root r)
        (H.tip (d.name j) b) (d.size j) (w j)) ∧
      (∑ j, ∑ Q, w j Q * H.excessPrice L r c Q) ≤ 2*H.rowBudget L r c := by
  choose t ht using d.color_list b
  refine ⟨fun j => t (d.color j) j,fun j => ?_,?_⟩
  · have he : d.allowance j (d.color j) = d.size j := by simp [allowance,start,size]
    rw [← he]
    exact (ht (d.color j)).single j
  · have hh := add_le_add (path_sums hist (ht true)) (path_sums hist (ht false))
    rw [← two_mul,← sum_add_distrib] at hh
    refine le_trans (sum_le_sum fun j _ => ?_) hh
    have hn (z) : 0 ≤ ∑ Q, t z j Q * H.excessPrice L r c Q :=
      sum_nonneg fun _ _ => mul_nonneg ((ht z).nn ..) (excess_nn hist ..)
    dsimp only
    cases d.color j
    · exact le_add_of_nonneg_left (hn true)
    · exact le_add_of_nonneg_right (hn false)

structure Five (d : H.Probes k L r I J) (c : E → ℝ) where
  child : I → ListCost (TripPath E)
  owner : Bool → J → ListCost (TripPath E)
  hc : Packing H.G.src H.G.dst (arcs H.x r) (H.root r) (H.loc ∘ d.v) d.supply
    (fun i => (child i).w)
  ho : ∀ b j, Single H.G.src H.G.dst (arcs H.x r) (H.root r) (H.tip (d.name j) b)
    (d.size j) (owner b j).w
  cp : ∀ i, (child i).price = H.excessPrice L r c
  op : ∀ b j, (owner b j).price = H.excessPrice L r c
  cb : ∑ i, (child i).total ≤ H.rowBudget L r c
  ob : ∀ b, ∑ j, (owner b j).total ≤ 2*H.rowBudget L r c

theorem five (hist : H.G.History x P c L) : Nonempty (d.Five c) := by
  obtain ⟨w,hw⟩ := d.children
  choose t ht hb using d.side_list hist
  exact ⟨⟨fun i => pathList hist (hw.single i) (d.supply_pos i),
    fun b j => pathList hist (ht b j) (d.size_pos j), hw, ht, fun _ => rfl,
    fun _ _ => rfl, path_sums hist hw, hb⟩⟩

namespace Five
variable {d} (f : d.Five c)

def debit (b : Bool) (i : I) :=
  (f.owner b (d.idx i)).charge (d.spent i) (d.amt i)
def paid (i : I) := f.debit false i + f.debit true i + (f.child i).total

lemma paid_total : ∑ i, f.paid i ≤ 5 * H.rowBudget L r c := by
  have he (b) : ∑ i, f.debit b i ≤ 2*H.rowBudget L r c := by
    rw [← sum_fiberwise univ d.idx]
    refine le_trans (sum_le_sum fun j _ => ?_) (f.ob b)
    refine le_trans (le_of_eq ?_) (d.charges_disjoint j (f.owner b j) (f.ho b j).amount)
    exact sum_congr rfl fun i hi => by rw [debit,(mem_filter.mp hi).2]
  rw [show (∑ i, f.paid i) = _ from sum_add_distrib, sum_add_distrib]
  linarith only [he true,he false,f.cb]

end Five
end Probes
end ForestBCR.Pruning.Run
end
