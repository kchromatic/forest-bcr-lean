import ForestBCR.PortPair

/-!
# Conditional transfers at the selected offset

Each parent consumes at most one unit per child label. Its conditional
transfer rate is the child's share of the port. Summing over the paired
paths recovers the original capacity coupling without having to order
or split the individual offers by hand.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Sheet.Children
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R C T J I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    [LinearOrder I] [Fintype I] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {c : E → ℝ}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {S : Finset (D × Bool)}
    {b : Sheet.Children w I} {m : b.Marks} {x θ : ℝ}

abbrev Parent (R D E T : Type) := Run.Owners R D E ⊕ T

def wt (l : Lists H.G H.root H.x) (h : Family.Supplements H) (v : Ray.Tokens J T) :
    Parent R D E T → ℝ := Sum.elim (Owners.mass l h) v.mass

omit [Fintype T] in
lemma wt_nn (l : Lists H.G H.root H.x) (h : Family.Supplements H) (v : Ray.Tokens J T)
    (y : Parent R D E T) : 0 ≤ wt l h v y := by
  cases y
  · exact Owners.nn ..
  exact v.nn _

variable (b : Sheet.Children w I) (a : s.Owners l h) (x : ℝ)

def ready (i : C) (e : E ⊕ E) : Parent R D E T → Prop :=
  Sum.elim (fun o => (a i).accepts o e) (fun u => w.cross i u = some e)

def transfer (y : Parent R D E T) (t : T) :=
  ∑ i, ∑ e, if b.Active x i t ∧ ready (w:=w) a i e y then
    (b.port a i e).share t else 0

def paid (t : T) := ∑ y, wt l h v y * b.transfer a x y t

omit [Fintype I] in
section
lemma ready_sum (i e) :
    ∑ y, (if ready (w:=w) a i e y then wt l h v y else 0) = ∑ j, (b.port a i e).parent j := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Eq.trans ?_ ((a i).total_room e)) ?_
  · exact sum_congr rfl fun o _ => by by_cases h : (a i).accepts o e <;> simp [ready,wt,Seats.room,h]
  exact sum_congr rfl fun t _ => by by_cases h : w.cross i t = some e <;> simp [ready,wt,port,Rays.both,Rays.offer,h]

lemma nonnegative (y t) : 0 ≤ b.transfer a x y t :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split;exact Ray.Port.share_nn ..;exact le_rfl

lemma paid_nn (t) : 0 ≤ b.paid a x t :=
  sum_nonneg fun y _ => mul_nonneg (wt_nn ..) (b.nonnegative a x y t)

lemma payment (t) :
    b.paid a x t = ∑ i, ∑ e, if b.Active x i t then
      (∑ j, (b.port a i e).sent t j) else 0 := by
  unfold paid transfer
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases ha : b.Active x i t
  · rw [ite_eq_left ha,show (∑ j, (b.port a i e).sent t j) = _ from
      (mul_sum _ _ _).symm,← b.ready_sum a i e,mul_sum]
    exact sum_congr rfl fun y _ => by simp [ha,mul_ite,mul_comm]
  simp [ha]

lemma receives (y t) (h : 0 < b.transfer a x y t) :
    ∃ i e, b.Active x i t ∧ b.hit i t = some e ∧ ready (w:=w) a i e y := by
  by_contra! hh
  refine h.not_ge (le_of_eq (sum_eq_zero fun i _ => sum_eq_zero fun e _ => ?_))
  split
  next h' =>
    have hn : b.hit i t ≠ some e := fun he => hh i e h'.1 he h'.2
    simp [Ray.Port.share,port,traffic,hn]
  rfl

lemma only_one {i j t u} (ha : b.Active x i t) (hb : b.Active x j u)
    (hh : b.name t = b.name u) : i = j := by
  rw [Active,hh] at ha
  by_contra hn
  rcases b.pieces _ i j hn (ha.1.trans ha.2) (hb.1.trans hb.2) with h|h
  · exact h.not_gt (hb.1.trans ha.2)
  exact h.not_gt (ha.1.trans hb.2)

lemma transfer_eq {i e y t} (ha : b.Active x i t) (he : ready (w:=w) a i e y) :
    b.transfer a x y t = (b.port a i e).share t := by
  rw [transfer,sum_eq_single i]
  · rw [sum_eq_single e]
    · exact ite_eq_left ⟨ha,he⟩
    · intro e' _ hn
      refine ite_eq_right (fun h => hn ?_)
      cases y
      · exact (a i).exclusive h.2 he
      exact Option.some.inj (h.2.symm.trans he)
    simp
  · intro j _ hn
    exact sum_eq_zero fun _ _ => ite_eq_right (fun h => hn (b.only_one x h.1 ha rfl))
  simp

lemma transfer_load (y j) : ∑ t with b.name t = j, b.transfer a x y t ≤ 1 := by
  by_cases h : ∃ t, b.name t = j ∧ 0 < b.transfer a x y t
  · obtain ⟨t,rfl,ht⟩ := h
    obtain ⟨i,e,hi,_,he⟩ := b.receives a x _ _ ht
    have hh := (b.port a i e).share_load (b.name t)
    have h' : (∑ u with b.name u = b.name t, (b.port a i e).share u) ≤ 1 := by
      convert hh using 1;congr 4
    refine le_trans (sum_le_sum fun u hu => ?_) h'
    have hm : b.Active x i u := by unfold Active;rw [(mem_filter.mp hu).2];exact hi
    exact (b.transfer_eq a x hm he).le
  exact (sum_nonpos fun t ht => le_of_not_gt (fun h' => h ⟨t,(mem_filter.mp ht).2,h'⟩)).trans
    zero_le_one

end
end ForestBCR.Pruning.Run.Sheet.Children
end
