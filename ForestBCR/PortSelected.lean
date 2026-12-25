import ForestBCR.PortTransfer

/-!
# Conservation at one offset

Selection inside the open cell partitions the mass of each child
token into matched and free portions. A free portion is marked as a
failure precisely when the token is present somewhere in the window.
The sum of their weighted durations is the offset objective's loss.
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

namespace Marks
variable (m : b.Marks) (a : s.Owners l h) (x : ℝ)
omit [Fintype I] in
section

def occurs (t : T) := ∃ i, b.Active x i t ∧ m.present i t

lemma no_occurrence {t : T} (hn : ¬m.occurs x t) : b.paid a x t = 0 := by
  rw [paid]
  refine sum_eq_zero fun y _ => mul_eq_zero_of_right _ (le_antisymm ?_ (b.nonnegative a x y t))
  by_contra! h
  obtain ⟨i,e,hi,he,_⟩ := b.receives a x _ _ h
  exact hn ⟨i,hi,Or.inl (by simp [he])⟩

lemma at_site (t : T) (i : C) :
    m.mass a i t + ∑ e, ∑ j, (b.port a i e).sent t j =
      if m.present i t then v.mass t else 0 := by
  have hh : (∑ e, (b.port a i e).lost t) + ∑ e, ∑ j, (b.port a i e).sent t j =
      ∑ e, b.traffic i e t := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun e _ => (b.port a i e).row t
  rw [mass,add_right_comm,hh]
  by_cases hm : m.miss i t
  · simp [traffic,(m.hit i t hm).1,present,hm]
  cases he : b.hit i t <;> simp [traffic,present,he,hm]

lemma balance (t : T) :
    (∑ i, if b.Active x i t then m.mass a i t else 0) + b.paid a x t =
      if m.occurs x t then v.mass t else 0 := by
  rw [b.payment,← sum_add_distrib]
  have he (i) :
      (if b.Active x i t then m.mass a i t else 0) + (∑ e, if b.Active x i t then
        ∑ j, (b.port a i e).sent t j else 0) =
      if b.Active x i t ∧ m.present i t then v.mass t else 0 := by
    by_cases h : b.Active x i t
    · simp only [h,ite_true,true_and,m.at_site]
    simp [h]
  rw [sum_congr rfl fun i _ => he i]
  by_cases h : m.occurs x t
  · rw [ite_eq_left h]
    obtain ⟨i,hi,hm⟩ := h
    rw [sum_eq_single i]
    · exact ite_eq_left ⟨hi,hm⟩
    · exact fun j _ hn => ite_eq_right (fun h => hn (b.only_one x h.1 hi rfl))
    simp
  rw [ite_eq_right h]
  exact sum_eq_zero fun i _ => ite_eq_right (fun he => h ⟨i,he⟩)

include m in
lemma paid_le (t : T) : b.paid a x t ≤ v.mass t := by
  refine le_trans (le_add_of_nonneg_left ?_) ((m.balance a x t).trans_le ?_)
  · refine sum_nonneg fun i _ => ?_
    split
    · refine add_nonneg (sum_nonneg fun _ _ => Ray.Port.lost_nn ..) ?_
      split;exact v.nn _;exact le_rfl
    exact le_rfl
  · split;exact le_rfl;exact v.nn _

lemma loss_eq : m.loss a x =
    ∑ t, if m.occurs x t then (v.mass t - b.paid a x t) * (v.v t).l else 0 := by
  refine sum_congr rfl fun t _ => ?_
  have he (i) : m.fee a i t x =
      (if b.Active x i t then m.mass a i t else 0) * (v.v t).l := by
    unfold fee Active
    split <;> ring
  rw [sum_congr rfl fun i _ => he i,← sum_mul,eq_sub_of_add_eq (m.balance a x t)]
  split
  · rfl
  next h => rw [m.no_occurrence a x h,sub_zero,zero_mul]

end
end Marks

variable (b : Children w I) (a : s.Owners l h) (x : ℝ)
omit [Fintype I] in
section

def rowOf (w : s.Rays v) : Parent R D E T → R := Sum.elim Prod.fst w.row
def key (b : Children w I) : Parent R D E T → Option I := Sum.elim (fun _ => none) (some ∘ b.name)

lemma contact_row {y t} (hp : 0 < b.transfer a x y t) :
    rowOf w y = w.row t := by
  obtain ⟨i,e,_,he,hp⟩ := b.receives a x _ _ hp
  rw [(b.valid _ _ _ he).2.1]
  cases y
  · exact hp.1
  exact (w.valid _ _ _ hp).2.1

lemma same_key {i e d y z} (hy : ready (w:=w) a i e y) (hz : ready (w:=w) a i d z) :
    b.key y = b.key z := by
  have hn (z t e d) (hy : (a i).accepts z e) (ht : w.cross i t = some d) : False :=
    hy.2.2 ((a i).ray (w.valid _ _ _ ht).1 _ _)
  cases y with
  | inl o =>
    cases z
    · rfl
    exact (hn _ _ _ _ hy hz).elim
  | inr t =>
    cases z with
    | inl o => exact (hn _ _ _ _ hz hy).elim
    | inr u =>
      have hr := w.valid _ _ _ hy
      have hs := w.valid _ _ _ hz
      have he : b.name t = b.name u := b.inj
        (Prod.ext (by dsimp only; rw [b.atRow,b.atRow,hr.2.1,hs.2.1])
          (by dsimp only; rw [b.label,b.label,hr.2.2.1,hs.2.2.1]))
      exact congrArg some he

def succ (j : Option I) : Option I :=
  if h : ∃ o : Option I, ∃ t y, some (b.name t) = j ∧ 0 < b.transfer a x y t ∧ b.key y = o
  then h.choose else none

end
lemma successor {y t} (hp : 0 < b.transfer a x y t) :
    b.key y = b.succ a x (some (b.name t)) := by
  unfold succ
  split
  next h =>
    obtain ⟨u,z,he,hz,hz'⟩ := h.choose_spec
    obtain ⟨i,e,hi,_,h₁⟩ := b.receives a x _ _ hp
    obtain ⟨j,d,hj,_,h₂⟩ := b.receives a x _ _ hz
    rw [b.only_one x hj hi (Option.some.inj he)] at h₂
    exact (b.same_key a h₁ h₂).trans hz'
  next h => exact (h ⟨_,t,y,rfl,hp,rfl⟩).elim

end ForestBCR.Pruning.Run.Sheet.Children
end
