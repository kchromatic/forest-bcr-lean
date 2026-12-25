import ForestBCR.PortSelected

/-!
# Atoms of an offset matching

One owner atom represents a pair of paths. A ray has two atoms, its
matched part and its residual part. Both make the same offers to child
labels. This identifies the marginals of the acyclic matching with
the transfers measured on the original, unsplit sheet.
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

abbrev Atom (R D E T : Type) := Run.Owners R D E ⊕ (T × Bool)

def forget : Atom R D E T → Parent R D E T := Sum.map id Prod.fst

variable (b) (a : s.Owners l h) (x : ℝ)
omit [Fintype I] in
section

def grams : Atom R D E T → ℝ :=
  Sum.elim (Owners.mass l h) (fun u => if u.2 then v.mass u.1 - b.paid a x u.1 else b.paid a x u.1)

def take (y : Atom R D E T) : Atom R D E T → ℝ :=
  Sum.elim (fun _ => 0) (fun u => if u.2 then 0 else b.transfer a x (forget y) u.1)

def free : Atom R D E T → Prop := Sum.elim (fun _ => True) (fun u => u.2 = true)

lemma grams_sum (F : Parent R D E T → ℝ) :
    ∑ y, b.grams a x y * F (forget y) = ∑ Y, wt l h v Y * F Y := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine congrArg₂ (·+·) rfl ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool]
  simp [grams,wt,forget];ring

lemma taken {y u} (hp : 0 < b.take a x y u) :
    ∃ t, u = Sum.inr (t,false) ∧ 0 < b.transfer a x (forget y) t := by
  rcases u with o|⟨t,_|_⟩
  · exact (lt_irrefl _ hp).elim
  · exact ⟨t,rfl,hp⟩
  exact (lt_irrefl _ hp).elim

lemma take_capacity (y j) :
    ∑ u with b.key (forget u) = j, b.take a x y u ≤ 1 := by
  rw [sum_filter,Fintype.sum_sum_type]
  cases j with
  | none => simp [take,key,forget]
  | some i =>
    have hh := b.transfer_load a x (forget y) i
    rw [sum_filter] at hh
    simpa [take,key,forget,Fintype.sum_prod_type,Fintype.sum_bool] using hh

end

def depth : Option I → ℝ := fun o => o.elim (peak b.dur univ + 1) b.dur

variable {b x}

def matching (z : EndsAt m c x θ) : Ray.Matching (Option I) (Atom R D E T) where
  label y := b.key (forget y)
  height := b.depth
  terminal := free
  successor := b.succ a x
  mass := b.grams a x
  amount y := by
    rcases y with o|⟨t,_|_⟩
    · exact Owners.nn l h o
    · exact b.paid_nn a x t
    exact sub_nonneg.mpr (m.paid_le a x t)
  take := b.take a x
  nn y u := by
    rcases u with o|⟨t,_|_⟩
    · exact le_rfl
    · exact b.nonnegative a x (forget y) t
    exact le_rfl
  capacity y j := by convert b.take_capacity a x y j using 1; congr 4
  support y u hp := by
    obtain ⟨t,rfl,hp⟩ := b.taken a x hp
    refine ⟨Bool.false_ne_true,b.successor a x hp,?_⟩
    obtain ⟨i,e,hi,he,hr⟩ := b.receives a x _ _ hp
    change b.dur (b.name t) < b.depth (b.key (forget y))
    cases h' : forget y with
    | inl o => exact lt_add_of_le_of_pos (le_peak (mem_univ _)) zero_lt_one
    | inr u =>
      rw [h'] at hr
      change b.dur (b.name t) < b.dur (b.name u)
      rw [b.term,b.term]
      exact (z.parent i t e u hi he hr).2
  balance u hn := by
    rcases u with o|⟨t,_|_⟩
    · exact (hn trivial).elim
    · exact b.grams_sum a x (fun y => b.transfer a x y t)
    exact (hn rfl).elim

end ForestBCR.Pruning.Run.Sheet.Children
end
