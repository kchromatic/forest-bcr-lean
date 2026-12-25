import ForestBCR.CellBudget

/-! # Appending a physical piece to a trace -/
noncomputable section
namespace ForestBCR.Segments.Trace
open Network Finset Restoration
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {M : ℝ} (f : Trace G c L r i)
    (hist : G.History x P c L) (hm : 0 ≤ M) (d : Earlier G L r i J M) (q : Rule)

def beginAt (hist : G.History x P c L) (r i : V) : Trace G c L r i where
  n := 0
  p _ := Sample.vertex hist r i
  start := Sample.vertex_paint ..
  init := rfl
  length _ := 0
  steps _ h := (Nat.not_lt_zero _ h).elim
  lip _ h := (Nat.not_lt_zero _ h).elim

def last := f.p f.n
def paid := (f.profile hist hm d).discounted q d.active

theorem paid_nn : 0 ≤ f.paid hist hm d q := Prefix.discounted_nonneg ..

def mem (a : Sample G L r) (u : V) (l : ℝ) :=
  q.member (Sample.contact hist hm a i u) l

def coeff (a b : Sample G L r) : ℝ :=
  ∏ j ∈ d.active, if mem (i:=i) hist hm q a (d.loc j) (d.dur j) ∧
    mem (i:=i) hist hm q b (d.loc j) (d.dur j) then 1 - q.discount else 1

theorem local_cost (j : ℕ) :
    ((f.profile hist hm d).data q).piece d.active j =
    coeff hist hm d q (f.p j) (f.p (j+1)) *
      (f.length j - ((f.p j).pt.z - (f.p (j+1)).pt.z)) := by
  apply congrArg (· * (f.length j - ((f.p j).pt.z - (f.p (j+1)).pt.z)))
  refine prod_congr rfl fun u hu => ?_
  simp only [Shortcut.Data.factor,Prefix.data,profile,frame,time,ite_eq_left hu,mem]
  rw [ite_eq_left hu]; rfl

variable {a : Sample G L r} {w : ℝ}
structure Step (f : Trace G c L r i) (a : Sample G L r) (w : ℝ) : Prop where
  tied : link G c w f.last.paint a.paint
  diff : f.last.pt.z - a.pt.z ≤ w

def push (h : f.Step a w) : Trace G c L r i where
  n := f.n + 1
  p j := if j ≤ f.n then f.p j else a
  start := by simp [f.start]
  init := by simp [f.init]
  length j := if j < f.n then f.length j else w
  steps j hj := by
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hs
    · simp only [le_refl,↓reduceIte,Nat.lt_irrefl,Nat.not_succ_le_self]
      exact h.tied
    · simp only [hs,hs.le,show j + 1 ≤ f.n from hs,↓reduceIte]
      exact f.steps j hs
  lip j hj := by
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|hs
    · simp only [le_refl,↓reduceIte,Nat.lt_irrefl,Nat.not_succ_le_self]
      exact h.diff
    · simp only [hs,hs.le,show j + 1 ≤ f.n from hs,↓reduceIte]
      exact f.lip j hs

@[simp] theorem push_last (h : f.Step a w) : (f.push h).last = a := by simp [last,push]

theorem push_paid (h : f.Step a w) :
    (f.push h).paid hist hm d q = f.paid hist hm d q +
      coeff hist hm d q f.last a * (w - (f.last.pt.z - a.pt.z)) := by
  unfold paid
  rw [final_payment,final_payment]
  simp only [payment,local_cost]
  change ∑ j ∈ range (f.n + 1), _ = _
  rw [sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have hs := mem_range.mp hj
    simp only [push,hs,hs.le,show j+1 ≤ f.n from hs,↓reduceIte]
  · simp [last,push]

theorem paid_start :
    (beginAt hist r i).paid hist hm d q = 0 := by
  unfold paid
  rw [final_payment]
  simp [payment,beginAt]

theorem along_start :
    (beginAt hist r i).last.pt.along i = 0 := by
  simp [last,beginAt,Sample.vertex,Node.along,Node.shared,stem_self]

theorem along_end :
    (Sample.vertex hist r r).pt.along i = G.phi L r i := by
  simp only [Sample.vertex,Node.along,Node.shared,phi_root,min_eq_left (hist.stem_lower ..),sub_zero]

include hist in
theorem along_le (y : Sample G L r) :
    y.pt.along i ≤ G.phi L r i :=
  sub_le_self _ (le_min y.pt.nn (hist.stem_lower ..))

end ForestBCR.Segments.Trace
