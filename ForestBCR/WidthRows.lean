import ForestBCR.WidthWindow

/-!
# Geometrically separated probes for a single row

Only levels with a nonempty child list need to be retained. The levels
of one owner form a block. The alternating block colors make different
owner intervals of one color disjoint. The same separation accounts for
the repeated use of a path list via disjoint budget increments.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Width
open scoped Classical

variable {V E D R I J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype I] [Fintype J]
    {H : Run V E D R} {r : R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E}

structure Probes (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (I J : Type) where
  level : I → ℝ
  pos : ∀ i, 0 < level i
  sep : ∀ i j, i ≠ j → level i ≤ level j / 5 ∨ level j ≤ level i / 5
  idx : I → J
  onto : Function.Surjective idx
  name : J → D
  inj : Function.Injective name
  v : I → D × Bool
  owner : ∀ i, owns (share H.x r) (level i) (name (idx i))
  use : ∀ i, H.Child k L r (level i) (v i)
  live : ∀ i, 0 < H.longest k L r (level i)

namespace Probes
variable (d : H.Probes k L r I J)

def t (i : I) := (d.name (d.idx i), d.v i)
def len (i : I) := H.longest k L r (d.level i)
def err (i : I) := H.errorTime k L r (d.level i) (d.name (d.idx i))
def amt (i : I) := 3/5 * d.level i
def shareOf (j : J) := H.x.p (d.name j) r

omit [Fintype I] [Fintype J] in
lemma role (i : I) : d.name (d.idx i) < (d.v i).1 ∧ d.level i ≤ H.mass r (d.v i) :=
  (d.owner i).iff_rival.mp (d.use i).1

omit [Fintype I] [Fintype J] in
lemma amt_nn (i : I) : 0 ≤ d.amt i := mul_nonneg (by norm_num) (d.pos i).le

omit [Fintype I] [Fintype J] in
lemma separated {i i' : I} (h : d.level i < d.level i') : d.level i ≤ d.level i'/5 :=
  (d.sep i i' (fun he => h.ne (congrArg d.level he))).resolve_right (by
    linarith only [h,d.pos i])

omit [Fintype I] [Fintype J] in
lemma appearances (s : Finset I) (a : D)
    (h : ∀ i ∈ s, d.name (d.idx i) = a ∨ (d.v i).1 = a) :
    ∑ i ∈ s, d.amt i ≤ 3/4 * H.x.p a r := by
  have hh : DisjointLevels (fun i => d.level i/5) d.level :=
    fun i j h _ _ => d.sep i j h
  have hb (i : I) (hi : i ∈ s) : d.level i ≤ H.x.p a r := by
    rcases h i hi with he|he
    · rw [← he]; exact (d.owner i).2
    · rw [← he]; exact (d.role i).2
  have he := hh.bound s (H.valid.p a r) (fun i _ => by linarith [d.pos i]) hb
    (fun i _ => by linarith [d.pos i])
  simp only [amt,sum_sub_distrib, div_eq_mul_inv,← sum_mul,← mul_sum] at he ⊢
  linarith only [he]

def fiber (j : J) := univ.filter (fun i => d.idx i = j)

omit [Fintype J] in
lemma fiber_nonempty (j : J) : (d.fiber j).Nonempty := by
  obtain ⟨i,hi⟩ := d.onto j
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩

def earliest (j : J) := ((d.fiber j).exists_min_image d.level (d.fiber_nonempty j)).choose
def low (j : J) := d.level (d.earliest j)

omit [Fintype J] in
lemma low_eq (j : J) : d.idx (d.earliest j) = j :=
  (mem_filter.mp ((d.fiber j).exists_min_image d.level (d.fiber_nonempty j)).choose_spec.1).2

omit [Fintype J] in
lemma low_owns (j : J) : owns (share H.x r) (d.low j) (d.name j) := by
  have h := d.owner (d.earliest j)
  rw [d.low_eq] at h
  exact h

omit [Fintype J] in
lemma low_le (i : I) : d.low (d.idx i) ≤ d.level i :=
  ((d.fiber _).exists_min_image d.level (d.fiber_nonempty _)).choose_spec.2 i
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)

omit [Fintype J] in
lemma earlier {a b : J} (h : d.name a < d.name b) : d.shareOf a < d.low b :=
  lt_of_not_ge fun h' => h.not_ge ((d.low_owns b).first h')

def previous (b : J) := univ.filter (fun a => d.name a < d.name b)
def color (b : J) : Bool := decide ((d.previous b).card % 2 = 0)

omit [Fintype I] in
lemma intervening {a b : J} (hab : d.name a < d.name b) (he : d.color a = d.color b) :
    ∃ j, d.name a < d.name j ∧ d.name j < d.name b := by
  have hn : a ∉ d.previous a := by simp [previous]
  by_contra! h
  have heq : d.previous b = insert a (d.previous a) := by
    ext j
    simp only [previous,mem_filter,mem_univ,true_and,mem_insert]
    refine ⟨fun hj => ?_,fun hj => hj.elim (fun h => h.symm ▸ hab) (fun h => h.trans hab)⟩
    exact (le_of_not_gt (fun h' => (h j h').not_gt hj)).eq_or_lt.imp_left (fun h => d.inj h)
  simp only [color,heq,card_insert_of_notMem hn,decide_eq_decide] at he
  omega

lemma spacing {a b : J} (hab : d.name a < d.name b) (he : d.color a = d.color b) :
    d.shareOf a ≤ d.low b / 5 := by
  obtain ⟨j,h₁,h₂⟩ := d.intervening hab he
  have hh : d.low j < d.low b := ((d.low_owns j).2).trans_lt (d.earlier h₂)
  exact (d.earlier h₁).le.trans (d.separated hh)

def start (z : Bool) (j : J) := if d.color j = z then d.low j / 5 else d.shareOf j

lemma owners_disjoint (z : Bool) : DisjointLevels (d.start z) d.shareOf := by
  intro a b h ha hb
  have hc : d.color a = z := by by_contra h'; simp [start,h'] at ha
  have hc' : d.color b = z := by by_contra h'; simp [start,h'] at hb
  rw [start,start,ite_eq_left hc,ite_eq_left hc']
  rcases lt_or_gt_of_ne (d.inj.ne h) with h|h
  · exact Or.inl (d.spacing h (hc.trans hc'.symm))
  · exact Or.inr (d.spacing h (hc'.trans hc.symm))

def size (j : J) := d.shareOf j - d.low j/5
def spent (i : I) := (d.level i - d.low (d.idx i)) / 5

omit [Fintype J] in
lemma size_pos (j : J) : 0 < d.size j := by
  have hh : d.low j ≤ d.shareOf j := (d.low_owns j).2
  have hn : 0 < d.low j := d.pos _
  unfold size; linarith

omit [Fintype J] in
lemma spent_nn (i : I) : 0 ≤ d.spent i :=
  div_nonneg (sub_nonneg.mpr (d.low_le i)) (by norm_num)

omit [Fintype J] in
lemma fits (i : I) : d.spent i + d.amt i ≤ d.size (d.idx i) := by
  have h : d.level i ≤ d.shareOf (d.idx i) := (d.owner i).2
  unfold spent amt size; linarith [d.pos i]

omit [Fintype J] in
lemma charges_disjoint (j : J) (a : ListCost (Finset (E ⊕ E))) (ha : a.amount = d.size j) :
    ∑ i ∈ d.fiber j, a.charge (d.spent i) (d.amt i) ≤ a.total := by
  let lo i := if d.idx i = j then a.top (d.spent i) else 0
  let hi i := if d.idx i = j then a.top (d.spent i + d.amt i) else 0
  have hs : DisjointLevels lo hi := by
    have hu (i : I) (hv : lo i < hi i) : d.idx i = j := by
      by_contra h; simp [lo,hi,h] at hv
    intro i n h hv hw
    have he := hu _ hv
    have he' := hu _ hw
    simp only [lo,hi,he,he',ite_true]
    rcases d.sep i n h with h|h
    · refine Or.inl (a.mono (add_nonneg (d.spent_nn i) (d.amt_nn i)) ?_)
      unfold spent amt
      rw [he,he']; linarith [d.pos i]
    · refine Or.inr (a.mono (add_nonneg (d.spent_nn n) (d.amt_nn n)) ?_)
      unfold spent amt
      rw [he,he']; linarith [d.pos n]
  have hl (i) (hi : i ∈ d.fiber j) : d.idx i = j := (mem_filter.mp hi).2
  have hb (i) (hi' : i ∈ d.fiber j) : hi i ≤ a.total := by
    rw [show hi i = _ from ite_eq_left (hl i hi')]
    exact a.top_le_total (add_nonneg (d.spent_nn i) (d.amt_nn i))
      ((d.fits i).trans_eq (by rw [ha, hl i hi']))
  have he := hs.bound (d.fiber j) a.total_nn
    (fun i h => by simp [lo,hl i h,a.top_nn (d.spent_nn i)]) hb
    (fun i h => by simp [lo,hi,hl i h,a.mono (d.spent_nn i) (le_add_of_nonneg_right (d.amt_nn i))])
  rw [sub_zero] at he
  refine le_trans (le_of_eq ?_) he
  exact sum_congr rfl fun i h => by simp [hi,lo,hl i h,ListCost.charge]

end Probes
end ForestBCR.Pruning.Run
end
