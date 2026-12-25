import ForestBCR.PortAxis

/-!
# Unmatched child offers and missed crossings

The two lengths charged to one full token are disjoint subsets of its
missed length. The initial ray offers and the pullback of the window
offers to the common offset axis are counted separately.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Sheet
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R C T J I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    [LinearOrder I] [Fintype I] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {c : E → ℝ}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {S : Finset (D × Bool)}

namespace Children
variable {b : Children w I}

structure Marks (b : Children w I) where
  pre : T → ℝ
  offered : ∀ t, (v.v t).l ≤ w.used t +
    (if (v.v t).full then 0 else (1-(v.v t).t)*(v.v t).l) + pre t
  miss : C → T → Prop
  hit : ∀ i t, miss i t → b.hit i t = none ∧ (v.v t).full
  window : ∀ i t, miss i t →
    0 ≤ b.lo i (b.name t) ∧ b.lo i (b.name t) ≤ b.hi i (b.name t) ∧
    b.hi i (b.name t) ≤ ε ∧ s.len i = (b.hi i (b.name t) - b.lo i (b.name t)) * (v.v t).l
  disjoint : ∀ t, pre t + ∑ i, (if miss i t then s.len i else 0) ≤
    if (v.v t).full then (v.v t).missed else 0

namespace Marks
variable (m : b.Marks) (a : s.Owners l h)

def Ip := ∑ t, v.mass t * m.pre t
def Ic := ∑ t, v.mass t * ∑ i, (if m.miss i t then s.len i else 0)

omit [Fintype I] in
lemma c_nn : 0 ≤ m.Ic := sum_nonneg fun t _ => mul_nonneg (v.nn _)
  (sum_nonneg fun _ _ => by split;exact s.nn _;exact le_rfl)

omit [Fintype I] in
lemma lost_le : m.Ip + m.Ic ≤ v.missed := by
  rw [Ip,Ic,← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  rw [← mul_add]
  exact (mul_le_mul_of_nonneg_left (m.disjoint t) (v.nn t)).trans_eq (by simp [mul_ite])

omit [Fintype I] in
lemma pre_le : v.duration ≤ w.occupied + v.uncovered + m.Ip := by
  rw [Rays.occupied,Ray.Tokens.uncovered,Ip,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun t _ => (mul_le_mul_of_nonneg_left (m.offered t) (v.nn t)).trans_eq ?_
  simp only [mul_add,mul_ite,mul_zero]

theorem vacant (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hr : Family.Restored H k L S v) :
    ∑ x, (b.chart a).vol x ≤ (H.G.stats H.root H.x c L).F +
      2*μ*H.widthTotal k L/lam^(Params.g-1) + (∑ u ∈ Sᶜ, H.lifetime k L u) +
      v.uncovered + m.Ip := by
  rw [b.volume]
  exact vacancy hist hs hk hr m.pre_le (w.free_eq a).le

def mass (i : C) (t : T) := (∑ e, (b.port a i e).lost t) + if m.miss i t then v.mass t else 0
def present (i : C) (t : T) := (b.hit i t).isSome ∨ m.miss i t
def fee (i : C) (t : T) (x : ℝ) :=
  ((v.v t).l * m.mass a i t) *
    if b.lo i (b.name t) < x ∧ x < b.hi i (b.name t) then 1 else 0
def loss (x : ℝ) := ∑ t, ∑ i, m.fee a i t x
def fits (d : Ray.Axis) := ∀ i t, m.present i t →
  d.contains (b.lo i (b.name t)) ∧ d.contains (b.hi i (b.name t))

omit [Fintype I] in
lemma time (i t) (h : m.present i t) :
    0 ≤ b.lo i (b.name t) ∧ b.lo i (b.name t) ≤ b.hi i (b.name t) ∧
    b.hi i (b.name t) ≤ ε ∧ s.len i = (b.hi i (b.name t) - b.lo i (b.name t)) * (v.v t).l := by
  rcases h with h|h
  · obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp h
    simpa only [b.term] using b.window i t e he
  exact m.window i t h

omit [Fintype I] in
lemma axis : ∃ d : Ray.Axis, m.fits d := by
  let f (z : C × T) := b.lo z.1 (b.name z.2)
  let g (z : C × T) := b.hi z.1 (b.name z.2)
  obtain ⟨d,hd⟩ := Ray.Axis.exists_axis (univ.image f ∪ univ.image g)
  refine ⟨d,fun i t ht => ?_⟩
  obtain ⟨hn,ha,hb,_⟩ := m.time i t ht
  exact ⟨hd _ (mem_union_left _ (mem_image_of_mem f (mem_univ (i,t)))) hn (ha.trans hb),
    hd _ (mem_union_right _ (mem_image_of_mem g (mem_univ (i,t)))) (hn.trans ha) hb⟩

omit [Fintype I] in
lemma zero (i t) (h : ¬ m.present i t) : m.mass a i t = 0 := by
  have hn : ¬ m.miss i t := fun ht => h (.inr ht)
  have he : b.hit i t = none := by cases he : b.hit i t; rfl; exact (h (.inl (by simp [he]))).elim
  rw [mass,ite_eq_right hn,add_zero]
  refine sum_eq_zero fun e _ => le_antisymm ?_ ((b.port a i e).lost_nn _)
  exact ((b.port a i e).lost_le t).trans_eq (by simp [port,traffic,he])

omit [Fintype I] in
lemma one {d : Ray.Axis} (hd : m.fits d) (i t) :
    d.integral (m.fee a i t) = s.len i * m.mass a i t := by
  unfold fee
  by_cases h : m.present i t
  · rw [Ray.Axis.mul, d.interval (hd i t h).1 (hd i t h).2 (m.time i t h).2.1,
      (m.time i t h).2.2.2];ring
  simp [m.zero a _ _ h,Ray.Axis.integral]


lemma unmatched :
    ∑ x, (b.chart a).vol x * ((b.chart a).offers x).card =
      ∑ t, ∑ i, s.len i * ∑ e, (b.port a i e).lost t := by
  let d := b.chart a
  have he (x) : d.vol x * (d.offers x).card =
      ∑ t, if t ∈ d.offers x then d.vol x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
  change ∑ x, d.vol x * (d.offers x).card = _
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun e _ => by rw [← sum_filter];exact d.lost i e t

lemma offsets {d : Ray.Axis} (hd : m.fits d) :
    (d.windows (m.loss a)).integral =
      (∑ x, (b.chart a).vol x * ((b.chart a).offers x).card) + m.Ic := by
  change d.integral (fun x => ∑ t, ∑ i, m.fee a i t x) = _
  rw [unmatched a]
  rw [d.sum _ (fun t x => ∑ i, m.fee a i t x),Ic,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [d.sum _ (fun i => m.fee a i t),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [m.one a hd,mass,mul_add]
  split <;> ring

/-- All input equalities on the offset, volume, full-token and missed
terms of the duration argument are now consequences of the sheet,
the initial and child marks, and the shared physical crossings. -/
def subdivision {E₁ E₂ : Type} [Fintype J] [Fintype E₁] [Fintype E₂]
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hr : Family.Restored H k L S v)
    (hp : H.Packed k L c S)
    (first : Restoration.Account J T E₁ pT v.mass (fun i => (v.v i).wT))
    (second : Restoration.Account J T E₂ pF v.mass (fun i => (v.v i).wF))
    (hfirst : ∑ e, first.c e ≤ (H.G.stats H.root H.x c L).excess)
    (hsecond : ∑ e, second.c e ≤ (H.G.stats H.root H.x c L).excess)
    (p : H.WindowWalks k L c S (b.chart a)) (he : p.excess = surplus v)
    {d : Ray.Axis} (hd : m.fits d) :
    H.Subdivision k L c S v (d.windows (m.loss a)) I T (Ray.Chart.Cell C (E ⊕ E) I T) E₁ E₂ where
  starts := hr
  partials := first
  branches := second
  first := hfirst
  second := hsecond
  unmatched := p.layout hp hist.cost_nonneg
  Ic := m.Ic
  Ip := m.Ip
  c_nn := m.c_nn
  disjoint := m.lost_le
  terms := b.terms a p he
  port := m.vacant a hist hs hk hr
  offsets := m.offsets a hd

end Marks
end Children
end ForestBCR.Pruning.Run.Sheet
end
