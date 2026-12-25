import ForestBCR.PortTests

/-!
# The chart of child windows

This file implements the per-label matching on the actual directed
ports of a sheet. A full token offers along its window. A partial
token contributes no child mass. Both kinds may provide a parent
crossing. The resulting residual volume is exactly the unused area.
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

structure Children (w : s.Rays v) (I : Type) [LinearOrder I] where
  name : T → I
  loc : I → D × Bool
  row : I → R
  inj : Function.Injective (fun i => (row i,loc i))
  label : ∀ t, loc (name t) = w.label t
  atRow : ∀ t, row (name t) = w.row t
  dur : I → ℝ
  nn : ∀ j, 0 ≤ dur j
  ordered : Monotone dur
  term : ∀ t, dur (name t) = (v.v t).l
  hit : C → T → Option (E ⊕ E)
  valid : ∀ i t e, hit i t = some e →
    (v.v t).full ∧ w.row t = s.row i ∧ e ∈ w.raw t ∧
    H.G.src e ∈ H.far (s.row i) (s.phase i) (s.label i) ∧
    H.G.dst e ∉ H.far (s.row i) (s.phase i) (s.label i)
  lo : C → I → ℝ
  hi : C → I → ℝ
  pieces : ∀ j, DisjointLevels (fun i => lo i j) (fun i => hi i j)
  window : ∀ i t e, hit i t = some e →
    0 ≤ lo i (name t) ∧ lo i (name t) ≤ hi i (name t) ∧ hi i (name t) ≤ ε ∧
    s.len i = (hi i (name t) - lo i (name t)) * dur (name t)

namespace Children
variable (b : Children w I) (a : s.Owners l h)

def full (v : Ray.Tokens J T) (t : T) := if (v.v t).full then v.mass t else 0
def traffic (i : C) (e : E ⊕ E) (t : T) :=
  if b.hit i t = some e then v.mass t else 0

omit [Fintype I] in
lemma cap (i : C) (e : E ⊕ E) (j : I) :
    ∑ t with b.name t = j, b.traffic i e t ≤ s.cap i e := by
  unfold traffic Sheet.cap windowCapacity
  rw [← sum_filter]
  unfold leaves
  split
  · rw [one_mul]
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => v.nn _)) (w.cap _ (b.loc j) _)
    intro t ht
    obtain ⟨hh,h'⟩ := mem_filter.mp ht
    obtain ⟨_,hr,hr',_⟩ := b.valid _ _ _ h'
    exact mem_filter.mpr ⟨mem_univ _,hr,by rw [← (mem_filter.mp hh).2,b.label],hr'⟩
  next hn =>
    rw [zero_mul]
    exact (sum_eq_zero fun t ht => False.elim
      (hn (b.valid _ _ _ (mem_filter.mp ht).2).2.2.2)).le

def port (i : C) (e : E ⊕ E) : Ray.Port I T ((D × AP E) ⊕ T) where
  label := b.name
  x := s.cap i e
  child := b.traffic i e
  parent j := w.both a i j e
  nn t := by unfold traffic;split;exact v.nn _;exact le_rfl
  pn j := (w.jointly a i).nn j _
  cap j := by convert b.cap i e j using 1; congr 4
  load := (w.jointly a i).cap e

def chart : Ray.Chart C (E ⊕ E) ((D × AP E) ⊕ T) I T where
  port := b.port a
  len := s.len
  nn := s.nn
  label := b.name
  same _ _ := rfl
  mass := full v
  mass_nn t := by unfold full;split;exact v.nn _;exact le_rfl
  offer := b.hit
  ticket i e t := by
    change b.traffic i e t = _
    unfold traffic
    split
    next ht => exact (ite_eq_left (b.valid _ _ _ ht).1).symm
    rfl
  dur := b.dur
  dur_nn := b.nn
  ordered := b.ordered
  lo := b.lo
  hi := b.hi
  pieces := b.pieces
  window := b.window

lemma volume :
    ∑ x, (b.chart a).vol x = w.emptyArea a := (b.chart a).total

lemma common {t j} (hj : j ∈ (b.chart a).earlier t) :
    b.row j = b.row (b.name t) := by
  obtain ⟨_,_,i,hi⟩ := mem_filter.mp hj
  obtain ⟨e,ht,u,rfl,hu⟩ := (b.chart a).meet_offer hi
  change b.row (b.name u) = _
  rw [b.atRow,b.atRow,(b.valid _ _ _ hu).2.1,(b.valid _ _ _ ht).2.1]

lemma distinct (t) :
    Set.InjOn b.loc ↑(insert (b.name t) ((b.chart a).earlier t)) := by
  have hh (j) (hj : j ∈ insert (b.name t) ((b.chart a).earlier t)) :
      b.row j = b.row (b.name t) :=
    (mem_insert.mp hj).elim (congrArg b.row) (b.common a)
  exact fun i hi j hj he => b.inj (Prod.ext ((hh _ hi).trans (hh _ hj).symm) he)


def surplus (v : Ray.Tokens J T) (t : T) := if (v.v t).full then (v.v t).v else 0

def walks (hist : H.G.History H.x.total P c L)
    (keep : ∀ t, w.label t ∈ S)
    (dur : ∀ t, (v.v t).l = H.rayTime k L (w.row t) (w.label t))
    (nn : ∀ t, (v.v t).full → 0 ≤ (v.v t).v)
    (cost : T → ℝ)
    (price : ∀ t, cost t ≤ Params.a * (v.v t).l + surplus v t)
    (paint : C → (E ⊕ E) → ℝ → V)
    (pre : ∀ t i e, b.hit i t = some e →
      link H.G c ((1 + b.lo i (b.name t) + Params.b) * (v.v t).l)
        (site (H.loc (w.label t))) (paint i e))
    (whole : ∀ t, funds c (cost t) (fun θ N => ∀ i e, b.hit i t = some e →
      H.holder N (w.label t) = H.G.part N (paint i e θ)))
    (suffix : ∀ t, (∃ i e, b.hit i t = some e) →
      funds c (cost t - (v.v t).l) (fun θ N =>
        ∀ i e, b.hit i t = some e → ∀ i' e', b.hit i' t = some e' →
        H.G.part N (paint i e θ) = H.G.part N (paint i' e' θ))) :
    H.WindowWalks k L c S (b.chart a) where
  loc := b.loc
  kept t := (b.label t).symm ▸ keep t
  dur t := by
    change b.dur (b.name t) ≤ H.lifetime k L (b.loc (b.name t))
    rw [b.term,b.label,dur]
    exact ray_time_le hist k _ _
  distinct := b.distinct a
  excess := surplus v
  nn t := by unfold surplus;split;apply nn;assumption;exact le_rfl
  cost := cost
  price t := by simpa only [chart,b.term] using price t
  paint := paint
  pre t i e he := by
    simpa only [chart,b.term,b.label] using pre t i e he
  whole t := by simpa only [chart,b.label] using whole t
  suffix t ht := by simpa only [chart,b.term] using suffix t ht

lemma terms {hp : H.Packed k L c S} {hc : ∀ e, 0 ≤ c e}
    (p : H.WindowWalks k L c S (b.chart a)) (he : p.excess = surplus v) :
    (p.layout hp hc).fullTerm = Ω * v.fullLength + v.excess := by
  simp only [Overlap.Layout.fullTerm,WindowWalks.layout,chart,b.term,he,
    Ray.Tokens.fullLength,Ray.Tokens.excess,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun t _ => by unfold full surplus;split <;> ring

end Children
end ForestBCR.Pruning.Run.Sheet
end
