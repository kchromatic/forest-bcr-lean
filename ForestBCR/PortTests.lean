import ForestBCR.PortChart
import ForestBCR.Physical

/-!
# Both physical packing tests on overlapping windows

A whole walk, its suffix, and a prefix to one specific contact per
earlier label are the only physical inputs. Applying the deletion
inequality to the purchased networks produces both packing tests of
the overlap estimate. Locations here may be limit points.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Ray Segments Params
open scoped Classical
variable {V E D R C M B J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype M] [Fintype B] [Fintype T]
    [LinearOrder J] [Fintype J] {H : Run V E D R}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {c : E → ℝ} {S : Finset (D × Bool)} {d : Chart C M B J T}

omit [Fintype D] [LinearOrder J] [Fintype J] in
lemma Packed.unanchored (hp : H.Packed k L c S)
    {I : Finset J} {l : J → D × Bool} {dur : J → ℝ} {j : J}
    (hinj : Set.InjOn l ↑I) (hs : ∀ i ∈ I, l i ∈ S) (_hj : j ∈ I)
    (hd : ∀ i ∈ I, dur i ≤ dur j ∧ dur i ≤ H.lifetime k L (l i))
    (hn : 0 ≤ dur j) {z : ℝ}
    (h : funds c z (fun _ N => ∀ i ∈ I, H.holder N (l i) = H.holder N (l j))) :
    A * ((∑ i ∈ I, dur i) - dur j) ≤ z := by
  obtain ⟨_,_,_,N,hN,he⟩ := h.choose
  let w (v : D × Bool) := min (dur j) (H.lifetime k L v)
  have hsub : I.image l ⊆ S := by
    intro v hv; obtain ⟨i,hi,rfl⟩ := mem_image.mp hv;exact hs i hi
  have hc : H.connects N (I.image l) := by
    intro v hv u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact (he _ ha).trans (he _ hb).symm
  have hh := hp _ hsub N hc w (fun _ _ => min_le_right ..)
  refine le_trans ?_ (hh.trans hN)
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (by norm_num [A])
  · rw [sum_image hinj]
    exact sum_le_sum fun i hi => le_min (hd _ hi).1 (hd _ hi).2
  · rcases peak_mem w (I.image l) with h|⟨v,_,h⟩
    · simpa only [h] using hn
    rw [← h];exact min_le_left ..

structure WindowWalks (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (S : Finset (D × Bool))
    (d : Chart C M B J T) where
  loc : J → D × Bool
  kept : ∀ t, loc (d.label t) ∈ S
  dur : ∀ t, d.dur (d.label t) ≤ H.lifetime k L (loc (d.label t))
  distinct : ∀ t, Set.InjOn loc ↑(insert (d.label t) (d.earlier t))
  excess : T → ℝ
  nn : ∀ t, 0 ≤ excess t
  cost : T → ℝ
  price : ∀ t, cost t ≤ a * d.dur (d.label t) + excess t
  paint : C → M → ℝ → V
  pre : ∀ t i e, d.offer i t = some e →
    link H.G c ((1 + d.lo i (d.label t) + b) * d.dur (d.label t))
      (site (H.loc (loc (d.label t)))) (paint i e)
  whole : ∀ t, funds c (cost t) (fun θ N => ∀ i e, d.offer i t = some e →
    H.holder N (loc (d.label t)) = H.G.part N (paint i e θ))
  suffix : ∀ t, (∃ i e, d.offer i t = some e) →
    funds c (cost t - d.dur (d.label t)) (fun θ N =>
      ∀ i e, d.offer i t = some e → ∀ i' e', d.offer i' t = some e' →
      H.G.part N (paint i e θ) = H.G.part N (paint i' e' θ))

namespace WindowWalks
variable (w : H.WindowWalks k L c S d) {t : T} {j : J}
    (hp : H.Packed k L c S) (hc : ∀ e, 0 ≤ c e)

def lead (d : Chart C M B J T) (t : T) (j : J) :=
  (1 + d.offset t j + b) * d.dur j

omit [Fintype D] [Fintype M] in
lemma other (h : j ∈ d.earlier t) :
    w.loc j ∈ S ∧ w.loc j ≠ w.loc (d.label t) ∧ d.dur j ≤ d.dur (d.label t) ∧
    d.dur j ≤ H.lifetime k L (w.loc j) := by
  obtain ⟨_,hl,i,hi⟩ := mem_filter.mp h
  obtain ⟨_,e,_,u,rfl,_⟩ := mem_filter.mp hi
  exact ⟨w.kept u,fun he => hl.ne (w.distinct t (mem_insert_of_mem h)
    (mem_insert_self ..) he),d.ordered hl.le,w.dur u⟩

omit [Fintype D] [Fintype M] in
lemma distinct_other (t : T) : Set.InjOn w.loc ↑(d.earlier t) :=
  fun _ hi _ hj => w.distinct t (mem_insert_of_mem hi) (mem_insert_of_mem hj)

def joins (t : T) (j : J) (θ : ℝ) (N : Finset E) :=
  ∃ i e, d.offer i t = some e ∧ H.holder N (w.loc j) = H.G.part N (w.paint i e θ)

omit [Fintype D] [Fintype M] in
lemma prefix_funds (h : j ∈ d.earlier t) : funds c (lead d t j) (w.joins t j) := by
  obtain ⟨i,hi,he,_⟩ := d.first h
  obtain ⟨_,e,h',u,rfl,hu⟩ := mem_filter.mp hi
  rw [lead,he]
  exact funds.modify (w.pre u i e hu) le_rfl fun θ N hN => ⟨i,e,h',hN⟩

include hc in
omit [Fintype D] [Fintype M] in
lemma bundle (t : T) :
    funds c (∑ j ∈ d.earlier t, lead d t j)
      (fun θ N => ∀ j ∈ d.earlier t, w.joins t j θ N) := by
  refine funds.family hc _ _ (w.joins t) ?_ (fun _ hj => w.prefix_funds hj)
  rintro j θ N M h ⟨i,e,h',he⟩
  exact ⟨i,e,h',enlarge he h⟩

include hp hc in
omit [Fintype D] [Fintype M] in
lemma first (t : T) : A * (∑ j ∈ d.earlier t, d.dur j) ≤ w.cost t + ∑ j ∈ d.earlier t, lead d t j := by
  refine hp.anchor (p:=fun _ => site (H.loc (w.loc (d.label t)))) (w.kept t) rfl
    (w.distinct_other t) (fun j hj => ⟨(w.other hj).1,(w.other hj).2.1⟩)
    (d.dur_nn _) (w.dur t) (fun _ hj => (w.other hj).2.2) ?_
  refine funds.join hc (w.whole t) (w.bundle hc t) le_rfl ?_
  intro θ N M hn hm j hj
  obtain ⟨i,e,hi,he⟩ := hm _ hj
  exact (enlarge (hn _ _ hi) subset_union_left).trans (enlarge he.symm subset_union_right)

include hp hc in
omit [Fintype D] [Fintype M] in
lemma second (h : j ∈ d.earlier t) (hm : ∀ i ∈ d.earlier t, d.dur i ≤ d.dur j) :
    A * ((∑ i ∈ d.earlier t, d.dur i) - d.dur j) ≤
      w.cost t - d.dur (d.label t) + ∑ i ∈ d.earlier t, lead d t i := by
  obtain ⟨_,_,i,hi⟩ := mem_filter.mp h
  obtain ⟨_,e,h',_⟩ := mem_filter.mp hi
  refine hp.unanchored (w.distinct_other t) (fun _ hi => (w.other hi).1) h
    (fun i hi => ⟨hm i hi,(w.other hi).2.2.2⟩) (d.dur_nn _) ?_
  refine funds.join hc (w.suffix t ⟨i,e,h'⟩) (w.bundle hc t) le_rfl ?_
  intro θ N M hn hw a ha
  obtain ⟨i,e,hi,he⟩ := hw _ ha
  obtain ⟨u,f,hu,hf⟩ := hw _ h
  exact (enlarge he subset_union_right).trans ((enlarge (hn _ _ hi _ _ hu)
    subset_union_left).trans (enlarge hf.symm subset_union_right))

def layout (hp : H.Packed k L c S) (hc : ∀ e, 0 ≤ c e) :
    Overlap.Layout J T (Chart.Cell C M J T) where
  label := d.label
  offers := d.offers
  inj := d.inj
  vol := d.vol
  vol_nn := d.vol_nn
  mass := d.mass
  mass_nn := d.mass_nn
  dur := d.dur
  dur_nn := d.dur_nn
  v := w.excess
  v_nn := w.nn
  earlier := d.earlier
  all_earlier := d.before
  u := d.offset
  offset_nn _ _ h := (d.bounds h).1
  offset_le _ _ h := (d.bounds h).2
  overlap_bound := d.overlap
  walk := w.cost
  walk_cost := w.price
  lead := lead d
  lead_cost _ _ _ := le_rfl
  whole := w.first hp hc
  suffix _ _ := w.second hp hc

end WindowWalks
end ForestBCR.Pruning.Run
end
