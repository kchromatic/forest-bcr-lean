import ForestBCR.Directed

/-! # Charging the amount at a stopping time to whole cells -/
noncomputable section
namespace ForestBCR.Subdivision
open Network Finset Segments Params Restoration
open scoped Classical
variable {V E D J : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {s t M : ℝ} {e : E ⊕ E}
    {hist : G.History x P c L} {hm : 0 ≤ M} {d : Trace.Earlier G L r i J M} {q : Rule}
    {a : Trace.Test hist hm d q} {Q : Finset (E ⊕ E)} {z : Partition}

def hit (hist : G.History x P c L) (hm : 0 ≤ M) (q : Rule) (r : V) (e : E ⊕ E) (i : V)
    (u : V) (l : ℝ) (s : ℝ) := ∃ hs : Blend s, Trace.mem (i:=i) hist hm q (point hist r e hs) u l

theorem hit_iff (hs : Blend s) {u : V} {l : ℝ} : hit hist hm q r e i u l s ↔
    Trace.mem (i:=i) hist hm q (point hist r e hs) u l :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨hs,h⟩⟩

def mark (hist : G.History x P c L) (hm : 0 ≤ M) (q : Rule) (r : V) (e : E ⊕ E)
    (u : V) (l : ℝ) (z : Partition) (t : ℝ) :=
  hit hist hm q r e u u l (z.lo t) ∧ hit hist hm q r e u u l t

def rate (hist : G.History x P c L) (hm : 0 ≤ M) (q : Rule) (d : Trace.Earlier G L r i J M)
    (e : E ⊕ E) (z : Partition) (t : ℝ) :=
  (∏ j ∈ d.active, (1 - if mark hist hm q r e (d.loc j) (d.dur j) z t then q.discount else 0)) *
    z.raw G L r c e t

def bill (a : Trace.Test hist hm d q) (e : E ⊕ E) (z : Partition) (t : ℝ) :=
  if mark hist hm q r e i a.l z t then rate hist hm q d e z t else 0

theorem rate_nn (ht : t ∈ z.ticks) :
    0 ≤ rate hist hm q d e z t := by
  apply mul_nonneg _ (z.raw_nn hist _ _ ht)
  apply prod_nonneg
  intro j _
  split
  · exact sub_nonneg.mpr q.discount_lt.le
  simp

theorem bill_nn (ht : t ∈ z.ticks) : 0 ≤ bill a e z t := by
  unfold bill
  split
  · exact rate_nn ht
  exact le_rfl

structure Good (a : Trace.Test hist hm d q) (e : E ⊕ E) (z : Partition) (t : ℝ) : Prop where
  height : Fixed (height G L r e) (z.lo t) t
  coord : Fixed (coord G L r e i) (z.lo t) t
  own : Stable (hit hist hm q r e i i a.l) (z.lo t) t
  earlier : ∀ j ∈ d.active, Stable (hit hist hm q r e i (d.loc j) (d.dur j)) (z.lo t) t
  equal : ∀ j ∈ d.active, ∀ v, hit hist hm q r e i (d.loc j) (d.dur j) v ↔
    hit hist hm q r e (d.loc j) (d.loc j) (d.dur j) v

theorem fee_factor (hg : Good a e z t) (ht : t ∈ z.ticks)
    (hs : Blend s) (hp : 0 < s) (hl : Blend (z.lo t)) (hu : Blend (mix s (z.lo t) t)) :
    Trace.coeff hist hm d q (point hist r e hl) (point hist r e hu) =
    ∏ j ∈ d.active, (1 - if mark hist hm q r e (d.loc j) (d.dur j) z t then q.discount else 0) := by
  refine prod_congr rfl fun j hj => ?_
  have he := (hg.earlier j hj).left (z.left ht).2.1 hp hs.2
  have he' := he.trans (and_congr (hg.equal j hj _) (hg.equal j hj _))
  rw [hit_iff hl,hit_iff hu] at he'
  unfold mark
  simp only [he'];split <;> simp

theorem interpolate_step (he : e ∈ Q) (hg : Good a e z t) (ht : t ∈ z.ticks)
    (hl : Blend (z.lo t)) (hr : Blend t) :
    a.Interpolates Q (point hist r e hl) (point hist r e hr) (bill a e z t)
      (rate hist hm q d e z t) := by
  intro f hf hy s hs
  rcases hs.1.eq_or_lt with h|hp
  · subst s
    exact ⟨f,hf,by rw [hy];simp [mix],fun h => (zero_ne_one h).elim,by simp,
      fun h => (lt_irrefl _ h).elim⟩
  have hh := (z.left ht).2.1
  obtain ⟨h₁,h₂⟩ := mix_in hh.le hs
  have hu : Blend (mix s (z.lo t) t) := ⟨hl.1.trans h₁,h₂.trans hr.2⟩
  have hstep : f.Step (point hist r e hu) ((mix s (z.lo t) t - z.lo t)*arcCost c e) := by
    constructor
    · rw [hy]; exact point_link hist r e hl hu h₁
    · rw [hy,point_height,point_height];exact lip hist r e h₁
  refine ⟨f.push hstep,f.follows_push hf hstep (Or.inr
    ⟨e,he,_,_,hl,hu,h₁,hy,rfl,rfl⟩),?_,?_,?_,?_⟩
  · rw [Trace.push_last,point_coord,point_coord,point_coord,affine_mix hh.le hs hg.coord]
  · intro h
    subst s
    rw [Trace.push_last]
    have h : mix 1 (z.lo t) t = t := by simp [mix]
    simp only [point,Sample.interior,h]
  · rw [Trace.push_paid,hy,point_height,point_height,affine_mix hh.le hs hg.height,
      fee_factor hg ht hs hp hl hu]
    unfold rate Partition.raw height mix
    ring
  · rw [Trace.push_last]
    intro _ h₁ h₂
    have hcov := ((hg.own.left hh hp hs.2).mp ⟨⟨hl,h₁⟩,⟨hu,h₂⟩⟩)
    rw [bill,ite_eq_left (show mark hist hm q r e i a.l z t from hcov)]

theorem traverse (he : e ∈ Q) (hg : Good a e z t) (ht : t ∈ z.ticks)
    (hl : Blend (z.lo t)) (hr : Blend t) :
    a.Through Q (point hist r e hl) (point hist r e hr) (bill a e z t) := by
  apply Trace.Test.Through.cell (bill_nn ht) (rate_nn (d:=d) (hist:=hist) (hm:=hm) (q:=q) (e:=e) ht)
  exact interpolate_step he hg ht hl hr

end ForestBCR.Subdivision
