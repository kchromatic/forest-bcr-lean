import ForestBCR.ArcGrid

/-! # Closed cells, their endpoints, and cuts inside a cell -/
noncomputable section
namespace ForestBCR.Subdivision
open Network Finset Segments Params Restoration
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {s M : ℝ} {a b u v r : V}

theorem mix_in {l h z : ℝ} (hl : l ≤ h) (hz : Blend z) :
    l ≤ mix z l h ∧ mix z l h ≤ h := by
  unfold mix
  constructor <;> linarith only [mul_nonneg hz.1 (sub_nonneg.mpr hl),
    mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hl)]

theorem affine_mix {l h z : ℝ} {f : ℝ → ℝ} (hl : l ≤ h) (hz : Blend z) (hf : Fixed f l h) :
    f (mix z l h) = mix z (f l) (f h) := by
  obtain ⟨m,hm⟩ := hf
  obtain ⟨ha,hb⟩ := mix_in hl hz
  rw [hm _ ha hb,hm _ le_rfl hl,hm _ hl le_rfl]
  unfold mix val; ring

theorem interior_mix {l h z : ℝ} (hl : l < h) (hz : 0 < z) (hz' : z < 1) :
    l < mix z l h ∧ mix z l h < h := by
  unfold mix
  constructor <;> linarith only [mul_pos hz (sub_pos.mpr hl),
    mul_pos (sub_pos.mpr hz') (sub_pos.mpr hl)]

/-- A stable adjacency predicate is unchanged when an interior point
is inserted at either end of a charged interval. -/
theorem Stable.left {Q : ℝ → Prop} {l h z : ℝ} (hq : Stable Q l h) (hl : l < h)
    (hz : 0 < z) (hz' : z ≤ 1) :
    Q l ∧ Q (mix z l h) ↔ Q l ∧ Q h := by
  rcases hz'.eq_or_lt with rfl|hs
  · simp [mix]
  obtain ⟨ha,hb⟩ := interior_mix hl hz hs
  rw [hq _ ha hb]
  tauto

theorem Stable.right {Q : ℝ → Prop} {l h z : ℝ} (hq : Stable Q l h) (hl : l < h)
    (hz : 0 ≤ z) (hz' : z < 1) :
    Q (mix z l h) ∧ Q h ↔ Q l ∧ Q h := by
  rcases hz.eq_or_lt with rfl|hs
  · simp [mix]
  obtain ⟨ha,hb⟩ := interior_mix hl hs hz'
  rw [hq _ ha hb]
  tauto

/-- Each directed arc has a canonical edge coordinate, reversed when
following the second orientation. -/
def start (e : E ⊕ E) (t : ℝ) : ℝ := Sum.elim (fun _ => t) (fun _ => 1-t) e

omit [Fintype E] in
theorem start_mem (e : E ⊕ E) (hs : Blend s) : Blend (start e s) := by
  cases e with
  | inl => exact hs
  | inr => exact ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩

variable (hist : G.History x P c L)

include hist
theorem altitude_ends (a b r : V) : altitude G L a b r 0 = G.phi L r a ∧
    altitude G L a b r 1 = G.phi L r b := by
  have hh := G.sep_identity L r a b
  have ha := hist.stem_upper r a b
  have hb := hist.stem_upper r b a
  rw [stem_comm G L r b a] at hb
  simp only [altitude,sub_zero,one_mul,sub_self,zero_mul]
  exact ⟨max_eq_left (by linarith),max_eq_right (by linarith)⟩

theorem payment (r : V)
    (e : E ⊕ E) :
    let a := G.left (und e)
    let b := G.right (und e)
    arcCost c e - (altitude G L a b r (start e 0) - altitude G L a b r (start e 1)) =
      G.toll L r c e := by
  have hh := altitude_ends hist (G.left (und e)) (G.right (und e)) r
  cases e with
  | inl e =>
    dsimp only [start,Sum.elim_inl]
    rw [hh.1,hh.2];rfl
  | inr e =>
    dsimp only [start,Sum.elim_inr]
    rw [sub_zero,sub_self,hh.1,hh.2];rfl


end ForestBCR.Subdivision

namespace ForestBCR.Subdivision
open Selection.Levels Network Finset Segments Params Restoration
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r : V}

/-- One nonsingular subinterval per noninitial grid point. -/
structure Partition where
  cuts : Finset ℝ
  ends : 0 ∈ cuts ∧ 1 ∈ cuts
  valid : ∀ t ∈ cuts, Blend t

namespace Partition
variable (z : Partition)
def lo (t : ℝ) := highest (z.cuts.filter (· < t))
def ticks := z.cuts.filter (0 < ·)
theorem left {t} (ht : t ∈ z.ticks) :
    z.lo t ∈ z.cuts ∧ z.lo t < t ∧ Gap z.cuts (z.lo t) t := by
  have hh : z.lo t ∈ insert 0 (z.cuts.filter (· < t)) := max'_mem _ (insert_nonempty _ _)
  have he : z.lo t ∈ z.cuts ∧ z.lo t < t := by
    rcases mem_insert.mp hh with h|h
    · rw [h];exact ⟨z.ends.1,(mem_filter.mp ht).2⟩
    exact mem_filter.mp h
  refine ⟨he.1,he.2,fun u hu hu' h => ?_⟩
  apply (not_le_of_gt hu)
  exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨h,hu'⟩))

theorem telescope (f : ℝ → ℝ) : ∑ t ∈ z.ticks, (f t - f (z.lo t)) = f 1 - f 0 := by
  suffices hh : ∀ S : Finset ℝ, (∀ t ∈ S, 0 < t) →
      ∑ t ∈ S, (f t - f (highest (S.filter (· < t)))) = f (highest S) - f 0 by
    have hu : highest z.ticks = 1 := by
      exact le_antisymm (highest_le zero_le_one fun t ht => (z.valid t (mem_filter.mp ht).1).2)
        (le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨z.ends.2,zero_lt_one⟩)))
    have he (t : ℝ) : z.lo t = highest (z.ticks.filter (· < t)) := by
      have ha : insert 0 (z.cuts.filter (· < t)) = insert 0 (z.ticks.filter (· < t)) := by
        ext u
        simp only [ticks,mem_insert,mem_filter]
        constructor
        · rintro (rfl|⟨hu,hh⟩)
          · left;rfl
          rcases (z.valid _ hu).1.eq_or_lt with h|h
          · exact Or.inl h.symm
          · exact Or.inr ⟨⟨hu,h⟩,hh⟩
        · tauto
      unfold lo highest
      generalize_proofs hp hq
      generalize insert 0 (z.cuts.filter (· < t)) = X at ha hp ⊢
      subst X; rfl
    simp_rw [he]
    rw [hh z.ticks (fun _ ht => (mem_filter.mp ht).2),hu]
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro; simp [highest]
  | insert x S h ih =>
    intro hp
    have hn : x ∉ S := fun hs => lt_irrefl _ (h x hs)
    have hx : highest (insert x S) = x := by
      refine le_antisymm (highest_le (hp _ (mem_insert_self ..)).le ?_)
        (le_max' _ _ (mem_insert_of_mem (mem_insert_self ..)))
      intro u hu
      rcases mem_insert.mp hu with rfl|hs
      · exact le_rfl
      · exact (h _ hs).le
    rw [sum_insert hn,filter_insert,ite_eq_right (lt_irrefl _),filter_true_of_mem h,hx]
    have he : ∑ t ∈ S, (f t - f (highest ((insert x S).filter (· < t)))) =
        ∑ t ∈ S, (f t - f (highest (S.filter (· < t)))) := by
      refine sum_congr rfl fun t ht => ?_
      rw [filter_insert,ite_eq_right (not_lt.mpr (h _ ht).le)]
    rw [he,ih (fun u hu => hp u (mem_insert_of_mem hu))]
    ring

def raw (G : Network V E D) (L : List (Phase V E)) (r : V) (c : E → ℝ) (e : E ⊕ E) (t : ℝ) :=
  let φ := altitude G L (G.left (und e)) (G.right (und e)) r
  (t-z.lo t)*arcCost c e - (φ (start e (z.lo t)) - φ (start e t))

theorem raw_sum (hist : G.History x P c L) (r : V) (e : E ⊕ E) :
    ∑ t ∈ z.ticks, z.raw G L r c e t = G.toll L r c e := by
  let f := altitude G L (G.left (und e)) (G.right (und e)) r
  have h₁ : ∑ t ∈ z.ticks, (t-z.lo t) = 1 := by simpa using z.telescope id
  have h₂ := z.telescope (fun t => f (start e t))
  simp only [raw,sum_sub_distrib,← sum_mul] at h₂ h₁ ⊢
  rw [h₁,one_mul,← payment hist r e]
  unfold f at h₂
  linarith only [h₂]
end Partition
end ForestBCR.Subdivision
