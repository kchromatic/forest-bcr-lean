import ForestBCR.PruningStop
import ForestBCR.Terminals

/-!
Residual cuts after purchasing the representatives. The three
cases in the manuscript can use one inequality. If a and b are the
services of the chosen endpoints, the retained boundary L satisfies

    a + b ≤ 2 L + q(T) + e(U).

In the spanning case this uses some of the slack of the sharper
bound in the paper. Summing still gives the full 3/10.
-/
noncomputable section
namespace ForestBCR.Pruning
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]

lemma boundary_compl (tail head : E → V) (x : E → ℝ) (A : Finset V) :
    boundary tail head x Aᶜ = boundary tail head x A := by
  apply sum_congr rfl
  intro e _
  by_cases hu : tail e ∈ A <;> by_cases hv : head e ∈ A <;>
    simp [crosses, leaves, hu, hv]

omit [Fintype V] in
lemma inside {tail head : E → V} {x z : E → ℝ}
    (hz : ∀ e, 0 ≤ z e) (A C : Finset V)
    (he : ∀ e, tail e ∈ C → head e ∈ C → z e = x e) :
    outgoing tail head x (C ∩ A) + outgoing tail head x (C \ A) ≤
      boundary tail head z A + outgoing tail head x C := by
  unfold outgoing boundary
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  by_cases hu : tail e ∈ C <;> by_cases hv : head e ∈ C <;>
    by_cases h1 : tail e ∈ A <;> by_cases h2 : head e ∈ A <;>
    simp [crosses, leaves, hu,hv,h1,h2, hz e] <;> exact (he e hu hv).symm.le

omit [Fintype V] in
lemma exit_sdiff {tail head : E → V} {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (T U : Finset V) :
    outgoing tail head x (T \ U) ≤ outgoing tail head x T + outgoing head tail x U := by
  unfold outgoing
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hx _)
  by_cases hu : tail e ∈ T <;> by_cases hv : head e ∈ T <;>
    by_cases h1 : tail e ∈ U <;> by_cases h2 : head e ∈ U <;>
    simp [leaves, hu,hv,h1,h2]

namespace Run
variable [LinearOrder D]
    {H : Run V E D R} {s t : ℕ} {S T U A : Finset V} {i j : D} {a b : Bool} {v : V}
    {r : R} {w : R → ℝ}

def Protected (H : Run V E D R) (r : R) (v : V) :=
  ∀ s i W, H.Eligible r s i W →
    (v ∈ W ↔ H.root r ∈ W) ∨ (H.root r ∈ W ∧ H.freeAt s v)

def shore (H : Run V E D R) (r : R) (S : Finset V) :=
  if H.root r ∈ S then Sᶜ else S

def relevant (H : Run V E D R) (r : R) (K : Finset V) : Prop :=
  ∃ s i W, H.Eligible r s i W ∧ K = H.shore r W

/-- All terminal service tests and arm prices will hold for the same z. -/
structure Row (H : Run V E D R) (r : R) (z : E ⊕ E → ℝ) : Prop where
  data : ∃ p, Retained H.tail H.head (H.arc r) (H.root r) p (H.relevant r) z ∧
    (∀ v, 0 < p v → H.Protected r v) ∧
    ∀ i b, H.Protected r (H.tip i b) → H.tip i b ≠ H.root r → H.x.p i r ≤ p (H.tip i b)

theorem row_exists (H : Run V E D R) (r : R) : ∃ z, H.Row r z := by
  have hex (v : V) : ∃ c : ℝ, 0 ≤ c ∧
      (∀ S : Finset V, H.root r ∉ S → v ∈ S → c ≤ outgoing H.tail H.head (H.arc r) S) ∧
      (0 < c → H.Protected r v) ∧
      ∀ i b, H.tip i b = v → H.Protected r v → v ≠ H.root r → H.x.p i r ≤ c := by
    by_cases h : H.Protected r v ∧ v ≠ H.root r
    · let F := univ.filter fun S : Finset V => H.root r ∉ S ∧ v ∈ S
      have hh (S : Finset V) : S ∈ F ↔ H.root r ∉ S ∧ v ∈ S := by simp [F]
      obtain ⟨S,hs,hmin⟩ := F.exists_min_image (outgoing H.tail H.head (H.arc r))
        ⟨{v},(hh _).mpr (by simp [Ne.symm h.2])⟩
      obtain ⟨hr,hv⟩ := (hh _).mp hs
      exact ⟨_,outgoing_nonneg (H.arc_nonneg r) _ _ S,fun T ht hu => hmin _ ((hh T).mpr ⟨ht,hu⟩),
        fun _ => h.1,fun i b he _ _ => directed r hr (he.symm ▸ hv)⟩
    · exact ⟨0,le_rfl,fun _ _ _ => outgoing_nonneg (H.arc_nonneg r) _ _ _,
        fun hp => (lt_irrefl _ hp).elim,fun _ _ _ ha hb => (h ⟨ha,hb⟩).elim⟩
  choose p hp htest hsafe hbound using hex
  obtain ⟨z,hz⟩ := restore (H.arc_nonneg r) hp (tail:=H.tail) (head:=H.head) (r:=H.root r)
    (fun S hr v hv => htest v S hr hv) (H.relevant r)
  exact ⟨z,⟨p,hz,hsafe,fun i b => hbound _ i b rfl⟩⟩

lemma protected_at (hb : H.before t v)
    (hf : ∀ s, t ≤ s → ∀ i W, H.Eligible r s i W → (v ∈ W ↔ H.root r ∈ W)) :
    H.Protected r v := by
  intro s i W he
  rcases lt_or_ge s t with h|h
  · have hh := hb s h
    by_cases hr : H.root r ∈ W
    · exact .inr ⟨hr,hh⟩
    · exact .inl (iff_of_false (fun hw => hh.2 i he.good
        (((he.arm.part.mem v).mp hw).symm ▸ he.arm)) hr)
  exact .inl (hf s h i W he)

lemma dichotomy {z : E ⊕ E → ℝ} (hz : H.Row r z) (hp : H.part t T) (hu : H.Exception t T U w) :
    (∀ v ∈ T, H.before t v → H.Protected r v) ∨ (H.root r ∉ T ∧
      ∀ e, H.tail e ∈ T \ U → H.head e ∈ T \ U → z e = H.arc r e) := by
  by_cases hr : H.root r ∈ T
  · exact .inl fun v hv hb => protected_at hb fun s hs i W he =>
      hp.together he.arm.part hs hv hr
  by_cases hw : ∃ s < t, ∃ i W, H.Eligible r s i W ∧ ¬H.live t i ∧ ∃ x ∈ W, x ∈ T
  · obtain ⟨s,hs,i,W,he,hd,x,hx,hxt⟩ := hw
    refine .inl fun v hv hb => protected_at hb ?_
    intro l hl k K hk
    have hik : i ≠ k := fun heq => hd (heq.symm ▸ hk.good.live.earlier hl)
    exact (hp.together hk.arm.part hl hv hxt).trans (he.nesting hk (hs.le.trans hl) hik hx)
  obtain ⟨p,hp',_⟩ := hz.data
  refine .inr ⟨hr,fun e ht hh => hp'.full e ?_⟩
  rintro _ ⟨s,i,W,he,rfl⟩
  have heq : H.tail e ∈ W ↔ H.head e ∈ W := by
    rcases lt_or_ge s t with h|h
    · have hnot (v) (hv : v ∈ T \ U) (hv' : v ∈ W) : False := by
        have hmem := (mem_sdiff.mp hv).1
        have hl : H.live t i := by
          by_contra hn
          exact hw ⟨s,h,i,W,he,hn,v,hv',hmem⟩
        exact (mem_sdiff.mp hv).2 (hu.contains W ⟨s,h,i,he.good,he.arm,hl,v,hv',hmem⟩ hv')
      exact iff_of_false (hnot _ ht) (hnot _ hh)
    exact hp.together he.arm.part h (mem_sdiff.mp ht).1 (mem_sdiff.mp hh).1
  unfold shore
  split
  · simpa only [mem_compl] using not_congr heq
  · exact heq

lemma Row.nonneg {z : E ⊕ E → ℝ} (hz : H.Row r z) : ∀ e, 0 ≤ z e := by
  obtain ⟨_,h,_⟩ := hz.data
  exact h.nonneg

lemma Row.le {z : E ⊕ E → ℝ} (hz : H.Row r z) : ∀ e, z e ≤ H.arc r e := by
  obtain ⟨_,h,_⟩ := hz.data
  exact h.le

lemma Row.protected {z : E ⊕ E → ℝ} (hz : H.Row r z)
    (hp : H.Protected r (H.tip i a)) (ha : ¬(H.tip i a ∈ A ↔ H.root r ∈ A)) :
    H.x.p i r ≤ boundary H.tail H.head z A := by
  obtain ⟨_,h,_,hb⟩ := hz.data
  have hn : H.tip i a ≠ H.root r := fun heq => ha (by rw [heq])
  apply (hb _ _ hp hn).trans
  by_cases hr : H.root r ∈ A
  · rw [← boundary_compl]
    exact h.cut _ (by simpa) _ (mem_compl.mpr (fun hm => ha (iff_of_true hm hr)))
  · exact h.cut _ hr _ (by by_contra hn'; exact ha (iff_of_false hn' hr))

lemma Stop.bound {z : E ⊕ E → ℝ} (h : H.Stop A t T i j a b)
    (hu : H.Exception t T U w) (hz : H.Row r z) :
    H.x.p i r + H.x.p j r ≤ 2 * boundary H.tail H.head z A + (H.q r T + w r) := by
  have hq : 0 ≤ H.q r T := by
    rw [← boundary_eq_q]
    exact boundary_nonneg (H.arc_nonneg _) _ _ _
  have hn := boundary_nonneg hz.nonneg H.tail H.head A
  rcases dichotomy hz h.part hu with hp|⟨hr,hfull⟩
  · have hcut : H.x.p i r ≤ boundary H.tail H.head z A ∨
        H.x.p j r ≤ boundary H.tail H.head z A := by
      by_cases hh : H.tip i a ∈ A ↔ H.root r ∈ A
      · refine .inr (hz.protected (hp _ h.two h.pastTwo) ?_)
        intro he
        have hiff := (he.trans hh.symm).trans h.split
        exact iff_not_self hiff
      exact .inl (hz.protected (hp _ h.one h.pastOne) hh)
    rcases h.live with he|⟨hi,hj⟩
    · rcases hcut with hc|hc <;> rw [he] at * <;> linarith [hu.nn r]
    have h1 := hi.q ⟨a,(h.part.mem _).mp h.one⟩ r
    have h2 := hj.q ⟨b,(h.part.mem _).mp h.two⟩ r
    rcases hcut with hc|hc <;> linarith [hu.nn r]
  · have h1 : H.tip i a ∈ T \ U := mem_sdiff.mpr ⟨h.one,hu.misses _ h.pastOne⟩
    have h2 : H.tip j b ∈ T \ U := mem_sdiff.mpr ⟨h.two,hu.misses _ h.pastTwo⟩
    have h3 := inside (x:=H.arc r) hz.nonneg A (T \ U) hfull
    have h4 := exit_sdiff (tail:=H.tail) (head:=H.head) (H.arc_nonneg r) T U
    have h5 : outgoing H.tail H.head (H.arc r) T ≤ H.q r T := by
      rw [← boundary_eq_q, boundary_eq]
      exact le_add_of_nonneg_right (outgoing_nonneg (H.arc_nonneg r) _ _ _)
    have h6 := hu.enters r hr
    have ha : H.root r ∉ (T \ U) ∩ A := fun hm => hr (sdiff_subset (mem_inter.mp hm).1)
    have hb : H.root r ∉ (T \ U) \ A := fun hm => hr (sdiff_subset (sdiff_subset hm))
    by_cases hmem : H.tip i a ∈ A
    · have h7 := directed r ha (mem_inter.mpr ⟨h1,hmem⟩)
      have h8 := directed r hb (mem_sdiff.mpr ⟨h2,h.split.mp hmem⟩)
      linarith only [h3,h4,h5,h6,h7,h8,hn]
    · have h7 := directed r hb (mem_sdiff.mpr ⟨h1,hmem⟩)
      have h8 := directed r ha (mem_inter.mpr ⟨h2,not_not.mp (mt h.split.mpr hmem)⟩)
      linarith only [h3,h4,h5,h6,h7,h8,hn]

/-- The cut bound after all representative paths have been bought. -/
theorem residualcut {z : R → E ⊕ E → ℝ} (hz : ∀ r, H.Row r (z r))
    (hclosed : ∀ t j, H.Good t j → (H.G.first j ∈ A ↔ H.G.second j ∈ A))
    (hsep : H.G.separates A) :
    3/10 ≤ ∑ r, boundary H.tail H.head (z r) A := by
  obtain ⟨_,_,i,j,_,_,hs⟩ := H.stop_exists A hclosed hsep
  obtain ⟨_,_,he⟩ := exception_exists hs.part hs.halt
  have h := sum_le_sum (s:=univ) fun r _ => hs.bound he (hz r)
  rw [sum_add_distrib, H.valid.mass, H.valid.mass, sum_add_distrib, ← mul_sum] at h
  linarith only [h,he.bound]

def kept (z : R → E ⊕ E → ℝ) (e : E) := ∑ r, (z r (.inl e) + z r (.inr e))

omit [LinearOrder D] in
theorem load_kept (H : Run V E D R) (z : R → E ⊕ E → ℝ) (A : Finset V) :
    H.G.load (kept z) A = ∑ r, boundary H.tail H.head (z r) A := by
  simp only [H.boundary_load, Network.load]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases h : H.G.crosses A e <;> simp [h,kept]

/-- Ordinary completion on the purchases, with no supplied residual
cover. Every Row and every set of representative paths works. -/
theorem complete {z : R → E ⊕ E → ℝ} (hz : ∀ r, H.Row r (z r)) {B : Finset E}
    (hbuy : ∀ t i, H.Good t i → H.G.Path B (H.G.first i) (H.G.second i))
    {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) :
    ∃ F, H.G.feasible F ∧ H.G.forest F ∧ price c F ≤ price c B + 20/3 * budget c (kept z) := by
  let k := fun e => (10/3:ℝ) * kept z e
  have hk (e) : 0 ≤ k e := mul_nonneg (by norm_num) (sum_nonneg fun r _ =>
    add_nonneg ((hz r).nonneg _) ((hz r).nonneg _))
  have hcover : H.G.covers B k := by
    intro A hA hsep
    have hh := residualcut hz (fun t i hi => (hbuy t i hi).stays _ hA) hsep
    rw [← load_kept] at hh
    have he : H.G.load k A = 10/3 * H.G.load (kept z) A := by
      unfold Network.load
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases h : H.G.crosses A e <;> simp [h,k]
    linarith
  obtain ⟨F,hf,hg,hp⟩ := Network.completion hc hk hcover
  have he : budget c k = 10/3 * budget c (kept z) := by
    unfold budget
    rw [mul_sum]
    exact sum_congr rfl fun e _ => mul_left_comm _ _ _
  exact ⟨F,hf,hg,by linarith⟩

end Run
end ForestBCR.Pruning
