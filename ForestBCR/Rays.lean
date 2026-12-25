import ForestBCR.PruningSources
import ForestBCR.Numerics

/-!
# Remaining load in an actual growth history (Section 7)

Large-record labels are accounted for using the disjoint owner intervals.
At most one of the other live labels is in the root part. Every remaining
live label is either retained as a ray or charged to its deleted lifetime.
-/

noncomputable section
namespace ForestBCR

open Params Finset
open scoped Classical

variable {D : Type} [Fintype D] [LinearOrder D]

def largeRecord (p : D → ℝ) (i : D) : Prop := lam * before p i < p i

theorem large_share {p : D → ℝ} {i : D} (h : largeRecord p i) :
    base p i = before p i ∧ p i ≤ μ * increment p i := by
  have hn : 0 ≤ before p i := peak_nonneg _ _
  unfold largeRecord lam at h
  have hb : base p i = before p i := min_eq_right (by linarith)
  rw [increment,hb]
  norm_num [μ,lam]
  linarith

theorem small_share {p : D → ℝ} {i : D} (hp : 0 ≤ p i) (h : ¬largeRecord p i) :
    p i ≤ lam * base p i := by
  unfold base
  rcases le_total (p i) (before p i) with h₁|h₁
  · rw [min_eq_left h₁]
    norm_num [lam]
    linarith
  · rw [min_eq_right h₁]
    exact not_lt.mp h

/-- All records except the last fit in the width of the last record. -/
theorem record_sum {p : D → ℝ} {S : Finset D} {P M : ℝ} (hn : ∀ i, 0 ≤ p i)
    (hp : 0 ≤ P) (hm : 0 ≤ M) (hr : ∀ i ∈ S, largeRecord p i)
    (hb : ∀ i ∈ S, base p i ≤ P) (hv : ∀ i ∈ S, p i ≤ M) :
    ∑ i ∈ S, p i ≤ M + μ * P := by
  have hμ : 0 ≤ μ := by norm_num [μ,lam]
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; exact add_nonneg hm (mul_nonneg hμ hp)
  let i := S.max' h
  have hi : i ∈ S := max'_mem _ _
  have h₁ : ∑ j ∈ S.erase i, increment p j ≤ P := by
    have hu : ∀ j ∈ S.erase i, p j ≤ P := by
      intro j hj
      have hji : j < i := S.lt_max'_of_mem_erase_max' h hj
      refine (before_le hji).trans ?_
      exact (large_share (hr i hi)).1.ge.trans (hb _ hi)
    have hl (j : D) (_ : j ∈ S.erase i) : 0 ≤ base p j :=
      le_min (hn _) (peak_nonneg _ _)
    have he := (disjoint_owners p).bound (S.erase i) hp hl hu
      (fun j _ => min_le_left _ _)
    rw [sub_zero] at he
    exact he
  rw [← add_sum_erase _ _ hi]
  apply add_le_add (hv i hi)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hμ)
  rw [mul_sum]
  exact sum_le_sum fun j hj => (large_share (hr j (mem_erase.mp hj).2)).2

omit [Fintype D] in
theorem two_ends (S : Finset (D × Bool)) {p : D → ℝ} (hn : ∀ i, 0 ≤ p i) :
    ∑ u ∈ S, p u.1 ≤ 2 * ∑ i ∈ S.image Prod.fst, p i := by
  have hsub : S ⊆ S.image Prod.fst ×ˢ (univ : Finset Bool) :=
    fun u hu => mem_product.mpr ⟨mem_image_of_mem Prod.fst hu,mem_univ _⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hn u.1))
  rw [sum_product,mul_sum]
  exact le_of_eq (sum_congr rfl fun i _ => by simp)

namespace Pruning.Run
open Network (Phase integrate share)
variable {V E R : Type} [Fintype V] [Fintype E] [Fintype R]
    {H : Run V E D R} {L : List (Phase V E)}
    {t s : ℕ} {r : R} {u : D × Bool}
    {k : Finset E → Finset V → D} {P : Finset E}

/-- Exactly one label in each separating part. -/
def labels (H : Run V E D R) (k : Finset E → Finset V → D) (P : Finset E) :=
  univ.filter fun u => H.holder P u ∈ H.G.act P ∧ k P (H.holder P u) = u.1

def rays (H : Run V E D R) (k : Finset E → Finset V → D) (r : R) (P : Finset E) :=
  (H.labels k P).filter fun u => H.root r ∉ H.holder P u ∧ ¬ largeRecord (share H.x r) u.1

def rayTime (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (u : D × Bool) :=
  integrate L (fun P => if u ∈ H.rays k r P then 1 else 0)

theorem label_iff : u ∈ H.labels k (H.edges t) ↔
    H.block t (H.loc u) ∈ H.parts t ∧ k (H.edges t) (H.block t (H.loc u)) = u.1 := by
  rw [labels,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem label_bijective (hk : H.Primary t (k (H.edges t))) :
    Set.BijOn (H.holder (H.edges t)) ↑(H.labels k (H.edges t)) ↑(H.parts t) := by
  refine ⟨fun _ hu => (label_iff.mp hu).1,?_,?_⟩
  · rintro ⟨i,a⟩ hi ⟨j,b⟩ hj he
    have hij : i = j := (label_iff.mp hi).2.symm.trans
      ((congrArg (k (H.edges t)) he).trans (label_iff.mp hj).2)
    subst j
    have h₀ := label_iff.mp hi
    have heq : k (H.edges t) (H.block t (H.loc (i,a))) = i := h₀.2
    have hl : H.live t i := heq ▸ hk.live _ h₀.1
    have hab := live_tip (i:=i) (a:=a) (b:=b) hl (H.self _ _)
      (((H.part_block _ _).mem _).mpr he.symm) (H.part_block _ _)
    rw [hab]
  · intro U hu
    obtain ⟨b,hb⟩ := hk.arm U hu
    let u := (k (H.edges t) U,b)
    have he : H.block t (H.loc u) = U := hb
    exact ⟨u,label_iff.mpr (by rw [he]; exact ⟨hu,rfl⟩),he⟩

theorem label_base (hu : u ∈ H.labels k (H.edges t)) (r : R) :
    base (share H.x r) u.1 ≤ H.heightP k r (H.edges t) := by
  obtain ⟨hp,he⟩ := label_iff.mp hu
  rw [← he]
  exact width_base hp _ _

theorem ray_width (hu : u ∈ H.rays k r (H.edges t)) :
    H.mass r u ≤ lam * H.heightP k r (H.edges t) := by
  obtain ⟨hl,_,hsmall⟩ := mem_filter.mp hu
  refine (small_share (p := share H.x r) (i := u.1) (H.valid.p u.1 r) hsmall).trans ?_
  exact mul_le_mul_of_nonneg_left (label_base hl r) (by norm_num [lam])

theorem ray_earlier (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hs : H.G.PrefixAt (H.edges t)) (hle : s ≤ t) (r) :
    H.rays k r (H.edges t) ⊆ H.rays k r (H.edges s) := by
  intro u hu
  obtain ⟨hp,hr,hm⟩ := mem_filter.mp hu
  obtain ⟨hv,he⟩ := label_iff.mp hp
  exact mem_filter.mpr ⟨label_iff.mpr (primary_earlier hk hs hle hv he),
    fun h => hr (Network.part_grow (H.grow hle) _ h),hm⟩


theorem row_labels (hk : H.Primary t (k (H.edges t))) (r : R) :
    ∑ u ∈ H.labels k (H.edges t), H.mass r u ≤
      2 * peak (share H.x r) (H.G.separated (H.edges t)) +
      (lam + 2 * μ) * H.heightP k r (H.edges t) +
      ∑ u ∈ H.rays k r (H.edges t), H.mass r u := by
  let p := share H.x r
  let A := H.labels k (H.edges t)
  let large (u : D × Bool) := largeRecord p u.1
  let root (u : D × Bool) := H.root r ∈ H.holder (H.edges t) u
  let big := A.filter large
  let small := A.filter (fun u => ¬large u)
  let B := small.filter root
  let Y := big.image Prod.fst
  let M := peak p (H.G.separated (H.edges t))
  let P₀ := H.heightP k r (H.edges t)
  have hn : ∀ i, 0 ≤ p i := fun i => H.valid.p _ _
  have hb : ∑ i ∈ Y, p i ≤ M + μ * P₀ := by
    refine record_sum hn (peak_nonneg _ _) (peak_nonneg _ _) ?_ ?_ ?_
    · intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hu).2
    · intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      exact label_base (mem_filter.mp hu).1 r
    · intro i hi
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨hp,he⟩ := label_iff.mp (mem_filter.mp hu).1
      refine le_peak (mem_filter.mpr ⟨mem_univ _,?_⟩)
      rw [← he]
      exact hk.live _ hp
  have hbig : ∑ u ∈ big, H.mass r u ≤ 2*(M + μ * P₀) :=
    (two_ends big hn).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  have hs : ∑ u ∈ B, H.mass r u ≤ lam * P₀ := by
    rcases B.eq_empty_or_nonempty with h|⟨u,hu⟩
    · rw [h,sum_empty]
      exact mul_nonneg (by norm_num [lam]) (peak_nonneg _ _)
    · have hroot (v : D × Bool) (hv : v ∈ B) :
          H.block t (H.root r) = H.holder (H.edges t) v :=
        ((H.part_block t (H.loc v)).mem _).mp (mem_filter.mp hv).2
      have hsub (v : D × Bool) (hv : v ∈ B) : v ∈ A :=
        (mem_filter.mp (mem_filter.mp hv).1).1
      have he : B = {u} := by
        ext v
        rw [mem_singleton]
        exact ⟨fun hv => (label_bijective hk).2.1 (hsub v hv) (hsub u hu)
          ((hroot v hv).symm.trans (hroot u hu)),fun h => h.symm ▸ hu⟩
      rw [he,sum_singleton]
      have hsmall : ¬ largeRecord p u.1 := (mem_filter.mp (mem_filter.mp hu).1).2
      exact (small_share (hn _) hsmall).trans
        (mul_le_mul_of_nonneg_left (label_base (hsub u hu) r) (by norm_num [lam]))
  have hrest : small.filter (fun u => ¬root u) = H.rays k r (H.edges t) := by
    ext v
    simp only [small,A,rays,mem_filter,large,root,p]
    tauto
  have he := sum_filter_add_sum_filter_not small root (H.mass r)
  rw [hrest] at he
  have he' : (∑ u ∈ big, H.mass r u) + (∑ u ∈ small, H.mass r u) = ∑ u ∈ A, H.mass r u :=
    sum_filter_add_sum_filter_not A large _
  change (∑ u ∈ B, H.mass r u) + _ = _ at he
  change ∑ u ∈ A, H.mass r u ≤ 2*M + (lam + 2*μ)*P₀ + _
  linarith only [he',he,hbig,hs]

theorem phase_labels (hk : H.Primary t (k (H.edges t))) :
    H.G.sepCharge (H.edges t) ≤ H.G.maxCharge H.x (H.edges t) +
      (lam + 2 * μ) * H.phaseP (k (H.edges t)) (H.edges t) +
      ∑ r, ∑ u ∈ H.rays k r (H.edges t), H.mass r u := by
  have h := sum_le_sum (s:=univ) (fun r _ => row_labels hk r)
  have card : (H.labels k (H.edges t)).card = (H.parts t).card :=
    Set.BijOn.finsetCard_eq _ (label_bijective hk)
  rw [sum_comm] at h
  have he (u) : ∑ r, H.mass r u = 1 := H.valid.mass _
  simp only [he,sum_const,nsmul_eq_mul,mul_one,card,sum_add_distrib,← mul_sum] at h
  unfold Network.maxCharge
  rw [← mul_sum]
  exact h


variable {c : E → ℝ}

theorem sum_all_rays (hh : H.G.History H.x.total P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) :
    integrate L H.G.sepCharge ≤ integrate L (H.G.maxCharge H.x) +
       (lam+2*μ) * integrate L (fun A => H.phaseP (k A) A) +
       ∑ r, ∑ u, H.mass r u * H.rayTime k L r u := by
  rw [show (∑ r, ∑ u, H.mass r u * H.rayTime k L r u) = _ from
      timed_sum H.mass (fun P r => H.rays k r P) L]
  induction hh with
  | done => simp [integrate]
  | @next P c d e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := phase_labels (hk t)
    rw [he] at hh
    have hi := ih fun a ha => hs a (List.mem_cons_of_mem _ ha)
    simp only [integrate,List.map_cons,List.sum_cons] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

theorem ray_time_le (hh : H.G.History H.x.total P c L) (k r u) :
    H.rayTime k L r u ≤ H.lifetime k L u := by
  apply hh.monotone
  intro T
  split
  · next ha =>
      rw [ite_eq_left (mem_filter.mp (mem_filter.mp ha).1).2]
  · split <;> simp

/-- The deletion estimate for the actual history. -/
theorem remaining (hh : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (S : Finset (D × Bool)) :
    let z := H.G.stats H.root H.x c L
    z.Z ≤ (∑ r, ∑ u ∈ S, H.mass r u * H.rayTime k L r u) +
       (∑ u ∈ Sᶜ, H.lifetime k L u) +
       (lam + 2 * μ) * integrate L (fun A => H.phaseP (k A) A) + z.F + z.W := by
  let z := H.G.stats H.root H.x c L
  have he : z.Z = z.Ys + z.F + z.W - z.M := by
    unfold Network.Stats.Z Network.Stats.Ys Network.Stats.J Network.Stats.L₀
    ring
  have ha : z.Ys = integrate L H.G.sepCharge :=
    (hh.accounting H.valid).2.2.2.2.2.2.2.1
  have hm := sum_all_rays hh hs.covers hk
  have hd : (∑ r, ∑ u, H.mass r u * H.rayTime k L r u) ≤
      (∑ r, ∑ u ∈ S, H.mass r u * H.rayTime k L r u) +
      (∑ u ∈ Sᶜ, H.lifetime k L u) := by
    rw [sum_comm, sum_comm (s:=univ) (t:=S), ← sum_add_sum_compl S]
    refine add_le_add le_rfl (sum_le_sum fun u _ => ?_)
    calc
      _ ≤ ∑ r, H.x.p u.1 r * H.lifetime k L u := sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (ray_time_le hh k r u) (H.valid.p ..)
      _ = _ := by rw [← sum_mul,H.valid.mass,one_mul]
  have hM : z.M = integrate L (H.G.maxCharge H.x) := rfl
  dsimp only
  rw [he,ha,hM]
  linarith only [hm,hd]

end Pruning.Run
end ForestBCR
end
