import ForestBCR.RayEstimate
import ForestBCR.RaySplit

/-!
# Unoccupied capacity before clipping the ray offers

The geometric estimate uses disjoint intervals (rᵢ/λ,rᵢ] on the
*preceding* maxima, rather than a bound on the sum of owner services.
At each phase we sum over the actual primary labels. This counts every
separating cut exactly once, including a separating root part.
-/

noncomputable section
namespace ForestBCR
open Network Finset Window Routing Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D]

private lemma sum_divided {I : Type} (S : Finset I) (f : I → ℝ) (b : ℝ) :
    ∑ i ∈ S, f i / b = (∑ i ∈ S, f i) / b := by simp only [div_eq_mul_inv,sum_mul]

theorem record_bases {p : D → ℝ} {S : Finset D} {P : ℝ} (hp : 0 ≤ P)
    (hr : ∀ i ∈ S, largeRecord p i) (hb : ∀ i ∈ S, base p i ≤ P) :
    ∑ i ∈ S, before p i ≤ μ * P := by
  let l i := if largeRecord p i then before p i / lam else before p i
  have he (i) (hi : l i < before p i) : largeRecord p i := by
    by_contra h
    simp [l,h] at hi
  have hd : DisjointLevels l (before p) := by
    have hh (i j) (hi : l i < before p i) (hj : l j < before p j) (hle : i < j) :
        before p i ≤ l j := by
      rw [show l j = before p j / lam from ite_eq_left (he j hj),
        le_div_iff₀ (by norm_num [lam]),mul_comm]
      exact (le_of_lt (he i hi)).trans (before_le hle)
    intro i j h hi hj
    exact (lt_or_gt_of_ne h).imp (hh i j hi hj) (hh j i hj hi)
  have hlo i (_ : i ∈ S) : 0 ≤ l i := by
    unfold l; split
    · exact div_nonneg (peak_nonneg ..) (by norm_num [lam])
    exact peak_nonneg ..
  have hhi (i) (hi : i ∈ S) : before p i ≤ P := (large_share (hr i hi)).1.ge.trans (hb _ hi)
  have hle (i) (_ : i ∈ S) : l i ≤ before p i := by
    unfold l; split
    · exact div_le_self (peak_nonneg ..) (by norm_num [lam])
    exact le_rfl
  have hx := hd.bound S hp hlo hhi hle
  have ha (i) (hi : i ∈ S) : l i = before p i / lam := ite_eq_left (hr _ hi)
  rw [sum_sub_distrib,sum_congr rfl ha,sum_divided] at hx
  norm_num [μ,lam,div_eq_mul_inv] at hx ⊢
  linarith only [hx]

namespace Pruning.Run
variable {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {t : ℕ} {r : R} {u : D × Bool}

def ownerDeposit (H : Run V E D R) (r : R) (P : Finset E) (u : D × Bool) :=
  if H.root r ∈ H.holder P u then peak (share H.x r) (H.G.separated P)
  else Record.extraMass (share H.x r) u.1

def deposit (H : Run V E D R) (k : Finset E → Finset V → D) (P : Finset E) :=
  ∑ r, ∑ u ∈ H.labels k P, H.ownerDeposit r P u

def capacityPhase (H : Run V E D R) (k : Finset E → Finset V → D) (P : Finset E) :=
  ∑ r, ∑ u ∈ H.labels k P, H.G.toward H.root H.x (H.holder P u) r

lemma large_sum (k : Finset E → Finset V → D) (r : R) (H : Run V E D R) (t : ℕ) :
    (∑ u ∈ H.labels k (H.edges t) with largeRecord (share H.x r) u.1, ForestBCR.before (share H.x r) u.1) ≤
      2 * μ * H.heightP k r (H.edges t) := by
  let p := share H.x r
  let B := (H.labels k (H.edges t)).filter fun u => largeRecord p u.1
  refine (two_ends B (p:=ForestBCR.before p) (fun _ => peak_nonneg ..)).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (record_bases (peak_nonneg ..) ?_ ?_) (by norm_num)
  · intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hu).2
  · intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact label_base (mem_filter.mp hu).1 r

lemma deposit_loss (hk : H.Primary t (k (H.edges t)))
    (hu : u ∈ H.labels k (H.edges t)) (r : R) :
    H.mass r u ≤ H.ownerDeposit r (H.edges t) u +
      (if largeRecord (share H.x r) u.1 then ForestBCR.before (share H.x r) u.1 else 0) /
        lam^(Params.g-1) +
      (if u ∈ H.rays k r (H.edges t) then H.mass r u else 0) := by
  unfold ownerDeposit
  split
  next h =>
    obtain ⟨hp,he⟩ := label_iff.mp hu
    have hh : u.1 ∈ H.G.separated (H.edges t) := mem_filter.mpr ⟨mem_univ _,he ▸ hk.live _ hp⟩
    refine le_trans (le_peak (p:=share H.x r) hh) (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right ?_) ?_)
    · exact div_nonneg (by split;exact peak_nonneg ..;exact le_rfl)
        (pow_nonneg (by norm_num [lam]) _)
    · split;exact H.valid.p ..;exact le_rfl
  next h =>
    by_cases hr : largeRecord (share H.x r) u.1
    · simp [Record.weight,hr,rays,h,hu,mass,share]
    · simp [Record.weight,hr,rays,h,hu]

lemma row_deposit (hk : H.Primary t (k (H.edges t))) (r : R) :
    ∑ u ∈ H.labels k (H.edges t), H.mass r u ≤
      (∑ u ∈ H.labels k (H.edges t), H.ownerDeposit r (H.edges t) u) +
        2*μ*H.heightP k r (H.edges t)/lam^(Params.g-1) +
      ∑ u ∈ H.rays k r (H.edges t), H.mass r u := by
  refine (sum_le_sum (fun u hu => deposit_loss hk hu r)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_divided,← sum_filter,← sum_filter]
  have hsub : (H.labels k (H.edges t)).filter (fun u => u ∈ H.rays k r (H.edges t)) =
      H.rays k r (H.edges t) := by ext; simp [rays]
  rw [hsub]
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (large_sum ..)
    (pow_nonneg (by norm_num [lam]) _))) le_rfl

lemma capacity_slack (hk : H.Primary t (k (H.edges t))) :
    H.capacityPhase k (H.edges t) =
      H.G.fCharge H.root H.x (H.edges t) + ∑ r, ∑ u ∈ H.labels k (H.edges t), H.mass r u := by
  have he (u) : ∑ r, H.mass r u = 1 := H.valid.mass _
  rw [capacityPhase,sum_comm,sum_comm (f:=fun r u => H.mass r u)]
  simp_rw [he]
  have bij := label_bijective hk
  have hh : ∑ u ∈ H.labels k (H.edges t), (H.G.forward H.root H.x (H.holder (H.edges t) u) - 1) =
      H.G.fCharge H.root H.x (H.edges t) :=
    sum_bij (fun u _ => H.holder (H.edges t) u) (fun _ hu => bij.1 hu)
      (fun _ hu _ hv => bij.2.1 hu hv) (fun _ hu => by
        obtain ⟨u,h,h'⟩ := bij.2.2 hu; exact ⟨u,h,h'⟩) (fun _ _ => rfl)
  rw [← hh,sum_sub_distrib,sub_add_cancel]
  rfl

lemma phase_deposit (hk : H.Primary t (k (H.edges t))) :
    H.capacityPhase k (H.edges t) ≤ H.G.fCharge H.root H.x (H.edges t) +
      H.deposit k (H.edges t) +
      2 * μ * H.phaseP (k (H.edges t)) (H.edges t) / lam^(Params.g-1) +
      ∑ r, ∑ u ∈ H.rays k r (H.edges t), H.mass r u := by
  have hh := sum_le_sum (s:=univ) (fun r _ => row_deposit hk r)
  rw [sum_add_distrib,sum_add_distrib,sum_divided,← mul_sum] at hh
  rw [capacity_slack hk]
  unfold phaseP deposit
  unfold heightP at hh
  linarith only [hh]


theorem all_deposit (hist : H.G.History H.x.total P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior) (hk : ∀ t, H.Primary t (k (H.edges t))) :
    integrate L (H.capacityPhase k) ≤ integrate L (H.G.fCharge H.root H.x) +
      integrate L (H.deposit k) + 2 * μ * H.widthTotal k L / lam^(Params.g-1) +
      ∑ r, ∑ u, H.mass r u * H.rayTime k L r u := by
  rw [show (∑ r, ∑ u, H.mass r u * H.rayTime k L r u) = _ from
      timed_sum H.mass (fun P r => H.rays k r P) L]
  unfold widthTotal
  induction hist with
  | done => simp [integrate]
  | @next P c dt e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := phase_deposit (hk t)
    rw [he] at hh
    have hi := ih fun u hu => hs u (List.mem_cons_of_mem _ hu)
    simp only [integrate,List.map_cons,List.sum_cons,div_eq_mul_inv] at hi hh ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]

theorem retained_deposit (hist : H.G.History H.x.total P c L)
    (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t))) (S : Finset (D × Bool)) :
    integrate L (H.capacityPhase k) ≤ integrate L (H.G.fCharge H.root H.x) +
      integrate L (H.deposit k) + 2 * μ * H.widthTotal k L / lam^(Params.g-1) +
      H.rayTotal k L S + (∑ u ∈ Sᶜ, H.lifetime k L u) := by
  rw [add_assoc]
  refine (all_deposit hist hs.covers hk).trans (add_le_add le_rfl ?_)
  rw [rayTotal,sum_comm,sum_comm (s:=univ) (t:=S),← sum_add_sum_compl S]
  refine add_le_add le_rfl (sum_le_sum fun u _ => ?_)
  calc
    _ ≤ ∑ r, H.x.p u.1 r * H.lifetime k L u := sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (ray_time_le hist k r u) (H.valid.p ..)
    _ = _ := by rw [← sum_mul,H.valid.mass,one_mul]

/-- Initial contributions of the clipped walks and the integrated
capacity and owner identities suffice for the unoccupied-volume field
of the subdivision. -/
theorem vacancy {J T : Type} [LinearOrder J] [Fintype T]
    {v : Ray.Tokens J T} {S : Finset (D × Bool)} {used Ip vacant : ℝ}
    (hist : H.G.History H.x.total P c L)
    (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hr : Family.Restored H k L S v)
    (hused : v.duration ≤ used + v.uncovered + Ip)
    (hvol : vacant + used + integrate L (H.deposit k) ≤ integrate L (H.capacityPhase k)) :
    vacant ≤ (H.G.stats H.root H.x c L).F + 2*μ*H.widthTotal k L / lam^(Params.g-1) +
      (∑ u ∈ Sᶜ, H.lifetime k L u) + v.uncovered + Ip := by
  have hh := retained_deposit hist hs hk S
  rw [rayTotal, Family.retained_total hist hr] at hh
  change _ ≤ integrate L (H.G.fCharge H.root H.x) + _ + _ + _ + _
  linarith only [hused,hvol,hh]

end Pruning.Run
end ForestBCR
end
