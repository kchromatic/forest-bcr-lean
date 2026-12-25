import ForestBCR.PruningDistance

/-!
Allowance for discarded same-demand attachments, and the loss
budget over all ports in the exterior comparison.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset Network
open Params (A)
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {t s : ℕ} {u v : D × Bool} {k : Finset E → Finset V → D} {P N : Finset E}
    {c : E → ℝ} {S I : Finset (D × Bool)} {r : R} {U : Finset V}

lemma source_increment (H : Run V E D R) (k r P) :
    ∑ u ∈ H.sources k r P, increment (share H.x r) u.1 ≤ 2 * H.heightP k r P := by
  let p := share H.x r
  let F (b : Bool) := univ.filter fun i => (i,b) ∈ H.sources k r P
  have hn : 0 ≤ H.heightP k r P := peak_nonneg ..
  have hh (b) : ∑ i ∈ F b, increment p i ≤ H.heightP k r P := by
    have hu (i) (hi : i ∈ F b) : p i ≤ H.heightP k r P := by
      obtain ⟨_,he,_,hl⟩ := (mem_filter.mp (mem_filter.mp hi).2).2
      rw [he] at hl
      exact hl
    have hd := (disjoint_owners p).bound (F b) hn
      (fun i _ => le_min (H.valid.p ..) (peak_nonneg ..)) hu
      (fun i _ => min_le_left ..)
    rw [sub_zero] at hd
    exact hd
  calc
    _ = ∑ b, ∑ i ∈ F b, increment p i := by
      simp only [F,sum_filter]
      rw [sum_comm]
      unfold sources
      rw [sum_filter,Fintype.sum_prod_type]
      simp [p]
    _ ≤ ∑ _ : Bool, H.heightP k r P := sum_le_sum fun b _ => hh b
    _ = _ := by simp

lemma same_bound (h : H.G.History H.x.total P c L) (k) :
    ∑ r, ∑ u, increment (share H.x r) u.1 * H.duration k L r u ≤ 2 * H.widthTotal k L := by
  unfold duration widthTotal
  rw [timed_sum (fun r u => increment (share H.x r) u.1) (fun P r => H.sources k r P) L,
    integrate_mul]
  apply h.monotone
  intro T
  rw [phaseP,mul_sum]
  exact sum_le_sum fun r _ => H.source_increment k r T

lemma discard_bound (h : H.G.History H.x.total P c L) (k)
    (m : R → D × Bool → ℝ) (hm : ∀ r u, m r u ≤ increment (share H.x r) u.1) :
    ∑ r, ∑ u, m r u * H.duration k L r u ≤ 2 * H.widthTotal k L :=
  le_trans (sum_le_sum fun r _ => sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_right (hm r u) (duration_nn h k r u)) (same_bound h k)

lemma heavy_count (hk : H.Primary t (k (H.edges t))) (r) :
    ((H.parts t).filter fun U =>
      H.heightP k r (H.edges t) < H.x.p (k (H.edges t) U) r).card ≤ 2 := by
  let K := k (H.edges t)
  let Y := (H.parts t).filter fun U => H.heightP k r (H.edges t) < H.x.p (K U) r
  change Y.card ≤ 2
  rcases Y.eq_empty_or_nonempty with h|⟨U,hu⟩
  · simp [h]
  let i := K U
  have hs : Y ⊆ univ.image (fun b => H.block t (H.tip i b)) := by
    intro W hw
    have he : K W = i := common_primary (k:=K) (r:=r) (mem_filter.mp hw).1 (mem_filter.mp hu).1
      (mem_filter.mp hw).2 (mem_filter.mp hu).2
    obtain ⟨b,hb⟩ := hk.arm _ (mem_filter.mp hw).1
    change H.block t (H.tip (K W) b) = W at hb
    rw [he] at hb
    exact mem_image.mpr ⟨_,mem_univ _,hb⟩
  exact (card_le_card hs).trans (card_image_le.trans (by simp))

variable {n : R → D × Bool → ℝ} {w : R → D × Bool → Finset (E ⊕ E) → ℝ}

/-- The list of crossing owners at a root port has total mass at least
the primary service. At a heavy port the lower bound is the primary
increment. At a light port only short paths offer. -/
structure PortRules (H : Run V E D R) (k : Finset E → Finset V → D)
    (w : R → D × Bool → Finset (E ⊕ E) → ℝ) (loss : Finset E → R → Finset V → ℝ)
    (t : ℕ) (r : R) (U : Finset V) : Prop where
  root : H.root r ∈ U → loss (H.edges t) r U ≤
    H.G.toward H.root H.x U r - H.x.p (k (H.edges t) U) r
  heavy : H.root r ∉ U → H.heightP k r (H.edges t) < H.x.p (k (H.edges t) U) r →
    loss (H.edges t) r U ≤ H.G.toward H.root H.x U r -
      increment (share H.x r) (k (H.edges t) U)
  light : H.low (k (H.edges t)) r (H.heightP k r (H.edges t)) U →
    loss (H.edges t) r U ≤ Rank.traffic H.tail H.head (w r) (H.sources k r (H.edges t))ᶜ U

variable {loss : Finset E → R → Finset V → ℝ}

lemma PortRules.bound (hp : H.PortRules k w loss t r U)
    (hk : H.Primary t (k (H.edges t))) (hw : H.Maximizing k r (n r) (w r))
    (hu : U ∈ H.parts t) :
    loss (H.edges t) r U ≤ H.directedGap (k (H.edges t)) r U +
      (if H.heightP k r (H.edges t) < H.x.p (k (H.edges t) U) r
        then H.heightP k r (H.edges t) else 0) := by
  have hn : 0 ≤ H.heightP k r (H.edges t) := peak_nonneg ..
  by_cases hr : H.root r ∈ U
  · exact (hp.root hr).trans (le_add_of_nonneg_right (by split <;> first | exact hn | exact le_rfl))
  split
  · next hh =>
      have he := hp.heavy hr hh
      have hb : base (share H.x r) (k (H.edges t) U) ≤ H.heightP k r (H.edges t) :=
        width_base hu _ _
      unfold directedGap
      unfold increment at he
      simp only [share] at he hb
      linarith only [he,hb]
  · next hh =>
      have hl := And.intro hr (le_of_not_gt hh)
      rw [add_zero]
      exact (hp.light hl).trans (hw.short hk hu hl)

lemma port_phase (hk : H.Primary t (k (H.edges t))) (hw : ∀ r, H.Maximizing k r (n r) (w r))
    (hp : ∀ r U, U ∈ H.parts t → H.PortRules k w loss t r U) :
    ∑ r, ∑ U ∈ H.parts t, loss (H.edges t) r U ≤
      H.G.fCharge H.root H.x (H.edges t) + 2 * H.phaseP (k (H.edges t)) (H.edges t) := by
  rw [← H.directed_total t (k (H.edges t)),phaseP,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun r _ => ?_
  refine le_trans (sum_le_sum fun U hu => (hp r U hu).bound hk (hw r) hu) ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast heavy_count hk r) (peak_nonneg ..))

def portLoss (H : Run V E D R) (loss : Finset E → R → Finset V → ℝ)
    (L : List (Phase V E)) :=
  integrate L fun P => ∑ r, ∑ U ∈ H.G.act P, loss P r U

lemma port_integral (h : H.G.History H.x.total P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hw : ∀ r, H.Maximizing k r (n r) (w r))
    (hp : ∀ t r U, U ∈ H.parts t → H.PortRules k w loss t r U) :
    H.portLoss loss L ≤ integrate L (H.G.fCharge H.root H.x) + 2 * H.widthTotal k L := by
  induction h with
  | done => simp [portLoss,widthTotal,integrate]
  | @next P c d e L hd _ _ _ ih =>
    have hh := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    obtain ⟨t,he⟩ := hs _ List.mem_cons_self
    change H.edges t = P at he
    subst P
    have he' := mul_le_mul_of_nonneg_left (port_phase (hk t) hw (hp t)) hd
    simp only [portLoss,widthTotal,integrate,List.map_cons,List.sum_cons,parts] at hh he' ⊢
    linarith only [hh,he']

end ForestBCR.Pruning.Run
