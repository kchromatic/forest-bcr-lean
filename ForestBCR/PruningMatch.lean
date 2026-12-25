import ForestBCR.PruningSeat
noncomputable section
namespace ForestBCR.Ext
open Finset Network Routing Selection Window Pruning.Run
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {H : Pruning.Run V E D R} {L : List (Phase V E)} {P : Finset E}
    {k : Finset E → Finset V → D} {c : E → ℝ} {r : R} {i : D}
    {U : Finset V} {t : ℕ} {u : D × Bool}
    {n : R → D × Bool → ℝ} {w : R → D × Bool → AP E → ℝ}
variable (d : Lists H.G H.root H.x)

def visitors (H : Pruning.Run V E D R) (k : Finset E → Finset V → D)
    (r : R) (P : Finset E) (U : Finset V) :=
  univ.filter fun u => H.loc u ∈ shore H r U ∧ (H.root r ∈ U ∨ u ∉ H.sources k r P)

def matching (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (r : R) (P : Finset E) (U : Finset V)
    (u : D × Bool) (T : AP E) (i : D) (j : Pair E) :=
  Ports.couple (entrance H r U)
    (traffic H.tail H.head (shore H r U) (w r) (visitors H k r P U))
    (seat d k r P U) (u,T) (i,j)

variable (hw : ∀ r, H.Maximizing k r (n r) (w r))
include hw
lemma nonneg (r P U u T i j) : 0 ≤ matching d k w r P U u T i j :=
  Ports.nonneg ((hw r).routes.traffic_load _ _) (seats d k r P U) _ _

lemma row (r P U u T) :
    ∑ i, ∑ j, matching d k w r P U u T i j ≤
      if u ∈ visitors H k r P U then w r u T else 0 := by
  have hh := Ports.row ((hw r).routes.traffic_load (visitors H k r P U) _)
    (seats d k r P U) (u,T)
  rw [Fintype.sum_prod_type, (hw r).routes.traffic_amount (free H r U)
    (fun _ hu => (mem_filter.mp hu).2.1)] at hh
  by_cases h : u ∈ visitors H k r P U <;> simpa only [h,ite_true,ite_false] using! hh

lemma col (r P U u i j) :
    ∑ T, matching d k w r P U u T i j ≤ wt d r i j := by
  have hh := Ports.col ((hw r).routes.traffic_load (visitors H k r P U) _)
    (seats d k r P U) (i,j)
  rw [Fintype.sum_prod_type] at hh
  exact (single_le_sum (f:=fun v => ∑ T, matching d k w r P U v T i j)
    (fun v _ => sum_nonneg fun T _ => nonneg d hw ..) (mem_univ u)).trans
    (hh.trans (seat_cap d ..))

omit hw in
def failed (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (w : R → D × Bool → AP E → ℝ) (r : R) (u : D × Bool) (P : Finset E) (U : Finset V) :=
  ∑ T, ((if u ∈ visitors H k r P U then w r u T else 0) -
    ∑ i, ∑ j, matching d k w r P U u T i j)

lemma failed_nn (r u P U) : 0 ≤ failed d k w r u P U :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (row d hw ..)

lemma loss_bound (r P U) : ∑ u, failed d k w r u P U ≤ H.G.toward H.root H.x U r -
    ∑ y, ∑ e, seat d k r P U y e := by
  have hh := Ports.deficit ((hw r).routes.traffic_load (visitors H k r P U) _)
    (seats d k r P U)
  rw [Fintype.sum_prod_type] at hh
  simp_rw [(hw r).routes.traffic_amount (free H r U) (S:=visitors H k r P U)
    (fun _ hu => (mem_filter.mp hu).2.1),Fintype.sum_prod_type (fun j : D × Pair E => _)] at hh
  have he : ∑ e, entrance H r U e = H.G.toward H.root H.x U r := H.exit_eq r (shore H r U)
  change _ ≤ (∑ e, entrance H r U e) - _ at hh
  rw [he] at hh
  conv_rhs => rhs; rw [Fintype.sum_prod_type]
  refine le_trans ?_ hh
  refine le_of_eq (sum_congr rfl fun u _ => sum_congr rfl fun T _ => ?_)
  by_cases h : u ∈ visitors H k r P U <;> simp only [h,ite_true,ite_false] <;> rfl

lemma loss_short (hr : H.root r ∉ U) :
    ∑ u, failed d k w r u P U ≤
      Pruning.Rank.traffic H.tail H.head (w r) (H.sources k r P)ᶜ U := by
  let S := visitors H k r P U
  have hsub : S ⊆ (H.sources k r P)ᶜ :=
    fun u hu => mem_compl.mpr ((mem_filter.mp hu).2.2.resolve_left hr)
  calc
    _ ≤ ∑ u, ∑ T, if u ∈ S then w r u T else 0 := sum_le_sum fun u _ =>
      sum_le_sum fun T _ => sub_le_self _ (sum_nonneg fun i _ =>
        sum_nonneg fun j _ => nonneg d hw ..)
    _ = ∑ u ∈ S, ∑ T, w r u T := by simp
    _ ≤ Pruning.Rank.traffic H.tail H.head (w r) S U := by
      refine sum_le_sum fun u hu => sum_le_sum fun T _ => ?_
      have hv : H.loc u ∈ U := by simpa [shore,hr] using (mem_filter.mp hu).2.1
      by_cases h : w r u T = 0
      · simp [h]
      have hh := Pruning.Rank.passes ((hw r).routes.support _ _ h) hr
      rw [ite_eq_left hv] at hh
      exact le_mul_of_one_le_left ((hw r).routes.nn ..) hh
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (sum_nonneg fun _ _ => Pruning.leaves_nonneg ..)
        ((hw r).routes.nn ..)

lemma rules (hs : H.Sync L) (ho : H.G.Ordered L) (hd : ∀ p ∈ L, d.outside p.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (r U) (hu : U ∈ H.parts t) :
    H.PortRules k w (fun P r U => ∑ u, failed d k w r u P U) t r U := by
  have hi : k (H.edges t) U ∈ H.G.separated (H.edges t) :=
    mem_filter.mpr ⟨mem_univ _,(hk t).live _ hu⟩
  have ha := ((hk t).live U hu).split ((hk t).arm U hu)
  have hlo := loss_bound d hw r (H.edges t) U
  constructor
  · intro hr
    have he : U = H.G.part (H.edges t) (H.root r) :=
      ((mem_part_iff_eq (mem_filter.mp hu).1 _).mp hr).symm
    have hd' : d.outside (H.edges t) := by
      rcases hs.only t with ⟨p,hp,h⟩|h
      · rw [h];exact hd _ hp
      · have hb := H.G.growth_sub _ H.x.total hu
        rw [h] at hb; contradiction
    have hh := seat_total d k r (H.edges t) U _ Subset.rfl (fun i hi => by
      have hh : sideA d k r (H.edges t) U := .inl hr
      rw [ite_eq_left hh,shore,ite_eq_left hr,mem_compl,he]
      exact hd' _ i hi)
    refine hlo.trans (sub_le_sub_left ?_ _)
    rw [sum_increment (p:=share H.x r) (fun _ => H.valid.p _ _) (prefix_all hs ho t)] at hh
    exact (le_peak hi).trans hh
  · intro hr _
    refine hlo.trans (sub_le_sub_left ?_ _)
    let i := k (H.edges t) U
    have hh : (if sideA d k r (H.edges t) U then d.a r i else d.b r i) ∈ shore H r U := by
      rw [shore,ite_eq_right hr]
      split
      · next h => exact h.resolve_left hr
      · next h =>
          have hn : d.a r i ∉ U := fun h' => h (.inr h')
          by_contra hb
          rcases d.ends r i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
          · exact ha (iff_of_false (h₁ ▸ hn) (h₂ ▸ hb))
          · exact ha (iff_of_false (h₁ ▸ hb) (h₂ ▸ hn))
    have hx := seat_total d k r (H.edges t) U {i} (singleton_subset_iff.mpr hi)
      (fun j hj => by rw [mem_singleton.mp hj]; exact hh)
    rw [sum_singleton] at hx
    exact hx
  · exact fun h => loss_short d hw h.1
end ForestBCR.Ext
