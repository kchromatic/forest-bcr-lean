import ForestBCR.RayGroups

/-!
# Physical rank of the selected ray groups

The contracted growing components admit one sink each. A physically
connected group meets at most one sink through its active labels. The
identification calculation then counts each paid separating part once,
even when the purchased network joins many groups to the same component.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Selection Params
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P S : Finset E} {t : ℕ}
    (d : H.Family G)

def occupied (k : Finset E → Finset V → D) (P : Finset E) (i : G) (u : D × Bool) :=
  d.ray k P u i + d.own k P u i - d.ray k P u i * d.own k P u i

lemma occupied_eq (k P i u) :
    d.occupied k P i u = if u ∈ d.active k P i then 1 else 0 := by
  simp only [occupied,active,mem_filter,mem_univ,true_and]
  unfold ray own
  split_ifs <;> norm_num at *

lemma after_within (k P i) :
    d.raw k P i - (d.slots k P).within i ≤ max (2*(((d.active k P i).card:ℝ) - 1)) 0 := by
  have he : (∑ u, d.occupied k P i u) = ((d.active k P i).card:ℝ) := by
    simp only [occupied_eq,sum_boole,filter_mem_eq_inter,univ_inter]
  have hn : 0 ≤ ∑ u, d.ray k P u i * d.own k P u i :=
    sum_nonneg fun u _ => mul_nonneg ((d.slots k P).ray_nn _ _) ((d.slots k P).owner_nn _ _)
  simp only [raw,Groups.Slots.within,slots,one_mul,← he,occupied,sum_sub_distrib]
  rw [← max_sub_sub_right]
  exact max_le_max (by linarith) (by linarith only [hn])

omit [Fintype G] in
def keptLabel (H : Run V E D R) (k : Finset E → Finset V → D)
    (P : Finset E) (T : Finset (Finset V)) (u : D × Bool) :=
  u ∈ H.labels k P ∧ H.holder P u ∉ T

variable {T : Finset (Finset V)}

lemma omitted (hk : H.Primary t (k (H.edges t))) (i : G)
    (hc : H.connects S (d.tree i))
    (ht : H.G.Sinks (H.G.growing x (H.edges t)) (S ∪ H.edges t) (k (H.edges t)) T) :
    ((d.active k (H.edges t) i).filter
      (fun u => ¬keptLabel H k (H.edges t) T u)).card ≤ 1 := by
  let A := d.active k (H.edges t) i
  have hm (u : D × Bool) (hu : u ∈ A)
      (h : ¬keptLabel H k (H.edges t) T u) : H.holder (H.edges t) u ∈ T :=
    by by_contra hn; exact h ⟨(d.active_mem _ _ hu).2,hn⟩
  have ha (u) : H.holder (H.edges t) u ⊆ H.holder (S ∪ H.edges t) u :=
    part_grow subset_union_right _
  refine card_le_one.mpr ?_
  intro u hu v hv
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  have h₁ := d.active_mem _ _ hu
  have h₂ := d.active_mem _ _ hv
  have he := hc.mono (show S ⊆ S ∪ H.edges t from subset_union_left) v h₂.1 u h₁.1
  have hb : H.holder (S ∪ H.edges t) u ∈
      H.G.blocks (S ∪ H.edges t) (H.G.growing x (H.edges t)) :=
    block_mem (ht.sub (hm u hu hu')) (H.G.self_part _ _)
  exact (label_bijective hk).2.1 h₁.2 h₂.2
    (ht.unique _ hb _ (hm u hu hu') (ha _) _ (hm v hv hv') (he ▸ ha v))

lemma kept (hk : H.Primary t (k (H.edges t))) (i : G)
    (hc : H.connects S (d.tree i))
    (ht : H.G.Sinks (H.G.growing x (H.edges t)) (S ∪ H.edges t) (k (H.edges t)) T) :
    d.raw k (H.edges t) i - (d.slots k (H.edges t)).within i ≤
      ∑ u, if keptLabel H k (H.edges t) T u then 2 * d.occupied k (H.edges t) i u else 0 := by
  refine (d.after_within ..).trans ?_
  let f := keptLabel H k (H.edges t) T
  have he : (∑ u, if f u then 2 * d.occupied k (H.edges t) i u else 0) =
      2 * (((d.active k (H.edges t) i).filter f).card:ℝ) := by
    rw [← sum_filter,← mul_sum]
    simp only [occupied_eq,sum_boole,filter_filter]
    congr 3; ext; simp [and_comm]
  rw [he]
  have hh := d.omitted hk i hc ht
  have hc' := card_filter_add_card_filter_not (s:=d.active k (H.edges t) i) f
  have hu : (d.active k (H.edges t) i).card ≤ ((d.active k (H.edges t) i).filter f).card + 1 :=
    hc'.symm.le.trans (Nat.add_le_add_left hh _)
  exact max_le (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (by exact_mod_cast hu))
    (by norm_num)) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

omit [Fintype G] in
lemma total_kept (hk : H.Primary t (k (H.edges t)))
    (ht : H.G.Sinks (H.G.growing x (H.edges t)) (S ∪ H.edges t) (k (H.edges t)) T) :
    (∑ u, if keptLabel H k (H.edges t) T u then (2:ℝ) else 0) ≤
      2 * (((H.G.growing x (H.edges t)).card:ℝ) -
        (H.G.blocks (S ∪ H.edges t) (H.G.growing x (H.edges t))).card) := by
  let A := univ.filter (keptLabel H k (H.edges t) T)
  have he : (A.image (H.holder (H.edges t))).card = A.card :=
    card_image_of_injOn fun _ hu _ hv => (label_bijective hk).2.1
      (mem_filter.mp hu).2.1 (mem_filter.mp hv).2.1
  have hs : A.image (H.holder (H.edges t)) ⊆ H.G.growing x (H.edges t) \ T := by
    intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hU
    obtain ⟨hl,hn⟩ := (mem_filter.mp hu).2
    exact mem_sdiff.mpr ⟨H.G.growth_sub _ _ ((label_bijective hk).1 hl),hn⟩
  have hc := card_le_card hs
  rw [he] at hc
  have hu : (A.card:ℝ) ≤ ((H.G.growing x (H.edges t) \ T).card:ℝ) := by exact_mod_cast hc
  rw [card_sdiff_of_subset ht.sub,Nat.cast_sub (card_le_card ht.sub),ht.size] at hu
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)


abbrev Choices (D G : Type) := D ⊕ G → Option G

theorem ranked (hk : H.Primary t (k (H.edges t))) (s : Choices D G)
    (hc : ∀ i ∈ d.groups.selected s, H.connects S (d.tree i)) (x : E → ℝ) :
    (d.slots k (H.edges t)).score (d.raw k (H.edges t)) s ≤
      2 * (((H.G.growing x (H.edges t)).card:ℝ) -
        (H.G.blocks (S ∪ H.edges t) (H.G.growing x (H.edges t))).card) := by
  obtain ⟨T,ht⟩ := sinks (G:=H.G) (P:=H.edges t) (S:=S ∪ H.edges t)
    (A:=H.G.growing x (H.edges t)) subset_union_right (filter_subset _ _) (k (H.edges t))
  have hh := (d.slots k (H.edges t)).kept s (d.raw k (H.edges t))
    (keptLabel H k (H.edges t) T)
    (fun u i => by simp only [slots,ray]; split <;> simp)
    (fun u i => by simp only [slots,own]; split <;> simp)
    (d.own_block k (H.edges t))
    (fun i hi => by
      have hh := d.kept hk i (hc i hi) ht
      simpa only [slots,mul_one,occupied] using hh)
  simp only [slots,mul_one] at hh
  exact hh.trans (total_kept hk ht)

def gain (k : Finset E → Finset V → D) (P : Finset E) :=
  ∑ i, d.mass i * d.raw k P i

def total (k : Finset E → Finset V → D) (P : Finset E) :=
  ∑ i, d.mass i * d.time k P i

theorem phase_credit (hk : H.Primary t (k (H.edges t))) (Q : Choices D G → Finset E)
    (hc : ∀ s, ∀ i ∈ d.groups.selected s, H.connects (Q s) (d.tree i)) (x : E → ℝ) :
    α * (d.gain k (H.edges t) - 5 * α * d.total k (H.edges t)
          - 4 * lam * H.phaseP (k (H.edges t)) (H.edges t)) ≤
      d.groups.law.exp (fun s => 2 * (((H.G.growing x (H.edges t)).card:ℝ) -
        (H.G.blocks (Q s ∪ H.edges t) (H.G.growing x (H.edges t))).card)) := by
  have hh := (d.slots k (H.edges t)).repeat_bound (d.raw k (H.edges t)) (d.same_bound k hk)
  rw [total_time] at hh
  exact hh.trans (sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (d.ranked hk s (hc s) x)
    (prod_nonneg fun _ _ => d.groups.law.nn _ _))

theorem credit (hist : H.G.History x P c L) (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (Q : Choices D G → Finset E)
    (hc : ∀ s, ∀ i ∈ d.groups.selected s, H.connects (Q s) (d.tree i)) :
    α * (integrate L (d.gain k) - 5*α*integrate L (d.total k) - 4*lam*H.widthTotal k L) ≤
      d.groups.law.exp (fun s => 2 * H.G.savedRank (Q s) L) := by
  induction hist with
  | done => simp [integrate,widthTotal,savedRank,Law.exp]
  | @next P c dt e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hh := d.phase_credit (hk t) Q hc x
    rw [he] at hh
    have hi := ih fun u hu => hs _ (List.mem_cons_of_mem _ hu)
    let f s := 2 * (((H.G.growing x P).card:ℝ) - (H.G.blocks (Q s ∪ P) (H.G.growing x P)).card)
    let p : Phase V E := ⟨P,H.G.growing x P,dt,e⟩
    have he (s) : 2 * H.G.savedRank (Q s) (p::L) =
        dt * f s + 2 * H.G.savedRank (Q s) L := by
      simp only [p,f,savedRank,chargeBlocks,List.map_cons,List.sum_cons]; ring
    change _ ≤ d.groups.law.exp (fun s => 2 * H.G.savedRank (Q s) (p::L))
    simp_rw [he]
    rw [Law.exp_add,Law.exp_mul]
    simp only [widthTotal,integrate,List.map_cons,List.sum_cons,f] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hh hd]


def buy (Q : G → Finset E) (s : Choices D G) := (d.groups.selected s).biUnion Q
def bill (cost : G → ℝ) (s : Choices D G) := ∑ i ∈ d.groups.selected s, cost i

lemma bill_eq (cost : G → ℝ) :
    d.groups.law.exp (d.bill cost) = α*∑ i, d.mass i * cost i := by
  have he (s) : d.bill cost s = ∑ i, cost i * d.groups.chosen i s :=
    (d.groups.term_sum s cost).symm
  rw [funext he,Law.exp_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Law.exp_mul,Groups.one,Groups.marginal]
  change cost i * (α * d.mass i) = _
  ring

/-- A fixed comparison bound holds for every possible selected union,
so in particular for an assignment attaining the score expectation. -/
theorem purchased (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (Q : G → Finset E) (cost : G → ℝ)
    (hc : ∀ i, H.connects (Q i) (d.tree i)) (hp : ∀ i, price c (Q i) ≤ cost i)
    {t₀ : ℝ} (ht : ∀ s, 2 * H.G.savedRank (d.buy Q s) L - price c (d.buy Q s) ≤ t₀) :
    integrate L (d.gain k) - ∑ i, d.mass i*cost i ≤
      t₀/α + 5*α*integrate L (d.total k) + 4*lam*H.widthTotal k L := by
  have hr := d.credit hist hs.covers hk (d.buy Q)
    (fun s i hi => (hc i).mono (subset_biUnion_of_mem Q hi))
  obtain ⟨s,_,he⟩ := d.groups.law.attain
    (fun s => 2 * H.G.savedRank (d.buy Q s) L - d.bill cost s)
  rw [Law.exp_sub,bill_eq] at he
  have hcost : price c (d.buy Q s) ≤ d.bill cost s := by
    unfold buy bill
    generalize d.groups.selected s = A
    let _ := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin _).injective
    refine le_trans (union_price (A:=Q) hist.cost_nonneg A) ?_
    exact sum_le_sum fun i _ => hp i
  norm_num [α,div_eq_mul_inv] at he hr ⊢
  linarith only [he,hr,hcost,ht s]

end ForestBCR.Pruning.Run.Family
end
