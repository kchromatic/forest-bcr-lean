import ForestBCR.Rays
import ForestBCR.RootEstimate
/-!
# Supplemental path lists in Section 7

Number the strict large records and take residues modulo g. By geometric
growth, each residue class can be routed in a single copy of the row.
-/
noncomputable section
namespace ForestBCR.Record
open Network Finset Params Routing
open scoped Classical
variable {D : Type} [Fintype D] [LinearOrder D] {p : D → ℝ} {i j : D}

def prev (p : D → ℝ) (i : D) := univ.filter (fun j => j < i ∧ largeRecord p j)
def colour (p : D → ℝ) (i : D) : Fin g :=
  ⟨(prev p i).card % g, Nat.mod_lt _ (by decide)⟩

theorem grow (hij : i < j) (S : Finset D)
    (hs : ∀ k ∈ S, i < k ∧ k < j ∧ largeRecord p k) :
    p i * lam ^ S.card ≤ before p j := by
  induction S using Finset.strongInductionOn generalizing j with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simpa [h] using (before_le (p:=p) hij)
    obtain ⟨k,hk,hmax⟩ := S.exists_max_image id h
    obtain ⟨hi,hj,hl⟩ := hs k hk
    have hh := ih (S.erase k) (erase_ssubset hk) hi (fun a ha => by
      obtain ⟨hne,ha'⟩ := mem_erase.mp ha
      exact ⟨(hs _ ha').1,lt_of_le_of_ne (hmax _ ha') hne,(hs _ ha').2.2⟩)
    rw [← card_erase_add_one hk,pow_succ,← mul_assoc,mul_comm _ lam]
    exact (mul_le_mul_of_nonneg_left hh (by norm_num [lam])).trans
      ((le_of_lt hl).trans (before_le hj))

theorem spacing (hn : ∀ k, 0 ≤ p k) (hij : i < j) (hi : largeRecord p i)
    (hc : colour p i = colour p j) : p i ≤ before p j / lam^(g-1) := by
  let S := (prev p j) \ insert i (prev p i)
  have he : i ∉ prev p i := by simp [prev]
  have sub : insert i (prev p i) ⊆ prev p j := by
    refine insert_subset (mem_filter.mpr ⟨mem_univ _,hij,hi⟩) ?_
    intro k hk
    obtain ⟨_,hk',h⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ _,hk'.trans hij,h⟩
  have hh : g - 1 ≤ S.card := by
    have h₁ := card_le_card sub
    rw [card_insert_of_notMem he] at h₁
    have h₂ : (prev p i).card % g = (prev p j).card % g := congrArg Fin.val hc
    unfold S
    rw [card_sdiff_of_subset sub,card_insert_of_notMem he]
    unfold g at *
    omega
  have hb : ∀ k ∈ S, i < k ∧ k < j ∧ largeRecord p k := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hk
    obtain ⟨_,hk',h⟩ := mem_filter.mp h₁
    refine ⟨?_,hk',h⟩
    by_contra! hle
    apply h₂
    rcases hle.eq_or_lt with he|hl
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hl,h⟩)
  rw [le_div_iff₀ (pow_pos (by norm_num [lam]) _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num [lam]) hh) (hn i)).trans
    (grow hij S hb)

def low (p : D → ℝ) (l : Fin g) (i : D) :=
  if largeRecord p i ∧ colour p i = l then before p i / lam ^ (g - 1) else p i

theorem intervals (hn : ∀ k, 0 ≤ p k) (l : Fin g) : DisjointLevels (low p l) p := by
  intro i j h hi hj
  have hit (k) (hk : low p l k < p k) : largeRecord p k ∧ colour p k = l := by
    by_contra h'
    simp [low,h'] at hk
  obtain ⟨h₁,h₂⟩ := hit i hi
  obtain ⟨h₃,h₄⟩ := hit j hj
  rw [low,low,ite_eq_left ⟨h₃,h₄⟩,ite_eq_left ⟨h₁,h₂⟩]
  rcases lt_or_gt_of_ne h with h|h
  · exact Or.inl (spacing hn h h₁ (h₂.trans h₄.symm))
  · exact Or.inr (spacing hn h h₃ (h₄.trans h₂.symm))

theorem low_bounds (hn : ∀ k, 0 ≤ p k) (l : Fin g) (i : D) : 0 ≤ low p l i ∧ low p l i ≤ p i := by
  unfold low
  split
  next h =>
    have h₀ : 0 ≤ before p i := peak_nonneg ..
    refine ⟨div_nonneg h₀ (pow_nonneg (by norm_num [lam]) _),?_⟩
    exact (div_le_self h₀ (one_le_pow₀ (by norm_num [lam]))).trans
      (by have he := h.1;unfold largeRecord lam at he;linarith)
  next => exact ⟨hn _,le_rfl⟩

def extraMass (p : D → ℝ) (i : D) := ∑ l, (p i - low p l i)

theorem weight (p : D → ℝ) (i : D) : extraMass p i =
    if largeRecord p i then p i - before p i / lam ^ (g-1) else 0 := by
  by_cases h : largeRecord p i
  · rw [extraMass,sum_eq_single (colour p i)]
    · simp [low,h]
    · intro l _ hl; simp [low,Ne.symm hl]
    · simp
  simp [extraMass,low,h]

theorem mass_bounds (hn : ∀ k, 0 ≤ p k) (i : D) :
    0 ≤ extraMass p i ∧ extraMass p i ≤ p i ∧ extraMass p i ≤ μ * increment p i := by
  refine ⟨sum_nonneg fun l _ => sub_nonneg.mpr (low_bounds hn l i).2,?_⟩
  rw [weight]
  split
  next h =>
    have hh : p i - before p i / lam^(g-1) ≤ p i :=
      sub_le_self _ (div_nonneg (peak_nonneg ..) (pow_nonneg (by norm_num [lam]) _))
    exact ⟨hh,hh.trans (large_share h).2⟩
  exact ⟨hn _,mul_nonneg (by norm_num [μ,lam]) (increment_nonneg ..)⟩


open Window Window.Lists Pruning.Run
variable {V E R : Type} [Fintype V] [Fintype E] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R}
    {L : List (Phase V E)} {c x' : E → ℝ} {P : Finset E}

def net (G : Network V E D) (L : List (Phase V E)) (i : D) (r : V) :=
  rootCredit G L i r - 2 * len G L i r

def margin (G : Network V E D) (L : List (Phase V E)) (i : D) (r : V) :=
  G.phi L r (G.first i) + G.phi L r (G.second i) - net G L i r

theorem margin_nn (hist : G.History x' P c L) (i : D) (v : V) : 0 ≤ margin G L i v := by
  have he : Ends G i (G.first i) (G.second i) := Or.inl ⟨rfl,rfl⟩
  unfold margin net
  linarith only [he.credit hist v,len_nn hist i v]

theorem margin_total (hist : G.History x.total P c L)
    (hv : G.Valid root x) (ho : G.Ordered L) :
    ownerSum x (fun r i => margin G L i (root r)) ≤
      2 * (integrate L (G.Dphase root x) + integrate L (G.fCharge root x)) := by
  have he : ownerSum x (fun r i => len G L i (root r)) = integrate L (G.Dphase root x) :=
    flow_integral x L (fun r i P => G.third P i (root r))
  have hs : ownerSum x (fun r i => margin G L i (root r)) =
      ownerSum x (fun r i => G.phi L (root r) (G.first i) + G.phi L (root r) (G.second i)) -
      ownerSum x (fun r i => rootCredit G L i (root r)) +
      2 * ownerSum x (fun r i => len G L i (root r)) := by
    simp only [ownerSum,margin,net,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
    simp only [← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun r _ => sum_congr rfl fun i _ => by ring
  rw [hs,he,credit_total hv ho]
  linarith only [hist.sum_pair hv ho]

variable {r : R} {s : D → V} {m : D → ℝ} {u w : D → AP E → ℝ}
omit [Fintype R] [LinearOrder D] in
theorem charge (hist : G.History x' P c L)
    (hw : Packing G.src G.dst (arcs x r) (root r) s m w) :
    (∑ i, cost c (w i)) ≤ budget (G.toll L (root r) c) (arcs x r) +
      (∑ i, G.phi L (root r) (s i) * m i) := by
  apply le_trans _ (add_le_add (hw.cost (hist.toll_nn (root r))) le_rfl)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← hw.amount i,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro T _
  by_cases hh : w i T = 0
  · simp [hh]
  have ht := (hw.support i T hh).telescope (G.phi L (root r))
  rw [phi_root,sub_zero] at ht
  simp only [price,toll,sum_sub_distrib,ht]
  exact le_of_eq (by ring)

structure Pairs (G : Network V E D) (root : R → V) (x : Point E D R) (r : R) (m : D → ℝ) where
  a : D → V
  b : D → V
  ends : ∀ i, Ends G i (a i) (b i)
  u : D → AP E → ℝ
  w : D → AP E → ℝ
  hu : Packing G.src G.dst (arcs x r) (root r) a m u
  hw : Packing G.src G.dst (arcs x r) (root r) b m w

def Pairs.amount (d : Pairs G root x r m) (c : E → ℝ) (L : List (Phase V E)) :=
  ∑ i, (cost c (d.u i) + cost c (d.w i) - net G L i (root r) * m i)

omit [Fintype R] in
theorem Pairs.bound (d : Pairs G root x r m) (hist : G.History x' P c L) :
    d.amount c L ≤ 2 * budget (G.toll L (root r) c) (arcs x r) +
      ∑ i, margin G L i (root r) * m i := by
  have he : ∑ i, margin G L i (root r) * m i =
      ∑ i, (G.phi L (root r) (d.a i) + G.phi L (root r) (d.b i) - net G L i (root r)) * m i := by
    apply sum_congr rfl
    intro i _
    rcases d.ends i with ⟨ha,hb⟩|⟨hb,ha⟩ <;> simp [ha,hb,margin,add_comm]
  rw [he]
  simp only [Pairs.amount,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib]
  linarith only [charge hist d.hu,charge hist d.hw]

def original (d : Lists G root x) (r : R) : Pairs G root x r (increment (share x r)) :=
  ⟨d.a r,d.b r,d.ends r,d.u r,d.w r,d.hu r,d.hw r⟩

def extra (x : Point E D R) (r : R) (l : Fin g) (i : D) :=
  x.p i r - low (share x r) l i

theorem supplements (hv : G.Valid root x) (d : Lists G root x) (r : R) (l : Fin g) :
    ∃ z : Pairs G root x r (extra x r l), z.a = d.a r ∧ z.b = d.b r := by
  have hh (s : D → V) (hs : ∀ i, s i = G.first i ∨ s i = G.second i) :=
    hv.levels r id s hs (low (share x r) l) (share x r)
      (intervals (fun i => hv.p i r) l)
      (fun i => (low_bounds (p:=share x r) (fun j => hv.p j r) l i).1)
      (fun i => (low_bounds (p:=share x r) (fun j => hv.p j r) l i).2) (fun _ => le_rfl)
  obtain ⟨u,hu⟩ := hh (d.a r) fun i => (d.ends r i).imp And.left And.right
  obtain ⟨w,hw⟩ := hh (d.b r) fun i => (d.ends r i).symm.imp And.left And.right
  exact ⟨⟨d.a r,d.b r,d.ends r,u,w,hu,hw⟩,rfl,rfl⟩


omit [Fintype V] in
theorem combined_mass (hv : G.Valid root x) (i : D) :
    (∑ r, (increment (share x r) i + ∑ l, extra x r l i)) ≤ 2 := by
  calc
    _ ≤ ∑ r, (x.p i r + x.p i r) := by
      apply sum_le_sum
      intro r _
      have hn : ∀ i, 0 ≤ share x r i := fun i => hv.p i r
      exact add_le_add (sub_le_self _ (le_min (hn _) (peak_nonneg ..)))
        (mass_bounds hn i).2.1
    _ = _ := by rw [sum_add_distrib,hv.mass];norm_num

theorem owner_cost (hist : G.History x.total P c L)
    (hv : G.Valid root x) (ho : G.Ordered L)
    (d : Lists G root x) (z : ∀ r l, Pairs G root x r (extra x r l)) :
    (∑ r, ((original d r).amount c L + ∑ l, (z r l).amount c L)) ≤
      2 * (1 + μ) * (integrate L (G.Dphase root x) + integrate L (G.fCharge root x)) +
        2 * ((g:ℝ) + 1) * (G.stats root x c L).excess := by
  let B (r) := budget (G.toll L (root r) c) (arcs x r)
  let C (r i) := margin G L i (root r) * increment (share x r) i
  have hh (r) : (∑ l, (z r l).amount c L) ≤ (g:ℝ) * (2 * B r) + μ * ∑ i, C r i := by
    apply le_trans (sum_le_sum fun l _ => (z r l).bound hist)
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
    apply add_le_add le_rfl
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    have hn : ∀ i, 0 ≤ share x r i := fun i => hv.p i r
    unfold C
    rw [mul_left_comm μ]
    exact mul_le_mul_of_nonneg_left (mass_bounds hn i).2.2 (margin_nn hist i _)
  have he (r) : (original d r).amount c L + (∑ l, (z r l).amount c L) ≤
      2*((g:ℝ)+1) * B r + (1+μ) * ∑ i, C r i := by
    have hu : (original d r).amount c L ≤ 2*B r + ∑ i, C r i := (original d r).bound hist
    linarith only [hu,hh r]
  apply le_trans (sum_le_sum fun r _ => he r)
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_comm]
  have hb : ∑ r, B r = (G.stats root x c L).excess := hist.excess root
  rw [hb]
  apply add_le_add _ le_rfl
  change (1+μ) * ownerSum x (fun r i => margin G L i (root r)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (margin_total hist hv ho)
    (by norm_num [μ,lam] : (0:ℝ) ≤ 1 + μ)]

end ForestBCR.Record
