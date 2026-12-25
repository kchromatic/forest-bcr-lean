import ForestBCR.PruningWitness
import ForestBCR.Accounting

/-!
Cost of retained capacities. One secondary neighbour besides the primary
suffices at each separating part. This leaves two extra units of slack
to pay for a failed arm by charging that arm itself. Exterior witnesses
are handled by the per-part inequality in PruningWitness.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {i j : D} {t : ℕ} {r : R}
    {U W : Finset V}

def parts (H : Run V E D R) (t : ℕ) := H.G.act (H.edges t)

omit [Fintype D] [LinearOrder D] in
lemma live.mem (hi : H.live t i) (ha : H.arm t i U) : U ∈ H.parts t :=
  mem_filter.mpr ⟨ha.part, i, hi.split ha⟩

omit [Fintype D] [LinearOrder D] in
lemma mem_live (hu : U ∈ H.parts t) : ∃ i, H.live t i ∧ H.arm t i U := by
  obtain ⟨hp,i,hi⟩ := mem_filter.mp hu
  rw [splits, Network.mem_part_iff_eq hp, Network.mem_part_iff_eq hp] at hi
  refine ⟨i,fun he => hi (by rw [show H.G.part (H.edges t) (H.G.first i) =
    H.G.part (H.edges t) (H.G.second i) from he]),?_⟩
  by_cases h : H.G.part (H.edges t) (H.G.first i) = U
  · exact ⟨false,h⟩
  exact ⟨true, by by_contra h'; exact hi (iff_of_false h h')⟩

/-- Single-time primary labels, with their defining order property. -/
structure Primary (H : Run V E D R) (t : ℕ) (k : Finset V → D) : Prop where
  live : ∀ U ∈ H.parts t, H.live t (k U)
  arm : ∀ U ∈ H.parts t, H.arm t (k U) U
  first : ∀ U ∈ H.parts t, ∀ i, H.live t i → H.arm t i U → k U ≤ i

theorem primary_exists [Nonempty D] (H : Run V E D R) (t : ℕ) : ∃ k, H.Primary t k := by
  have hex (U) : ∃ i, U ∈ H.parts t → H.live t i ∧ H.arm t i U ∧
      ∀ j, H.live t j → H.arm t j U → i ≤ j := by
    by_cases h : U ∈ H.parts t
    · obtain ⟨i,hi,hu⟩ := mem_live h
      let F := univ.filter fun d => H.live t d ∧ H.arm t d U
      obtain ⟨d,hd,hm⟩ := F.exists_min_image id ⟨i,mem_filter.mpr ⟨mem_univ _,hi,hu⟩⟩
      exact ⟨d,fun _ => ⟨(mem_filter.mp hd).2.1,(mem_filter.mp hd).2.2,
        fun j hj ha => hm j (mem_filter.mpr ⟨mem_univ _,hj,ha⟩)⟩⟩
    exact ⟨Classical.arbitrary D,fun h' => (h h').elim⟩
  choose k hk using hex
  exact ⟨k,fun U h => (hk U h).1,fun U h => (hk U h).2.1,fun U h => (hk U h).2.2⟩

def other (H : Run V E D R) (t : ℕ) (U : Finset V) (i j : D) :=
    H.live t j ∧ H.arm t j U ∧ ¬H.linked t j i

def alt (H : Run V E D R) (t : ℕ) (U : Finset V) (i : D) :=
  if h : ∃ j, H.other t U i j then h.choose else i

def width (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R) :=
  peak (fun U => base (Network.share H.x r) (k U)) (H.parts t)

def loose (H : Run V E D R) (k : Finset V → D) (r : R) (U : Finset V) :=
  H.q r U - H.x.p (k U) r

def ticket (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R) (U : Finset V) :=
  2 * (H.q r U - H.x.p (H.alt t U (k U)) r) +
  (if 3/40 < H.slack U then 2 * H.q r U else 0) + H.debt U (k U) r

def sumLoose (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R) :=
  ∑ U ∈ H.parts t, H.loose k r U

def tickets (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R) :=
  ∑ U ∈ H.parts t, H.ticket t k r U

variable {k : Finset V → D}

omit [LinearOrder D] in
lemma alt_spec (h : ∃ j, H.other t U i j) : H.other t U i (H.alt t U i) := by
  rw [alt, dite_eq_left h]
  exact h.choose_spec

omit [Fintype D] in
lemma Primary.q (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) : H.x.p (k U) r ≤ H.q r U :=
  (hk.live _ hu).q (hk.arm _ hu) _

lemma Primary.alt (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    H.x.p (H.alt t U (k U)) r ≤ H.q r U := by
  by_cases h : ∃ j, H.other t U (k U) j
  · exact (alt_spec h).1.q (alt_spec h).2.1 _
  simpa only [Run.alt,h,dite_false] using hk.q hu r

omit [Fintype D] in
lemma Primary.loose (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    0 ≤ H.loose k r U := sub_nonneg.mpr (hk.q hu r)

omit [Fintype D] in
lemma Primary.sumLoose (hk : H.Primary t k) (r) : 0 ≤ H.sumLoose t k r :=
  sum_nonneg fun _ hu => hk.loose hu _

omit [Fintype D] in
lemma Primary.one (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    H.q r U - H.x.p (k U) r ≤ H.sumLoose t k r :=
  single_le_sum (f:=H.loose k r) (fun _ hw => hk.loose hw _) hu

omit [Fintype D] [LinearOrder D] in
lemma pair_le {f : Finset V → ℝ} (hf : ∀ W ∈ H.parts t, 0 ≤ f W)
    (hu : U ∈ H.parts t) (hw : W ∈ H.parts t) (hne : U ≠ W) :
    f U + f W ≤ ∑ S ∈ H.parts t, f S := by
  rw [← sum_pair hne]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩) (fun _ h _ => hf _ h)

omit [Fintype D] [LinearOrder D] in
lemma arm_eq (_hi : H.live t i) (hu : H.arm t i U) (hw : H.arm t i W) (hne : U ≠ W)
    {S} (hs : H.arm t i S) : S = U ∨ S = W := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hw
  obtain ⟨c,rfl⟩ := hs
  cases a <;> cases b <;> cases c <;> first | exact .inl rfl | exact .inr rfl | contradiction

lemma Primary.ticket (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    0 ≤ H.ticket t k r U :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (hk.alt hu r)))
    (by split <;> linarith [H.q_nonneg r U])) (H.debt_nonneg _ _ _)

lemma Primary.tickets (hk : H.Primary t k) (r) : 0 ≤ H.tickets t k r :=
  sum_nonneg fun _ hu => hk.ticket hu _

lemma Primary.oneTicket (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    H.ticket t k r U ≤ H.tickets t k r :=
  single_le_sum (f:=H.ticket t k r) (fun _ hw => hk.ticket hw _) hu

lemma Primary.debt (hk : H.Primary t k) (hu : U ∈ H.parts t) (r) :
    H.debt U (k U) r ≤ H.ticket t k r U := by
  unfold Run.ticket
  split <;> linarith only [hk.alt hu r,H.q_nonneg r U]

lemma Primary.ticket_total (hk : H.Primary t k) (hθ : ∀ i, H.owner i = Network.theta H.x i)
    (hu : U ∈ H.parts t) :
    ∑ r, H.ticket t k r U ≤ (5+2/(3/40)) * H.slack U + 3/20 * H.free (k U) := by
  have h := debt_total hθ U (k U) (hk.q hu)
  have hn : 0 ≤ H.slack U := by
    unfold slack
    exact sub_nonneg.mpr ((H.valid.mass _).symm.le.trans (sum_le_sum fun r _ => hk.q hu r))
  unfold Run.ticket
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, H.valid.mass]
  have hs : ∑ r, H.q r U = H.slack U + 1 := by unfold slack; ring
  by_cases hbig : 3/40 < H.slack U
  · simp only [hbig, ite_true, ← mul_sum]
    linarith
  · simp only [hbig, ite_false, sum_const_zero]
    linarith

lemma width_base (hu : U ∈ H.parts t) (k : Finset V → D) (r) :
    base (Network.share H.x r) (k U) ≤ H.width t k r :=
  le_peak (p := fun W => base (Network.share H.x r) (k W)) hu

lemma common_primary (hu : U ∈ H.parts t) (hw : W ∈ H.parts t)
    (hu' : H.width t k r < H.x.p (k U) r) (hw' : H.width t k r < H.x.p (k W) r) :
    k U = k W := by
  have aux {X Y} (hY : Y ∈ H.parts t)
      (hx : H.width t k r < H.x.p (k X) r) (hy : H.width t k r < H.x.p (k Y) r)
      (hlt : k X < k Y) : False := by
    have hh := width_base hY k r
    have hb := before_le (p:=Network.share H.x r) hlt
    exact (lt_min hy (hx.trans_le hb)).not_ge hh
  exact le_antisymm (not_lt.mp (aux hu hw' hu')) (not_lt.mp (aux hw hu' hw'))

def due (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R) :=
  5/2 * H.width t k r + 5 * H.sumLoose t k r + H.tickets t k r

lemma width_nonneg (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r) : 0 ≤ H.width t k r :=
  peak_nonneg _ _

lemma Primary.due_nonneg (hk : H.Primary t k) (r) : 0 ≤ H.due t k r := by
  unfold due
  linarith only [hk.sumLoose r,hk.tickets r,H.width_nonneg t k r]

variable {m : ℝ}

/-- The two marked parts have enough original load. If the basic
allowance fails, both their primaries have large service. -/
lemma Primary.high (hk : H.Primary t k) (hu : U ∈ H.parts t) (hm : m ≤ H.q r U)
    (hbad : H.due t k r < 2 * m) : H.width t k r < H.x.p (k U) r := by
  unfold due at hbad
  linarith only [hk.one hu r,hk.sumLoose r,hk.tickets r,H.width_nonneg t k r,hm,hbad]

/-- Every part outside a high-service primary has small load. -/
lemma Primary.low (hk : H.Primary t k) (hu : U ∈ H.parts t) (hw : W ∈ H.parts t)
    (hi : H.width t k r < H.x.p (k U) r) (ha : ¬ H.arm t (k U) W) :
    H.q r W ≤ H.width t k r + H.sumLoose t k r := by
  by_contra! h
  have hh : H.width t k r < H.x.p (k W) r := by linarith only [hk.one hw r,h]
  exact ha (by rw [common_primary hu hw hi hh]; exact hk.arm _ hw)

/-- The marked part has no neighbour outside the primary pair. -/
lemma Primary.no_other (hk : H.Primary t k) (hu : U ∈ H.parts t)
    (hm : m ≤ H.q r U) (hbad : H.due t k r < 2 * m) :
    ¬∃ j, H.other t U (k U) j := by
  intro hex
  obtain ⟨hl,_,hn⟩ := alt_spec hex
  unfold linked at hn
  push Not at hn
  obtain ⟨S,hs,hn⟩ := hn
  have hq := (hl.q hs r).trans (hk.low hu (hl.mem hs) (hk.high hu hm hbad) hn)
  have he : 2 * (H.q r U - H.x.p (H.alt t U (k U)) r) ≤ H.tickets t k r := by
    apply le_trans _ (hk.oneTicket hu r)
    unfold Run.ticket
    split <;> linarith only [H.q_nonneg r U,H.debt_nonneg U (k U) r]
  unfold due at hbad
  linarith only [hm,hbad,hq,he,H.width_nonneg t k r,hk.sumLoose r]

lemma Primary.tight (hk : H.Primary t k) (hu : U ∈ H.parts t)
    (hm : m ≤ H.q r U) (hbad : H.due t k r < 2 * m) :
    (∑ r, H.q r U) ≤ 1 + 3/40 := by
  by_contra! h
  have hh : 3/40 < H.slack U := by unfold slack; linarith
  have he := hk.oneTicket hu r
  rw [Run.ticket, ite_eq_left hh] at he
  unfold due at hbad
  linarith only [hm,hbad,he,H.width_nonneg t k r,hk.sumLoose r,hk.alt hu r,H.debt_nonneg U (k U) r]

lemma Primary.small_mass (hk : H.Primary t k) (hu : U ∈ H.parts t)
    (h : Network.theta H.x (k U) < 3/20) (r) :
    H.x.p (k U) r ≤ H.width t k r + H.ticket t k r U := by
  have he := hk.debt hu r
  rw [Run.debt, ite_eq_left h] at he
  have hn := sum_nonneg (s:=H.closeSet U (k U)) (fun d _ => H.gap_nonneg U d r)
  have hh := width_base hu k r
  change Network.share H.x r (k U) ≤ _
  unfold increment at he
  linarith only [he,hn,hh]

lemma Primary.close (hk : H.Primary t k) (hu : U ∈ H.parts t) (hw : W ∈ H.parts t)
    (hi : H.width t k r < H.x.p (k U) r) (ha : ¬H.arm t (k U) W)
    (hθ : 3/20 ≤ Network.theta H.x (k U)) (hj : H.live t j) (hjw : H.arm t j W)
    (htv : H.tv (k U) j ≤ 3/40) :
    H.x.p (k U) r ≤ H.width t k r + H.sumLoose t k r + H.ticket t k r W := by
  have hc : k U ∈ H.closeSet W (k W) := by
    refine mem_filter.mpr ⟨mem_univ _,fun he => ha (he.symm ▸ hk.arm W hw),hθ,?_⟩
    apply le_trans _ htv
    apply sum_le_sum
    intro s _
    exact max_le_max (by linarith only [hj.q hjw s]) le_rfl
  have hg := single_le_sum (f:=fun d => H.gap W d r) (fun d _ => H.gap_nonneg W d r) hc
  have hd := hk.debt hw r
  have hi' := hk.low hu hw hi ha
  have hg' : H.x.p (k U) r - H.q r W ≤ H.gap W (k U) r := le_max_left _ _
  unfold Run.debt at hd
  split at hd <;> linarith only [hg,hg',hd,hi',increment_nonneg (Network.share H.x r) (k W)]

end ForestBCR.Pruning.Run
