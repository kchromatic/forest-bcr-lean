import ForestBCR.PruningAccount

/-!
The two marked parts must be a good pair if the first set of charges
cannot account for twice the maximum assignment.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {i j : D} {t : ℕ} {r : R}
    {U W S : Finset V} {k : Finset V → D} {m : ℝ}

structure Marked (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R)
    (U W : Finset V) (m : ℝ) : Prop where
  first : U ∈ H.parts t
  second : W ∈ H.parts t
  ne : U ≠ W
  heavy : m ≤ H.q r U
  heavy' : m ≤ H.q r W
  bad : H.due t k r < 2 * m

lemma Marked.high (h : H.Marked t k r U W m) (hk : H.Primary t k) :
    H.width t k r < H.x.p (k U) r := hk.high h.first h.heavy h.bad

lemma Marked.same (h : H.Marked t k r U W m) (hk : H.Primary t k) : k U = k W :=
  common_primary h.first h.second (h.high hk) (hk.high h.second h.heavy' h.bad)

lemma Marked.reduce (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hs : H.arm t (k U) S) : S = U ∨ S = W :=
  arm_eq (hk.live _ h.first) (hk.arm _ h.first) (by rw [h.same hk]; exact hk.arm _ h.second)
    h.ne hs

lemma Marked.alone (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hj : H.live t j) (hn : ¬ H.outside t (k U) j) : H.linked t j (k U) ∧ k U ≤ j := by
  unfold outside at hn
  push Not at hn
  obtain ⟨S,hs,hj'⟩ := hn
  rcases h.reduce hk hs with h1|h1
  · subst S
    exact ⟨by by_contra hb; exact hk.no_other h.first h.heavy h.bad ⟨j,hj,hj',hb⟩,
      hk.first _ h.first j hj hj'⟩
  subst S
  rw [h.same hk]
  exact ⟨by by_contra hb; exact hk.no_other h.second h.heavy' h.bad ⟨j,hj,hj',hb⟩,
    hk.first _ h.second j hj hj'⟩

lemma Marked.mass (h : H.Marked t k r U W m) (hk : H.Primary t k) :
    3/20 ≤ Network.theta H.x (k U) := by
  by_contra! hlt
  have he := h.same hk
  have hu := hk.small_mass h.first hlt r
  have hw := hk.small_mass h.second (he ▸ hlt) r
  have hd : H.ticket t k r U + H.ticket t k r W ≤ H.tickets t k r :=
    pair_le (f:=H.ticket t k r) (fun _ hw => hk.ticket hw r) h.first h.second h.ne
  have hb := h.bad
  unfold due at hb
  linarith only [hu,hw,hd,h.heavy,h.heavy',hb,hk.one h.first r,hk.one h.second r,
    hk.sumLoose r,H.width_nonneg t k r]

lemma Marked.far (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hj : H.live t j) (ho : H.outside t (k U) j) : 3/40 < H.tv (k U) j := by
  by_contra! hn
  let A := H.block t (H.G.first j)
  let B := H.block t (H.G.second j)
  have ha : H.arm t j A := ⟨false,rfl⟩
  have hb : H.arm t j B := ⟨true,rfl⟩
  have h1 := hk.close h.first (hj.mem ha) (h.high hk) (fun he => ho _ he ha) (h.mass hk) hj ha hn
  have h2 := hk.close h.first (hj.mem hb) (h.high hk) (fun he => ho _ he hb) (h.mass hk) hj hb hn
  have hd : H.ticket t k r A + H.ticket t k r B ≤ H.tickets t k r :=
    pair_le (f:=H.ticket t k r) (fun _ hw => hk.ticket hw r) (hj.mem ha) (hj.mem hb) hj
  have hbad := h.bad
  unfold due at hbad
  linarith only [h1,h2,hd,h.heavy,hbad,hk.one h.first r,hk.sumLoose r,H.width_nonneg t k r]

lemma Marked.good (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hθ : ∀ i, H.owner i = Network.theta H.x i) : H.Good t (k U) where
  live := hk.live _ h.first
  isolated := fun _ => h.alone hk
  slack := by
    intro S hs
    rcases h.reduce hk hs with h1|h1
    · subst S; exact hk.tight h.first h.heavy h.bad
    subst S; exact hk.tight h.second h.heavy' h.bad
  threshold := by rw [hθ]; exact h.mass hk
  far := fun _ => h.far hk

lemma Marked.dominates (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hj : H.live t j) (ho : H.outside t (k U) j) :
    5/4 * H.x.p j r ≤ H.x.p (k U) r := by
  have ha : H.arm t j (H.block t (H.G.first j)) := ⟨false,rfl⟩
  have hg := hk.low h.first (hj.mem ha) (h.high hk) (fun he => ho _ he ha)
  have hb := h.bad
  unfold due at hb
  linarith only [hg,hj.q ha r,h.heavy,hb,hk.one h.first r,hk.sumLoose r,hk.tickets r]

/-- Row-wise min-cut requirement of the exterior lemma. This form
allows plugging in any light-part cover, including nonseparating
active parts. -/
def LightCover (H : Run V E D R) (t : ℕ) (k : Finset V → D) (r : R) (R' : Finset V) :=
  H.root r ∉ R' ∧ ∀ v, H.root r ∉ H.block t v → H.active t (H.block t v) →
    (H.block t v ∈ H.parts t → H.x.p (k (H.block t v)) r ≤ H.width t k r) → v ∈ R'

lemma high_cover (hu : U ∈ H.parts t) (hhigh : H.width t k r < H.x.p (k U) r)
    (hk : H.Primary t k) {X : Finset V} (he : H.Eligible r t (k U) X)
    (hr : H.root r ∈ X) {R' : Finset V} (hc : H.LightCover t k r R') (v : V)
    (hv : v ∉ X) (hp : H.Protected r v) : v ∈ R' := by
  obtain ⟨ha,hf⟩ := ((hp t _ X he).resolve_left (fun h => hv (h.mpr hr))).2
  have hrv : H.root r ∉ H.block t v := fun h =>
    hv ((H.part_block _ _).grow he.arm.part le_rfl h hr (H.self _ _))
  apply hc.2 v hrv ha
  intro hw
  by_contra! h
  have heq := common_primary hu hw hhigh h
  exact hf _ he.good (by rw [heq]; exact hk.arm _ hw)

omit [Fintype D] [LinearOrder D] in
lemma shore_tip (hi : H.live t i) (ha : H.arm t i S) (r) :
    ∃ b, H.tip i b ∈ H.shore r S := by
  by_cases hr : H.root r ∈ S
  · have hs := hi.split ha
    by_cases h : H.G.first i ∈ S
    · exact ⟨true,by
        rw [shore,ite_eq_left hr]
        exact mem_compl.mpr (fun hm => hs (iff_of_true h hm))⟩
    exact ⟨false,by rw [shore,ite_eq_left hr]; exact mem_compl.mpr h⟩
  rw [shore,ite_eq_right hr]
  exact ha.block_tip

variable {z : E ⊕ E → ℝ} {Y : Finset V}

lemma Marked.price_arm (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hθ : ∀ i, H.owner i = Network.theta H.x i) (hz : H.Row r z)
    (hc : H.LightCover t k r Y) (ha : H.arm t (k U) S) :
    boundary H.tail H.head z S ≤
      5 * (H.q r S - H.x.p (k U) r) +
      (if H.root r ∈ S then outgoing H.tail H.head (H.arc r) Y else 0) := by
  have hg := h.good hk hθ
  have hq := hg.live.q ha r
  by_cases hsm : H.q r S < 5/4 * H.x.p (k U) r
  · have he : H.Eligible r t (k U) S :=
      ⟨hg,ha,(H.width_nonneg _ _ _).trans_lt (h.high hk),fun _ => h.dominates hk,hsm⟩
    obtain ⟨p,hp,hprot,_⟩ := hz.data
    have hr : H.relevant r (H.shore r S) := ⟨t,_,S,he,rfl⟩
    have hn : H.root r ∉ H.shore r S := by unfold shore; split <;> simp_all only [mem_compl,not_true_eq_false,not_false_eq_true]
    obtain ⟨b,hb⟩ := shore_tip hg.live ha r
    have hdir := directed r hn hb
    by_cases hroot : H.root r ∈ S
    · have hcover (v) (hv : v ∈ H.shore r S) (hv' : 0 < p v) : v ∈ Y := by
        rw [shore,ite_eq_left hroot,mem_compl] at hv
        exact high_cover h.first (h.high hk) hk he hroot hc v hv (hprot _ hv')
      have hdir' := directed r (S:=H.shore r S ∪ Y) (by simp [hn,hc.1]) (mem_union_left Y hb)
      have hbound := hp.light_price (H.arc_nonneg r) hr hn hcover hdir hdir'
      rw [shore,ite_eq_left hroot,boundary_compl,boundary_compl,boundary_eq_q] at hbound
      rw [ite_eq_left hroot]
      linarith
    · have hcover (v) (hv : v ∈ H.shore r S) (hv' : 0 < p v) : v ∈ (∅ : Finset V) := by
        rw [shore,ite_eq_right hroot] at hv
        exact (hroot (((hprot v hv' t _ S he).resolve_right (fun h => hroot h.1)).mp hv)).elim
      have hbound := hp.light_price (H.arc_nonneg r) hr hn hcover hdir (by simpa using hdir)
      rw [shore,ite_eq_right hroot,boundary_eq_q] at hbound
      have h0 : outgoing H.tail H.head (H.arc r) ∅ = 0 := by simp [outgoing,leaves]
      rw [ite_eq_right hroot]
      linarith
  · have hl := boundary_mono hz.le H.tail H.head S
    rw [boundary_eq_q] at hl
    split <;> linarith [outgoing_nonneg (H.arc_nonneg r) H.tail H.head Y]

lemma Marked.price (h : H.Marked t k r U W m) (hk : H.Primary t k)
    (hθ : ∀ i, H.owner i = Network.theta H.x i) (hz : H.Row r z)
    (hc : H.LightCover t k r Y) :
    boundary H.tail H.head z U + boundary H.tail H.head z W ≤
      H.due t k r + outgoing H.tail H.head (H.arc r) Y := by
  have hu := h.price_arm hk hθ hz hc (hk.arm _ h.first)
  have hw := h.price_arm hk hθ hz hc (S:=W) (by rw [h.same hk]; exact hk.arm _ h.second)
  have hh : H.loose k r U + H.loose k r W ≤ H.sumLoose t k r :=
    pair_le (f:=H.loose k r) (fun _ hw => hk.loose hw r) h.first h.second h.ne
  have hn : H.root r ∈ U → H.root r ∈ W → False := fun h1 h2 =>
    h.ne (((hk.arm _ h.first).part.mem _ |>.mp h1).symm.trans
      ((hk.arm _ h.second).part.mem _ |>.mp h2))
  unfold loose at hh
  rw [← h.same hk] at hh
  unfold due
  split_ifs at hu hw <;> first | exact False.elim (hn (by assumption) (by assumption)) |
    linarith [H.width_nonneg t k r,hk.tickets r,outgoing_nonneg (H.arc_nonneg r) H.tail H.head Y]

omit [Fintype D] in
lemma marked_sum (hz : H.Row r z) (hu : U ∈ H.parts t) (hw : W ∈ H.parts t) (hne : U ≠ W)
    (h1 : m ≤ H.q r U) (h2 : m ≤ H.q r W) :
    ∑ S ∈ H.parts t, boundary H.tail H.head z S ≤
    (∑ S ∈ H.parts t, H.q r S) - 2*m +
      (boundary H.tail H.head z U + boundary H.tail H.head z W) := by
  have hb (S) : 0 ≤ H.q r S - boundary H.tail H.head z S := by
    rw [← boundary_eq_q]
    exact sub_nonneg.mpr (boundary_mono hz.le _ _ _)
  have he := pair_le (f:=fun S => H.q r S - boundary H.tail H.head z S)
    (fun S _ => hb S) hu hw hne
  rw [sum_sub_distrib] at he
  linarith

theorem row_price (hk : H.Primary t k) (hθ : ∀ i, H.owner i = Network.theta H.x i)
    (hz : H.Row r z) (hc : H.LightCover t k r Y) :
    ∑ S ∈ H.parts t, boundary H.tail H.head z S ≤
      (∑ S ∈ H.parts t, H.q r S) - 2*peak (Network.share H.x r) (H.G.separated (H.edges t)) +
        (H.due t k r + outgoing H.tail H.head (H.arc r) Y) := by
  let m := peak (Network.share H.x r) (H.G.separated (H.edges t))
  by_cases hb : H.due t k r < 2 * m
  · rcases peak_mem (Network.share H.x r) (H.G.separated (H.edges t)) with h0|⟨d,hd,he⟩
    · change m = 0 at h0
      linarith only [hk.due_nonneg r,hb,h0]
    have hl : H.live t d := (mem_filter.mp hd).2
    have hu : H.arm t d (H.block t (H.G.first d)) := ⟨false,rfl⟩
    have hw : H.arm t d (H.block t (H.G.second d)) := ⟨true,rfl⟩
    have h : H.Marked t k r (H.block t (H.G.first d)) (H.block t (H.G.second d)) m :=
      ⟨hl.mem hu,hl.mem hw,hl,he.ge.trans (hl.q hu r),he.ge.trans (hl.q hw r),hb⟩
    exact (marked_sum hz h.first h.second h.ne h.heavy h.heavy').trans
      (add_le_add le_rfl (h.price hk hθ hz hc))
  · have hs : ∑ S ∈ H.parts t, boundary H.tail H.head z S ≤ ∑ S ∈ H.parts t, H.q r S := by
      apply sum_le_sum
      intro S _
      rw [← boundary_eq_q]
      exact boundary_mono hz.le _ _ _
    unfold m at hb
    linarith only [hs,hb,outgoing_nonneg (H.arc_nonneg r) H.tail H.head Y]

end ForestBCR.Pruning.Run
