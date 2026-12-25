import ForestBCR.WidthPorts
import ForestBCR.Window

/-!
# Averaging over usable ports without random offsets

Order usable locations by inclusion of the shore away from the root.
For any tail in that shore its root potential pays for every location
with a larger shore. The quadratic window estimate then telescopes in
this order. The direct contact at the root pays for any missing length.
-/

noncomputable section
namespace ForestBCR
open Network Finset
open scoped Classical
variable {V E D R I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Pruning.Run V E D R} {r : R} {i : D}
    {u : ℝ} {v : D × Bool} {P : Finset E}
    {k : Finset E → Finset V → D} {L : List (Phase V E)} {c x : E → ℝ}
    {m C l : ℝ}

namespace Window

omit [Fintype V] in
/-- Starting at the direct contact, add the remaining usable length,
one location at a time. At each step select a minimal shore. -/
theorem nested (S : Finset I) (away : I → Finset V) (w d : I → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, away i ⊆ away j ∨ away j ⊆ away i)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (k y : ℝ)
    (h : ∀ i ∈ S, (y + ∑ j ∈ S with away i ⊆ away j, w j) * m ≤ C + l*d i) :
    area m C k (y + ∑ i ∈ S, w i) - area m C k y ≤ l * ∑ i ∈ S, w i * d i := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h₀|h₀
    · simp [h₀]
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun i => (away i).card) h₀
    have hs (j) (hj : j ∈ S) : away i ⊆ away j := by
      rcases hn i hi j hj with h|h
      · exact h
      · exact (eq_of_subset_of_card_le h (hmin j hj)).ge
    have he := h i hi
    rw [filter_true_of_mem hs] at he
    have sub := erase_subset i S
    have he' (j) (hj : j ∈ S.erase i) :
        (y + ∑ n ∈ S.erase i with away j ⊆ away n, w n) * m ≤ C + l*d j := by
      apply le_trans _ (h j (sub hj))
      exact mul_le_mul_of_nonneg_right (add_le_add_right
        (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub)
          (fun n hn _ => hw n (mem_filter.mp hn).1)) _) hm
    have hh := ih _ (erase_ssubset hi) (fun j hj n hn' => hn j (sub hj) n (sub hn'))
      (fun j hj => hd j (sub hj)) (fun j hj => hw j (sub hj)) he'
    rw [← add_sum_erase _ w hi] at he ⊢
    rw [← add_sum_erase S (fun i => w i * d i) hi]
    have hstep := step (k:=k) (y:=y + ∑ i ∈ S.erase i, w i)
      hm (by linarith only [hw i hi]) (mul_nonneg hl (hd i hi)) he
      (d:=w i) (by linarith) (hw i hi)
    linarith only [hh,hstep]

omit [Fintype V] in
theorem nested_bound (S : Finset I) (away : I → Finset V) (w d : I → ℝ)
    (hn : ∀ i ∈ S, ∀ j ∈ S, away i ⊆ away j ∨ away j ⊆ away i)
    (hd : ∀ i ∈ S, 0 ≤ d i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hl : 0 < l) (hm : 0 ≤ m)
    (hdirect : (l - ∑ i ∈ S, w i) * m ≤ C)
    (h : ∀ i ∈ S, ((l - ∑ i ∈ S, w i) + ∑ j ∈ S with away i ⊆ away j, w j) * m ≤
      C + l*d i) :
    (1 - Params.h/2)*l*m ≤ C + (∑ i ∈ S, w i * d i) / Params.h := by
  let k := (1-Params.h)*l
  let y := l - ∑ i ∈ S, w i
  have hh := nested S away w d hn hd hw hl.le hm k y h
  have he : y + ∑ i ∈ S, w i = l := by simp [y]
  rw [he] at hh
  have hy : area m C k y ≤ 0 := by
    dsimp only [area]
    rcases le_total y k with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (by
      change y*m ≤ C at hdirect
      linarith only [hdirect,mul_le_mul_of_nonneg_left h' hm])
  have he' : k ≤ l := by unfold k Params.h; linarith only [hl]
  rw [area,max_eq_left (sub_nonneg.mpr he')] at hh
  apply le_of_mul_le_mul_left _ hl
  unfold k Params.h at *
  linarith only [hh,hy]
end Window

namespace Pruning.Run
variable {U W : Finset V} {s t : ℕ}

def away (z : V) (U : Finset V) := if z ∈ U then Uᶜ else U

lemma away_mem {z w : V} : w ∈ away z U ↔ splits U w z := by
  by_cases h : z ∈ U <;> simp [away,splits,h]

lemma away_avoids (U : Finset V) (z : V) : z ∉ away z U := by simp [away_mem,splits]

omit [Fintype D] [LinearOrder D] in
lemma away_mono (hs : H.part s U) (ht : H.part t W)
    {z w : V} (hu : w ∈ away z U) (hw : w ∈ away z W) (h : s ≤ t) :
    away z U ⊆ away z W ∨ away z W ⊆ away z U := by
  by_cases hz : z ∈ U <;> by_cases hwz : z ∈ W <;>
    simp only [away,hz,hwz,ite_true,ite_false,mem_compl] at hu hw ⊢
  · exact Or.inr fun v hv => mem_compl.mpr (fun hm => mem_compl.mp hv (hs.grow ht h hz hwz hm))
  · exact Or.inr fun v hv => mem_compl.mpr (fun hm => hwz (hs.grow ht h hm hv hz))
  · exact Or.inl fun v hv => mem_compl.mpr (fun hm => hw (hs.grow ht h hv hm hu))
  · exact Or.inl (hs.grow ht h hu hw)

def locations (H : Run V E D R) (k : Finset E → Finset V → D)
    (r : R) (i : D) (v : D × Bool) :=
  univ.filter (fun y : Finset E × Finset V => ∃ t, H.edges t = y.1 ∧ y.2 ∈ H.parts t ∧
    k y.1 y.2 = i ∧ H.loc v ∈ away (H.root r) y.2)


variable {y b : Finset E × Finset V}

omit [Fintype D] [LinearOrder D] in
lemma at_location (h : y ∈ H.locations k r i v) :
    ∃ t, H.edges t = y.1 ∧ y.2 ∈ H.parts t ∧
    k y.1 y.2 = i ∧ H.loc v ∈ away (H.root r) y.2 := (mem_filter.mp h).2

omit [Fintype D] [LinearOrder D] in
lemma nested_locations (h : y ∈ H.locations k r i v) (hb : b ∈ H.locations k r i v) :
    away (H.root r) y.2 ⊆ away (H.root r) b.2 ∨
    away (H.root r) b.2 ⊆ away (H.root r) y.2 := by
  obtain ⟨s,_,hs,_,h₁⟩ := at_location h
  obtain ⟨t,_,ht,_,h₂⟩ := at_location hb
  have hs' : H.part s y.2 := (mem_filter.mp hs).1
  have ht' : H.part t b.2 := (mem_filter.mp ht).1
  rcases le_total s t with h|h
  · exact away_mono hs' ht' h₁ h₂ h
  · exact (away_mono ht' hs' h₂ h₁ h).symm

omit [Fintype D] [LinearOrder D] in
lemma location_sum (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (r : R) (i : D) (v : D × Bool)
    (f : Finset E → Finset V → ℝ) :
    (∑ y ∈ H.locations k r i v, observed L y.1 * f y.1 y.2) =
      integrate L (fun A => ∑ U, if (A,U) ∈ H.locations k r i v then f A U else 0) := by
  have hh : H.locations k r i v = univ.filter (· ∈ H.locations k r i v) := by ext; simp
  rw [← weight_times]
  conv_lhs => rw [hh,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun P _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun U _ => by simp [mul_ite]

lemma location_iff (hs : H.Sync L) {p : Phase V E} (hp : p ∈ L) :
    (p.prior,U) ∈ H.locations k r i v ↔ U ∈ H.G.act p.prior ∧ k p.prior U = i ∧
      H.loc v ∈ away (H.root r) U := by
  constructor
  · intro h
    obtain ⟨t,he,ht,h₁,h₂⟩ := at_location h
    refine ⟨?_,h₁,h₂⟩
    change H.edges t = p.prior at he
    rw [← he]; exact ht
  · rintro ⟨ht,h₁,h₂⟩
    obtain ⟨t,he⟩ := hs.covers p hp
    exact mem_filter.mpr ⟨mem_univ _,t,he,by unfold parts; rw [he]; exact ht,h₁,h₂⟩

lemma location_measure (hs : H.Sync L) (k r i v) :
    (∑ y ∈ H.locations k r i v, observed L y.1) = H.usableTotal k L r i v := by
  have hh := H.location_sum k L r i v (fun _ _ => 1)
  simp only [mul_one] at hh
  rw [hh]
  apply integrate_on
  intro p hp
  refine Eq.trans (sum_subset (subset_univ (H.G.act p.prior)) ?_).symm ?_
  · intro U _ hn
    simp [location_iff hs hp,hn]
  refine sum_congr rfl fun U hU => ?_
  by_cases h : k p.prior U = i <;>
    simp [location_iff hs hp,hU,h,usable,side,away_mem]

lemma location_tail (hist : H.G.History x P c L) (hs : H.Sync L)
    {z : V} (hz : z ∈ away (H.root r) y.2) (k i v) :
    (∑ b ∈ H.locations k r i v with away (H.root r) y.2 ⊆ away (H.root r) b.2,
        observed L b.1) ≤ H.G.phi L (H.root r) z := by
  let f (_ : Finset E) (U : Finset V) : ℝ :=
    if away (H.root r) y.2 ⊆ away (H.root r) U then 1 else 0
  have he := H.location_sum k L r i v f
  simp only [f,mul_ite,mul_one,mul_zero] at he
  rw [← sum_filter] at he
  rw [he]
  apply hist.on_phases
  intro p hp
  unfold cutDist
  refine le_trans (le_of_eq (sum_subset (subset_univ (H.G.act p.prior)) ?_).symm) ?_
  · intro U _ hU; simp [location_iff hs hp,hU]
  refine sum_le_sum fun U hU => ?_
  by_cases h : away (H.root r) y.2 ⊆ away (H.root r) U
  · have hh := away_mem.mp (h hz)
    simp [h,side,hh]; split <;> simp
  simp [h,side]; split <;> simp

omit [Fintype D] [LinearOrder D] in
lemma observed_nn (hist : H.G.History x P c L) (S) : 0 ≤ observed L S := by
  have hz : integrate L (fun _ => 0) = 0 := by simp [integrate]
  rw [← hz]
  apply hist.on_phases
  intro T _; split <;> simp

/-- A port must supply the comparison for each lower bound f valid on
the chosen shore. Smaller values than the tail's actual φ are allowed. -/
theorem location_window (hist : H.G.History x P c L) (hs : H.Sync L)
    (d : Finset E → Finset V → ℝ)
    (hd : ∀ y ∈ H.locations k r i v, 0 ≤ d y.1 y.2)
    (hl : 0 < l) (hm : 0 ≤ m)
    (hdirect : (l - H.usableTotal k L r i v) * m ≤ C)
    (h : ∀ y ∈ H.locations k r i v, ∀ f, f ≤ H.usableTotal k L r i v →
      (∀ z ∈ away (H.root r) y.2, f ≤ H.G.phi L (H.root r) z) →
      (l - H.usableTotal k L r i v + f) * m ≤ C + l*d y.1 y.2) :
    (1 - Params.h/2)*l*m ≤ C +
      (∑ y ∈ H.locations k r i v, observed L y.1 * d y.1 y.2) / Params.h := by
  rw [← location_measure hs] at hdirect
  apply Window.nested_bound (H.locations k r i v) (fun y => away (H.root r) y.2)
    (fun y => observed L y.1) (fun y => d y.1 y.2)
    (fun _ h _ h' => nested_locations h h') hd (fun _ _ => observed_nn hist _) hl hm hdirect
  intro y hy
  rw [location_measure hs]
  apply h y hy
  · rw [← location_measure hs]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => observed_nn hist _
  · exact fun z hz => location_tail hist hs hz k i v

end Pruning.Run
end ForestBCR
end
