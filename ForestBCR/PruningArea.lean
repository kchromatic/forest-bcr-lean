import ForestBCR.PruningCenter
import ForestBCR.RootPorts

/-!
Two-sided telescoping over a merger history. Each label can use a
single strongest comparison in its row. The two potentials telescope
in opposite directions at the junction of ascent and descent.
-/
noncomputable section
namespace ForestBCR.ExtArea
open Finset Network Window
open Params (A hG)
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    {G : Network V E D} {L : List (Phase V E)} {P : Finset E}
    {c x : E → ℝ} {r v : V} {l d m C : ℝ}

def score (l z : ℝ) := min ((2*A-3)*l) (2*A*l - 3*z)
def wall (l : ℝ) := (2*A-3-3*hG)*l
def energy (l m C z : ℝ) := area m C (wall l) (score l z)

lemma gain_step {z y b : ℝ} (hm : 0 ≤ m) (hl : 0 ≤ l)
    (hy : y ≤ z) (hb : 0 ≤ b) (hd : l < z → score l y * m ≤ C + l*b) :
    energy l m C y - energy l m C z ≤ (z-y) * (3*l*b) := by
  by_cases hn : l < z
  · have h₁ : score l z ≤ score l y := by unfold score; gcongr
    have h₂ : score l y - score l z ≤ 3*(z-y) := by
      unfold score
      rw [min_eq_right (show 2*A*l - 3*z ≤ (2*A-3)*l by linarith)]
      exact sub_le_iff_le_add.mpr ((min_le_right ..).trans (by linarith))
    have hh := step hm h₁ (mul_nonneg hl hb) (hd hn) h₂ (by linarith)
      (k:=wall l)
    unfold energy
    linarith only [hh]
  · have he (u) (hu : u ≤ z) : score l u = (2*A-3)*l :=
      min_eq_left (by linarith)
    unfold energy
    rw [he y hy,he z le_rfl,sub_self]
    exact mul_nonneg (sub_nonneg.mpr hy) (mul_nonneg (mul_nonneg (by norm_num) hl) hb)

omit [Fintype D] in
lemma equal_phi (hist : G.History x P c L) {u v} (he : G.part P u = G.part P v) (r) :
    G.phi L r u = G.phi L r v := by
  apply integrate_on
  intro p hp
  have hh : G.part p.prior u = G.part p.prior v :=
    Pruning.Run.part_lift (hist.prefix hp) he
  apply sum_congr rfl
  intro U hu
  simp only [side,splits,mem_part_iff_eq (mem_filter.mp hu).1,hh]

def rate (G : Network V E D) (P : Finset E) (r v : V) : ℝ :=
  if G.part P v ≠ G.part P r ∧ G.part P v ∈ G.act P then 1 else 0

def fee (G : Network V E D) (r v : V) (f : Finset E → Finset V → ℝ) (P : Finset E) :=
  rate G P r v * f P (G.part P v) + rate G P v r * f P (G.part P r)

omit [Fintype D] [Fintype E] in
theorem splitD (G : Network V E D) (P : Finset E) (r v : V) :
    G.cutDist P r v = rate G P v r + rate G P r v := by
  by_cases h : G.part P r = G.part P v
  · simp [cutDist_zero G P r v h,rate,h]
  rw [cutDist_eq _ _ _ _ h]
  simp [rate,h,Ne.symm h]

omit [Fintype D] [Fintype E] in
lemma rate_nn (G : Network V E D) (P : Finset E) (r v : V) : 0 ≤ rate G P r v := by
  unfold rate; split <;> simp

omit [Fintype D] in
lemma scalar_nn (hist : G.History x P c L) (f : Finset E → ℝ) (hf : ∀ P, 0 ≤ f P) :
    0 ≤ integrate L f := by
  induction hist with
  | done => simp [integrate]
  | next ht _ _ _ ih => exact add_nonneg (mul_nonneg ht (hf _)) ih

variable [LinearOrder D]
lemma meet_nn (hist : G.History x P c L) (i) : 0 ≤ G.meetTime L i := by
  induction hist with
  | done => simp [meetTime,integrate]
  | next ht _ _ _ ih => exact add_nonneg (mul_nonneg ht (by dsimp only [delay];split <;> simp)) ih

set_option maxHeartbeats 600000 in
theorem both (hist : G.History x P c L)
    {f : Finset E → Finset V → ℝ} {sources : Finset E → Prop} [DecidablePred sources]
    {Φ : V → ℝ} {height : D → ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (a b : ℝ) (hab : a+b+G.phi L r v = d)
    (hφ : ∀ p ∈ L, ∀ u ∉ G.part p.prior r, a + G.phi L r u ≤ Φ u)
    (hdec : ∀ p ∈ L, ∀ q ∈ L, q.prior ⊆ p.prior → sources p.prior → sources q.prior)
    (hs : ∀ p ∈ L, sources p.prior →
      b + integrate L (fun P => if sources P then 1 else 0) ≤ l)
    (hh : ∀ p ∈ L, ∀ i ∈ G.separated p.prior,
      a + G.meetTime L i ≤ height i ∧ b + G.meetTime L i ≤ height i)
    (hf : ∀ p ∈ L, ∀ U ∈ G.act p.prior, 0 ≤ f p.prior U)
    (hb : ∀ p ∈ L, ∀ U ∈ G.act p.prior, splits U v r → ∀ z,
      (∀ u, splits U u r → d - z ≤ Φ u) →
      (r ∈ U → ∀ i ∈ G.separated p.prior, d - z ≤ height i) →
      (r ∉ U → ¬ sources p.prior ∧ ∀ i ∈ G.separated p.prior, l ≤ height i) →
      score l z * m ≤ C + l * f p.prior U) :
    energy l m C b - energy l m C (d-a) ≤ 3*l * integrate L (fee G r v f) := by
  induction hist generalizing a b with
  | done =>
    simp [phi,integrate] at hab
    rw [← hab,add_sub_cancel_left,sub_self]
    simp [integrate]
  | @next P c t e L ht hp₁ hp₂ tail ih =>
    let p : Phase V E := ⟨P,G.growing x P,t,e⟩
    have hp : p ∈ p :: L := List.mem_cons_self ..
    let a' := a + t * rate G P v r
    let b' := b + t * rate G P r v
    have hu (u) (h : u ∉ G.part P r) : a' + G.phi L r u ≤ Φ u := by
      have hh := hφ p hp u h
      change a + (t * G.cutDist P r u + G.phi L r u) ≤ _ at hh
      have hz : G.part P r ≠ G.part P u := fun h' => h (h'.symm ▸ G.self_part _ _)
      have hd : rate G P v r ≤ G.cutDist P r u := by
        rw [cutDist_eq _ _ _ _ hz]
        unfold rate;split
        next h' => rw [ite_eq_left h'.2];split <;> norm_num
        split <;> split <;> norm_num
      unfold a'
      linarith only [hh,mul_le_mul_of_nonneg_left hd ht]
    have he : a' + b' + G.phi L r v = d := by
      change a+b+(t*G.cutDist P r v+G.phi L r v) = d at hab
      rw [splitD] at hab
      unfold a' b'
      linarith only [hab]
    have hmem (u : Phase V E) (h : u ∈ L) := List.mem_cons_of_mem p h
    have hrate (u w) : rate G P u w ≤ 1 := by unfold rate;split <;> simp
    have hinc (y) (hy : y ≤ 1) : a + t*y ≤ a+t ∧ b + t*y ≤ b+t := by
      constructor <;> linarith only [mul_le_mul_of_nonneg_left hy ht]
    have hm' (u : Phase V E) (h : u ∈ p :: L) (i) (hi : i ∈ G.separated u.prior) :
        a+t+G.meetTime L i ≤ height i ∧ b+t+G.meetTime L i ≤ height i := by
      have hy : i ∈ G.separated P := mem_filter.mpr ⟨mem_univ _, fun he =>
        (mem_filter.mp hi).2 (Pruning.Run.part_lift
          ((show G.History x P c (p :: L) from .next ht hp₁ hp₂ tail).prefix h) he)⟩
      have ha := hh u h i hi
      change a+(t*G.delay P i+G.meetTime L i) ≤ _ ∧ b+(t*G.delay P i+G.meetTime L i) ≤ _ at ha
      rw [delay,ite_eq_left hy,mul_one] at ha
      simpa only [add_assoc] using ha
    have ih' := ih a' b' he (fun u h y hy =>
        hu y (fun h' => hy (part_grow ((subset_insert e P).trans (tail.prefix h)) _ h')))
      (fun u h v hv => hdec u (hmem u h) v (hmem v hv))
      (fun u h h' => by
        have hx := hs u (hmem u h) h'
        change b + (t*(if sources P then 1 else 0) + integrate L (fun P => if sources P then 1 else 0)) ≤ _ at hx
        have he : sources P := by
          exact hdec u (hmem u h) p hp ((subset_insert e P).trans (tail.prefix h)) h'
        rw [ite_eq_left he,mul_one] at hx
        unfold b'
        linarith only [hx,(hinc _ (hrate r v)).2])
      (fun u h i hi => by
        obtain ⟨h₁,h₂⟩ := hm' u (hmem u h) i hi
        unfold a' b';constructor
        · linarith only [h₁,(hinc _ (hrate v r)).1]
        · linarith only [h₂,(hinc _ (hrate r v)).2])
      (fun u h => hf u (hmem u h)) (fun u h => hb u (hmem u h))
    have hh' (i) (hi : i ∈ G.separated P) : a+t ≤ height i ∧ b+t ≤ height i := by
      obtain ⟨h₁,h₂⟩ := hm' p hp i hi
      have h₀ := meet_nn tail i
      constructor <;> linarith only [h₁,h₂,h₀]
    have asc : energy l m C b - energy l m C b' ≤
        3*l * (t * (rate G P r v * f P (G.part P v))) := by
      by_cases h : G.part P v ≠ G.part P r ∧ G.part P v ∈ G.act P
      · have hb' : b' = b+t := by simp [b',rate,h]
        have hr : r ∉ G.part P v := fun h' => h.1 (part_eq h').symm
        have hvr : v ∉ G.part P r := fun h' => h.1 (part_eq h')
        have hsp : splits (G.part P v) v r := fun h' => hr (h'.mp (G.self_part _ _))
        rw [hb',rate,ite_eq_left h]
        have hz : l < b+t → score l b * m ≤ C + l*f P (G.part P v) := by
          intro hlt
          apply hb p hp _ h.2 hsp b _ (fun h => (hr h).elim)
          · refine fun _ => ⟨?_,fun i hi => hlt.le.trans (hh' _ hi).2⟩
            intro h'
            have hx := hs p hp h'
            change b+(t*(if sources P then 1 else 0)+integrate L (fun P => if sources P then 1 else 0)) ≤ _ at hx
            rw [ite_eq_left h',mul_one] at hx
            have hz : 0 ≤ integrate L (fun P => if sources P then 1 else 0) :=
              scalar_nn tail _ (by intro Q;split <;> simp)
            linarith only [hx,hz,hlt]
          · intro u hs'
            have hm : u ∈ G.part P v := by
              by_contra hn
              exact hs' (iff_of_false hn hr)
            have hne : u ∉ G.part P r := fun h' => h.1 ((part_eq hm).symm.trans (part_eq h'))
            have hh := hφ p hp u hne
            have heq := equal_phi (show G.History x P c (p :: L) from .next ht hp₁ hp₂ tail)
              (part_eq hm) r
            rw [heq] at hh
            linarith only [hab,hh]
        have hn := gain_step hm hl (by linarith : b ≤ b+t) (hf p hp _ h.2) hz
        change energy l m C b - _ ≤ _ at hn
        dsimp only [p] at hn
        linarith only [hn]
      · simp [b',rate,h]
    have desc : energy l m C (d-a') - energy l m C (d-a) ≤
        3*l * (t * (rate G P v r * f P (G.part P r))) := by
      by_cases h : G.part P r ≠ G.part P v ∧ G.part P r ∈ G.act P
      · have ha' : a' = a+t := by simp [a',rate,h]
        have hr := G.self_part P r
        have hv : v ∉ G.part P r := fun h' => h.1 (part_eq h').symm
        have hsp : splits (G.part P r) v r := fun h' => hv (h'.mpr hr)
        rw [rate,ite_eq_left h]
        have hz : l < d-a → score l (d-a') * m ≤ C + l*f P (G.part P r) := by
          intro _
          refine hb p hp _ h.2 hsp _ ?_ ?_ (fun h => (h hr).elim)
          · intro u hs'
            have hne : u ∉ G.part P r := fun h' => hs' (iff_of_true h' hr)
            linarith only [hu u hne,phi_nn tail r u]
          · intro _ i hi
            linarith only [ha',(hh' _ hi).1]
        have hn := gain_step hm hl (by linarith : d-a' ≤ d-a) (hf p hp _ h.2) hz
        dsimp only [p] at hn
        rw [ha'] at hn ⊢
        linarith only [hn]
      · simp [a',rate,h]
    change _ ≤ 3*l * (t * fee G r v f P + integrate L (fee G r v f))
    unfold fee at *
    linarith only [ih',asc,desc]
lemma finish {f : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hc : 0 ≤ C) (hf : 0 ≤ f)
    (hd : score l d * m ≤ C) (he : energy l m C 0 - energy l m C d ≤ 3*l*f) :
    (2*A-3-3*hG/2)*l*m ≤ C + f/hG := by
  have hn : energy l m C d ≤ 0 := by
    rcases le_total (score l d) (wall l) with h|h
    · simp [energy,area,max_eq_right (sub_nonpos.mpr h)]
    unfold energy area
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_right ..)
      (by linarith only [hd,mul_le_mul_of_nonneg_right h hm])
  rcases hl.eq_or_lt with h|h
  · rw [← h,mul_zero,zero_mul]
    exact add_nonneg hc (div_nonneg hf (by norm_num [hG]))
  have hz : score l 0 = (2*A-3)*l := min_eq_left (by linarith)
  have he' : energy l m C 0 ≤ 3*l*f := by linarith only [he,hn]
  rw [energy,area,hz,max_eq_left (by unfold wall hG; linarith)] at he'
  apply le_of_mul_le_mul_left _ h
  norm_num [wall,hG] at he' ⊢
  linarith only [he']

omit [Fintype E] [Fintype D] [LinearOrder D] in
lemma fee_eq (f : Finset E → Finset V → ℝ) (P : Finset E) (r v) :
    fee G r v f P = ∑ U ∈ G.act P, if splits U v r then f P U else 0 := by
  have hh (u w) : rate G P w u * f P (G.part P u) =
      ∑ U ∈ G.act P, if G.part P u = U ∧ G.part P w ≠ U then f P U else 0 := by
    by_cases h : G.part P u ∈ G.act P
    · rw [sum_eq_single_of_mem (G.part P u) h
        (fun U _ hn => ite_eq_right (fun he => hn he.1.symm))]
      by_cases he : G.part P u = G.part P w <;> simp [rate,h,he,Ne.symm]
    · simp only [rate,h,and_false,ite_false,zero_mul]
      symm
      apply sum_eq_zero
      intro U hu
      split
      · next he => exact (h (he.1.symm ▸ hu)).elim
      · rfl
  rw [fee,hh,hh,← sum_add_distrib]
  refine sum_congr rfl fun U hu => ?_
  simp only [splits,mem_part_iff_eq (mem_filter.mp hu).1]
  split_ifs <;> simp_all; tauto

end ForestBCR.ExtArea
