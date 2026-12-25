import ForestBCR.Records
import ForestBCR.Regions

/-!
# The rooted tree metric of the separating prices

The length shared by two routes is the weight of the cuts separating
both starting points from the root. Laminarity gives the branch inequality
directly, including simultaneous events and zero lengths.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {P Q : Finset E}
    {L : List (Phase V E)} {c x : E → ℝ} {U W : Finset V} {i j v r : V}

def both (U : Finset V) (r i j : V) : ℝ :=
  if splits U i r ∧ splits U j r then 1 else 0

def stem (G : Network V E D) (L : List (Phase V E)) (r i j : V) :=
  integrate L (fun S => ∑ U ∈ G.act S, both U r i j)

theorem stem_comm (G : Network V E D) (L : List (Phase V E)) (r i j : V) :
    G.stem L r i j = G.stem L r j i := by
  simp only [stem,both,and_comm]

theorem stem_self (G : Network V E D) (L : List (Phase V E)) (r i : V) :
    G.stem L r i i = G.phi L r i := by
  simp only [stem,both,and_self,phi,cutDist,side]

theorem sep_identity (G : Network V E D) (L : List (Phase V E)) (r i j : V) :
    G.phi L i j = G.phi L r i + G.phi L r j - 2*G.stem L r i j := by
  have he (P : Finset E) : G.cutDist P i j = G.cutDist P r i + G.cutDist P r j -
      2 * ∑ U ∈ G.act P, both U r i j := by
    unfold cutDist
    rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro W _
    by_cases hr : r ∈ W <;> by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;>
      norm_num [both,side,splits,hr,hi,hj]
  induction L with
  | nil => simp [phi,stem,integrate]
  | cons a L ih =>
    simp only [phi,stem,integrate,List.map_cons,List.sum_cons] at ih ⊢
    rw [he a.prior]
    linarith

theorem nested (h : P ⊆ Q) (hu : U ∈ G.parts P) (hw : W ∈ G.parts Q)
    {a b : V} (ha : a ∈ U) (hb : b ∈ U) : a ∈ W ↔ b ∈ W := by
  have he := ((mem_part_iff_eq hu _).mp ha).trans ((mem_part_iff_eq hu _).mp hb).symm
  have hh : a ∈ G.part Q b := part_grow h b ((mem_part_iff_eq (G.mem_parts P b) _).mpr he)
  rw [mem_part_iff_eq hw,mem_part_iff_eq hw,part_eq hh]

theorem incompatible (h : P ⊆ Q) (hu : U ∈ G.parts P) (hw : W ∈ G.parts Q)
    (hi : splits U i r) (hj : splits U j r) (hv : ¬splits U v r)
    (hj' : splits W j r) (hv' : splits W v r) (hi' : ¬splits W i r) : False := by
  unfold splits at *
  by_cases hr : r ∈ U
  · have hh := nested h hu hw ((not_not.mp hv).mpr hr) hr
    exact hv' hh
  have h₁ : i ∈ U := by tauto
  have h₂ : j ∈ U := by tauto
  exact hj' ((nested h hu hw h₂ h₁).trans (not_not.mp hi'))

variable [Fintype E]
theorem History.cuts_mono (h : G.History x P c L) {f g : Finset V → ℝ}
    (hle : ∀ a ∈ L, ∀ U ∈ G.act a.prior, f U ≤ g U) :
    integrate L (fun S => ∑ U ∈ G.act S, f U) ≤ integrate L (fun S => ∑ U ∈ G.act S, g U) := by
  induction h with
  | done => exact le_rfl
  | next ht _ _ _ ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum
      (hle _ (List.mem_cons_self ..))) ht) (ih (fun a ha => hle a (List.mem_cons_of_mem _ ha)))

theorem History.stem_upper (h : G.History x P c L) (r i j : V) :
    G.stem L r i j ≤ G.phi L r i := by
  apply h.cuts_mono
  intro a _ U _
  by_cases h : splits U i r <;> simp [both,side,h]
  split <;> simp

theorem History.stem_lower (h : G.History x P c L) (r i j : V) :
    0 ≤ G.stem L r i j := by
  induction h with
  | done => simp [stem,integrate]
  | next ht _ _ _ ih =>
    exact add_nonneg (mul_nonneg ht (sum_nonneg fun U _ => by unfold both;split <;> simp)) ih

theorem History.branch (h : G.History x P c L) (r i j v : V) :
    min (G.stem L r i j) (G.stem L r j v) ≤ G.stem L r i v := by
  by_cases hh : ∀ a ∈ L, ∀ U ∈ G.act a.prior, splits U i r → splits U j r → splits U v r
  · apply (min_le_left _ _).trans
    apply h.cuts_mono
    intro a ha U hu
    unfold both
    split
    next ht => rw [ite_eq_left ⟨ht.1,hh a ha U hu ht.1 ht.2⟩]
    split <;> norm_num
  push Not at hh
  obtain ⟨a,ha,U,hu,h₁,h₂,h₃⟩ := hh
  apply (min_le_right _ _).trans
  apply h.cuts_mono
  intro b hb W hw
  unfold both
  split
  next ht =>
    have hi : splits W i r := by
      by_contra hn
      rcases h.chain ha hb with h'|h'
      · exact incompatible h' (mem_filter.mp hu).1 (mem_filter.mp hw).1 h₁ h₂ h₃ ht.1 ht.2 hn
      · exact incompatible h' (mem_filter.mp hw).1 (mem_filter.mp hu).1 ht.2 ht.1 hn h₂ h₁ h₃
    rw [ite_eq_left ⟨hi,ht.2⟩]
  split <;> norm_num

def projection (G : Network V E D) (L : List (Phase V E)) (r i v : V) :=
  G.phi L r i - G.stem L r i v

def History.contact (h : G.History x P c L) (r i j v : V) (d : ℝ)
    (hd : G.phi L j v ≤ d) : Restoration.Contact (G.projection L r j i) where
  proj := G.projection L r j v
  off := G.projection L r v j
  dist := d
  r := G.phi L r j - G.stem L r i v
  proj_nn := sub_nonneg.mpr (h.stem_upper ..)
  off_nn := sub_nonneg.mpr (h.stem_upper ..)
  metric := by
    unfold projection
    rw [stem_comm G L r v j]
    linarith only [hd,G.sep_identity L r j v]
  r_lower := by
    unfold projection
    rw [stem_comm G L r v j]
    linarith only [h.stem_upper r v i,G.stem_comm L r v i]
  r_upper := by
    unfold projection
    have hh := h.branch r i j v
    rw [stem_comm G L r i j] at hh
    rcases min_choice (G.stem L r j i) (G.stem L r j v) with e|e
    · exact le_max_of_le_left (sub_le_sub le_rfl (e ▸ hh))
    · exact le_max_of_le_right (sub_le_sub le_rfl (e ▸ hh))
  before := by
    unfold projection
    intro he
    have h₁ := h.branch r i j v
    have h₂ := h.branch r i v j
    rw [stem_comm G L r i j] at h₁ h₂
    rw [stem_comm G L r v j] at h₂
    rw [min_eq_left (by linarith)] at h₁
    rcases min_choice (G.stem L r i v) (G.stem L r j v) with e|e <;> linarith

end ForestBCR.Network
