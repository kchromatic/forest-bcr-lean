import ForestBCR.Timed
import ForestBCR.Levels
import ForestBCR.Numerics

/-!
# From a graph and its LP point to the numerical budget

All integrals are finite sums over phases. We use the actual forward and
reverse capacities across a separating shore, and the maximum assignment
among *all* currently separated demands. No terminal order is needed for
these quantities.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
variable (G : Network V E D) (root : R → V) (x : Point E D R)

def rowLoad (r : R) (U : Finset V) := G.load (fun e => x.fwd r e + x.rev r e) U
def toward (U : Finset V) (r : R) :=
  G.outgoing (x.fwd r) (x.rev r) (if root r ∈ U then Uᶜ else U)
def forward (U : Finset V) := ∑ r, G.toward root x U r
def back (U : Finset V) := G.load x.total U - G.forward root x U

omit [Fintype V] in
theorem rows (U : Finset V) : ∑ r, G.rowLoad x r U = G.load x.total U := by
  unfold rowLoad load
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  by_cases he : G.crosses U e <;> simp [he, Point.total]

variable {G root x}
theorem Valid.forward_lower (h : G.Valid root x) {U : Finset V} (hs : G.separates U) :
    1 ≤ G.forward root x U := by
  obtain ⟨i,hi⟩ := hs
  rw [← h.mass i]
  apply sum_le_sum
  intro r _
  unfold toward
  split
  next hr =>
    apply h.cut r i _ (by simpa)
    simp only [meet,mem_compl]
    exact or_iff_not_imp_left.mpr fun hn hv => hi (iff_of_true (not_not.mp hn) hv)
  next hr =>
    exact h.cut r i U hr (or_iff_not_imp_left.mpr fun hn => by
      by_contra hv
      exact hi (iff_of_false hn hv))

theorem Valid.back_nn (h : G.Valid root x) (U : Finset V) : 0 ≤ G.back root x U := by
  rw [back,← rows]
  apply sub_nonneg.mpr
  apply sum_le_sum
  intro r _
  apply sum_le_sum
  intro e _
  have hf := h.fwd r e
  have hb := h.rev r e
  by_cases hr : root r ∈ U <;> by_cases ha : G.left e ∈ U <;>
    by_cases hd : G.right e ∈ U <;> simp [crosses,splits,ha,hd,hf,hb,hr]

variable (G root x)
def extra (P : Finset E) := G.growing x.total P \ G.act P
def fCharge (P : Finset E) := ∑ U ∈ G.act P, (G.forward root x U - 1)
def wCharge (P : Finset E) := ∑ U ∈ G.act P, G.back root x U
def nCharge (P : Finset E) := ∑ U ∈ G.extra x P, (G.load x.total U - 1)
def kCharge (P : Finset E) := ((G.extra x P).card:ℝ)
theorem local_balance (P : Finset E) :
    budget (G.rate (G.growing x.total P)) x.total =
      (G.growing x.total P).card + G.fCharge root x P + G.wCharge root x P + G.nCharge x P := by
  have sub := G.growth_sub P x.total
  have hd : G.extra x P ∪ G.act P = G.growing x.total P := sdiff_union_of_subset sub
  have hdis : Disjoint (G.extra x P) (G.act P) := by
    exact disjoint_left.mpr fun U h h' => (mem_sdiff.mp h).2 h'
  rw [rate_budget,← hd,sum_union hdis,card_union_of_disjoint hdis]
  simp only [fCharge,wCharge,nCharge,back,sum_sub_distrib,sum_const,nsmul_eq_mul,
    mul_one,Nat.cast_add]
  ring

variable {G root x}
theorem Valid.phase_signs (h : G.Valid root x) (P : Finset E) :
    0 ≤ G.fCharge root x P ∧ 0 ≤ G.wCharge root x P ∧ 0 ≤ G.kCharge x P ∧
    2/5 * G.kCharge x P ≤ G.nCharge x P := by
  refine ⟨sum_nonneg fun U hu => sub_nonneg.mpr (h.forward_lower (mem_filter.mp hu).2),
    sum_nonneg fun U _ => h.back_nn U,Nat.cast_nonneg _,?_⟩
  calc
    _ = ∑ _U ∈ G.extra x P, (2/5:ℝ) := by simp [kCharge,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro U hu
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hu
      obtain ⟨hp,hs|hs⟩ := mem_filter.mp ht
      · exact False.elim (hn (mem_filter.mpr ⟨hp,hs⟩))
      · linarith

def integrate (L : List (Phase V E)) (f : Finset E → ℝ) :=
  (L.map fun p => p.duration * f p.prior).sum

variable {P : Finset E} {L : List (Phase V E)} {c : E → ℝ}

theorem History.monotone (h : G.History x.total P c L)
    {f g : Finset E → ℝ} (hfg : ∀ T, f T ≤ g T) :
    integrate L f ≤ integrate L g := by
  induction h with
  | done => simp [integrate]
  | next ht _ _ _ ih => exact add_le_add (mul_le_mul_of_nonneg_left (hfg _) ht) ih

theorem History.signs (h : G.History x.total P c L) (hv : G.Valid root x) :
    0 ≤ integrate L (G.fCharge root x) ∧ 0 ≤ integrate L (G.wCharge root x) ∧
    0 ≤ integrate L (G.kCharge x) ∧
    2/5 * integrate L (G.kCharge x) ≤ integrate L (G.nCharge x) := by
  induction h with
  | done => simp [integrate]
  | @next P c t e L ht _ _ _ ih =>
    obtain ⟨hf,hw,hk,hn⟩ := hv.phase_signs P
    obtain ⟨hF,hW,hK,hN⟩ := ih
    refine ⟨add_nonneg (mul_nonneg ht hf) hF,add_nonneg (mul_nonneg ht hw) hW,
        add_nonneg (mul_nonneg ht hk) hK,?_⟩
    simp only [integrate,List.map_cons,List.sum_cons] at hN ⊢
    linarith [mul_le_mul_of_nonneg_left hn ht]

theorem History.paid (h : G.History x.total P c L) (hv : G.Valid root x) :
    charged L + integrate L (G.fCharge root x) + integrate L (G.wCharge root x) +
      integrate L (G.nCharge x) ≤ budget c x.total := by
  induction h with
  | done hc => simpa [charged,integrate] using hv.budget_nonneg hc
  | @next P c t e L ht _ _ _ ih =>
    rw [budget_debit,local_balance G root x] at ih
    simp only [charged,integrate,List.map_cons,List.sum_cons] at ih ⊢
    linarith

/-! ### The two components with maximum share at a phase -/
variable [Fintype D]
def separated (G : Network V E D) (P : Finset E) :=
  univ.filter fun i => G.part P (G.first i) ≠ G.part P (G.second i)

def maxCharge (G : Network V E D) (x : Point E D R) (P : Finset E) :=
  ∑ r, 2 * peak (share x r) (G.separated P)

theorem Valid.row_peak (h : G.Valid root x) (P : Finset E) (r : R) :
    2 * peak (share x r) (G.separated P) ≤ ∑ U ∈ G.act P, G.rowLoad x r U := by
  have hn (U) : 0 ≤ G.rowLoad x r U := by
    refine sum_nonneg fun e _ => ?_
    split
    · exact add_nonneg (h.fwd r e) (h.rev r e)
    · exact le_rfl
  rcases peak_mem (share x r) (G.separated P) with h0|⟨i,hi,he⟩
  · rw [h0,mul_zero]
    exact sum_nonneg fun U _ => hn U
  have hne := (mem_filter.mp hi).2
  let A := G.part P (G.first i)
  let B := G.part P (G.second i)
  have ha := G.mem_parts P (G.first i)
  have hb := G.mem_parts P (G.second i)
  have h1 : splits A (G.first i) (G.second i) := by
    simp only [A,splits,mem_part_iff_eq ha]; simp [Ne.symm hne]
  have h2 : splits B (G.first i) (G.second i) := by
    simp only [B,splits,mem_part_iff_eq hb]; simp [hne]
  have hsub : ({A,B} : Finset (Finset V)) ⊆ G.act P := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_filter.mpr ⟨ha,i,h1⟩,mem_filter.mpr ⟨hb,i,h2⟩⟩
  rw [← he,two_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub (fun U _ _ => hn U))
  rw [sum_pair (show A ≠ B from hne)]
  exact add_le_add (h.row A i h1 r) (h.row B i h2 r)

theorem Valid.max_phase (h : G.Valid root x) (P : Finset E) :
    G.maxCharge x P ≤ ∑ U ∈ G.act P, G.load x.total U := by
  apply le_trans (sum_le_sum (s:=univ) fun r _ => h.row_peak P r)
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun U _ => rows G x U)


def sepCharge (G : Network V E D) (P : Finset E) := ((G.act P).card:ℝ)
omit [Fintype D] in
theorem History.sum_sep (h : G.History x.total P c L) :
    charged L = integrate L G.sepCharge + integrate L (G.kCharge x) := by
  induction h with
  | done => simp [charged,integrate]
  | @next P c t e L ht _ _ _ ih =>
    have hcard : (G.growing x.total P).card = (G.act P).card + (G.extra x P).card := by
      have hh := G.growth_sub P x.total
      unfold extra
      rw [card_sdiff_of_subset hh]
      exact (Nat.add_sub_of_le (card_le_card hh)).symm
    simp only [charged,integrate,List.map_cons,List.sum_cons,kCharge,sepCharge,hcard,Nat.cast_add] at ih ⊢
    linarith

theorem History.dominates (h : G.History x.total P c L) (hv : G.Valid root x) :
    integrate L (G.maxCharge x) ≤ integrate L G.sepCharge +
      integrate L (G.fCharge root x) + integrate L (G.wCharge root x) := by
  induction h with
  | done => simp [integrate]
  | @next P c t e L ht _ _ _ ih =>
    have hh : G.maxCharge x P ≤ G.sepCharge P + G.fCharge root x P + G.wCharge root x P := by
      apply (hv.max_phase P).trans
      simp only [sepCharge,fCharge,wCharge,back,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
      linarith
    simp only [integrate,List.map_cons,List.sum_cons] at ih ⊢
    linarith [mul_le_mul_of_nonneg_left hh ht]

/-- The measured statistics for an actual growth history. -/
structure Stats where
  B : ℝ
  Y : ℝ
  K : ℝ
  F : ℝ
  W : ℝ
  Dn : ℝ
  M : ℝ
namespace Stats
variable (s : Stats)
def Ds := s.F + s.W
def L₀ := s.B - (s.Y + s.F + s.W + s.Dn)
def J := s.K + s.Dn + s.L₀
def Z := s.B - s.J - s.M
def excess := 2 * s.W + s.J
def Ys := s.Y - s.K
end Stats

def stats (G : Network V E D) (root : R → V) (x : Point E D R) (c : E → ℝ)
    (L : List (Phase V E)) : Stats where
  B := budget c x.total
  Y := charged L
  K := integrate L (G.kCharge x)
  F := integrate L (G.fCharge root x)
  W := integrate L (G.wCharge root x)
  Dn := integrate L (G.nCharge x)
  M := integrate L (G.maxCharge x)

theorem History.accounting (h : G.History x.total P c L) (hv : G.Valid root x) :
    let s := G.stats root x c L
    0 ≤ s.F ∧ 0 ≤ s.W ∧ 0 ≤ s.K ∧ 0 ≤ s.Dn ∧ 0 ≤ s.L₀ ∧ s.K ≤ s.Dn / (2/5) ∧
    0 ≤ s.Z ∧ s.Ys = integrate L G.sepCharge ∧ s.B - s.Y = s.Ds + s.Dn + s.L₀ := by
  obtain ⟨hf,hw,hk,hn⟩ := h.signs hv
  have hp := h.paid hv
  have hm := h.dominates hv
  have hs := h.sum_sep
  simp only [Stats.Z,Stats.J,Stats.L₀,Stats.Ys,Stats.Ds,stats]
  exact ⟨hf,hw,hk,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
end ForestBCR.Network
