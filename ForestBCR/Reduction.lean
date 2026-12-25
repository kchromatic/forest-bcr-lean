import ForestBCR.Purchases

/-!
# Reduction of the unrestricted gap to four bounds on the same history

Main.lean supplies the first three estimates and reduces the fourth
to a ray-duration bound. The data B,
F, W, K, Dn, J, D, P, G and Z in the reduction below are functions of
the original network, LP point and growth history. There is no assumption
concerning the cost of the isolated-pair forest.
-/
noncomputable section
namespace ForestBCR
open scoped Classical
open Finset Network Pruning Params

/-- Only the last estimate needs an auxiliary ray duration. The inequalities
are stated before rounding any numerical coefficient. -/
structure FourEstimates (s : Stats) (D P G t : ℝ) : Prop where
  centers : (1 - h / 2) * D ≤ t / q + s.F / h + 2 * (1 + p / q) * (s.F + s.excess)
  triples : (1 - h / 2) * P ≤ 5 * Real.log 5 / 3 *
    (3 / 2 * t + 5 * s.excess + s.F / h) + 3 * (s.F + D)
  exterior : (2 * A - 3 - 3 * hG / 2) * (G - t / (2 - A)) ≤
    t / q + p / q * (2 * D + 2 * s.F + 2 * s.excess) + 3 * s.excess +
    2 * (A + 1) * P + (s.F + 2 * P) / hG
  rays : ∃ T : ℝ,
      χ * T ≤ t / α + 2 * (1 + μ) * (D + s.F) + (2 * (g : ℝ) + 2 + Q) * s.excess +
        (4 * lam + 2 * Kstar * μ / lam ^ (g - 1)) * P + Kstar * (s.F + t / (2 - A)) +
        4 * (s.excess + A * lam * P) + (2 * D + 2 * s.F + 2 * s.excess + 6 * t) ∧
      s.Z ≤ T + t / (2 - A) + (lam + 2 * μ) * P + s.F + s.W

variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R}
    {L : List (Phase V E)} {c : E → ℝ}

def Achieves (G : Network V E D) (x : Point E D R) (c : E → ℝ) (ρ : ℝ) :=
  ∃ F, G.feasible F ∧ G.forest F ∧ price c F ≤ ρ * budget c x.total

namespace Pruning.Run
variable [LinearOrder D] {H : Run V E D R} {K : Finset E → Finset V → D}

theorem combine (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t)))
    {F : Finset E} (hf : H.G.feasible F) (hg : H.G.forest F)
    (hl : price c F ≤ 2 * charged L)
    (he : FourEstimates (H.G.stats H.root H.x c L) (H.thirdTotal L) (H.widthTotal K L)
      (H.exteriorTotal K L) (2 * charged L - price c F)) :
    Achieves H.G H.x c (2 - 1/114847) := by
  obtain ⟨B,hB,hb,hp⟩ := isolated hist hs ho hk
  let s := H.G.stats H.root H.x c L
  obtain ⟨hf0,hw,hk0,hn,h₀,hk',_,_,hd⟩ := hist.accounting H.valid
  obtain ⟨T,ht,hz⟩ := he.rays
  have hc : C = 20/3 := by norm_num [C,σ]
  have hwit : Nonempty (Ledger s.B (price c F) (price c B)) := by
    refine ⟨⟨2 * charged L - price c F,s.F,s.W,s.Dn,s.L₀,s.K,s.J,s.M,
      H.thirdTotal L,H.widthTotal K L,H.exteriorTotal K L,T,s.Z,sub_nonneg.mpr hl,
      hf0,hw,hn,h₀,hk0,?_,rfl,hk',rfl,he.centers,he.triples,he.exterior,ht,hz,?_⟩⟩
    · change 2 * s.B - price c F = 2 * s.Y - price c F + 2*s.F + 2*s.W + 2*s.Dn + 2*s.L₀
      unfold Stats.Ds at hd
      unfold s
      linarith
    · rw [hc]
      exact hp
  obtain ⟨w⟩ := hwit
  rcases le_total (price c F) (price c B) with hl|hl
  · exact ⟨F,hf,hg,(min_eq_left hl).symm.le.trans w.sharp⟩
  · exact ⟨B,hB,hb,(min_eq_right hl).symm.le.trans w.sharp⟩
end Pruning.Run

/-- Pure structural question about the primary representatives and the
integrated rank of physical purchases. No algorithm or forest-cost
guarantee is an input. -/
def Structural (hv : G.Valid root x) (hist : G.History x.total ∅ c L) : Prop :=
  letI := G.priority L
  let H := Run.mkRun hist hv
  ∀ K : Finset E → Finset V → D, (∀ j, H.Primary j (K (H.edges j))) →
    ∀ t : ℝ, 0 ≤ t → (∀ S : Finset E, 2 * G.savedRank S L - price c S ≤ t) →
    FourEstimates (G.stats root x c L) (H.thirdTotal L) (H.widthTotal K L)
      (H.exteriorTotal K L) t

/-- This is a conditional gap result. The all-purchases comparison uses
finiteness and makes no complexity claim. -/
theorem gap_of_structural (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e)
    (missing : ∀ L, ∀ hist : G.History x.total ∅ c L, Structural hv hist) :
    Achieves G x c (2 - (1:ℝ)/114847) := by
  rcases isEmpty_or_nonempty D with hemp|hd
  · have hf : G.feasible ∅ := by
      rintro U hu ⟨i,_⟩
      exact isEmptyElim i
    exact ⟨∅,hf,fun _ h => False.elim (notMem_empty _ h),by
      simpa [price] using mul_nonneg (show (0:ℝ) ≤ 2-1/114847 by norm_num) (hv.budget_nonneg hc)⟩
  obtain ⟨L,hist,_⟩ := history_exists hc (hv.project ∅)
  let _ := G.priority L
  let H := Run.mkRun hist hv
  obtain ⟨K,hk⟩ := Run.primary_sequence H
  obtain ⟨F,hf,hg,hl,hh⟩ := hist.search univ
  have he := missing L hist K hk _ (sub_nonneg.mpr hl) (fun S => hh S (mem_univ S))
  exact Run.combine (H:=H) hist (Run.sync_mkRun hist hv) hist.ordered hk hf hg hl he

theorem manuscript_factor (hv : G.Valid root x) (hc : ∀ e, 0 ≤ c e)
    (missing : ∀ L, ∀ hist : G.History x.total ∅ c L, Structural hv hist) :
    Achieves G x c (2 - (1:ℝ)/115000) := by
  obtain ⟨F,hf,hg,hc'⟩ := gap_of_structural hv hc missing
  exact ⟨F,hf,hg,by linarith [hv.budget_nonneg hc]⟩

end ForestBCR
