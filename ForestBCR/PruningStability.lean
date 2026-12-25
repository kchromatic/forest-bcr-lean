import ForestBCR.Gap

/-!
Expose all three stability inequalities on an actual growth history.
The first statement assumes the four measured inequalities on that
history. The second discharges these hypotheses by the unrestricted
finite timed search used in the real-valued existence proof.
-/
noncomputable section
namespace ForestBCR
open Network Finset Pruning Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    {G : Network V E D} {root : R → V} {x : Point E D R}
    {L : List (Phase V E)} {c : E → ℝ}

namespace Pruning.Run
variable [LinearOrder D] {H : Run V E D R} {K : Finset E → Finset V → D}

theorem stability (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t)))
    {loc : ℝ} (hl : loc ≤ 2 * charged L)
    (he : FourEstimates (H.G.stats H.root H.x c L) (H.thirdTotal L) (H.widthTotal K L)
      (H.exteriorTotal K L) (2 * charged L - loc)) :
    let s := H.G.stats H.root H.x c L
    s.Z ≤ 15951 * (2*s.B-loc) ∧ s.B - s.M ≤ 15953 * (2*s.B-loc) ∧
    ∃ B, H.G.feasible B ∧ H.G.forest B ∧ price c B ≤ s.B + 114846 * (2*s.B-loc) := by
  obtain ⟨B,hB,hb,hp⟩ := isolated hist hs ho hk
  let s := H.G.stats H.root H.x c L
  obtain ⟨hf0,hw,hk0,hn,h₀,hk',_,_,hd⟩ := hist.accounting H.valid
  obtain ⟨T,ht,hz⟩ := he.rays
  have hc : C = 20/3 := by norm_num [C,σ]
  have budget' : 2 * s.B - loc = 2 * s.Y - loc + 2*s.F + 2*s.W + 2*s.Dn + 2*s.L₀ := by
    unfold Stats.Ds at hd
    unfold s
    linarith
  rw [← hc] at hp
  let w : Ledger s.B loc (price c B) :=
    ⟨2 * charged L - loc,s.F,s.W,s.Dn,s.L₀,s.K,s.J,s.M,
      H.thirdTotal L,H.widthTotal K L,H.exteriorTotal K L,T,s.Z,sub_nonneg.mpr hl,
      hf0,hw,hn,h₀,hk0,budget',rfl,hk',rfl,he.centers,he.triples,he.exterior,ht,hz,hp⟩
  exact ⟨w.stability.1,w.stability.2.1,B,hB,hb,w.stability.2.2⟩

end Pruning.Run

theorem Network.History.stability [Nonempty D] (hist : G.History x.total ∅ c L)
    (hv : G.Valid root x) :
    let s := G.stats root x c L
    ∃ F B, G.feasible F ∧ G.forest F ∧ G.feasible B ∧ G.forest B ∧
      price c F ≤ 2 * charged L ∧
      (∀ U, 2 * G.savedRank U L - price c U ≤ 2 * charged L - price c F) ∧
      s.Z ≤ 15951 * (2*s.B - price c F) ∧ s.B - s.M ≤ 15953 * (2*s.B - price c F) ∧
      price c B ≤ s.B + 114846 * (2*s.B - price c F) := by
  let _ := G.priority L
  let H := Run.mkRun hist hv
  obtain ⟨K,hk⟩ := Run.primary_sequence H
  obtain ⟨F,hF,hg,hl,hh⟩ := hist.search univ
  have ht (U) := hh U (mem_univ _)
  have he := Run.estimates_of_duration (H:=H) hist (Run.sync_mkRun hist hv)
    hist.ordered hk (sub_nonneg.mpr hl) ht (rays hv c L hist K hk _ (sub_nonneg.mpr hl) ht)
  obtain ⟨hz,hm,B,hB,hb,hp⟩ := Run.stability (H:=H) hist (Run.sync_mkRun hist hv)
    hist.ordered hk hl he
  exact ⟨F,B,hF,hg,hB,hb,hl,ht,hz,hm,hp⟩
end ForestBCR
