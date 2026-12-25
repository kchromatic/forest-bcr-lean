import ForestBCR.GeneralBit

/-! # The two final candidates and their separate costs -/
noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)} {c : E → ℝ}
    {K : Finset E → Finset V → D} {B : Finset E}

open Params in
theorem costs_stable {A : D → Finset E} (hA : ∀ i, H.G.Shortest c i (A i))
    (hB : B = H.purchased.biUnion A) (hist : H.G.History H.x.total ∅ c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (K (H.edges t)))
    {F O : Finset E} (hres : ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → H.G.covers B y →
      price c O ≤ price c B + 2 * budget c y)
    (hl : price c F ≤ 2 * charged L)
    (he : FourEstimates (H.G.stats H.root H.x c L) (H.thirdTotal L) (H.widthTotal K L)
      (H.exteriorTotal K L) (2 * charged L - price c F)) :
    let s := H.G.stats H.root H.x c L
    s.Z ≤ 15951 * (2*s.B - price c F) ∧ s.B - s.M ≤ 15953 * (2*s.B - price c F) ∧
    price c O ≤ s.B + 114846 * (2*s.B - price c F) := by
  obtain ⟨y,hy,hcov,hp⟩ := purchased_residual hA hB hist hs ho hk
  let s := H.G.stats H.root H.x c L
  obtain ⟨hf0,hw,hk0,hn,h₀,hk',_,_,hd⟩ := hist.accounting H.valid
  obtain ⟨T,ht,hz⟩ := he.rays
  have hc : C = 20/3 := by norm_num [C,σ]
  have hwit : ∃ w : Ledger s.B (price c F) (price c O), w.Z = s.Z ∧ w.M = s.M := by
    refine ⟨⟨2 * charged L - price c F,s.F,s.W,s.Dn,s.L₀,s.K,s.J,s.M,
      H.thirdTotal L,H.widthTotal K L,H.exteriorTotal K L,T,s.Z,sub_nonneg.mpr hl,
      hf0,hw,hn,h₀,hk0,?_,rfl,hk',rfl,he.centers,he.triples,he.exterior,ht,hz,?_⟩,rfl,rfl⟩
    · change 2 * s.B - price c F = 2 * s.Y - price c F + 2*s.F + 2*s.W + 2*s.Dn + 2*s.L₀
      unfold Stats.Ds at hd
      unfold s
      linarith
    · rw [hc]
      exact (hres _ hy hcov).trans hp
  obtain ⟨w,hZ,hM⟩ := hwit
  have hw := w.stability
  rw [hZ,hM] at hw
  exact hw
end ForestBCR.Pruning.Run
end

namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning
open Deletion.Spine RangeTrial
open scoped Classical

def fullPlan : Plan :=
  withTriples (withCenters (firstFrom Flow.builder)
    (lastThree (Deletion.addStars (tests catalog)) (lastTwo Flow.builder (trialWith realized menu))))

def timedOutput (a : Request) (j : Fin 6) := timed a (trials fullPlan j a)
def locOutput (a : Request) := select a.1.2 (timedOutput a 0) (timedOutput a)
def pairOutput (a : Request) := ordinary a.1.1 a.1.2 (buy a)
theorem plan_time : ∀ i, ComputableInPolyTime (fullPlan i) requestEnc maskEnc := by
  have hm : FastMenu menu := menu_time (fst _ _) (snd _ _)
  apply withTriples_time
  intro i
  cases i using Fin.cases with
  | zero => exact firstTrial_time (firstFrom_time Flow.builder_time)
  | succ j =>
    exact lastThree_time (Deletion.addStars_time (tests_time catalog_time))
      (lastTwo_time Flow.builder_time (fast hm)) j

theorem two_candidates_time :
    BitTime (locOutput ∘ unpack) binaryRequest ∧ BitTime (pairOutput ∘ unpack) binaryRequest := by
  let z := id' (encIn := requestEnc)
  have ht (i) : ComputableInPolyTime (trials fullPlan i) requestEnc maskEnc := by
    cases i using Fin.cases with
    | zero => exact const []
    | succ j => exact plan_time j
  have hm (i) : ComputableInPolyTime (fun a => timedOutput a i) requestEnc maskEnc :=
    finish_time.comp ((z.fst'.fst'.prod (ht i)).prod history_time)
  exact ⟨bit_time ((select_time (timed:=fun i a => timedOutput a i)
      z.fst'.snd' (hm 0) hm).comp unpack_time),
    bit_time ((ordinary_time z.fst'.fst' z.fst'.snd' buy_time).comp unpack_time)⟩
end ForestBCR.Poly
