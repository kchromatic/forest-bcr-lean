import ForestBCR.RangeTrial
import ForestBCR.BitRank

/-! # It suffices that a single entry has the required geometric witness. -/

namespace ForestBCR.Poly.RangeTrial
open Turing.MultiTapeTM ComputableInPolyTime Network Pruning Finset
open scoped Classical

abbrev Menu := Request → Slot → List GroupTrial.Data

def FastMenu (W : Menu) :=
  ComputableInPolyTime (fun z : Request × Slot => W z.1 z.2)
    (encProd requestEnc slotEnc) (encList GroupTrial.dataEnc)

theorem fast {W : Menu} (hw : FastMenu W) : FastRays (trialWith realized W) := by
  let i := encProd requestEnc slotEnc
  let ha := fst requestEnc slotEnc
  have h := mapWithInput (f:=fun z : Request × Slot => buy z.1) hw
    (GroupTrial.purchase_time (length_list' (ha.comp (fst i GroupTrial.dataEnc)).fst'.snd')
      (snd _ _))
  exact select_time (gain:=fun z : Request × Slot => realized z.1) h
    (realized_time (ha.comp (fst _ _)) (snd _ _))

section Correct
open Deletion Deletion.Spine
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {Q : Catalog} {W : Request → Slot → List GroupTrial.Data}
def Covered (Q : Catalog) (W : Request → Slot → List GroupTrial.Data)
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    ∀ hlog : history (request G c p) = schedule L,
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let b := (solve (addStars (tests Q)) a).1
    let S := survivors d b
    let X := index Q m a b
    ∀ k : Finset (Fin m) → Finset (Fin n) → Fin d,
      ∀ hk : ∀ j, H.Primary j (k (H.edges j)),
      ∀ h : Good H k L (realWeights c) S X,
        let hs := Run.sync_mkRun hh hp
        let ho := priority_ordered G c p hh hlog
        ∃ y ∈ W a b, Witness (H:=H) hh hs ho hk X S h y

theorem rays (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real) (h : Covered Q W G c p hp) :
    RaysFor (tests Q) (trialWith realized W) G c p hp := by
  intro hn L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  let _ := lexTriples d
  let H := Run.mkRun hh hp
  let b := (solve (addStars (tests Q)) a).1
  let S := survivors d b
  intro _ _ _ _ _ k hk t hn' hpack hd hdel hq ht
  have hg := index_good (Q:=Q) hc hp hh hlog b k hk hpack
  obtain ⟨y,hy,hw⟩ := h hn L hh hlog k hk hg
  have hs : H.Sync L := Run.sync_mkRun hh hp
  have ho := priority_ordered G c p hh hlog
  refine duration (H:=H) hh hs ho hk hg hw hd ?_ ?_ ht
  · refine le_trans ?_ hdel
    exact le_of_eq (sum_congr (by ext; simp only [mem_compl]) (fun _ _ => rfl))
  have hw' := clock_of_schedule G c p hp hc hh hlog
  have he : a.1.2.length = m := by simp [a,request,config]
  have hq' := trialWith_bound (s:=b) (w:=W) (gain:=realized) (a:=a)
    (f:=fun f => 2 * G.savedRank (edges m f) L - price (realWeights c) (edges m f))
    (realized_eq G c p hh hw') hy hn' hq
  simp only [buy,he] at hq'
  exact hq'
end Correct


end ForestBCR.Poly.RangeTrial
