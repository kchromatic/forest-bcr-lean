import ForestBCR.PolyPacking
import ForestBCR.Main

/-!
# Reduction using the computed survivor set

This module combines the binary machine, the first center trial on a
supplied menu, and the adaptive deletion procedure on supplied test lists.
The two final purchase programs see the input together with a pair of
masks indicating the *deleted* endpoint occurrences. For the proof of the
two remaining estimates they may use the packing inequalities on the last
pass and the total lifetime bound already verified for this machine.

GeneralBit combines this reduction with explicit constructions of the
path lists, test masks and final purchases. The rounding input includes
a rational feasible point.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning Params
open Deletion (Tests FastTests Packs solve survivors)

abbrev Later := Fin 2 → Request × Slot → Mask
def FastLater (R : Later) :=
  ∀ j, ComputableInPolyTime (R j) (encProd requestEnc slotEnc) maskEnc

def lastThree (T : Tests) (R : Later) : LastPlans :=
  Fin.cases (Deletion.purchase T) (fun j a => R j (a,(solve T a).1))

theorem lastThree_time {T : Tests} {R : Later} (ht : FastTests T) (hr : FastLater R) :
    ∀ j, ComputableInPolyTime (lastThree T R j) requestEnc maskEnc := by
  intro j
  cases j using Fin.cases with
  | zero => exact Deletion.purchase_time ht
  | succ i => exact (hr i).comp (id'.prod (Deletion.solve_time ht).fst')

def ExteriorBound (s : Stats) (D P G t : ℝ) :=
  (2*A - 3 - 3*hG/2) * (G - t/(2-A)) ≤
    t/q + p/q * (2*D + 2*s.F + 2*s.excess) + 3*s.excess +
    2*(A+1)*P + (s.F + 2*P)/hG

section Correct
open scoped Classical
variable {n m d : ℕ} {G : Network (Fin n) (Fin m) (Fin d)} {c : Fin m → ℚ}
    {p : RatPoint m d n} {P : Request → Menu} {T : Tests} {R : Later}

def LaterObligations (P : Request → Menu) (T : Tests) (R : Later)
    (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) : Prop :=
  ¬ G.feasible ∅ →
  ∀ L, ∀ hh : G.History p.real.total ∅ (realWeights c) L,
    history (request G c p) = schedule L →
    MenuWitness hp c L (P (request G c p)) ∧
    let a := request G c p
    let _ := priorityOrder a d
    let H := Run.mkRun hh hp
    let b := (solve T a).1
    let S := survivors d b
    ∀ K : Finset (Fin m) → Finset (Fin n) → Fin d,
      (∀ j, H.Primary j (K (H.edges j))) →
      ∀ t : ℝ, 0 ≤ t →
        Packs T a b H K L (realWeights c) →
        (∑ u ∈ Sᶜ, H.lifetime K L u) ≤ t/(2-A) →
        (∀ j, let F := edges m (R j (a,b))
              2 * G.savedRank F L - price (realWeights c) F ≤ t) →
        (let _ := lexTriples d
         ∑ u ∈ H.picked K L (realWeights c), (H.tripleTrial K L (realWeights c)).score u ≤ t) →
        ExteriorBound (G.stats id p.real (realWeights c) L) (H.thirdTotal L)
          (H.widthTotal K L) (H.exteriorTotal K L) t ∧
        H.DurationBound K L (realWeights c) t S

theorem later_suffices (hc : ∀ i, 0 ≤ c i) (hp : G.Valid id p.real)
    (hb : LaterObligations P T R G c p hp) :
    LastObligations P (lastThree T R) G c p hp := by
  intro hn L hh hlog
  let a := request G c p
  let _ := priorityOrder a d
  let H := Run.mkRun hh hp
  let S := survivors d (solve T a).1
  obtain ⟨hz,he⟩ := hb hn L hh hlog
  refine ⟨hz,?_⟩
  intro _ _ k hk t ht hq hscores
  have hs : H.Sync L := Run.sync_mkRun hh hp
  obtain ⟨hpack,hprice⟩ := Deletion.solve_correct G c p T hc hp hh hlog hk
  have hL := hprice t (hq 0)
  obtain ⟨hext,hdur⟩ := he k hk t ht hpack hL (fun j => hq j.succ) hscores
  refine ⟨hext,H.rayTotal k L S,hdur,?_⟩
  have hrem := Run.remaining (H:=H) hh hs hk S
  refine hrem.trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl ?_) le_rfl)
    le_rfl) le_rfl)
  refine le_trans ?_ hL
  exact le_of_eq (sum_congr (by ext; simp only [mem_compl];rfl) (fun _ _ => rfl))

end Correct

theorem conditional_five (P : Request → Menu) (T : Tests) (R : Later)
    (hP : ComputableInPolyTime P requestEnc menuDataEnc)
    (ht : FastTests T) (hr : FastLater R) :
    BitTime (roundWith P (lastThree T R)) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real,
      LaterObligations P T R G c p hp →
      let F := edges m (roundWith P (lastThree T R) (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  obtain ⟨h,hbound⟩ := conditional_four P (lastThree T R) hP (lastThree_time ht hr)
  exact ⟨h,fun G c p hc hp hb => hbound G c p hc hp (later_suffices hc hp hb)⟩

end ForestBCR.Poly
