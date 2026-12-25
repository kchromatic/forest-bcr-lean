import ForestBCR.FlowSeatTime

/-! # Exact port tests for both directed masks of every owner -/
noncomputable section
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Flow Window Params Routing
open RayIndex (pack picked_pack)
open scoped Classical

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L)
    (s : Mask) (hP : ∃ t ∈ L, t.prior = edges m s)
    (r : Fin n) (u : Fin d × Bool) (v : Fin n) (i : Fin d) (e : Fin m ⊕ Fin m)
    (o : PairTag n d m) (Q : AP (Fin m))
local notation "ord" => priorityOrder (request G c p) d
local notation "H₀" => @mkRun _ _ _ _ _ _ _ _ ord _ _ _ _ _ hist hp
local notation "l₀" => main G c p hp
local notation "y₀" => extra G c p hp hist
local notation "a₀" => request G c p
local notation "e₀" => number G c p
local notation "z₀" => seats G c p hp hist r u hlog (edges m s) hP

theorem inside_eq {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} (hg : H.G = G) :
    inside a₀ s (stamp u) v.val = true ↔ v ∈ H.holder (edges m s) u := by
  rw [inside,address_eq G c p hg,same_eq,holder,hg,mem_part_iff_eq (G.mem_parts _ _)]

theorem faces_eq :
    faces a₀ s (stamp u) r.val v.val = true ↔ v ∈ (H₀).far r (edges m s) u := by
  have he (v : Fin n) := inside_eq G c p s u v (H:=H₀) rfl
  change _ ↔ v ∈ away r ((H₀).holder (edges m s) u)
  by_cases h : r ∈ (H₀).holder (edges m s) u <;>
    simp [faces,he,away,h,← Bool.not_eq_true]

theorem exits_eq :
    exits a₀ s (stamp u) r.val (pack e₀ Q) (e₀ e).val = true ↔
      Port G.src G.dst ((H₀).far r (edges m s) u) Q e := by
  have h : (pack e₀ Q).getD (e₀ e).val false = true ↔ e ∈ Q := by
    conv => rhs; rw [← picked_pack e₀ Q]
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (mem_filter.mp h).2⟩
  simp only [exits,oriented_eq,Bool.and_eq_true,h,Bool.not_eq_true',← Bool.not_eq_true,
    faces_eq G c p hp hist,Port]

theorem selected_eq :
    selected a₀ s (stamp u) r.val (pack e₀ Q) (e₀ e).val = true ↔
      (firstExit e₀ G.src G.dst ((H₀).far r (edges m s) u)).chosen Q e := by
  rw [selected,Bool.and_eq_true,exits_eq G c p hp hist,List.all_eq_true]
  apply and_congr Iff.rfl
  constructor
  · intro h j hj
    have hh := h (e₀ j).val (List.mem_range.mpr (e₀ j).isLt)
    rw [Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      exits_eq G c p hp hist,decide_eq_true_eq] at hh
    exact hh.resolve_left (not_not.mpr hj)
  intro h j hj
  obtain ⟨k,hk⟩ := (e₀).surjective ⟨j,List.mem_range.mp hj⟩
  have he : (e₀ k).val = j := congrArg Fin.val hk
  rw [← he,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,exits_eq G c p hp hist,
    decide_eq_true_eq]
  exact or_iff_not_imp_left.mpr fun hh => h k (not_not.mp hh)

theorem listId_eq :
    let _ := ord
    listId a₀ s (stamp u) r.val = slot (z₀).tag := by
  let _ := ord
  intro _
  have hr := inside_eq G c p s u r (H:=H₀) rfl
  change _ = slot (shade H₀ (edges m s) r u)
  simp only [listId,hr]
  simp only [stamp,Supplement.isLarge_eq,Supplement.residue_eq,shade,
    show (H₀).root r = r from rfl,show (H₀).x = p.real from rfl]
  split_ifs <;> rfl

theorem firstSide_eq :
    let _ := ord
    firstSide a₀ s (stamp u) r.val = (z₀).side := by
  have hr := inside_eq G c p s u r (H:=H₀) rfl
  simp only [firstSide,hr,seats,chooseSeats,show (H₀).root r = r from rfl]

theorem guest_eq :
    let _ := ord
    guest a₀ s (stamp u) r.val i.val = true ↔ i ∈ (z₀).eligible := by
  let _ := ord
  intro _
  have hr := inside_eq G c p s u r (H:=H₀) rfl
  change _ ↔ i ∈ labels H₀ (edges m s) r u
  simp only [guest,hr]
  simp only [stamp,labels,show (H₀).root r = r from rfl,
    show (H₀).x = p.real from rfl,show (H₀).G = G from rfl]
  split_ifs <;> simp_all [← Bool.not_eq_true,met_eq,Supplement.isLarge_eq,Fin.val_inj]

theorem side_ne (b : Bool) (ho : bill G c p o ≠ 0) :
    path G c p o.2.2.1 (!b) o.1 o.2.1 (OPath o b) ≠ 0 := by
  cases b <;> intro he
  · change path G c p o.2.2.1 true o.1 o.2.1 o.2.2.2.2 = 0 at he
    simp [bill,he] at ho
  · change path G c p o.2.2.1 false o.1 o.2.1 o.2.2.2.1 = 0 at he
    simp [bill,he] at ho

theorem present_eq (ho : bill G c p o ≠ 0) :
    let _ := ord
    present a₀ s (stamp u) r.val (named G c p o) (e₀ e).val = true ↔ (z₀).accepts o e := by
  let _ := ord
  intro _
  have hid := listId_eq G c p hp hist hlog s hP r u
  have hb := firstSide_eq G c p hp hist hlog s hP r u
  have hg := guest_eq G c p hp hist hlog s hP r u o.2.1
  have hr : (named G c p o).1 = r.val ↔ o.1 = r := Fin.val_inj
  have ht : (named G c p o).2.2.1 = slot (z₀).tag ↔ o.2.2.1 = (z₀).tag :=
    slot_injective.eq_iff
  have hk : (named G c p o).2.1 = o.2.1.val := rfl
  simp only [present,hid,hb,hk,arcMask_eq,Bool.and_eq_true,decide_eq_true_eq,hr,ht,hg,
    selected_eq G c p hp hist,Seats.accepts]
  refine and_congr_right (fun hr' => and_congr_right (fun ht' => ?_))
  have hn := side_ne G c p o (z₀).side ho
  rw [hr',ht',← seatPath_eq G c p hp hist] at hn
  change _ ∧ (z₀).router.chosen (OPath o (z₀).side) e ↔ _
  unfold Seats.traffic Router.flow
  split
  · next h => exact iff_of_true h hn
  · next h => exact iff_of_false h (fun hn => hn rfl)

theorem room_eq :
    let _ := ord
    (room a₀ s (stamp u) r.val (named G c p o) (e₀ e).val : ℝ) = (z₀).room e o := by
  let _ := ord
  intro _
  unfold Seats.room
  rw [room,apply_ite Rat.cast,weight_eq,Rat.cast_zero,← mass_eq G c p hp hist]
  by_cases h : bill G c p o = 0
  · simp [h]
  simp only [present_eq G c p hp hist hlog s hP r u e o h]

end ForestBCR.Poly.OwnerIndex
