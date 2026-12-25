import ForestBCR.PolyGroupRows

/-! # Exact phase indicators and integrated coefficients -/
namespace ForestBCR.Poly.RayChoice
open Network Finset Pruning Selection Params
open scoped Classical
noncomputable section

attribute [local instance 5000] LinearOrder.toDecidableEq

variable {n m d : ℕ} {U : Type} [Fintype U]
  (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
  {l : Family} {g : U ≃ Fin l.length} {Q : U → Finset (Fin m)} {t : ℕ}
  [ord : LinearOrder (Fin d)] {F : H.Family U}
  (ho : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (h : Encodes F l g Q) (hk : H.Primary t (k (H.edges t)))

include ho hg hx hr h hk in
theorem ray_eq (i : U) (u : Fin d × Bool) :
    (ray (request G c p) (mask (H.edges t)) (item l (g i).val) (stamp u) : ℝ) =
      F.ray k (H.edges t) u i := by
  subst ord
  let _ := priorityOrder (request G c p) d
  have hp := primary_eq G c p hg (edges_mask _).symm u hk
  have he : same (request G c p) (mask (H.edges t)) (H.loc u).val (F.row i).val = true ↔
      H.root (F.row i) ∈ H.holder (H.edges t) u := by
    rw [same_eq,edges_mask,Run.holder,hr,id_eq,hg,mem_part_iff_eq (G.mem_parts _ _),eq_comm]
  rw [ray,Run.Family.ray,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  refine if_congr ?_ rfl rfl
  simp only [Bool.and_eq_true,h.labels,hp,h.row,Bool.not_eq_true',← Bool.not_eq_true,
    address_eq G c p hg,he,decide_eq_true_eq,Run.rays,mem_filter,largeRecord,
    not_lt,show (stamp u).1 = u.1.val from rfl,and_assoc]
  rw [← Rat.cast_le (K:=ℝ),Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofNat,
    previous_eq,service_eq,hx]
  rfl

include ho hg h hk in
theorem own_eq (i : U) (u : Fin d × Bool) :
    (own (request G c p) (mask (H.edges t)) (item l (g i).val) (stamp u) : ℝ) =
      F.own k (H.edges t) u i := by
  subst ord
  let _ := priorityOrder (request G c p) d
  have hp := primary_eq G c p hg (edges_mask _).symm u hk
  rw [own,Run.Family.own,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]
  refine if_congr ?_ rfl rfl
  simp only [Bool.and_eq_true,hp,decide_eq_true_eq,show (stamp u).1 = u.1.val from rfl,h.owner]

omit ord in
theorem total_eq (f : Tip → ℚ) :
    (total (request G c p) f : ℝ) = ∑ u : Fin d × Bool, (f (stamp u) : ℝ) := by
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  rw [total,len,Deletion.labels_sum]

include ho hg hx hr h hk in
theorem earned_eq (i : U) :
    (earned (request G c p) (item l (g i).val) (mask (H.edges t)) : ℝ) =
      F.raw k (H.edges t) i - (F.slots k (H.edges t)).within i := by
  simp only [earned,Rat.cast_add,Rat.cast_sub,Rat.cast_max,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,
    Rat.cast_zero,total_eq,ray_eq G c p ho hg hx hr h hk,own_eq G c p ho hg h hk,
    Run.Family.raw,Groups.Slots.within,Run.Family.slots,one_mul]

include ho hg hx hr h hk in
theorem charge_eq (i j : U) :
    (charge (request G c p) (item l (g i).val) (item l (g j).val) (mask (H.edges t)) : ℝ) =
      (F.slots k (H.edges t)).separate i j := by
  simp only [charge,total_eq,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,
    ray_eq G c p ho hg hx hr h hk,own_eq G c p ho hg h hk,Groups.Slots.separate,
    Run.Family.slots,one_mul]

end
end ForestBCR.Poly.RayChoice
