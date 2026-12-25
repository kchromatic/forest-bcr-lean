import ForestBCR.RayRealize
import ForestBCR.SpineDuration

/-!
# Relating the binary ray trial to the physical rank bound

Each column has an independently checkable cost bound and connectivity
condition. Its reward and each ordered-pair penalty are finite sums over
the original list of phases. The trial's machine output hence suffices
for duration without assuming anything about the score of its output.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Selection Params Poly.GroupTrial
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E}
    (d : H.Family G)

def reward (k : Finset E → Finset V → D) (L : List (Phase V E)) (cost : G → ℝ) (i : G) :=
  integrate L (fun A => d.raw k A i - (d.slots k A).within i) - cost i

def penalty (k : Finset E → Finset V → D) (L : List (Phase V E)) (i j : G) :=
  integrate L (fun A => (d.slots k A).separate i j)

theorem award_eq (k L cost) : d.award k L cost =
    objective d.groups (d.reward k L cost) (d.penalty k L) := by
  funext s
  rw [award,bill,← d.groups.term_sum s cost]
  unfold objective reward
  simp only [sub_mul,sum_sub_distrib]
  rw [sub_right_comm]
  congr 1
  unfold forecast penalty
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at ih ⊢
    rw [ih,Groups.Slots.score]
    simp only [mul_sub,mul_sum,← mul_assoc]
    ring

end ForestBCR.Pruning.Run.Family

namespace ForestBCR.Poly.GroupTrial
open Network Finset Selection Params Pruning Pruning.Run
open scoped Classical
variable {V D R G : Type} [Fintype V] [Fintype R] [Fintype D] [LinearOrder D] [Fintype G]
    {m : ℕ} {H : Run V (Fin m) D R} {k : Finset (Fin m) → Finset V → D}
    {L : List (Phase V (Fin m))} {c x : Fin m → ℝ} {P : Finset (Fin m)}
    {d : H.Family G}

def Prepared (z : Data) (d : H.Family G) (k : Finset (Fin m) → Finset V → D)
    (L : List (Phase V (Fin m))) (c : Fin m → ℝ) (cost : G → ℝ) :=
  ∃ (B N : ℕ) (l : D ⊕ G ≃ Fin B) (r : G ≃ Fin N),
    Entries l r z.1 d.groups (d.reward k L (price c ∘ masks r z m)) (d.penalty k L) ∧
    Weights l r z.2.1 d.groups.law ∧
    (∀ i, H.connects (masks r z m i) (d.tree i)) ∧
    (∀ i, price c (masks r z m i) ≤ cost i)

theorem Prepared.prediction {z : Data} {cost : G → ℝ}
    (hz : Prepared z d k L c cost)
    (hist : H.G.History x P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) :
    d.prediction k L cost ≤
      2 * H.G.savedRank (edges m (purchase m z)) L - price c (edges m (purchase m z)) := by
  obtain ⟨B,N,l,r,ha,hw,hc,hp⟩ := hz
  obtain ⟨s,h,he⟩ := realizes ha hw m
  let q := price c ∘ masks r z m
  rw [← d.award_eq k L q] at h
  have heq : edges m (purchase m z) = d.buy (masks r z m) s := by
    rw [he]; ext; simp [Family.buy]
  rw [heq]
  refine le_trans ?_ (h.trans (d.award_upper hist hs hk s (masks r z m) q hc (fun _ => le_rfl)))
  unfold Family.prediction Family.award
  rw [Law.exp_sub,Law.exp_sub,Family.bill_eq,Family.bill_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sum_le_sum
    (fun i _ => mul_le_mul_of_nonneg_left (hp i) (d.nn i))) (by norm_num [α])) _

end ForestBCR.Poly.GroupTrial
end


