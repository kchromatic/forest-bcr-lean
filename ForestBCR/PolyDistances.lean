import ForestBCR.PolyStarBound

/-!
# Weighted consequences of the star tests

This is the layer argument from PruningDistance with its hypothesis reduced
to the distance tests verified by the machine. It applies to arbitrary
submasses, in particular the injections of an optimizing simultaneous flow.
No optimization over connected networks enters the hypothesis.
-/
noncomputable section
namespace ForestBCR.Poly.Deletion
open Pruning Pruning.Run
open Finset Network
open Params (A)
open Selection.Levels
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {t s : ℕ} {u v : D × Bool} {k : Finset E → Finset V → D} {P N : Finset E}
    {c : E → ℝ} {S I : Finset (D × Bool)} {r : R} {l : D × Bool → ℝ}

def DistanceTests (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (S : Finset (D × Bool)) :=
  ∀ (I : Finset (D × Bool)), I ⊆ S → ∀ l : D × Bool → ℝ,
    (∀ i ∈ I, l i ≤ H.lifetime k L i) → ∀ v,
    ∑ i ∈ I, H.shortfall c v l i ≤ A * peak l I

omit [Fintype D] in
lemma DistanceTests.distance (hp : DistanceTests H k L c S) (h : H.G.History H.x.total P c L)
    (r : R) (n b : D × Bool → ℝ) (m : Finset E → ℝ)
    (hl : ∀ u ∈ S, l u ≤ H.lifetime k L u) (hn : ∀ u ∈ S, n u ≤ b u)
    (hb : ∀ u ∈ S, 0 ≤ b u) (hm : ∀ P, 0 ≤ m P)
    (hd : ∀ u ∈ S, l u ≤ integrate L (fun P => if b u ≤ m P then 1 else 0)) :
    ∑ u ∈ S, n u * H.shortfall c r l u ≤ A * integrate L m := by
  let T := (S.image b ∪ univ.image m).filter (0 < ·)
  have ht (x) (hx : x ∈ T) : 0 < x := (mem_filter.mp hx).2
  let B (x) := S.filter fun u => x ≤ b u
  let f (x : ℝ) (P : Finset E) : ℝ := if x ≤ m P then 1 else 0
  have hh (x : ℝ) : ∑ u ∈ B x, H.shortfall c r l u ≤ A * integrate L (f x) := by
    refine (hp _ (filter_subset _ _) l (fun u hu => hl _ (mem_filter.mp hu).1) r).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num [A]))
    rcases peak_mem l (B x) with he|⟨u,hu,he⟩
    · rw [he]; exact integrate_nn h (fun _ => by unfold f; split <;> simp)
    rw [← he]
    obtain ⟨hs,hx⟩ := mem_filter.mp hu
    refine (hd u hs).trans (h.monotone ?_)
    intro P
    unfold f
    split
    · next hu => rw [ite_eq_left (hx.trans hu)]
    · split <;> simp
  have hw (u) (hu : u ∈ S) : b u = ∑ x ∈ T, Selection.Levels.width T x * (if x ≤ b u then 1 else 0) :=
    layers T ht ((hb _ hu).eq_or_lt.imp Eq.symm fun hx =>
      mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem b hu),hx⟩)
  have hw' (P : Finset E) : m P = ∑ x ∈ T, Selection.Levels.width T x * f x P :=
    layers T ht ((hm P).eq_or_lt.imp Eq.symm fun hx =>
      mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem m (mem_univ P)),hx⟩)
  calc
    _ ≤ ∑ u ∈ S, b u * H.shortfall c r l u :=
      sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hn _ hu) shortfall_nn
    _ = ∑ x ∈ T, Selection.Levels.width T x * ∑ u ∈ B x, H.shortfall c r l u := by
      simp only [B,sum_filter,mul_sum]
      rw [sum_comm (s:=T)]
      refine sum_congr rfl fun u hu => ?_
      conv_lhs => lhs; rw [hw _ hu]
      simp only [sum_mul,mul_assoc,ite_mul,one_mul,zero_mul]
    _ ≤ ∑ x ∈ T, Selection.Levels.width T x * (A * integrate L (f x)) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hh x) (width_nn (ht x hx).le _)
    _ = _ := by
      simp_rw [mul_left_comm _ A,integrate_mul (Selection.Levels.width T _)]
      rw [← mul_sum, integrate_sum]
      exact congrArg (fun g => A * integrate L g) (funext fun P => (hw' P).symm)

lemma DistanceTests.distance_sources (hp : DistanceTests H k L c S)
    (h : H.G.History H.x.total P c L) (r) (n : D × Bool → ℝ)
    (hn : ∀ u, n u ≤ H.mass r u) :
    ∑ u ∈ S, n u * H.shortfall c r (H.duration k L r) u ≤ A * integrate L (H.heightP k r) := by
  apply hp.distance h r n (H.mass r) _ (fun u _ => duration_le h k r u) (fun u _ => hn u)
    (fun u _ => H.valid.p _ _) (fun _ => peak_nonneg ..)
  intro u _
  apply h.monotone
  intro T
  split
  · next hu =>
      obtain ⟨_,he,_,hl⟩ := (mem_filter.mp hu).2
      rw [he] at hl
      split
      · exact le_rfl
      · next hn => exact (hn hl).elim
  · split <;> simp

lemma DistanceTests.distance_ambient (hp : DistanceTests H k L c S)
    (h : H.G.History H.x.total P c L) (r) (n : D × Bool → ℝ)
    (hn : ∀ u, n u ≤ H.mass r u) {f : D × Bool → Finset E → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hl : ∀ u ∈ S, integrate L (f u) ≤ H.lifetime k L u)
    (hf : ∀ u ∈ S, ∀ T, f u T ≤ 1) (hm : ∀ u ∈ S, ∀ T, 0 < f u T →
      H.mass r u ≤ a * H.heightP k r T) :
    ∑ u ∈ S, n u * H.shortfall c r (fun v => integrate L (f v)) u ≤
      A * (a * integrate L (H.heightP k r)) := by
  rw [integrate_mul]
  apply hp.distance h r n (H.mass r) _ hl (fun u _ => hn u)
    (fun u _ => H.valid.p _ _) (fun _ => mul_nonneg ha (peak_nonneg ..))
  intro u hu
  apply h.monotone
  intro T
  split
  · exact hf u hu T
  · next hx => exact le_of_not_gt (fun h' => hx (hm u hu T h'))

variable {n : R → D × Bool → ℝ} {w : R → D × Bool → Finset (E ⊕ E) → ℝ}

theorem deficit_row (h : H.G.History H.x.total P c L)
    (hw : H.Maximizing k r (n r) (w r)) (hp : DistanceTests H k L c S) :
    ∑ u ∈ S, n r u * H.deficit L r (H.duration k L r) u ≤
      A * integrate L (H.heightP k r) + budget (H.G.toll L (H.root r) c) (H.arc r) := by
  let l := H.duration k L r
  have hh (u) : n r u * H.deficit L r l u ≤ n r u * H.shortfall c r l u +
      ∑ T, H.extraCost c L r T * w r u T := by
    rw [← hw.routes.amount u,sum_mul,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    by_cases hz : w r u T = 0
    · simp [hz]
    rw [mul_comm (H.extraCost ..),← mul_add]
    exact mul_le_mul_of_nonneg_left (deficit_path h (hw.routes.support _ _ hz) l)
      (hw.routes.nn _ _)
  apply le_trans (sum_le_sum (s:=S) (fun u _ => hh u))
  rw [sum_add_distrib]
  refine add_le_add (hp.distance_sources h r _ hw.capacity) ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S) ?_) (hw.routes.cost (h.toll_nn _))
  exact fun u _ _ => sum_nonneg fun T _ => mul_nonneg (extra_nn h ..) (hw.routes.nn ..)

theorem deficit_rows (h : H.G.History H.x.total P c L)
    (hw : ∀ r, H.Maximizing k r (n r) (w r)) (hp : DistanceTests H k L c S) :
    ∑ r, ∑ u ∈ S, n r u * H.deficit L r (H.duration k L r) u ≤
      A * H.widthTotal k L + (H.G.stats H.root H.x c L).excess := by
  refine le_trans (sum_le_sum (s:=univ) (fun r _ => deficit_row h (hw r) hp)) ?_
  rw [sum_add_distrib,← mul_sum,integrate_sum,h.excess H.root |>.symm]
  exact le_rfl

end ForestBCR.Poly.Deletion
