import ForestBCR.PruningDelete
import ForestBCR.Centers

/-!
Physical shortest-path tests and their level integral. Distances are capped
at A times the label duration. A positive deficit therefore has a shortest
path, even when the input network need not be connected.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset Network
open Params (A)
open Selection.Levels
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {t s : ℕ} {u v : D × Bool} {k : Finset E → Finset V → D} {P N : Finset E}
    {c : E → ℝ} {S I : Finset (D × Bool)} {r : R} {l : D × Bool → ℝ}

def shortfall (H : Run V E D R) (c : E → ℝ) (r : R) (l : D × Bool → ℝ) (u : D × Bool) :=
  A * l u - Routing.dist H.tail H.head (H.root r) (arcCost c) (A * l u) (H.loc u)

omit [Fintype D] [LinearOrder D] in
lemma shortfall_nn : 0 ≤ H.shortfall c r l u := sub_nonneg.mpr (Routing.dist_cap _)

omit [Fintype D] [LinearOrder D] in
lemma shortfall_test (hc : ∀ e, 0 ≤ c e) (h : 0 < H.shortfall c r l u) :
    ∃ B, H.G.part B (H.loc u) = H.G.part B (H.root r) ∧
      price c B ≤ A * l u - H.shortfall c r l u := by
  rcases Routing.dist_attained (a:=H.tail) (b:=H.head) (l:=arcCost c)
    (r:=H.root r) (M:=A * l u) (H.loc u) with he|⟨B,hb,he⟩
  · simp [shortfall,he] at h
  refine ⟨B.image und,part_eq ?_,?_⟩
  · exact (route_closed (G:=H.G) hb Subset.rfl (H.G.part_closed _ _)).mpr (H.G.self_part _ _)
  rw [shortfall,sub_sub_cancel,← he]
  exact (sum_image_le_of_nonneg (f:=c) (g:=und) (s:=B) (fun u _ => hc u)).trans
    (le_of_eq (sum_congr rfl fun e _ => by cases e <;> rfl))

omit [Fintype D] in
lemma Packed.test (hp : H.Packed k L c S) (hc : ∀ e, 0 ≤ c e)
    (hi : I ⊆ S) (hl : ∀ u ∈ I, l u ≤ H.lifetime k L u) (r) :
    ∑ u ∈ I, H.shortfall c r l u ≤ A * peak l I := by
  let T := I.filter fun u => 0 < H.shortfall c r l u
  have hex : ∀ u ∈ T, ∃ B, H.G.part B (H.loc u) = H.G.part B (H.root r) ∧
      price c B ≤ A * l u - H.shortfall c r l u :=
    fun u hu => shortfall_test hc (mem_filter.mp hu).2
  choose! B hb hcost using hex
  have hroot (u) (hu : u ∈ T) : H.G.part (T.biUnion B) (H.loc u) =
      H.G.part (T.biUnion B) (H.root r) :=
    part_lift (subset_biUnion_of_mem B hu) (hb _ hu)
  have ht := hp T ((filter_subset _ _).trans hi) (T.biUnion B)
    (fun u hu v hv => (hroot _ hu).trans (hroot _ hv).symm)
    l (fun u hu => hl _ (mem_filter.mp hu).1)
  have hu : price c (T.biUnion B) ≤ ∑ u ∈ T, (A*l u - H.shortfall c r l u) :=
    le_trans (b:=∑ u ∈ T, price c (B u)) (by
      generalize T = Y
      induction Y using Finset.induction_on with
      | empty => simp [price]
      | @insert u Y hn ih =>
        rw [biUnion_insert,sum_insert hn]
        exact (price_union hc _ _).trans (add_le_add le_rfl ih)) (sum_le_sum hcost)
  rw [sum_sub_distrib,← mul_sum] at hu
  have he : ∑ u ∈ T, H.shortfall c r l u = ∑ u ∈ I, H.shortfall c r l u :=
    sum_subset (filter_subset _ _) fun u h hn => le_antisymm
      (not_lt.mp fun h' => hn (mem_filter.mpr ⟨h,h'⟩)) shortfall_nn
  have hm : peak l T ≤ peak l I := by
    rcases peak_mem l T with h|⟨u,hu,h⟩
    · rw [h]; exact peak_nonneg ..
    · rw [← h]; exact le_peak (mem_filter.mp hu).1
  linarith only [ht,hu,he,mul_le_mul_of_nonneg_left hm (by norm_num [A] : 0 ≤ A)]

omit [Fintype V] [Fintype E] in
lemma integrate_sum {I : Type} (T : Finset I) (f : I → Finset E → ℝ) (L : List (Phase V E)) :
    ∑ i ∈ T, integrate L (f i) = integrate L (fun P => ∑ i ∈ T, f i P) := by
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,sum_add_distrib,mul_sum] at ih ⊢
    rw [ih]

omit [Fintype V] [Fintype E] in
lemma integrate_mul (a : ℝ) (f : Finset E → ℝ) (L : List (Phase V E)) :
    a * integrate L f = integrate L (fun P => a * f P) := by
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih,mul_left_comm a p.duration]

omit [Fintype D] [LinearOrder D] in
theorem integrate_nn (h : H.G.History H.x.total P c L) {f : Finset E → ℝ}
    (hf : ∀ P, 0 ≤ f P) : 0 ≤ integrate L f := by
  have hz : integrate L (fun _ => 0) = 0 := by simp [integrate]
  rw [← hz]; exact h.monotone hf

omit [Fintype D] in
lemma Packed.distance (hp : H.Packed k L c S) (h : H.G.History H.x.total P c L)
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
    refine (hp.test h.cost_nonneg (filter_subset _ _) (fun u hu => hl _ (mem_filter.mp hu).1) r).trans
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

lemma Packed.distance_sources (hp : H.Packed k L c S)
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

lemma Packed.distance_ambient (hp : H.Packed k L c S)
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

def deficit (H : Run V E D R) (L : List (Phase V E)) (r : R) (l : D × Bool → ℝ)
    (u : D × Bool) :=
  max (A * l u - H.G.phi L (H.root r) (H.loc u)) 0

def extraCost (H : Run V E D R) (c : E → ℝ) (L : List (Phase V E)) (r : R)
    (T : Finset (E ⊕ E)) := price (H.G.toll L (H.root r) c) T

omit [Fintype D] [LinearOrder D] in
theorem extra_nn (h : H.G.History H.x.total P c L) (r T) :
    0 ≤ H.extraCost c L r T := sum_nonneg fun _ _ => h.toll_nn _ _

omit [Fintype D] [LinearOrder D] in
lemma deficit_path (h : H.G.History H.x.total P c L) {T}
    (ht : Routing.Route H.tail H.head (H.root r) (H.loc u) T) (l) :
    H.deficit L r l u ≤ H.shortfall c r l u + H.extraCost c L r T := by
  refine max_le ?_ (add_nonneg shortfall_nn (extra_nn h ..))
  have hh : H.extraCost c L r T = price (arcCost c) T - H.G.phi L (H.root r) (H.loc u) := by
    have he := ht.telescope (H.G.phi L (H.root r))
    rw [H.G.phi_root,sub_zero] at he
    unfold extraCost price Network.toll
    rw [sum_sub_distrib]
    exact congrArg (_ - ·) he
  rw [hh,shortfall]
  linarith only [Routing.dist_le (l:=arcCost c) (M:=A * l u) ht]

variable {n : R → D × Bool → ℝ} {w : R → D × Bool → Finset (E ⊕ E) → ℝ}

theorem deficit_row (h : H.G.History H.x.total P c L)
    (hw : H.Maximizing k r (n r) (w r)) (hp : H.Packed k L c S) :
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
    (hw : ∀ r, H.Maximizing k r (n r) (w r)) (hp : H.Packed k L c S) :
    ∑ r, ∑ u ∈ S, n r u * H.deficit L r (H.duration k L r) u ≤
      A * H.widthTotal k L + (H.G.stats H.root H.x c L).excess := by
  refine le_trans (sum_le_sum (s:=univ) (fun r _ => deficit_row h (hw r) hp)) ?_
  rw [sum_add_distrib,← mul_sum,integrate_sum,h.excess H.root |>.symm]
  exact le_rfl

end ForestBCR.Pruning.Run
