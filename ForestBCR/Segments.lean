import ForestBCR.RayTree

/-!
# Paying for networks assembled from fractions of physical edges

A point on an edge is represented by a step function of a threshold
in (0,1]. For any finite family of links use the same threshold for
all links and round the points to the endpoints. Some threshold gives
a network of whole edges with no cost increase. The construction also
covers zero lengths and coincident points.
-/
noncomputable section
namespace ForestBCR.Segments
open Network Selection.Levels Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {c : E → ℝ}
    {S T : Finset ℝ} {a b d : ℝ} {I : Type}

def site (v : V) : ℝ → V := fun _ => v
def atEdge (G : Network V E D) (e : E) (x t : ℝ) :=
  if t ≤ x then G.right e else G.left e

def Grid (T : Finset ℝ) : Prop := 1 ∈ T ∧ ∀ t ∈ T, 0 < t ∧ t ≤ 1

theorem Grid.total (h : Grid T) : ∑ t ∈ T, width T t = 1 := by
  rw [sum_width T (fun t ht => (h.2 t ht).1)]
  exact le_antisymm (highest_le (by norm_num) (fun t ht => (h.2 t ht).2))
    (le_max' _ _ (mem_insert_of_mem h.1))

def funds (c : E → ℝ) (b : ℝ) (p : ℝ → Finset E → Prop) : Prop :=
  ∃ S : Finset ℝ, Grid S ∧ ∀ T, Grid T → S ⊆ T → ∃ F : ℝ → Finset E,
    (∑ t ∈ T, width T t * price c (F t)) ≤ b ∧ ∀ t ∈ T, p t (F t)

def link (G : Network V E D) (c : E → ℝ) (b : ℝ) (f g : ℝ → V) :=
  funds c b (fun t X => G.part X (f t) = G.part X (g t))

variable {p q z : ℝ → Finset E → Prop} {f g h : ℝ → V}

theorem funds.choose (w : funds c b p) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ ∃ N, price c N ≤ b ∧ p t N := by
  obtain ⟨S,hs,hh⟩ := w
  obtain ⟨F,hF,hp⟩ := hh _ hs Subset.rfl
  obtain ⟨u,hu,hl⟩ := S.exists_min_image (fun t => price c (F t)) ⟨1,hs.1⟩
  refine ⟨u,(hs.2 u hu).1,(hs.2 u hu).2,F u,?_,hp u hu⟩
  have hh := sum_le_sum (s:=S) fun t ht =>
    mul_le_mul_of_nonneg_left (hl t ht) (width_nn (hs.2 t ht).1.le S)
  rw [← sum_mul,hs.total,one_mul] at hh
  exact hh.trans hF

theorem funds.base (N : Finset E) (hb : price c N ≤ b)
    (hp : ∀ t, 0 < t → t ≤ 1 → p t N) : funds c b p := by
  refine ⟨{1},by simp [Grid],fun T ht _ => ⟨fun _ => N,?_,fun t hm =>
    hp t (ht.2 t hm).1 (ht.2 t hm).2⟩⟩
  rwa [← sum_mul,ht.total,one_mul]

theorem funds.modify (hp : funds c a p) (hab : a ≤ b)
    (hh : ∀ t N, p t N → q t N) : funds c b q := by
  obtain ⟨S,hs,hh'⟩ := hp
  refine ⟨S,hs,fun T ht hst => ?_⟩
  obtain ⟨F,hF,hp⟩ := hh' T ht hst
  exact ⟨F,hF.trans hab,fun t hm => hh _ _ (hp t hm)⟩

theorem funds.join (hc : ∀ e, 0 ≤ c e) (hp : funds c a p) (hq : funds c b q)
    (hab : a + b ≤ d) (hh : ∀ t N M, p t N → q t M → z t (N ∪ M)) :
    funds c d z := by
  obtain ⟨A,ha,hA⟩ := hp
  obtain ⟨B,hb,hB⟩ := hq
  have hg : Grid (A ∪ B) := ⟨mem_union_left _ ha.1,fun t ht =>
    (mem_union.mp ht).elim (ha.2 t) (hb.2 t)⟩
  refine ⟨A ∪ B,hg,fun T ht hsub => ?_⟩
  obtain ⟨F,hF,hp⟩ := hA T ht (subset_union_left.trans hsub)
  obtain ⟨K,hK,hq⟩ := hB T ht (subset_union_right.trans hsub)
  refine ⟨fun t => F t ∪ K t,?_,fun t hm => hh _ _ _ (hp t hm) (hq t hm)⟩
  apply le_trans _ ((add_le_add hF hK).trans hab)
  rw [← sum_add_distrib]
  exact sum_le_sum fun t hm => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (price_union hc ..) (width_nn (ht.2 t hm).1.le _)

theorem enlarge {N M : Finset E} {u v : V} (he : G.part N u = G.part N v) (hs : N ⊆ M) :
    G.part M u = G.part M v :=
  part_eq (part_grow hs v ((mem_part_iff_eq (G.mem_parts N v) _).mpr he))

theorem link.symm (hp : link G c a f g) : link G c a g f :=
  funds.modify hp le_rfl fun _ _ he => he.symm

theorem link.trans (hc : ∀ e, 0 ≤ c e) (hp : link G c a f g) (hq : link G c b g h) :
    link G c (a+b) f h :=
  funds.join hc hp hq le_rfl fun _ _ _ he he' =>
    (enlarge he subset_union_left).trans (enlarge he' subset_union_right)

theorem link.edge (G : Network V E D) (c : E → ℝ) (e : E)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    link G c ((b-a)*c e) (atEdge G e a) (atEdge G e b) := by
  let S := ({1,a,b} : Finset ℝ).filter (0 < ·)
  have hs : Grid S := by
    refine ⟨by simp [S],fun t ht => ⟨(mem_filter.mp ht).2,?_⟩⟩
    have hh := (mem_filter.mp ht).1
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl|rfl <;> linarith
  refine ⟨S,hs,fun T ht hst => ⟨fun t => if a < t ∧ t ≤ b then {e} else ∅,?_,?_⟩⟩
  · have hl (x) (hx : 0 ≤ x) (h : x = a ∨ x = b) :
        x = ∑ t ∈ T, width T t * (if t ≤ x then 1 else 0) := by
      apply layers T (fun t h => (ht.2 t h).1)
      exact hx.eq_or_lt.imp Eq.symm fun hx => hst (mem_filter.mpr
        ⟨by rcases h with rfl|rfl <;> simp,hx⟩)
    have h₁ := hl a ha (.inl rfl)
    have h₂ := hl b (ha.trans hab) (.inr rfl)
    conv_rhs => rw [h₂,h₁,← sum_sub_distrib,sum_mul]
    apply sum_le_sum
    intro t _
    rcases le_or_gt t a with h|h
    · simp [price,h,h.trans hab,not_lt.mpr h]
    by_cases h' : t ≤ b <;> simp [price,h,h',not_le.mpr h]
  · intro t _
    dsimp only [atEdge]
    by_cases h : t ≤ a
    · rw [ite_eq_left h,ite_eq_left (h.trans hab)]
    by_cases h' : t ≤ b
    · rw [ite_eq_right h,ite_eq_left h',ite_eq_left (show a < t ∧ t ≤ b from ⟨not_le.mp h,h'⟩)]
      exact arc_eq (e:=Sum.inl e) (mem_singleton_self _)
    rw [ite_eq_right h,ite_eq_right h']

end ForestBCR.Segments
