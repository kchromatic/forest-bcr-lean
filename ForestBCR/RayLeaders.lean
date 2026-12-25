import ForestBCR.RayAllocation

/-!
# Choosing winning children

A successful full piece that ends at terminal mass and outlives that
mass comes with a passage to its row root. Select the longest such child
in each group. All shorter descendants are then covered by the same
time allowance, including when a group has no live owner.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Family
open Network Finset Window Routing Params Segments
open scoped Classical
variable {V E D R G J T : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [LinearOrder J] [Fintype T]
    {H : Run V E D R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c : E → ℝ} {P : Finset E}
    {d : H.Family G} {D₀ : Finset (D × Bool)} {v : Ray.Tokens J T}
    {l : Lists H.G H.root H.x} {θ : ℝ}

structure Return (z : d.Tags l) (c : E → ℝ) (L : List (Phase V E)) (i : G)
    (u : D × Bool) (w : ℝ) where
  stop : ℝ → V
  pre : link H.G c w (site (H.loc u)) stop
  rest : link H.G c (d.height L i +
    (if (d.owner i).isSome then H.excessPrice L (d.row i) c (z.u i) else 0))
    stop (site (H.root (d.row i)))
  original : d.owner i ≠ none → z.tag i = none
  Apath : ∀ j, d.owner i = some j →
    Route H.G.src H.G.dst (H.root (d.row i)) (l.a (d.row i) j) (z.u i)
  Bpath : ∀ j, d.owner i = some j →
    Route H.G.src H.G.dst (H.root (d.row i)) (l.b (d.row i) j) (z.w i)
  onPath : ∀ j, d.owner i = some j → ∀ θ, 0 < θ → θ ≤ 1 →
    H.G.part ((z.u i).image und) (stop θ) = H.G.part ((z.u i).image und) (H.root (d.row i))

structure Pieces (d : H.Family G) (l : Lists H.G H.root H.x)
    (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ)
    (D₀ : Finset (D × Bool)) (v : Ray.Tokens J T) (θ : ℝ) where
  z : d.Tags l
  f : d.Allocation k L v
  walk : G → D × Bool → ℝ
  failed : G → Finset (D × Bool)
  kept : ∀ i, d.labels i ⊆ D₀
  nn : ∀ i, ∀ u ∈ d.labels i, 0 ≤ f.surplus i u
  price : ∀ i, ∀ u ∈ d.labels i,
    walk i u ≤ (1+θ)*f.long i u + f.surplus i u + B'*f.short i u
  attached : ∀ i, d.Attachment k L c i (z.bill c i) (walk i)
  passage : ∀ i, ∀ u ∈ d.labels i, (attached i).leader u →
    f.full i u → u ∉ failed i → d.height L i < H.rayTime k L (d.row i) u →
    Return z c L i u (walk i u)

namespace Pieces
variable (p : d.Pieces l k L c D₀ v θ)

def leaders (i : G) := (d.labels i).filter fun u =>
  (p.attached i).leader u ∧ p.f.full i u ∧ u ∉ p.failed i ∧
  d.height L i < H.rayTime k L (d.row i) u

def W : Finset G := univ.filter (fun i => (p.leaders i).Nonempty)

def pick (i : G) : D × Bool :=
  if h : (p.leaders i).Nonempty then ((p.leaders i).exists_max_image
    (H.rayTime k L (d.row i)) h).choose else (k ∅ ∅,false)

omit [Fintype T] in
lemma best {i : G} (h : i ∈ p.W) :
    p.pick i ∈ p.leaders i ∧
    ∀ u ∈ p.leaders i, H.rayTime k L (d.row i) u ≤ H.rayTime k L (d.row i) (p.pick i) := by
  have hn := (mem_filter.mp h).2
  rw [pick,dite_eq_left hn]
  exact ((p.leaders i).exists_max_image (H.rayTime k L (d.row i)) hn).choose_spec

def path (i : G) (hi : i ∈ p.W) : Return p.z c L i (p.pick i) (p.walk i (p.pick i)) :=
  let h := mem_filter.mp (p.best hi).1
  p.passage _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

def winners : d.Winners D₀ l :=
  p.z.winners p.W p.pick (fun _ hi => (mem_filter.mp (p.best hi).1).1)
    (fun _ hi => p.kept _ (mem_filter.mp (p.best hi).1).1) (fun i hi => (p.path i hi).original)

def winner_path (i : G) (hi : i ∈ p.W) :
    p.winners.Passage k L c i (p.walk i (p.pick i)) where
  stop := (p.path i hi).stop
  pre := (p.path i hi).pre
  rest := (p.path i hi).rest
  win := fun _ _ => (mem_filter.mp (p.best hi).1).2.2.2.2
  Apath := (p.path i hi).Apath
  Bpath := (p.path i hi).Bpath
  onPath := (p.path i hi).onPath

def extra (i : G) := if i ∈ p.W then p.winners.span k L i - d.height L i else 0
def excess (i : G) := ∑ u ∈ d.labels i, p.f.surplus i u
def short (i : G) := ∑ u ∈ d.labels i, p.f.short i u
def loss (i : G) := ∑ u ∈ d.labels i with u ∈ p.failed i, H.rayTime k L (d.row i) u
def finish (i : G) := d.height L i + p.loss i + p.short i + p.extra i

omit [Fintype T] in
lemma extra_nn (i) : 0 ≤ p.extra i := by
  unfold extra
  split
  next h => exact sub_nonneg.mpr (mem_filter.mp (p.best h).1).2.2.2.2.le
  exact le_rfl

omit [Fintype T] in
lemma loss_nn (i) : 0 ≤ p.loss i :=
  sum_nonneg fun _ hu => (p.f.time_pos _ _ (mem_filter.mp hu).1).le

omit [Fintype T] in
lemma short_nn (i u) (hu : u ∈ d.labels i) : 0 ≤ p.f.short i u := by
  unfold Allocation.short
  split; exact le_rfl; exact (p.f.time_pos i u hu).le

omit [Fintype T] in
lemma partial_nn (i) : 0 ≤ p.short i := sum_nonneg (p.short_nn i)

omit [Fintype T] in
lemma owner_finish (i) : d.height L i ≤ p.finish i :=
  (le_add_of_nonneg_right (p.loss_nn i)).trans ((le_add_of_nonneg_right
    (p.partial_nn i)).trans (le_add_of_nonneg_right (p.extra_nn i)))

omit [Fintype T] in
lemma height_nn (hist : H.G.History H.x.total P c L) (i) : 0 ≤ d.height L i := by
  unfold height
  split
  · exact le_rfl
  next j h =>
    have hh := hist.monotone (f:=fun _ => 0)
      (g:=fun A => H.G.delay A j) (by intro A; unfold delay;split <;> simp)
    simpa [integrate,meetTime] using hh

omit [Fintype T] in
lemma ray_finish (hist : H.G.History H.x.total P c L) (i) :
    ∀ u ∈ d.labels i, H.rayTime k L (d.row i) u ≤ p.finish i := by
  refine (p.attached i).duration ?_
  intro u hu hh
  have hn := height_nn (d:=d) hist i
  have hl := p.loss_nn i
  have hs := p.partial_nn i
  have he := p.extra_nn i
  unfold finish
  by_cases hf : p.f.full i u
  · by_cases h : u ∈ p.failed i
    · have h₁ : H.rayTime k L (d.row i) u ≤ p.loss i := single_le_sum
        (fun _ hm => (p.f.time_pos _ _ (mem_filter.mp hm).1).le) (mem_filter.mpr ⟨hu,h⟩)
      linarith only [hn,hs,he,h₁]
    rcases le_or_gt (H.rayTime k L (d.row i) u) (d.height L i) with h'|h'
    · exact h'.trans (p.owner_finish i)
    have hu' : u ∈ p.leaders i := mem_filter.mpr ⟨hu,hh,hf,h,h'⟩
    have hi : i ∈ p.W := mem_filter.mpr ⟨mem_univ _,u,hu'⟩
    have hm : H.rayTime k L (d.row i) u ≤ p.winners.span k L i := (p.best hi).2 _ hu'
    rw [extra,ite_eq_left hi]
    linarith only [hm,hl,hs]
  have h₁ : p.f.short i u ≤ p.short i := single_le_sum (p.short_nn i) hu
  rw [Allocation.short,ite_eq_right hf] at h₁
  linarith only [h₁,hn,hl,he]

end Pieces
end ForestBCR.Pruning.Run.Family
end
