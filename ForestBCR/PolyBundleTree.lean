import ForestBCR.PolyBundleRound

/-! # Connectivity and payment for the assembled physical networks -/
namespace ForestBCR.Poly.Bundle
open Finset Network Pruning Segments
open scoped Classical
noncomputable section

variable {V E D R U I J T B : Type} [Fintype V] [Fintype E] [Fintype D]
    [LinearOrder D] [Fintype R] [Fintype U] [Fintype B] [LinearOrder J]
    {H : Run V E D R} {l : Window.Lists H.G H.root H.x}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {S : Finset (D × Bool)} {c : E → ℝ} {θ : ℝ}
    {p : H.Plan l k L S v I U} (f : p.Fibres B) (z : p.Routes c θ)

def toll (x : U) : ℝ := if p.owner x = none then z.cost x else p.bill c x

structure Reached (z : p.Routes c θ) (x : U) (t : ℝ) (N : Finset E) : Prop where
  owner : ∀ u : D × Bool, p.owner x = some u.1 → H.holder N u = H.G.part N (z.stop x t)
  ray : p.owner x = none → H.holder N (p.loc x) = H.G.part N (z.stop x t)
  offer : ∀ g ∈ z.offer x, H.G.part N (g t) = H.G.part N (z.stop x t)

theorem Reached.enlarge {x : U} {t : ℝ} {N N' : Finset E}
    (h : Reached z x t N) (hs : N ⊆ N') : Reached z x t N' :=
  ⟨fun _ hu => Segments.enlarge (h.owner _ hu) hs,
    fun hv => Segments.enlarge (h.ray hv) hs,fun _ hg => Segments.enlarge (h.offer _ hg) hs⟩

theorem bill (i : B) : ∑ x ∈ f.members i, toll z x = (f.pieces z).bill i := by
  have he (x : U) : toll z x = p.bill c x + (if p.owner x = none then z.cost x else 0) := by
    by_cases h : p.owner x = none <;> simp [toll,Run.Plan.bill,h]
  rw [sum_congr rfl fun x _ => he x,sum_add_distrib,← sum_filter]
  rw [sum_eq_single_of_mem (f.leader i) (f.mem i)]
  · change p.bill c (f.leader i) + ∑ x ∈ f.rays i, z.cost x =
      p.bill c (f.leader i) + ∑ u ∈ f.labels i, z.cost (f.atom i u)
    rw [Run.Plan.Fibres.labels,sum_image (f.inj i)]
    exact congrArg (_ + ·) (sum_congr rfl fun x hx => by rw [f.atom_eq hx])
  intro x hx hn
  have hv : p.owner x = none := by
    by_contra ht
    exact hn (f.unique hx (p.own x ht))
  exact ite_eq_left hv

theorem connects (i : B) (t : ℝ) (N : Finset E)
    (h : ∀ x ∈ f.members i, Reached z x t N) : H.connects N (f.family.tree i) := by
  have hh (x : U) (hx : x ∈ f.members i) :
      H.G.part N (z.stop x t) = H.G.part N (z.stop (f.leader i) t) := by
    by_contra hn
    let A := (f.members i).filter fun u => H.G.part N (z.stop u t) ≠ H.G.part N (z.stop (f.leader i) t)
    obtain ⟨u,hu,hm⟩ := A.exists_max_image (fun u => p.d.height (p.d.label u))
      ⟨x,mem_filter.mpr ⟨hx,hn⟩⟩
    obtain ⟨hu,hu'⟩ := mem_filter.mp hu
    obtain ⟨v,hv,hp⟩ := (f.step hu (fun he => hu' (by rw [he]))).2.2
    have he := (h v hv).offer _ (z.takes _ _ hp).1
    exact (p.d.support _ _ hp).2.2.not_ge
      (hm _ (mem_filter.mpr ⟨hv,fun he' => hu' (he.trans he')⟩))
  have hs u (hu : u ∈ f.family.tree i) : H.holder N u = H.G.part N (z.stop (f.leader i) t) := by
    rcases mem_union.mp hu with hm|hm
    · obtain ⟨hx,hv,he⟩ := f.atom_spec i u hm
      exact (congrArg (H.holder N) he.symm).trans (((h _ hx).ray hv).trans (hh _ hx))
    exact (h _ (f.mem i)).owner _ (mem_filter.mp hm).2
  exact fun u hu w hw => (hs _ hu).trans (hs _ hw).symm

end
end ForestBCR.Poly.Bundle
