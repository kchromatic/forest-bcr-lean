import ForestBCR.PortLoss

/-!
# Lifting a fractional matching to physical groups

Each atom is either a portion of one ray token or a whole paired path.
A group is a fiber over one terminal atom. Marginals of the lift recover
all costs and capacities when the fibers are summed.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R G U I T J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype G] [Fintype U] [Fintype I] [Fintype T]
    [LinearOrder J] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {S : Finset (D × Bool)}

structure Plan (H : Run V E D R) (l : Lists H.G H.root H.x)
    (k : Finset E → Finset V → D) (L : List (Phase V E)) (S : Finset (D × Bool))
    (v : Ray.Tokens J T) (I U : Type) [Fintype U] where
  d : Ray.Matching I U
  row : U → R
  loc : U → D × Bool
  owner : U → Option D
  token : U → Option T
  extra : Family.Supplements H
  tag : U → Option (Fin Params.g)
  left : U → AP E
  right : U → AP E
  own : ∀ x, owner x ≠ none → d.terminal x
  same : ∀ x y, 0 < d.take x y → row x = row y
  name : ∀ x y, owner x = none → owner y = none → row x = row y →
    loc x = loc y → d.label x = d.label y
  supply : ∀ r j, ∑ x with row x = r ∧ owner x = some j, d.mass x ≤
    increment (share H.x r) j + Record.extraMass (share H.x r) j
  rays : ∀ r u, ∑ x with owner x = none ∧ row x = r ∧ loc x = u, d.mass x ≤ H.mass r u
  priceA : ∀ r j a Q, ∑ x with (row x = r ∧ owner x = some j ∧ tag x = a) ∧ left x = Q,
    d.mass x = (Family.source l extra r a).u j Q
  priceB : ∀ r j a Q, ∑ x with (row x = r ∧ owner x = some j ∧ tag x = a) ∧ right x = Q,
    d.mass x = (Family.source l extra r a).w j Q
  occurrences : ∀ t, ∑ x with owner x = none ∧ token x = some t, d.mass x = v.mass t
  time : ∀ x, owner x = none → ∃ t,
    token x = some t ∧ (v.v t).l = H.rayTime k L (row x) (loc x)
  kept : ∀ x, owner x = none → loc x ∈ S

namespace Plan
variable {p : H.Plan l k L S v I U}

structure Fibres (p : H.Plan l k L S v I U) (G : Type) [Fintype G] where
  members : G → Finset U
  mass : G → ℝ
  pos : ∀ g, 0 < mass g
  valid : ∀ g, p.d.Valid (members g)
  marginal : ∀ x, ∑ g with x ∈ members g, mass g = p.d.mass x

omit [Fintype T] in
theorem split (p : H.Plan l k L S v I U) :
    ∃ (G : Type) (_ : Fintype G), Nonempty (p.Fibres G) := by
  obtain ⟨G,inst,m,w,hp,hv,hm⟩ := p.d.split
  exact ⟨G,inst,⟨⟨m,w,hp,hv,hm⟩⟩⟩

namespace Fibres
variable (f : p.Fibres G)
omit [Fintype I] [Fintype T] in
section

def leader (g : G) := (f.valid g).2.choose

lemma mem (g) : f.leader g ∈ f.members g := (f.valid g).2.choose_spec.1

lemma stop (g) : p.d.terminal (f.leader g) := (f.valid g).2.choose_spec.2.1

lemma step {g : G} {x : U} (hx : x ∈ f.members g) (hn : x ≠ f.leader g) :
    ¬p.d.terminal x ∧ p.d.height (p.d.label x) < p.d.height (p.d.label (f.leader g)) ∧
    ∃ y ∈ f.members g, 0 < p.d.take y x :=
  (f.valid g).2.choose_spec.2.2 x hx hn

lemma unique {g : G} {x : U} (hx : x ∈ f.members g) (ht : p.d.terminal x) :
    x = f.leader g := by by_contra hn; exact (f.step hx hn).1 ht

lemma row {g : G} {x : U} (hx : x ∈ f.members g) :
    p.row x = p.row (f.leader g) := by
  by_contra h
  let A := (f.members g).filter (fun u => p.row u ≠ p.row (f.leader g))
  obtain ⟨u,hu,hm⟩ := A.exists_max_image (fun u => p.d.height (p.d.label u))
    ⟨x,mem_filter.mpr ⟨hx,h⟩⟩
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨y,hy,hp⟩ := (f.step hu (fun he => hn (congrArg p.row he))).2.2
  exact (p.d.support _ _ hp).2.2.not_ge
    (hm y (mem_filter.mpr ⟨hy,fun he => hn ((p.same _ _ hp).symm.trans he)⟩))

lemma each {g : G} {x : U} (hx : x ∈ f.members g) :
    f.mass g ≤ p.d.mass x := by
  rw [← f.marginal]
  exact single_le_sum (fun i _ => (f.pos i).le) (mem_filter.mpr ⟨mem_univ _,hx⟩)

def rays (g : G) := (f.members g).filter fun x => p.owner x = none
def labels (g : G) := (f.rays g).image p.loc

lemma inj (g) : Set.InjOn p.loc ↑(f.rays g) := by
  intro x hx y hy he
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact (f.valid g).1 hx hy (p.name _ _ hx' hy' ((f.row hx).trans (f.row hy).symm) he)

def atom (g : G) (u : D × Bool) :=
  if h : u ∈ f.labels g then (mem_image.mp h).choose else f.leader g

lemma atom_spec (g u) (hu : u ∈ f.labels g) :
    f.atom g u ∈ f.members g ∧ p.owner (f.atom g u) = none ∧ p.loc (f.atom g u) = u := by
  have hh := (mem_image.mp hu).choose_spec
  rw [atom,dite_eq_left hu]
  exact ⟨(mem_filter.mp hh.1).1,(mem_filter.mp hh.1).2,hh.2⟩

lemma atom_eq {g : G} {x : U} (hx : x ∈ f.rays g) : f.atom g (p.loc x) = x := by
  obtain ⟨ha,hb,hc⟩ := f.atom_spec _ _ (mem_image_of_mem _ hx)
  exact f.inj g (mem_filter.mpr ⟨ha,hb⟩) hx hc

lemma all_sum (F : U → ℝ) :
    ∑ i, f.mass i * (∑ x ∈ f.members i, F x) = ∑ x, p.d.mass x * F x := by
  have he (g) : ∑ x ∈ f.members g, F x = ∑ x, if x ∈ f.members g then F x else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [he,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← f.marginal,sum_mul,sum_filter]
  exact sum_congr rfl fun g _ => by split <;> simp


lemma at_leaders (F : U → Prop) [DecidablePred F] (hF : ∀ x, F x → p.owner x ≠ none) :
    ∑ i with F (f.leader i), f.mass i = ∑ x with F x, p.d.mass x := by
  have hh := f.all_sum (fun x => if F x then 1 else 0)
  rw [sum_filter,sum_filter]
  simp only [mul_ite,mul_one,mul_zero] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (f.leader i) (f.mem i)]
  · split <;> simp
  intro x hx hn
  exact ite_eq_right fun h => hn (f.unique hx (p.own x (hF x h)))

lemma at_rays (F : U → ℝ) :
    ∑ i, f.mass i * (∑ u ∈ f.labels i, F (f.atom i u)) =
    ∑ x with p.owner x = none, p.d.mass x * F x := by
  have hh := f.all_sum (fun x => if p.owner x = none then F x else 0)
  simp only [mul_ite,mul_zero,← sum_filter] at hh
  refine Eq.trans ?_ hh
  refine sum_congr rfl fun i _ => congrArg (f.mass i * ·) ?_
  rw [labels,sum_image (f.inj i)]
  exact sum_congr rfl fun x hx => by rw [f.atom_eq hx]

lemma cap (r u) : ∑ i with p.row (f.leader i) = r ∧ u ∈ f.labels i, f.mass i ≤ H.mass r u := by
  have hh := f.at_rays (fun x => if p.row x = r ∧ p.loc x = u then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_filter] at hh
  refine le_trans (le_of_eq (Eq.trans ?_ hh)) (p.rays r u)
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  have he (v) (hv : v ∈ f.labels i) :
      (if p.row (f.atom i v) = r ∧ p.loc (f.atom i v) = u then (1:ℝ) else 0) =
      (if p.row (f.leader i) = r ∧ v = u then 1 else 0) := by
    obtain ⟨ha,_,hb⟩ := f.atom_spec i _ hv
    rw [hb,f.row ha]
  rw [sum_filter,sum_congr rfl he]
  by_cases h : p.row (f.leader i) = r <;> simp [h,mul_ite]

def family : H.Family G where
  row i := p.row (f.leader i)
  labels := f.labels
  owner i := p.owner (f.leader i)
  mass := f.mass
  nn i := (f.pos i).le
  free i hi := by
    let x := f.leader i
    have hh : p.d.mass x ≤ H.mass (p.row x) (p.loc x) := le_trans
      (single_le_sum (fun u _ => p.d.amount u) (mem_filter.mpr ⟨mem_univ _,hi,rfl,rfl⟩))
      (p.rays _ _)
    exact (f.each (f.mem i)).trans (hh.trans ((H.valid.share_unit _ _).trans (by norm_num)))
  rays := f.cap
  pairs r j := (f.at_leaders (fun x => p.row x = r ∧ p.owner x = some j)
    (fun x hx => by simp [hx.2])).trans_le (p.supply r j)

def tags : f.family.Tags l where
  extra := p.extra
  tag i := p.tag (f.leader i)
  u i := p.left (f.leader i)
  w i := p.right (f.leader i)
  left r j a Q := (f.at_leaders
    (fun x => (p.row x = r ∧ p.owner x = some j ∧ p.tag x = a) ∧ p.left x = Q)
    (fun x hx => by simp [hx.1.2.1])).trans (p.priceA r j a Q)
  right r j a Q := (f.at_leaders
    (fun x => (p.row x = r ∧ p.owner x = some j ∧ p.tag x = a) ∧ p.right x = Q)
    (fun x hx => by simp [hx.1.2.1])).trans (p.priceB r j a Q)

lemma time (i u) (hu : u ∈ f.labels i) :
    ∃ t, p.token (f.atom i u) = some t ∧ (v.v t).l = H.rayTime k L (p.row (f.leader i)) u := by
  obtain ⟨hx,hx',he⟩ := f.atom_spec _ _ hu
  obtain ⟨t,ht,hh⟩ := p.time _ hx'
  rw [he,f.row hx] at hh
  exact ⟨t,ht,hh⟩

def allocation : f.family.Allocation k L v where
  token i u := p.token (f.atom i u)
  duration := f.time
  issued t := by
    have hh := f.at_rays (fun x => if p.token x = some t then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_filter,sum_const,nsmul_eq_mul] at hh
    exact hh.trans (p.occurrences t)

end
end Fibres
end Plan
end ForestBCR.Pruning.Run
end
