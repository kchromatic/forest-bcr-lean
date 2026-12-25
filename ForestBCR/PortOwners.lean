import ForestBCR.PortVacancy
import ForestBCR.PortRouter

/-!
# Parent offers at owner locations

Choose one of the two packed sides at each location. At a root part
the eligible paths are precisely the original A paths of live owners.
At a nonroot large record the chosen supplemental list contains one
eligible demand. At a ray location no owner paths are offered. The
result gives the individual arc capacities and exact total occupancy.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset ForestBCR.Window Routing Params
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D]
    {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {r : R} {P : Finset E} {u : D × Bool}

def far (H : Run V E D R) (r : R) (P : Finset E) (u : D × Bool) :=
  away (H.root r) (H.holder P u)

def windowCapacity (H : Run V E D R) (r : R) (P : Finset E) (u : D × Bool) (e : E ⊕ E) :=
  leaves (H.far r P u) (H.G.src e) (H.G.dst e) * arcs H.x r e

omit [Fintype D] [LinearOrder D] in
lemma window_sum (H : Run V E D R) (r P u) :
    ∑ e, H.windowCapacity r P u e = H.G.toward H.root H.x (H.holder P u) r :=
  arcs_out H.G H.x r _

def seatLoc (l : Lists H.G H.root H.x) (h : Family.Supplements H) (r : R)
    (t : Option (Fin Params.g)) (a : Bool) :=
  if a then (Family.source l h r t).a else (Family.source l h r t).b

def seatPath (l : Lists H.G H.root H.x) (h : Family.Supplements H) (r : R)
    (t : Option (Fin Params.g)) (a : Bool) :=
  if a then (Family.source l h r t).u else (Family.source l h r t).w

structure Seats (l : Lists H.G H.root H.x) (h : Family.Supplements H)
    (r : R) (P : Finset E) (u : D × Bool) where
  tag : Option (Fin Params.g)
  side : Bool
  eligible : Finset D
  valid : ∀ j ∈ eligible, seatLoc l h r tag side j ∈ H.far r P u
  total : ∑ j ∈ eligible, Family.supply H r tag j = H.ownerDeposit r P u
  root : H.root r ∈ H.holder P u → tag = none ∧ side = true ∧ eligible = H.G.separated P
  other : H.root r ∉ H.holder P u → ∀ j ∈ eligible,
    j = u.1 ∧ largeRecord (share H.x r) j ∧ tag = some (Record.colour (share H.x r) j)

  router : Router H.G.src H.G.dst (H.far r P u)

namespace Seats
variable (s : Seats l h r P u)

def traffic := s.router.flow
  (seatPath l h r s.tag s.side) s.eligible

lemma packing :
    Packing H.G.src H.G.dst (arcs H.x r) (H.root r)
      (seatLoc l h r s.tag s.side) (Family.supply H r s.tag)
      (seatPath l h r s.tag s.side) := by
  unfold seatLoc seatPath
  split
  · exact (Family.source l h r s.tag).hu
  exact (Family.source l h r s.tag).hw

lemma load : Ports.Load (H.windowCapacity r P u) s.traffic := s.router.load s.packing _

lemma measure : ∑ j, ∑ e, s.traffic j e = H.ownerDeposit r P u :=
  (s.router.mass s.packing (away_avoids _ _) s.valid).trans s.total

lemma supports (j : D × AP E) (e : E ⊕ E) (he : s.traffic j e ≠ 0) :
    j.1 ∈ s.eligible ∧ e ∈ j.2 ∧ H.G.src e ∈ H.far r P u ∧ H.G.dst e ∉ H.far r P u ∧
    s.traffic j e = seatPath l h r s.tag s.side j.1 j.2 := by
  have hh := (s.router.support (w:=seatPath l h r s.tag s.side) (S:=s.eligible) he).2
  unfold traffic Router.flow at he ⊢
  split at he
  next h' => exact ⟨h'.1,hh.1,hh.2.1,hh.2.2,ite_eq_left h'⟩
  contradiction

lemma ray {k : Finset E → Finset V → D} (hu : u ∈ H.rays k r P) (j e) :
    s.traffic j e = 0 := by
  obtain ⟨_,hr,hl⟩ := mem_filter.mp hu
  by_contra hn
  obtain ⟨he,h'⟩ := s.other hr _ (s.supports _ _ hn).1
  exact hl (he ▸ h'.1)

lemma endpoints (h : Family.Supplements H) (r : R) (u : D × Bool)
    (t : Option (Fin Params.g)) :
    ∃ b, seatLoc l h r t b u.1 = H.loc u := by
  rcases (Family.source l h r t).ends u.1 with ⟨ha,hb⟩|⟨ha,hb⟩
  · cases h : u.2
    · exact ⟨true,by simp [seatLoc,loc,tip,h,ha]⟩
    exact ⟨false,by simp [seatLoc,loc,tip,h,hb]⟩
  · cases h : u.2
    · exact ⟨false,by simp [seatLoc,loc,tip,h,ha]⟩
    exact ⟨true,by simp [seatLoc,loc,tip,h,hb]⟩

theorem exists_seats (l : Lists H.G H.root H.x) (h : Family.Supplements H)
    (ho : H.G.PrefixAt P) (hl : l.outside P) (r : R) (u : D × Bool) :
    Nonempty (Seats l h r P u) := by
  by_cases hr : H.root r ∈ H.holder P u
  · have hh : H.far r P u = (H.G.part P (H.root r))ᶜ := by
      unfold far away; rw [ite_eq_left hr,part_eq hr]; rfl
    refine ⟨⟨none,true,H.G.separated P,?_,?_,fun _ => ⟨rfl,rfl,rfl⟩,fun hn => (hn hr).elim,Router.arbitrary _ _ _⟩⟩
    · intro j hj
      rw [hh]
      exact mem_compl.mpr (hl r j hj)
    rw [ownerDeposit,ite_eq_left hr]
    exact sum_increment (fun i => H.valid.p i r) ho
  by_cases hb : largeRecord (share H.x r) u.1
  · let t := Record.colour (share H.x r) u.1
    obtain ⟨b,he⟩ := endpoints (l:=l) h r u (some t)
    refine ⟨⟨some t,b,{u.1},?_,?_,fun h => (hr h).elim,?_,Router.arbitrary _ _ _⟩⟩
    · intro j hj
      rw [mem_singleton.mp hj,he,far,away,ite_eq_right hr]; exact H.G.self_part ..
    · rw [sum_singleton,ownerDeposit,ite_eq_right hr,Record.weight,ite_eq_left hb]
      unfold Family.supply
      simp only [Record.extra,Record.low,ite_eq_left (show largeRecord (share H.x r) u.1 ∧
        Record.colour (share H.x r) u.1 = t from ⟨hb,rfl⟩)]
      rfl
    · intro _ j hj; rw [mem_singleton.mp hj]; exact ⟨rfl,hb,rfl⟩
  exact ⟨⟨none,false,∅,by simp,by simp [ownerDeposit,Record.weight,hb,hr],
    fun h => (hr h).elim,by simp,Router.arbitrary _ _ _⟩⟩

end Seats
end ForestBCR.Pruning.Run
end
