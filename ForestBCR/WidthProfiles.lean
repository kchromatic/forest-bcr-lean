import ForestBCR.Rays
import ForestBCR.Width
import ForestBCR.Distance

/-!
# Width profiles from a growth history

This module computes the profiles inserted into the geometric averaging
lemma directly from the vertex parts and the primal point. At level u the
width profile selects the longest surviving label with a sufficiently
large earlier rival. The error profile consists of bad locations and
third-part time of the level owner. Both use right-closed levels.
-/

noncomputable section
namespace ForestBCR
open Finset
open scoped Classical

variable {V E D R I J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype I] [Fintype J]

namespace Network

def observed (L : List (Phase V E)) (P : Finset E) :=
  integrate L (fun A => if P = A then 1 else 0)

omit [Fintype V] in
lemma weight_times (L : List (Phase V E)) (f : Finset E → ℝ) :
    (∑ P, observed L P * f P) = integrate L f := by
  induction L with
  | nil => simp [observed,integrate]
  | cons p L ih =>
    simp only [observed,integrate,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at ih ⊢
    rw [ih]
    simp [mul_ite,ite_mul]

variable {G : Network V E D} {x : E → ℝ} {L : List (Phase V E)}
    {A : Finset E} {c : E → ℝ} {f g : Finset E → ℝ}

omit [Fintype D] [LinearOrder D] in
lemma History.on_phases (hh : G.History x A c L)
    (h : ∀ a ∈ L, f a.prior ≤ g a.prior) : integrate L f ≤ integrate L g := by
  induction hh with
  | done => simp [integrate]
  | @next P c d e L hd _ _ _ ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ (List.mem_cons_self ..)) hd)
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

omit [Fintype V] [Fintype E] in
lemma integrate_on (h : ∀ a ∈ L, f a.prior = g a.prior) :
    integrate L f = integrate L g := by
  apply congrArg List.sum
  exact List.map_congr_left fun p hp => congrArg (p.duration * ·) (h p hp)

omit [Fintype V] [Fintype E] in
lemma integrated_sum (L : List (Phase V E)) (f : Finset E → I → ℝ) :
    integrate L (fun P => ∑ i, f P i) = ∑ i, integrate L (fun P => f P i) := by
  induction L with
  | nil => simp [integrate]
  | cons p L ih =>
    simp only [integrate,List.map_cons,List.sum_cons,mul_sum,sum_add_distrib] at ih ⊢
    rw [ih]

omit [Fintype V] [Fintype D] [LinearOrder D] in
lemma Valid.share_unit {z : Point E D R} {root : R → V} (hv : G.Valid root z)
    (r : R) (i : D) : share z r i ≤ 1 := by
  rw [← hv.mass i]
  exact single_le_sum (f:=z.p i) (fun s _ => hv.p i s) (mem_univ r)
end Network

namespace Geometric
open Network

/-- A signed profile for two endpoints at every phase and position. -/
structure Bands (E I : Type) where
  lo : Finset E → I → ℝ
  hi : Finset E → I → ℝ
  cost : Finset E → I → ℝ
  nn : ∀ P i, 0 ≤ lo P i
  ordered : ∀ P i, lo P i ≤ hi P i
  unit : ∀ P i, hi P i ≤ 1

namespace Bands
variable (d : Bands E I) (L : List (Phase V E))

def steps : Steps ((Finset E × I) ⊕ Finset E × I) where
  height := Sum.elim (fun z => d.hi z.1 z.2) (fun z => d.lo z.1 z.2)
  coeff := Sum.elim (fun z => observed L z.1 * d.cost z.1 z.2)
    (fun z => -(observed L z.1 * d.cost z.1 z.2))
  nn := by
    rintro (z|z)
    · exact (d.nn _ _).trans (d.ordered _ _)
    · exact d.nn _ _
  unit := by
    rintro (z|z)
    · exact d.unit _ _
    · exact (d.ordered _ _).trans (d.unit _ _)

omit [Fintype V] in
lemma area : (d.steps L).area =
    integrate L (fun P => ∑ i, (d.hi P i - d.lo P i) * d.cost P i) := by
  rw [← weight_times]
  simp only [Steps.area,steps,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,← sum_add_distrib,mul_sum]
  exact sum_congr rfl fun P _ => sum_congr rfl fun i _ => by ring

omit [Fintype V] in
lemma at_level (u : ℝ) :
    profile (d.steps L).height (d.steps L).coeff u =
    integrate L (fun P => ∑ i, if d.lo P i < u ∧ u ≤ d.hi P i then d.cost P i else 0) := by
  rw [← weight_times]
  simp only [profile,steps,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Fintype.sum_prod_type,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun P _ => sum_congr rfl fun i _ => ?_
  rcases le_or_gt u (d.lo P i) with h|h
  · simp [atom,h,h.trans (d.ordered P i),not_lt.mpr h]
  · by_cases h' : u ≤ d.hi P i <;> simp [atom,h,h',not_le.mpr h]

end Bands

namespace Steps
variable (d : Steps I) (e : Steps J)

def join : Steps (I ⊕ J) where
  height := Sum.elim d.height e.height
  coeff := Sum.elim d.coeff e.coeff
  nn := by rintro (i|j); exact d.nn i; exact e.nn j
  unit := by rintro (i|j); exact d.unit i; exact e.unit j

lemma area_join : (d.join e).area = d.area + e.area := by
  simp only [area,join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

lemma level_join (u : ℝ) :
    profile (d.join e).height (d.join e).coeff u =
      profile d.height d.coeff u + profile e.height e.coeff u := by
  simp only [profile,join,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

end Steps
end Geometric

namespace Pruning.Run
open Geometric
open Network (Phase share integrate)
variable {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {r : R} {u : ℝ} {t : ℕ} {v : D × Bool}
    {A : Finset E} {c : E → ℝ}


def widthBands (H : Run V E D R) (k : Finset E → Finset V → D) : Bands E R where
  lo := fun _ _ => 0
  hi := fun P r => H.heightP k r P
  cost := fun _ _ => 1
  nn := fun _ _ => le_rfl
  ordered := fun _ _ => peak_nonneg _ _
  unit := by
    intro P r
    unfold heightP
    rcases peak_mem (fun U => base (share H.x r) (k P U)) (H.G.act P)
      with h|⟨U,_,h⟩
    · rw [h]; exact zero_le_one
    · rw [← h]
      exact (min_le_left _ _).trans (H.valid.share_unit r _)

def thirdBands (H : Run V E D R) : Bands E (R × D) where
  lo := fun _ j => base (share H.x j.1) j.2
  hi := fun _ j => H.x.p j.2 j.1
  cost := fun P j => H.G.third P j.2 (H.root j.1)
  nn := fun _ _ => le_min (H.valid.p ..) (peak_nonneg _ _)
  ordered := fun _ _ => min_le_left _ _
  unit := fun _ _ => H.valid.share_unit .. 

def badBands (H : Run V E D R) (k : Finset E → Finset V → D) :
    Bands E (Finset V × R) where
  lo := fun P i => H.x.p (k P i.1) i.2
  hi := fun P i => max (H.x.p (k P i.1) i.2) (min 1 (H.G.toward H.root H.x i.1 i.2))
  cost := fun P i => if i.1 ∈ H.G.act P then 1 else 0
  nn := fun _ _ => H.valid.p ..
  ordered := fun _ _ => le_max_left _ _
  unit := fun _ _ => max_le (H.valid.share_unit ..) (min_le_left _ _)

lemma width_area (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E)) :
    ((H.widthBands k).steps L).area = integrate L (fun P => H.phaseP (k P) P) := by
  rw [Bands.area]
  simp only [widthBands,sub_zero,mul_one]; rfl

lemma third_area (H : Run V E D R) (L : List (Phase V E)) :
    (H.thirdBands.steps L).area = integrate L (H.G.Dphase H.root H.x) := by
  rw [Bands.area]
  simp only [thirdBands,Fintype.sum_prod_type]
  apply Network.integrate_on
  exact fun p _ => sum_congr rfl fun r _ => sum_congr rfl fun i _ => mul_comm _ _

lemma bad_area (hh : H.G.History H.x.total A c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) :
    ((H.badBands k).steps L).area ≤ integrate L (H.G.fCharge H.root H.x) := by
  rw [Bands.area]
  apply hh.on_phases
  intro p hp
  obtain ⟨t,he⟩ := hs.covers p hp
  rw [← he]
  simp only [Network.fCharge,badBands,Fintype.sum_prod_type]
  simp only [mul_ite,mul_one,mul_zero,
    ← ite_sum_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  refine sum_le_sum fun U hu => ?_
  rw [← H.valid.mass (k (H.edges t) U),Network.forward,← sum_sub_distrib]
  exact sum_le_sum fun r _ => sub_le_sub_right (max_le
    (sub_nonneg.mp ((hk t).directedGap hu r)) (min_le_right _ _)) _

def longest (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (r : R) (u : ℝ) :=
  integrate L (fun P => if u ≤ H.heightP k r P then 1 else 0)

def thirdTime (H : Run V E D R) (L : List (Phase V E)) (r : R) (i : D) :=
  integrate L (fun P => H.G.third P i (H.root r))

def badTime (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (r : R) (u : ℝ) :=
  integrate L (fun P => ∑ U ∈ H.G.act P,
    if H.x.p (k P U) r < u ∧ u ≤ H.G.toward H.root H.x U r then 1 else 0)

def owns (p : D → ℝ) (u : ℝ) (i : D) := base p i < u ∧ u ≤ p i

lemma width_level (hu : 0 < u) :
    let d := (H.widthBands k).steps L
    profile d.height d.coeff u = ∑ r, H.longest k L r u := by
  dsimp only
  rw [Bands.at_level,Network.integrated_sum]
  simp only [widthBands,hu,true_and]; rfl

lemma third_level (u : ℝ) :
    let d := H.thirdBands.steps L
    profile d.height d.coeff u =
      ∑ r, ∑ i with owns (share H.x r) u i, H.thirdTime L r i := by
  dsimp only
  rw [Bands.at_level]
  simp only [thirdBands,Fintype.sum_prod_type]
  rw [Network.integrated_sum]
  apply sum_congr rfl
  intro r _
  rw [Network.integrated_sum,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : owns (share H.x r) u i
  · simp only [ite_eq_left hi]; unfold owns at hi; simp only [share] at hi ⊢; simp [hi,thirdTime]
  · simp only [ite_eq_right hi]; unfold owns at hi; simp only [share] at hi ⊢; simp [hi,integrate]

omit [Fintype D] [LinearOrder D] in
lemma bad_level (hu : u ≤ 1) :
    let d := (H.badBands k).steps L
    profile d.height d.coeff u = ∑ r, H.badTime k L r u := by
  dsimp only
  rw [Bands.at_level]
  simp only [badBands,Fintype.sum_prod_type]
  unfold badTime
  rw [← Network.integrated_sum]
  apply Network.integrate_on
  intro p _
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  refine Eq.trans (sum_subset (subset_univ (H.G.act p.prior)) ?_).symm ?_
  · intro U _ hn
    simp [hn]
  refine sum_congr rfl ?_
  intro U hU
  by_cases h : H.x.p (k p.prior U) r < u
  · simp [le_max_iff,not_le.mpr h,h,le_min_iff,hu,hU]
  · simp [h]


end Pruning.Run
end ForestBCR
end
