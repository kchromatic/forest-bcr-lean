import ForestBCR.RayTree

/-!
Regular locations of the price tree, with their actual phase, active part
and within-phase offset. The coordinate along a route is computed from its
initial climb, or by subtracting the root's climb in the reverse direction.
The projection of a graph vertex is strictly on the side prescribed by the
cut. In particular no graph vertex projects to a regular location.
-/

noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P Q : Finset E} {r i j a b : V} {U : Finset V}

structure Location (G : Network V E D) (L : List (Phase V E)) where
  phase : Phase V E
  part : Finset V
  offset : ℝ
  onList : phase ∈ L
  active : part ∈ G.act phase.prior
  pos : 0 < offset
  interior : offset < phase.duration

def climbRate (G : Network V E D) (Q : Finset E) (i : V) (S : Finset E) :=
  if S ⊂ Q ∧ G.part S i ∈ G.act S then (1:ℝ) else 0

def climb (G : Network V E D) (L : List (Phase V E)) (Q : Finset E) (i : V) :=
  integrate L (G.climbRate Q i)

def Location.ascending (d : Location G L) (i : V) := G.climb L d.phase.prior i + d.offset
def Location.coord (d : Location G L) (r i : V) :=
  if r ∈ d.part then G.phi L r i - d.ascending r else d.ascending i

omit [Fintype V] in
lemma integrated_sub (L : List (Phase V E)) (f g : Finset E → ℝ) :
    integrate L f - integrate L g = integrate L (fun S => f S - g S) := by
  induction L with
  | nil => simp [integrate]
  | cons p l ih =>
    change p.duration*f p.prior + integrate l f - (p.duration*g p.prior + integrate l g) =
      p.duration*(f p.prior-g p.prior) + integrate l (fun S => f S - g S)
    rw [← ih];ring

lemma advance_rate (G : Network V E D) (P : Finset E) (r i j : V) :
    G.cutDist P r i - (∑ W ∈ G.act P,both W r i j) =
      ∑ W ∈ G.act P, if splits W i r ∧ ¬ splits W j r then (1:ℝ) else 0 := by
  rw [cutDist,← sum_sub_distrib]
  refine sum_congr rfl fun W _ => ?_
  by_cases h : splits W i r <;> by_cases k : splits W j r <;> norm_num [h,k,both,side]

lemma projection_swap (G : Network V E D) (L : List (Phase V E)) (r i j : V) :
    G.projection L r i j + G.projection L i r j = G.phi L r i := by
  have he := G.sep_identity L r i j
  have hf := G.sep_identity L i r j
  have hg := G.sep_identity L r i r
  have hh : G.stem L r i r = 0 := by simp [stem,integrate,both,splits]
  rw [hh,phi_root] at hg
  unfold projection; linarith

variable [Fintype E]
lemma History.charge_at (hist : G.History x P c L) (q : Phase V E) (hq : q ∈ L) :
    q.duration ≤ integrate L (fun S => if S = q.prior then (1:ℝ) else 0) := by
  induction hist with
  | done => contradiction
  | @next P c t e L ht hp hz tail ih =>
    change q.duration ≤ t * (if P = q.prior then (1:ℝ) else 0) +
      integrate L (fun S => if S = q.prior then (1:ℝ) else 0)
    rcases List.mem_cons.mp hq with rfl|h
    · have hnn := tail.on_list (f:=fun _ => 0)
        (g:=fun S => if S = P then 1 else 0) (fun _ _ => by split <;> norm_num)
      simpa [integrate] using hnn
    exact le_add_of_nonneg_of_le (mul_nonneg ht (by split <;> norm_num)) (ih h)

namespace Location
variable (d : Location G L) (hist : G.History x P c L)
include hist

theorem before (hi : i ∈ d.part) (hr : r ∉ d.part) (hj : j ∈ d.part) :
    G.projection L r i j ≤ G.climb L d.phase.prior i := by
  rw [projection,phi,stem,integrated_sub]
  refine hist.on_list fun p hp => ?_
  rw [advance_rate]
  by_cases he : ∃ W ∈ G.act p.prior, splits W i r ∧ ¬ splits W j r
  · have aux (W) (hw : W ∈ G.act p.prior) (ha : splits W i r ∧ ¬ splits W j r) :
        p.prior ⊂ d.phase.prior ∧ G.part p.prior i = W := by
      have hw' := (mem_filter.mp hw).1
      have hu := (mem_filter.mp d.active).1
      have hn : ¬d.phase.prior ⊆ p.prior := by
        intro h
        exact ha.1 ((nested h hu hw' hi hj).trans (not_not.mp ha.2))
      have hs := (hist.chain hp d.onList).resolve_right hn
      refine ⟨⟨hs,hn⟩,(mem_part_iff_eq hw' _).mp ?_⟩
      by_contra ht
      have hr' : r ∈ W := by
        by_contra h;exact ha.1 (iff_of_false ht h)
      have hj' := (not_not.mp ha.2).mpr hr'
      exact hr ((nested hs hw' hu hj' hr').mp hj)
    obtain ⟨W,hw,ha⟩ := he
    obtain ⟨hs,hu⟩ := aux W hw ha
    rw [sum_eq_single W]
    · simp [climbRate,hs,hu,hw,ha]
    · intro Z hz hn
      exact ite_eq_right (fun h => hn ((aux Z hz h).2.symm.trans hu))
    simp [hw]
  · have hh : ∀ W ∈ G.act p.prior, ¬ (splits W i r ∧ ¬ splits W j r) :=
      fun W hw h => he ⟨W,hw,h⟩
    rw [sum_eq_zero (fun W hw => ite_eq_right (hh W hw))]
    unfold climbRate;split <;> norm_num

theorem after (hi : i ∈ d.part) (hr : r ∉ d.part) (hj : j ∉ d.part) :
    G.climb L d.phase.prior i + d.phase.duration ≤ G.projection L r i j := by
  let Q := d.phase.prior
  let f (S : Finset E) := S ⊆ Q ∧ G.part S i ∈ G.act S
  refine le_trans ?_ (hist.separate_projection (f:=f) ?_)
  · apply (add_le_add le_rfl (hist.charge_at _ d.onList)).trans
    rw [← le_sub_iff_add_le,climb,integrated_sub]
    refine hist.on_list fun p _ => ?_
    have he : G.part Q i = d.part := (mem_part_iff_eq (mem_filter.mp d.active).1 _).mp hi
    by_cases h : p.prior = Q
    · have hu : d.part ∈ G.act Q := d.active
      simp only [show d.phase.prior = Q from rfl,climbRate,h,f,he,hu];norm_num
    have hh : p.prior ⊂ Q ↔ p.prior ⊆ Q := ⟨fun h => h.1,fun hs => ⟨hs,
      fun h' => h (Subset.antisymm hs h')⟩⟩
    simp only [show d.phase.prior = Q from rfl,climbRate,h,f,hh,ite_false,sub_zero]
    split <;> norm_num
  · intro p _ h
    have hu := (mem_filter.mp d.active).1
    have hw := G.mem_parts p.prior i
    exact ⟨h.2,fun hh => hr ((nested h.1 hw hu (G.self_part ..) hh).mp hi),
      fun hh => hj ((nested h.1 hw hu (G.self_part ..) hh).mp hi)⟩

theorem side (hi : splits d.part i r) (v) :
    (splits d.part v r → G.projection L r i v < d.coord r i) ∧
    (¬splits d.part v r → d.coord r i < G.projection L r i v) := by
  by_cases hr : r ∈ d.part
  · have hi' : i ∉ d.part := fun h => hi (iff_of_true h hr)
    have hh := G.projection_swap L r i v
    rw [coord,ite_eq_left hr,ascending]
    constructor
    · intro hv
      have hv' : v ∉ d.part := fun h => hv (iff_of_true h hr)
      linarith only [hh,d.after hist hr hi' hv',d.interior]
    · intro hv
      have hv' := (not_not.mp hv).mpr hr
      linarith only [hh,d.before hist hr hi' hv',d.pos]
  · have hi' : i ∈ d.part := by by_contra h;exact hi (iff_of_false h hr)
    rw [coord,ite_eq_right hr,ascending]
    constructor
    · intro hv
      have hv' : v ∈ d.part := by by_contra h;exact hv (iff_of_false h hr)
      exact lt_of_le_of_lt (d.before hist hi' hr hv') (lt_add_of_pos_right _ d.pos)
    · intro hv
      have hv' : v ∉ d.part := fun h => hr ((not_not.mp hv).mp h)
      exact lt_of_lt_of_le (add_lt_add_right d.interior _) (d.after hist hi' hr hv')

theorem order (hi : splits d.part i r) (v) :
    (G.projection L r i v < d.coord r i ↔ splits d.part v r) ∧
    (d.coord r i < G.projection L r i v ↔ ¬splits d.part v r) := by
  obtain ⟨hl,hr⟩ := d.side hist hi v
  exact ⟨⟨fun h => by by_contra hn;exact h.not_ge (hr hn).le,hl⟩,
    ⟨fun h hv => h.not_ge (hl hv).le,hr⟩⟩

theorem interior_coord (hi : splits d.part i r) :
    0 < d.coord r i ∧ d.coord r i < G.phi L r i := by
  have hh := (d.side hist hi i).1 hi
  rw [projection,stem_self,sub_self] at hh
  have ht := (d.side hist hi r).2 (by simp [splits])
  rw [projection] at ht
  exact ⟨hh,ht.trans_le (sub_le_self _ (hist.stem_lower ..))⟩

def depth (d : Location G L) (r i : V) := G.phi L r i - d.coord r i

theorem depth_eq (hi : splits d.part i r) (hj : splits d.part j r) :
    d.depth r i = d.depth r j := by
  by_cases hr : r ∈ d.part
  · simp [depth,coord,hr]
  have hi' : i ∈ d.part := by by_contra h;exact hi (iff_of_false h hr)
  have hj' : j ∈ d.part := by by_contra h;exact hj (iff_of_false h hr)
  have hh : G.phi L r i - G.phi L r j = G.climb L d.phase.prior i - G.climb L d.phase.prior j := by
    rw [phi,phi,climb,climb,integrated_sub,integrated_sub]
    have he (p : Phase V E) (hp : p ∈ L) :
        G.cutDist p.prior r i - G.cutDist p.prior r j =
        G.climbRate d.phase.prior i p.prior - G.climbRate d.phase.prior j p.prior := by
      have hu := (mem_filter.mp d.active).1
      by_cases hs : p.prior ⊂ d.phase.prior
      · have aux (v) (hv : v ∈ d.part) : G.part p.prior r ≠ G.part p.prior v := by
          intro h
          have hr' := (mem_part_iff_eq (G.mem_parts p.prior v) r).mpr h
          exact hr ((nested hs.1 (G.mem_parts p.prior v) hu (G.self_part ..) hr').mp hv)
        rw [cutDist_eq _ _ _ _ (aux i hi'),cutDist_eq _ _ _ _ (aux j hj')]
        simp [climbRate,hs]
      have h : d.phase.prior ⊆ p.prior := by
        rcases hist.chain d.onList hp with h|h
        · exact h
        by_contra hn;exact hs ⟨h,hn⟩
      have hh' : G.cutDist p.prior r i = G.cutDist p.prior r j := by
        refine sum_congr rfl fun W hw => ?_
        have hh₁ := nested h hu (mem_filter.mp hw).1 hi' hj'
        by_cases hj₁ : j ∈ W <;> by_cases hr₁ : r ∈ W <;> simp [ForestBCR.side,splits,hh₁,hj₁,hr₁]
      simp [climbRate,hs,hh']
    exact le_antisymm (hist.on_list fun p hp => (he p hp).le)
      (hist.on_list fun p hp => (he p hp).ge)
  simp only [depth,coord,hr,ite_false,ascending];linarith

theorem stem_side (hi : splits d.part i r) (v) :
    (splits d.part v r → d.depth r i < G.stem L r i v) ∧
    (¬splits d.part v r → G.stem L r i v < d.depth r i) := by
  obtain ⟨hl,hr⟩ := d.side hist hi v
  unfold projection at *
  unfold depth
  exact ⟨fun h => by linarith only [hl h],fun h => by linarith only [hr h]⟩

end Location
end ForestBCR.Network
