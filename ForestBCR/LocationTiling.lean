import ForestBCR.Location
import ForestBCR.WidthProfiles

/-!
Each separating part at each distinct prior edge set gives a segment of
the price tree. On a given route the corresponding intervals have
disjoint interiors and total length exactly equal to the route length.
-/
noncomputable section
namespace ForestBCR.Network
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P Q S T : Finset E} {r i j : V} {U W : Finset V}

omit [Fintype V] [Fintype E] in
lemma no_observed (h : ∀ a ∈ L, a.prior ≠ Q) : observed L Q = 0 := by
  have hh : observed L Q = integrate L (fun _ => 0) := integrate_on
    fun a ha => ite_eq_right (h a ha).symm
  simpa [integrate] using hh

omit [Fintype V] [Fintype E] in
lemma seen (h : 0 < observed L Q) : ∃ a ∈ L, a.prior = Q := by
  by_contra! hn
  exact h.ne' (no_observed hn)

omit [Fintype V] [Fintype E] in
lemma integrated_add (L : List (Phase V E)) (f g : Finset E → ℝ) :
    integrate L f + integrate L g = integrate L (fun S => f S + g S) := by
  induction L with
  | nil => simp [integrate]
  | cons p l ih =>
    change p.duration*f p.prior + integrate l f + (p.duration*g p.prior + integrate l g) =
      p.duration*(f p.prior+g p.prior) + integrate l (fun S => f S + g S)
    rw [← ih];ring

namespace History

lemma seen_exact (hist : G.History x P c L) {p : Phase V E} (hp : p ∈ L) :
    observed L p.prior = p.duration := by
  induction hist with
  | done => contradiction
  | @next P c t e L ht hr hz tail ih =>
    have he : e ∉ P := fun h => hr.ne' (rate_zero (filter_subset _ _) h)
    have hne (a : Phase V E) (ha : a ∈ L) : a.prior ≠ P := by
      intro h;exact he (h ▸ tail.prefix ha (mem_insert_self ..))
    change t * (if p.prior = P then 1 else 0) + observed L p.prior = p.duration
    rcases List.mem_cons.mp hp with rfl|hp
    · simp [no_observed hne]
    rw [ite_eq_right (hne p hp),ih hp];ring

lemma seen_nn (hist : G.History x P c L) (Q) : 0 ≤ observed L Q := by
  have h := hist.on_list (f:=fun _ => 0) (g:=fun S => if Q = S then 1 else 0)
    (fun p _ => by split <;> norm_num)
  simpa [observed,integrate] using h

lemma climb_nn (hist : G.History x P c L) (Q i) : 0 ≤ G.climb L Q i := by
  have h := hist.on_list (f:=fun _ => 0) (g:=G.climbRate Q i)
    (fun p _ => by unfold climbRate;split <;> norm_num)
  simpa [climb,integrate] using h

lemma climb_add (_hist : G.History x P c L) (Q i) (h : G.part Q i ∈ G.act Q) :
    G.climb L Q i + observed L Q =
      integrate L (fun T => if T ⊆ Q ∧ G.part T i ∈ G.act T then 1 else 0) := by
  rw [climb,observed,integrated_add]
  refine integrate_on fun p _ => ?_
  by_cases he : Q = p.prior
  · rw [← he];simp [climbRate,h]
  have hh : p.prior ⊂ Q ↔ p.prior ⊆ Q :=
    ⟨fun h => h.1,fun hs => ⟨hs,fun h => he (Subset.antisymm h hs)⟩⟩
  simp [climbRate,hh,he]

lemma climb_order (hist : G.History x P c L) (i) (h : G.part Q i ∈ G.act Q) (h' : Q ⊂ S) :
    G.climb L Q i + observed L Q ≤ G.climb L S i := by
  rw [hist.climb_add Q i h]
  refine hist.on_list fun p _ => ?_
  unfold climbRate
  split
  next hh => rw [ite_eq_left ⟨hh.1.trans_ssubset h',hh.2⟩]
  split <;> norm_num

end History

omit [Fintype E] in
lemma apart (h : S ⊆ Q) (hu : U ∈ G.parts Q) (hi : splits U i r) :
    G.part S i ≠ G.part S r := by
  intro hh
  have h' := (mem_part_iff_eq (G.mem_parts S r) i).mpr hh
  exact hi (nested h (G.mem_parts S r) hu h' (G.self_part ..))

lemma History.both_climbs (hist : G.History x P c L) (hu : G.part Q i ∈ G.act Q)
    (hi : G.part Q i ≠ G.part Q r) (hw : G.part S r ∈ G.act S)
    (hr : G.part S i ≠ G.part S r) :
    G.climb L Q i + observed L Q + (G.climb L S r + observed L S) ≤ G.phi L r i := by
  rw [hist.climb_add _ _ hu,hist.climb_add _ _ hw,integrated_add]
  refine hist.on_list fun p _ => ?_
  by_cases h : G.part p.prior i = G.part p.prior r
  · have aux (T : Finset E) (ht : G.part T i ≠ G.part T r) : ¬p.prior ⊆ T := by
      intro hs;exact ht (part_eq (part_grow hs _
        ((mem_part_iff_eq (G.mem_parts p.prior r) i).mpr h)))
    rw [cutDist_zero _ _ _ _ h.symm]
    simp [aux Q hi,aux S hr]
  rw [cutDist_eq _ _ _ _ (Ne.symm h)]
  split_ifs <;> first | norm_num;done | tauto

lemma History.climb_bound (hist : G.History x P c L) (hu : G.part Q i ∈ G.act Q)
    (hi : G.part Q i ≠ G.part Q r) :
    G.climb L Q i + observed L Q ≤ G.phi L r i := by
  rw [hist.climb_add _ _ hu]
  refine hist.on_list fun p _ => ?_
  split
  next h =>
    have hne : G.part p.prior i ≠ G.part p.prior r := by
      intro hh;exact hi (part_eq (part_grow h.1 _
        ((mem_part_iff_eq (G.mem_parts p.prior r) i).mpr hh)))
    rw [cutDist_eq _ _ _ _ (Ne.symm hne),ite_eq_left h.2]
    split <;> norm_num
  exact G.cut_nn _ _ _

def routeLo (G : Network V E D) (L : List (Phase V E)) (S : Finset E) (U : Finset V) (r i : V) :=
  if r ∈ U then G.phi L r i - (G.climb L S r + observed L S) else G.climb L S i

def routeHi (G : Network V E D) (L : List (Phase V E)) (S : Finset E) (U : Finset V) (r i : V) :=
  G.routeLo L S U r i + observed L S

omit [Fintype E] in
lemma pick_end (hu : U ∈ G.act S) (hi : splits U i r) :
    (r ∈ U → G.part S r = U) ∧ (r ∉ U → G.part S i = U) := by
  have hh := mem_part_iff_eq (mem_filter.mp hu).1
  exact ⟨(hh r).mp,fun hr => (hh i).mp (by by_contra ht;exact hi (iff_of_false ht hr))⟩

lemma History.route_bounds (hist : G.History x P c L) (hu : U ∈ G.act S) (hi : splits U i r) :
    0 ≤ G.routeLo L S U r i ∧ G.routeHi L S U r i ≤ G.phi L r i := by
  have hh := apart (Subset.rfl) (mem_filter.mp hu).1 hi
  unfold routeHi routeLo
  split
  next hr =>
    have hw := (pick_end hu hi).1 hr
    have hg := hist.climb_bound (show G.part S r ∈ G.act S by rwa [hw]) (Ne.symm hh)
    have he : G.phi L i r = G.phi L r i := by
      rw [sep_identity G L r i r,phi_root];simp [stem,integrate,both,splits]
    constructor <;> linarith [hist.climb_nn S r]
  next hr =>
    have hw := (pick_end hu hi).2 hr
    exact ⟨hist.climb_nn _ _,hist.climb_bound (by rwa [hw]) hh⟩

lemma History.route_disjoint (hist : G.History x P c L) (hu : U ∈ G.act Q) (hi : splits U i r)
    (hw : W ∈ G.act S) (hj : splits W i r) (hne : (Q,U) ≠ (S,W))
    (hq : 0 < observed L Q) (hs : 0 < observed L S) :
    G.routeHi L Q U r i ≤ G.routeLo L S W r i ∨ G.routeHi L S W r i ≤ G.routeLo L Q U r i := by
  obtain ⟨p,hp,rfl⟩ := seen hq
  obtain ⟨q,hq',rfl⟩ := seen hs
  have aux (v) (hv : G.part p.prior v = U) (hv' : G.part q.prior v = W) :
      G.climb L p.prior v + observed L p.prior ≤ G.climb L q.prior v ∨
      G.climb L q.prior v + observed L q.prior ≤ G.climb L p.prior v := by
    have hn : p.prior ≠ q.prior := by
      intro h; exact hne (Prod.ext h (by rw [← hv,← hv',h]))
    rcases hist.chain hp hq' with h|h
    · exact .inl (hist.climb_order _ (by rwa [hv]) ⟨h,fun h' => hn (Subset.antisymm h h')⟩)
    exact .inr (hist.climb_order _ (by rwa [hv']) ⟨h,fun h' => hn (Subset.antisymm h' h)⟩)
  have he := apart (Subset.rfl) (mem_filter.mp hu).1 hi
  have hf := apart (Subset.rfl) (mem_filter.mp hw).1 hj
  obtain ⟨h₁,h₂⟩ := pick_end hu hi
  obtain ⟨h₃,h₄⟩ := pick_end hw hj
  unfold routeHi routeLo
  by_cases hr : r ∈ U <;> by_cases ht : r ∈ W <;> simp only [hr,ht,ite_true,ite_false]
  · rcases aux r (h₁ hr) (h₃ ht) with h|h
    · right;linarith
    left;linarith
  · right;exact le_sub_iff_add_le.mpr (hist.both_climbs (by rwa [h₄ ht]) hf (by rwa [h₁ hr]) he)
  · left;exact le_sub_iff_add_le.mpr (hist.both_climbs (by rwa [h₂ hr]) he (by rwa [h₃ ht]) hf)
  exact aux i (h₂ hr) (h₄ ht)

omit [Fintype E] in
lemma Location.position (d : Location G L) (r i : V) :
    d.coord r i = if r ∈ d.part then G.phi L r i - G.climb L d.phase.prior r - d.offset
      else G.climb L d.phase.prior i + d.offset := by
  unfold coord ascending;split <;> ring

def track (G : Network V E D) (L : List (Phase V E)) (r i : V) :=
  Finset.univ.filter fun p : Finset E × Finset V =>
    p.2 ∈ G.act p.1 ∧ splits p.2 i r ∧ 0 < observed L p.1

lemma History.route_total (hist : G.History x P c L) (r i : V) :
    (∑ p ∈ G.track L r i, observed L p.1) = G.phi L r i := by
  rw [track,sum_filter,Fintype.sum_prod_type,phi,← weight_times]
  refine sum_congr rfl fun S _ => ?_
  rw [cutDist,mul_sum]
  have he : G.act S = univ.filter (fun W => W ∈ G.act S) := by ext;simp
  conv_rhs => rw [he,sum_filter]
  refine sum_congr rfl fun W _ => ?_
  rcases (hist.seen_nn S).eq_or_lt with h|h
  · simp [← h]
  by_cases hw : W ∈ G.act S <;> by_cases hi : splits W i r <;> simp [h,hw,hi,side]

end ForestBCR.Network
