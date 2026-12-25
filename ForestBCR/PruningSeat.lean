import ForestBCR.PruningOriginal

/-!
Contacts are matched through an actual common directed arc. For each
location use one side of all the paired paths, selecting the side that
contains the primary endpoint at a nonroot location.
-/
noncomputable section
namespace ForestBCR.Ext
open Finset Network Routing Selection Window Pruning.Run
open scoped Classical
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [LinearOrder D] [Fintype R]
    {H : Pruning.Run V E D R} {L : List (Phase V E)} {P : Finset E}
    {k : Finset E → Finset V → D} {c : E → ℝ} {r : R} {i : D}
    {U : Finset V} {t : ℕ} {u : D × Bool}
    {n : R → D × Bool → ℝ} {w : R → D × Bool → AP E → ℝ}
variable (d : Lists H.G H.root H.x)

def shore (H : Pruning.Run V E D R) (r : R) (U : Finset V) :=
  if H.root r ∈ U then Uᶜ else U

def entrance (H : Pruning.Run V E D R) (r : R) (U : Finset V) (e : E ⊕ E) :=
  Pruning.leaves (shore H r U) (H.tail e) (H.head e) * H.arc r e

def sideA (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (r : R) (P : Finset E) (U : Finset V) := H.root r ∈ U ∨ d.a r (k P U) ∈ U

def seat (d : Lists H.G H.root H.x) (k : Finset E → Finset V → D)
    (r : R) (P : Finset E) (U : Finset V) (y : D × Pair E) (e : E ⊕ E) :=
  if y.1 ∈ H.G.separated P ∧ ticket H.tail H.head (shore H r U)
      (if sideA d k r P U then y.2.1 else y.2.2) e then wt d r y.1 y.2 else 0

omit [Fintype D] [LinearOrder D] in
lemma free (H : Pruning.Run V E D R) (r U) : H.root r ∉ shore H r U := by
  by_cases h : H.root r ∈ U <;> simp [shore,h]

omit [Fintype D] [LinearOrder D] in
lemma oriented {v} : v ∈ shore H r U ↔ splits U v (H.root r) := by
  by_cases h : H.root r ∈ U <;> simp [shore,splits,h]

lemma seat_sum (k r P U i e) :
    ∑ j : Pair E, seat d k r P U (i,j) e =
      if sideA d k r P U then
        ∑ T, traffic H.tail H.head (shore H r U) (d.u r) (H.G.separated P) (i,T) e
      else ∑ T, traffic H.tail H.head (shore H r U) (d.w r) (H.G.separated P) (i,T) e := by
  rw [Fintype.sum_prod_type]
  by_cases h : sideA d k r P U
  · simp only [seat,traffic,ite_eq_left h,← ite_sum_zero,fst]
  · rw [sum_comm]
    simp only [seat,traffic,ite_eq_right h,← ite_sum_zero,snd]

lemma seats (k r P U) : Ports.Load (entrance H r U) (seat d k r P U) := by
  refine ⟨fun y e => by unfold seat; split_ifs <;> first | exact positive d .. | exact le_rfl,?_⟩
  intro e
  rw [Fintype.sum_prod_type]
  simp_rw [seat_sum]
  by_cases h : sideA d k r P U
  · simp only [ite_eq_left h]
    simpa only [Fintype.sum_prod_type] using!
      ((d.hu r).traffic_load (H.G.separated P) (shore H r U)).cap e
  · simp only [ite_eq_right h]
    simpa only [Fintype.sum_prod_type] using!
      ((d.hw r).traffic_load (H.G.separated P) (shore H r U)).cap e

lemma seat_cap (k r P U y) : ∑ e, seat d k r P U y e ≤ wt d r y.1 y.2 := by
  let T := if sideA d k r P U then y.2.1 else y.2.2
  by_cases hn : ∃ f, Port H.tail H.head (shore H r U) T f
  · have hh (e) : ticket H.tail H.head (shore H r U) T e ↔ e = hn.choose :=
      ⟨fun ⟨_,h⟩ => h,fun h => ⟨hn,h⟩⟩
    change ∑ e, (if _ ∧ ticket H.tail H.head (shore H r U) T e then _ else _) ≤ _
    by_cases h : y.1 ∈ H.G.separated P <;> simp [h,hh,positive]
  have hh (e) : ¬ ticket H.tail H.head (shore H r U) T e := fun ⟨h,_⟩ => hn h
  change ∑ e, (if _ ∧ ticket H.tail H.head (shore H r U) T e then _ else _) ≤ _
  simp [hh,positive]

lemma seat_use {y e} (h : seat d k r P U y e ≠ 0) :
    y.1 ∈ H.G.separated P ∧ wt d r y.1 y.2 ≠ 0 ∧
      (e ∈ y.2.1 ∨ e ∈ y.2.2) := by
  unfold seat at h
  let T := if sideA d k r P U then y.2.1 else y.2.2
  have hh : y.1 ∈ H.G.separated P ∧ ticket H.tail H.head (shore H r U) T e := by
    by_contra hn
    exact h (ite_eq_right hn)
  rw [ite_eq_left hh] at h
  obtain ⟨ht,he⟩ := hh.2
  have hc : e ∈ T := he.symm ▸ ht.choose_spec.1
  unfold T at hc
  exact ⟨hh.1,h,by split at hc <;> first | exact Or.inl hc | exact Or.inr hc⟩

lemma seat_total (k r P U) (A : Finset D) (hs : A ⊆ H.G.separated P)
    (ha : ∀ i ∈ A, (if sideA d k r P U then d.a r i else d.b r i) ∈ shore H r U) :
    ∑ i ∈ A, increment (share H.x r) i ≤ ∑ y, ∑ e, seat d k r P U y e := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A)
    (fun _ _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => (seats d k r P U).nn ..))
  refine sum_le_sum fun i hi => ?_
  rw [← total d r i]
  refine sum_le_sum fun j _ => ?_
  by_cases hn : wt d r i j = 0
  · rw [hn]
    exact sum_nonneg fun _ _ => (seats d k r P U).nn ..
  obtain ⟨h₁,h₂⟩ := support d hn
  let T := if sideA d k r P U then j.1 else j.2
  have ht : Route H.tail H.head (H.root r)
      (if sideA d k r P U then d.a r i else d.b r i) T := by
    unfold T
    split <;> assumption
  have he := ht.exit_port (free H r U) (ha _ hi)
  have hh (e) : ticket H.tail H.head (shore H r U) T e ↔ e = he.choose :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨he,h⟩⟩
  change _ ≤ ∑ e, if i ∈ H.G.separated P ∧ ticket H.tail H.head (shore H r U) T e
      then wt d r i j else 0
  simp [hs hi,hh]
end ForestBCR.Ext
