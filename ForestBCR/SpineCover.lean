import ForestBCR.SpineBound
import ForestBCR.Segments

/-! # Simultaneous rounding of a listed network and all its branches -/

noncomputable section
namespace ForestBCR.Poly.Deletion.Spine
open Network Finset Pruning Segments Params
open scoped Classical
variable {V E D R J U : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {S : Finset (D × Bool)}
    {c : E → ℝ} {X : Finset (Finset E)} {I : Finset J} {B : Finset E}

def Good (H : Run V E D R) (k : Finset E → Finset V → D) (L : List (Phase V E))
    (c : E → ℝ) (S : Finset (D × Bool)) (X : Finset (Finset E)) :=
  ∀ B ∈ X, Cover H k L c S B

lemma Cover.indexed (hp : Cover H k L c S B) {l : J → D × Bool} {dur : J → ℝ}
    (hinj : Set.InjOn l ↑I) (hs : ∀ i ∈ I, l i ∈ S)
    (hd : ∀ i ∈ I, dur i ≤ H.lifetime k L (l i))
    {a : ℝ} (ha : 0 ≤ a) (hm : ∀ i ∈ I, dur i ≤ a)
    {v : V} {N : J → Finset E}
    (hn : ∀ i ∈ I, H.holder (B ∪ N i) (l i) = H.G.part (B ∪ N i) v) :
    A * ((∑ i ∈ I, dur i) - a) ≤ price c B + ∑ i ∈ I, price c (N i) := by
  let g (u) := if h : ∃ i ∈ I, l i = u then N h.choose else ∅
  have he (i) (hi : i ∈ I) : g (l i) = N i := by
    have hh : ∃ j ∈ I, l j = l i := ⟨i,hi,rfl⟩
    rw [show g (l i) = N hh.choose from dite_eq_left hh]
    exact congrArg N (hinj hh.choose_spec.1 hi hh.choose_spec.2)
  let q (u) := min (H.lifetime k L u) a
  have hsub : I.image l ⊆ S := by
    intro x hx;obtain ⟨i,hi,rfl⟩ := mem_image.mp hx;exact hs i hi
  have hconn (u) (hu : u ∈ I.image l) :
      H.holder (B ∪ g u) u = H.G.part (B ∪ g u) v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    rw [he i hi]
    exact hn i hi
  have hh := hp _ hsub v g hconn q (fun _ _ => min_le_left ..)
  rw [sum_image hinj,sum_image hinj] at hh
  have hmax : peak q (I.image l) ≤ a := by
    rcases peak_mem q (I.image l) with h|⟨u,_,h⟩
    · exact h.trans_le ha
    rw [← h]; exact min_le_right ..
  have hsum : ∑ i ∈ I, dur i ≤ ∑ i ∈ I, q (l i) :=
    sum_le_sum fun i hi => le_min (hd _ hi) (hm _ hi)
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hsum hmax) (by norm_num [A])).trans
    (hh.trans_eq (congrArg (price c B + ·) (sum_congr rfl fun i hi => congrArg (price c) (he i hi))))

open Selection.Levels

omit [Fintype E] in
lemma same_threshold {w : ℝ} {f : J → ℝ} {P : ℝ → Finset E → Prop}
    {Q : J → ℝ → Finset E → Prop} (hp : funds c w P)
    (hq : ∀ j ∈ I, funds c (f j) (Q j)) :
    ∃ (t : ℝ) (B : Finset E) (N : J → Finset E), P t B ∧ (∀ j ∈ I, Q j t (N j)) ∧
      price c B + ∑ j ∈ I, price c (N j) ≤ w + ∑ j ∈ I, f j := by
  obtain ⟨U,hu,hU⟩ := hp
  unfold funds at hq
  choose! S hs hS using hq
  let T := U ∪ I.biUnion S
  have ht : Grid T := by
    refine ⟨mem_union_left _ hu.1,fun t hm => ?_⟩
    rcases mem_union.mp hm with hm|hm
    · exact hu.2 _ hm
    obtain ⟨i,h,hi⟩ := mem_biUnion.mp hm
    exact (hs i h).2 _ hi
  obtain ⟨B,hb,hb'⟩ := hU T ht subset_union_left
  choose! N hn hn' using fun j (hj : j ∈ I) => hS j hj T ht
    ((subset_biUnion_of_mem S hj).trans subset_union_right)
  let g t := price c (B t) + ∑ j ∈ I, price c (N j t)
  obtain ⟨x,hx,hmin⟩ := T.exists_min_image g ⟨1,ht.1⟩
  have hh := sum_le_sum (s:=T) fun t h => mul_le_mul_of_nonneg_left (hmin t h)
    (width_nn (ht.2 t h).1.le T)
  rw [← sum_mul,ht.total,one_mul] at hh
  refine ⟨x,B x,fun j => N j x,hb' _ hx,fun j hj => hn' j hj x hx,hh.trans ?_⟩
  simp only [g,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s:=T) (t:=I)]
  exact add_le_add hb (sum_le_sum (fun j hj => hn j hj))


theorem Cover.anchor (hp : Cover H k L c S B) {l : J → D × Bool} {dur : J → ℝ}
    {u : D × Bool} (hu : u ∈ S) (hinj : Set.InjOn l ↑I)
    (hs : ∀ i ∈ I, l i ∈ S ∧ l i ≠ u) (hd : ∀ i ∈ I, dur i ≤ H.lifetime k L (l i))
    {a : ℝ} (ha : 0 ≤ a) (hm : ∀ i ∈ I, dur i ≤ a) (hl : a ≤ H.lifetime k L u)
    {N : J → Finset E}
    (hn : ∀ i ∈ I, H.holder (B ∪ N i) (l i) = H.holder (B ∪ N i) u) :
    A * ∑ i ∈ I, dur i ≤ price c B + ∑ i ∈ I, price c (N i) := by
  let T := insert none (I.image some)
  let d (i : Option J) := i.elim a dur
  let g (i : Option J) := i.elim u l
  let f (i : Option J) := i.elim ∅ N
  have hh (i : J) : some i ∈ T ↔ i ∈ I := by simp [T]
  have h₁ : Set.InjOn g ↑T := by
    intro x hx y hy he
    cases x <;> cases y
    · rfl
    · exact ((hs _ ((hh _).mp hy)).2 he.symm).elim
    · exact ((hs _ ((hh _).mp hx)).2 he).elim
    exact congrArg some (hinj ((hh _).mp hx) ((hh _).mp hy) he)
  have hc : ∀ i ∈ T, g i ∈ S ∧ d i ≤ H.lifetime k L (g i) ∧ d i ≤ a ∧
      H.holder (B ∪ f i) (g i) = H.G.part (B ∪ f i) (H.loc u) := by
    rintro (_|i) hi
    · exact ⟨hu,hl,le_rfl,rfl⟩
    have h := (hh _).mp hi
    exact ⟨(hs _ h).1,hd _ h,hm _ h,hn _ h⟩
  have he := hp.indexed (N:=f) h₁ (fun i hi => (hc i hi).1)
    (fun i hi => (hc i hi).2.1) ha (fun i hi => (hc i hi).2.2.1) (fun i hi => (hc i hi).2.2.2)
  have ht : (none : Option J) ∉ I.image some := by simp
  unfold T at he
  rw [sum_insert ht,sum_insert ht,sum_image (Option.some_injective J).injOn,
    sum_image (Option.some_injective J).injOn] at he
  simpa [f,d,price] using he

def Funded (c : E → ℝ) (X : Finset (Finset E)) (w : ℝ)
    (p : ℝ → Finset E → Prop) := funds c w (fun t B => B ∈ X ∧ p t B)

theorem Good.anchor (hp : Good H k L c S X) {l : J → D × Bool} {dur : J → ℝ}
    {u : D × Bool} (hu : u ∈ S) (hinj : Set.InjOn l ↑I)
    (hs : ∀ i ∈ I, l i ∈ S ∧ l i ≠ u) (hd : ∀ i ∈ I, dur i ≤ H.lifetime k L (l i))
    {a : ℝ} (ha : 0 ≤ a) (hm : ∀ i ∈ I, dur i ≤ a) (hl : a ≤ H.lifetime k L u)
    {w : ℝ} {f : J → ℝ} {P : ℝ → Finset E → Prop} {Q : J → ℝ → Finset E → Prop}
    (hb : Funded c X w P) (hq : ∀ j ∈ I, funds c (f j) (Q j))
    (hconn : ∀ t B, P t B → ∀ i ∈ I, ∀ N, Q i t N →
      H.holder (B ∪ N) (l i) = H.holder (B ∪ N) u) :
    A * ∑ i ∈ I, dur i ≤ w + ∑ i ∈ I, f i := by
  obtain ⟨t,B,N,⟨hB,h⟩,hn,hprice⟩ := same_threshold hb hq
  exact ((hp B hB).anchor hu hinj hs hd ha hm hl
    (N:=N) (fun i hi => hconn t B h i hi _ (hn _ hi))).trans hprice

end ForestBCR.Poly.Deletion.Spine
end
