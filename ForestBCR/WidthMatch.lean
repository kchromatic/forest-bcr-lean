import ForestBCR.WidthRows

/-!
# Charging all unmatched weight at one physical location

The child routes form one packing and the indicated owner list fits
the same capacities. Every selected pair of paths shares an outgoing
arc of the designated shore. The aggregate deficit over levels is
bounded by the forward slack of that location.
-/

noncomputable section
namespace ForestBCR.Routing
open Finset Pruning
open scoped Classical
variable {V E I : Type} [Fintype I] [Fintype E]
    {a b : E → V} {x : E → ℝ} {y : V} {U : Finset V}
    {s : I → V} {d : I → ℝ} {w : I → Finset E → ℝ} {S : Finset I}
    {c : Finset E → ℝ} {v : V} {p k : ℝ}

def Single (a b : E → V) (x : E → ℝ) (r v : V) (p : ℝ) (u : Finset E → ℝ) :=
  Packing a b x r (fun _ : Unit => v) (fun _ => p) (fun _ => u)

lemma Packing.single (hp : Packing a b x y s d w) (i : I) :
    Single a b x y (s i) (d i) (w i) := by
  refine ⟨fun _ => hp.nn i,fun _ => hp.support i,fun _ => hp.amount i,fun e => ?_⟩
  rw [Fintype.sum_unique]
  exact le_trans (single_le_sum (f:=fun i => ∑ P, if e ∈ P then w i P else 0)
    (fun j _ => sum_nonneg fun P _ => by split; exact hp.nn _ _; exact le_rfl) (mem_univ i))
    (hp.cap e)

omit [Fintype I] in
lemma Single.support (hs : Single a b x y v p c) (A : Finset E) (h : c A ≠ 0) :
    Route a b y v A := Packing.support hs () A h

omit [Fintype I] in
lemma Single.amount (hs : Single a b x y v p c) : ∑ P, c P = p := Packing.amount hs ()

omit [Fintype I] in
lemma Single.nn (hs : Single a b x y v p c) (A) : 0 ≤ c A := Packing.nn hs () _

structure Matches (a b : E → V) (U : Finset V) (s t : Finset E → ℝ) (m : ℝ)
    (M : Finset E → Finset E → ℝ) : Prop where
  nn : ∀ A B, 0 ≤ M A B
  left : ∀ A, ∑ B, M A B ≤ s A
  right : ∀ B, ∑ A, M A B ≤ t B
  size : m ≤ ∑ A, ∑ B, M A B
  port : ∀ A B, M A B ≠ 0 → ∃ e ∈ A, e ∈ B ∧ a e ∈ U

/-- All the crossing lists are compared with the same owner list. The
constant k is the lower endpoint of the owner's service interval. -/
theorem match_subset (ha : Packing a b x y s d w) (hb : Single a b x y v (p-k) c)
    (hy : y ∉ U) (hv : v ∈ U) (hs : ∀ i ∈ S, s i ∈ U)
    (hk : 0 ≤ k) (hp : p ≤ outgoing a b x U) :
    ∃ δ : I → ℝ, (∀ i, 0 ≤ δ i) ∧ (∑ i, δ i) ≤ outgoing a b x U - p ∧
      ∀ i ∈ S, ∃ M, Matches a b U (w i) c (d i - k - δ i) M := by
  let f := traffic a b U w S
  let g := traffic a b U (fun _ : Unit => c) univ
  let q (e) := leaves U (a e) (b e) * x e
  have ha' : Ports.Load q f := ha.traffic_load S U
  have hb' : Ports.Load q g := Packing.traffic_load hb univ U
  let M (i : I) (A B : Finset E) := Ports.couple q f g (i,A) ((),B)
  have he (i : I) (A : Finset E) :
      ∑ z, Ports.couple q f g (i,A) z = ∑ B, M i A B := by
    rw [Fintype.sum_prod_type,Fintype.sum_unique]
  have hM (i A B) : 0 ≤ M i A B := Ports.nonneg ha' hb' _ _
  have hg (P : Finset E) : ∑ e, g ((),P) e = c P := by
    have hh := Packing.traffic_amount hb hy (S:=univ) (fun _ _ => hv) () P
    exact hh.trans (ite_eq_left (mem_univ ()))
  have hf (i : I) (A : Finset E) : ∑ e, f (i,A) e = if i ∈ S then w i A else 0 :=
    ha.traffic_amount hy hs i A
  have hm (i A) : ∑ B, M i A B ≤ ∑ e, f (i,A) e := by
    rw [← he]; exact Ports.row ha' hb' _
  let lost (i : I) := ∑ A, ((∑ e, f (i,A) e) - ∑ B, M i A B)
  have hl (i : I) : 0 ≤ lost i := sum_nonneg fun A _ => sub_nonneg.mpr (hm i A)
  have hl' : ∑ i, lost i ≤ (outgoing a b x U - p) + k := by
    have hh := Ports.deficit ha' hb'
    rw [Fintype.sum_prod_type] at hh
    conv_rhs at hh => rhs; rw [Fintype.sum_prod_type,Fintype.sum_unique]
    simp only [he,hg,hb.amount] at hh
    exact hh.trans (le_of_eq (by change outgoing a b x U - (p-k) = _; ring))
  refine ⟨fun i => max (lost i-k) 0,fun _ => le_max_right _ _,
    Width.deficit hk (sub_nonneg.mpr hp) lost hl hl',fun i hi => ⟨M i,hM i,?_,?_,?_,?_⟩⟩
  · intro A
    exact (hm i A).trans_eq ((hf i A).trans (ite_eq_left hi))
  · intro B
    have hh := Ports.col ha' hb' ((),B)
    rw [Fintype.sum_prod_type,hg] at hh
    exact (single_le_sum (f:=fun j => ∑ A, M j A B)
      (fun j _ => sum_nonneg fun A _ => hM _ A B) (mem_univ i)).trans hh
  · have hh := le_max_left (lost i-k) 0
    simp only [lost,hf,hi,ite_true,sum_sub_distrib,ha.amount] at hh
    linarith only [hh,le_max_left (lost i-k) 0,show lost i =
      d i - ∑ A, ∑ B, M i A B from by simp [lost,hf,hi,sum_sub_distrib,ha.amount]]
  · intro A B h
    obtain ⟨e,he₁,he₂⟩ := Ports.support (x:=q) (a:=f) (b:=g) (i:=(i,A)) (j:=((),B)) h
    have hh := (traffic_support he₁).2
    exact ⟨e,hh.1,(traffic_support he₂).2.1,hh.2.1⟩

end ForestBCR.Routing
end
