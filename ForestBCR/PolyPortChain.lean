import ForestBCR.PolyLedgerMatrix
import ForestBCR.FlowOwnerMeta

/-!
# A shared-threshold walk through retained contacts

The first anchor is the ray source. The contacts follow in traversal
order. A last anchor can be appended for the selected hit or for a
direct return to the root. A failed or partial ray needs only to connect
its offers to the start.
-/
namespace ForestBCR.Poly.PortChain
open Finset Network Segments Scan
open scoped Classical
noncomputable section

attribute [local instance 5000] Deletion.Spine.klassSpine

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    {R : Type} {S : Finset R} {point : R → ℝ → Fin n} {time : R → ℝ}
    {u v : ℝ → Fin n} {l h : ℝ} {s : List R}
    {a b : Anchor} {z : List Anchor}

def Works (u v : ℝ → Fin n) (F : Set (ℝ → Fin n)) (h : ℝ) (z : List Anchor) :=
  funds (realWeights c) h (fun t N =>
    (∀ q, Bundle.agrees z t q → edges m (walk (request G c p) z q) = N) ∧
    G.part N (u t) = G.part N (v t) ∧ ∀ g ∈ F, G.part N (g t) = G.part N (v t))

theorem chain_ended (hc : ∀ i, 0 ≤ c i) (hp : OrderedLinks G (realWeights c) S time point)
    (hs : ∀ i ∈ s, i ∈ S)
    (ha : ∀ i ∈ s, link G (realWeights c) (time i - l) u (point i))
    (hb : ∀ i ∈ s, link G (realWeights c) (h - time i) (point i) v)
    (he : link G (realWeights c) (h - l) u v)
    (ho : s.Pairwise (fun i j => time i ≤ time j)) :
    funds (realWeights c) (h-l) (fun t N => N = chain G c p t u (s.map point ++ [v]) ∧
      G.part N (u t) = G.part N (v t) ∧ ∀ i ∈ s, G.part N (point i t) = G.part N (v t)) := by
  have hc' (i) : 0 ≤ realWeights c i := Rat.cast_nonneg.mpr (hc i)
  induction s generalizing l u with
  | nil =>
    refine (canonical G c p hc he).modify le_rfl ?_
    rintro t N ⟨rfl,he⟩
    simp [chain,he]
  | cons i s ih =>
    have hi := hs i List.mem_cons_self
    have ht (j) (hj : j ∈ s) := hs _ (List.mem_cons_of_mem _ hj)
    obtain ⟨ho,ho'⟩ := List.pairwise_cons.mp ho
    have hh := ih ht (fun j hj => hp.joins i hi j (ht j hj) (ho j hj))
      (fun j hj => hb j (List.mem_cons_of_mem _ hj)) (hb i List.mem_cons_self) ho'
    refine funds.join hc' (canonical G c p hc (ha i List.mem_cons_self)) hh (by linarith) ?_
    rintro t X Y ⟨rfl,hx⟩ ⟨rfl,hy,hy'⟩
    refine ⟨by rw [List.map_cons,List.cons_append,chain],
      (enlarge hx subset_union_left).trans (enlarge hy subset_union_right),?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact enlarge hy subset_union_right
    exact enlarge (hy' j hj) subset_union_right

theorem at_threshold {b : List (ℝ → Fin n)} {t : ℝ} {q : ℚ}
    (ha : paints a u) (hz : List.Forall₂ paints z b)
    (hq : Bundle.agrees (a::z) t q) :
    edges m (walk (request G c p) (a::z) q) = chain G c p t u b := by
  have aux {x : Anchor} {y : ℝ → Fin n} (hx : x ∈ a::z) (hy : paints x y) :
      spot q x = (y t).val := by
    simp only [spot,decide_eq_true_eq,hq _ hx,hy t]
  refine walk_eq G c p (aux List.mem_cons_self ha) ?_
  have h (x) (hx : x ∈ z) y (hy : paints x y) := aux (List.mem_cons_of_mem _ hx) hy
  clear hq aux
  induction hz with
  | nil => exact .nil
  | cons hp _ ih =>
    exact .cons (h _ List.mem_cons_self _ hp)
      (ih fun x hx => h _ (List.mem_cons_of_mem _ hx))

theorem snoc {y : List (ℝ → Fin n)} (hz : List.Forall₂ paints z y) (hv : paints b v) :
    List.Forall₂ paints (z ++ [b]) (y ++ [v]) := by
  induction hz with
  | nil => exact .cons hv .nil
  | cons h _ ih => exact .cons h ih

theorem ended (hc : ∀ i, 0 ≤ c i) (hp : OrderedLinks G (realWeights c) S time point)
    (hs : ∀ i, i ∈ s ↔ i ∈ S)
    (ha : ∀ i ∈ S, link G (realWeights c) (time i) u (point i))
    (hb : ∀ i ∈ S, link G (realWeights c) (h - time i) (point i) v)
    (he : link G (realWeights c) h u v)
    (ho : s.Pairwise (fun i j => time i ≤ time j))
    (hu : paints a u) (hz : List.Forall₂ paints z (s.map point)) (hv : paints b v) :
    Works G c p u v (point '' (↑S : Set R)) h (a::(z ++ [b])) := by
  have hh := chain_ended G c p (l:=0) hc hp (fun i => (hs i).mp)
    (fun i hi => by rw [sub_zero];exact ha _ ((hs _).mp hi))
    (fun i hi => hb _ ((hs _).mp hi)) (by rw [sub_zero];exact he) ho
  rw [sub_zero] at hh
  refine hh.modify le_rfl ?_
  rintro t N ⟨rfl,h₁,h₂⟩
  refine ⟨fun _ h => at_threshold G c p hu (snoc hz hv) h,h₁,?_⟩
  rintro g ⟨i,hi,rfl⟩
  exact h₂ _ ((hs _).mpr hi)

theorem open_end (hc : ∀ i, 0 ≤ c i) (hp : OrderedLinks G (realWeights c) S time point)
    (hs : ∀ i, i ∈ s ↔ i ∈ S)
    (ha : ∀ i ∈ S, link G (realWeights c) (time i) u (point i))
    (hb : ∀ i ∈ S, time i ≤ h) (he : 0 ≤ h)
    (ho : s.Pairwise (fun i j => time i ≤ time j))
    (hu : paints a u) (hz : List.Forall₂ paints z (s.map point)) :
    Works G c p u u (point '' (↑S : Set R)) h (a::z) := by
  have hh := chain_bound G c p hc hp hb he (fun i => (hs i).mp)
    (fun i hi => by rw [sub_zero];exact ha _ ((hs _).mp hi)) ho
  rw [sub_zero] at hh
  refine hh.modify le_rfl ?_
  rintro t N ⟨rfl,h₂⟩
  refine ⟨fun _ h => at_threshold G c p hu hz h,rfl,?_⟩
  rintro g ⟨i,hi,rfl⟩
  exact (h₂ _ ((hs _).mpr hi)).symm

end
end ForestBCR.Poly.PortChain
