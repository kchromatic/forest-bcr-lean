import ForestBCR.PolyBundleData

/-! # The cheapest common threshold pays at most the group's bill -/
namespace ForestBCR.Poly.Bundle
open Finset Network Pruning Segments
open Couple (Matrix)
open scoped Classical
noncomputable section

theorem pointwise {E : Type} {c : E → ℝ} {a : ℝ} {P : ℝ → Finset E → Prop}
    (h : funds c a P) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) : ∃ N, P t N := by
  obtain ⟨S,hs,h⟩ := h
  have hh : Grid (insert t S) := by
    refine ⟨mem_insert_of_mem hs.1,fun v hv => ?_⟩
    rcases mem_insert.mp hv with rfl|hv
    · exact ⟨ht,ht'⟩
    exact hs.2 _ hv
  obtain ⟨F,_,hF⟩ := h _ hh (subset_insert ..)
  exact ⟨F t,hF t (mem_insert_self ..)⟩

variable {n m d : ℕ} {U I J T : Type}
    [LinearOrder (Fin d)] [Fintype U] [LinearOrder J]
    {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {l : Window.Lists H.G H.root H.x}
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
    {v : Ray.Tokens J T} {S : Finset (Fin d × Bool)} {c : Fin m → ℚ} {θ : ℝ}
    {p : H.Plan l k L S v I U} {z : p.Routes (realWeights c) θ}
    {a : Request} {t : Matrix} {w : Directory} {h : Couple.Describes p.d t}

variable {G : Network (Fin n) (Fin m) (Fin d)} {r : RatPoint m d n}
    (b : Physical (request G c r) z h w)
local notation "f" => fibres p h
local notation "req" => request G c r

def network (a : Request) (w : Directory) (i : Group t) := edges m (cheapest a w (names t i))

include b

theorem linked (i : Group t) :
    H.connects (network req w i) ((f).family.tree i) := by
  obtain ⟨q,hq,he⟩ := (cheapest_spec G c r w (names t i)).1
  obtain ⟨h₁,h₂⟩ := ticks_valid _ _ hq
  unfold network
  rw [he]
  refine connects (f) z i (q:ℝ) _ ?_
  intro x hx
  obtain ⟨hp,hm⟩ := (member i x).mp hx
  obtain ⟨_,hh⟩ := pointwise (b.covers _ hp) h₁ h₂
  refine Reached.enlarge z (hh q (fun _ _ => Rat.cast_le.symm)).2 ?_
  exact fun e h => (in_union G c r w _ e q).mpr ⟨_,hm,h⟩

theorem paid (hc : ∀ i, 0 ≤ c i) (i : Group t) :
    price (realWeights c) (network req w i) ≤ ((f).pieces z).bill i := by
  have hc' : ∀ i, 0 ≤ realWeights c i := fun j => Rat.cast_nonneg.mpr (hc j)
  let P (x : U) (τ : ℝ) (N : Finset (Fin m)) :=
    ∀ q, agrees (entry w (h.name x)).2.2.2 τ q →
      edges m (purchase req (entry w (h.name x)) q) ⊆ N ∧
        Reached z x τ (edges m (purchase req (entry w (h.name x)) q))
  have hg := Segments.funds.family hc' ((f).members i) (toll z) P
    (fun _ _ _ _ h₁ h₂ q h₃ => ⟨(h₂ q h₃).1.trans h₁,(h₂ q h₃).2⟩)
    (fun x hx => b.covers _ ((member i x).mp hx).1)
  obtain ⟨τ,hτ,hτ',N,hn,hN⟩ := hg.choose
  obtain ⟨q,hq,hq'⟩ := round w (names t i) hτ hτ'
  rw [← bill]
  refine ((cheapest_spec G c r w _).2 q hq).trans ((price_mono hc' ?_).trans hn)
  intro e he
  obtain ⟨j,hj,hp⟩ := (in_union G c r w _ e q).mp he
  obtain ⟨x,hx,rfl⟩ := (listed (p:=p) (h:=h) i j).mp hj
  exact (hN x hx q (hq' _ hj)).1 hp

end
end ForestBCR.Poly.Bundle
