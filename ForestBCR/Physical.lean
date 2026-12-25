import ForestBCR.Segments

/-! # The packing inequality for shortcut traces from the actual deletion pass -/
noncomputable section
namespace ForestBCR
open Network Finset Segments Shortcut Restoration Params
open scoped Classical
variable {V E D R J : Type} [Fintype V] {G : Network V E D} {c : E → ℝ}
    [LinearOrder J] {d : Shortcut.Data J} {x : ℕ} {I : Finset J} {es : List (Action J)}

namespace Shortcut.Data.Geometry
variable (f : d.Geometry) (path : ℕ → ℝ → V) (loc : J → V)

def physical (G : Network V E D) (c : E → ℝ) :=
  (∀ t, t < d.n → Segments.link G c (f.segment t) (path t) (path (t+1))) ∧
  ∀ j t, d.eligible j t →
    Segments.link G c (f.distance j t) (path t) (site (loc j)) ∧
    Segments.link G c (f.distance j (d.last j)) (site (loc j)) (path (d.last j))

theorem realization (hc : ∀ e, 0 ≤ c e) (hf : f.physical path loc G c) (h : d.Legal x I es) :
    funds c ((es.map f.cost).sum + (es.map f.link).sum)
      (fun t S => ∀ j ∈ labels es, G.part S (path x t) = G.part S (loc j)) := by
  induction h with
  | finish =>
    exact funds.base ∅ (by simp [ForestBCR.price]) (by simp [labels])
  | @keep x I es hx _ _ ih =>
    refine funds.join hc (hf.1 x hx) ih (by simp only [List.map_cons,List.sum_cons,cost,Geometry.link];linarith) ?_
    intro t S T hs ht j hj
    exact (enlarge hs subset_union_left).trans (enlarge (ht j hj) subset_union_right)
  | @jump x I es j _ hj _ ih =>
    have hh := hf.2 j x hj
    have hu := funds.join hc hh.2 ih (le_refl _) (z:=fun _ S => ∀ k ∈ labels es,
      G.part S (loc j) = G.part S (loc k)) (fun t S T hs ht k hk =>
      (enlarge hs subset_union_left).trans (enlarge (ht k hk) subset_union_right))
    refine funds.join hc hh.1 hu (by simp only [List.map_cons,List.sum_cons,cost,Geometry.link];linarith) ?_
    intro t S T hs ht k hk
    have he : G.part (S ∪ T) (path x t) = G.part (S ∪ T) (loc j) := enlarge hs subset_union_left
    rcases mem_insert.mp hk with rfl|h'
    · exact he
    · exact he.trans (enlarge (ht k h') subset_union_right)
  | @reject x I es j _ hj _ ih =>
    refine funds.join hc (hf.2 j x hj).1 ih
      (by simp only [List.map_cons,List.sum_cons,cost,Geometry.link];linarith) ?_
    intro t S T hs ht k hk
    rcases mem_insert.mp hk with rfl|h'
    · exact enlarge hs subset_union_left
    exact enlarge (ht k h') subset_union_right

theorem end_link (hc : ∀ e, 0 ≤ c e) (hf : f.physical path loc G c)
    (h : d.Legal x I es) (hx : x ≤ d.n) :
    Segments.link G c (es.map f.cost).sum (path x) (path d.n) := by
  induction h with
  | finish hn =>
    rw [le_antisymm hx hn]
    exact funds.base ∅ (by simp [ForestBCR.price]) (fun _ _ _ => rfl)
  | @keep x I es hlt _ _ ih =>
    exact Segments.link.trans hc (hf.1 x hlt) (ih hlt)
  | @jump x I es j _ hj _ ih =>
    have hh := hf.2 j x hj
    exact Segments.link.trans hc (Segments.link.trans hc hh.1 hh.2) (ih (d.later j x hj).2)
  | reject _ _ _ ih =>
    simpa [cost] using ih hx
end Shortcut.Data.Geometry

namespace Pruning.Run
variable [Fintype E] [Fintype R] [Fintype D] [LinearOrder D] {H : Run V E D R}
    {L : List (Phase V E)} {k : Finset E → Finset V → D} {S : Finset (D × Bool)}

omit [LinearOrder J] [Fintype D] in
theorem Packed.anchor (hp : H.Packed k L c S)
    {p : ℕ → ℝ → V} {l : J → D × Bool} {i : D × Bool}
    (hi : i ∈ S) (h0 : p 0 = site (H.loc i))
    (hl : Set.InjOn l ↑I) (hs : ∀ j ∈ I, l j ∈ S ∧ l j ≠ i)
    {dur : J → ℝ} {a : ℝ} (ha : 0 ≤ a) (hai : a ≤ H.lifetime k L i)
    (hd : ∀ j ∈ I, dur j ≤ a ∧ dur j ≤ H.lifetime k L (l j))
    {b : ℝ} (hf : funds c b (fun t N => ∀ j ∈ I, H.G.part N (p 0 t) = H.holder N (l j))) :
    A * ∑ j ∈ I, dur j ≤ b := by
  obtain ⟨t,_,_,N,hN,hconn⟩ := hf.choose
  rw [h0] at hconn
  let T := insert i (I.image l)
  have ih : i ∉ I.image l := fun he => by
    obtain ⟨j,hj,h⟩ := mem_image.mp he
    exact (hs j hj).2 h
  have hsub : T ⊆ S := insert_subset hi (by
    intro v hv;obtain ⟨j,hj,rfl⟩ := mem_image.mp hv;exact (hs j hj).1)
  have he (v) (hv : v ∈ T) : H.holder N i = H.holder N v := by
    rcases mem_insert.mp hv with rfl|h
    · rfl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact hconn j hj
  let w (v) := min a (H.lifetime k L v)
  have h1 : w i = a := min_eq_left hai
  have hmax : peak w T ≤ a := by
    unfold peak
    apply max'_le
    intro z hz
    rcases mem_insert.mp hz with rfl|h
    · exact ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    exact min_le_left ..
  have h₂ := hp T hsub N (fun v hv u hu => (he v hv).symm.trans (he u hu)) w
    (fun _ _ => min_le_right ..)
  apply le_trans _ (h₂.trans hN)
  apply mul_le_mul_of_nonneg_left _ (by norm_num [A])
  have h₃ : (∑ j ∈ I, dur j) ≤ ∑ j ∈ I, w (l j) :=
    sum_le_sum fun j hj => le_min (hd j hj).1 (hd j hj).2
  unfold T at hmax ⊢
  rw [sum_insert ih,sum_image hl,h1]
  linarith only [hmax,h₃]

omit [Fintype D] in
theorem Packed.shortcut (hp : H.Packed k L c S) (hc : ∀ e, 0 ≤ c e)
    (f : Prefix J) (r : Rule) (p : ℕ → ℝ → V) (l : J → D × Bool) (i : D × Bool)
    (hi : i ∈ S) (h0 : p 0 = site (H.loc i))
    (hl : Set.InjOn l ↑I) (hs : ∀ j ∈ I, l j ∈ S ∧ l j ≠ i)
    {a : ℝ} (ha : 0 ≤ a) (hai : a ≤ H.lifetime k L i)
    (hd : ∀ j ∈ I, f.dur j ≤ a ∧ f.dur j ≤ H.lifetime k L (l j))
    (hf : (f.geom r).physical p (fun j => H.loc (l j)) H.G c) :
    f.Packed r I := by
  have hr := (f.data r).legal_run I
  exact hp.anchor (I:=Shortcut.Data.labels ((f.data r).run I)) (l:=l) (dur:=f.dur)
    hi h0 (fun _ hj _ hk => hl (hr.subset hj) (hr.subset hk))
    (fun j hj => hs j (hr.subset hj)) ha hai (fun j hj => hd j (hr.subset hj))
    ((f.geom r).realization _ _ hc hf hr)
end Pruning.Run
end ForestBCR

