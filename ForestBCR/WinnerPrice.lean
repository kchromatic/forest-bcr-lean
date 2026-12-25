import ForestBCR.RayTerms
import ForestBCR.WidthEstimate
import ForestBCR.RayTree
import ForestBCR.Segments

/-!
# Comparing one winning child to physical purchases

A physical prefix and a suffix to the root control the capped distance.
A different purchase joins the prefix to both owner paths. If the
child outlasts the owner, it is live on every phase of that owner, so
the triple can credit both of the owner's primary designations.
-/

noncomputable section
namespace ForestBCR
open Network Finset Routing
open Params (A)
open scoped Classical
variable {V E D R G : Type} [Fintype V] [Fintype E]
    {L : List (Phase V E)} {c x : E → ℝ} {P S : Finset E}

namespace Network

omit [Fintype V] [Fintype E] in
lemma Path.price_bound {G : Network V E D} {v r : V}
    (h : G.Path S r v) (hc : ∀ e, 0 ≤ c e)
    (f : V → ℝ) (hr : f r ≤ 0) (he : ∀ e, f (G.left e) - f (G.right e) ≤ c e ∧
        f (G.right e) - f (G.left e) ≤ c e) : f v ≤ price c S := by
  let bound (T : Finset E) (w : V) :=
    T ⊆ S ∧ f w ≤ price c T ∧ ∀ e ∈ T, f (G.left e) ≤ price c T ∧ f (G.right e) ≤ price c T
  have move {T : Finset E} {u w : V} {e : E}
      (h : bound T u) (hs : e ∈ S)
      (hm : (u = G.left e ∧ w = G.right e) ∨ (w = G.left e ∧ u = G.right e)) :
      bound (insert e T) w := by
    obtain ⟨hsub,h₀,h₁⟩ := h
    by_cases h' : e ∈ T
    · rw [insert_eq_of_mem h']
      exact ⟨hsub,hm.elim (fun h => h.2.symm ▸ (h₁ _ h').2)
        (fun h => h.1.symm ▸ (h₁ _ h').1),h₁⟩
    have hh : f (G.left e) ≤ price c (insert e T) ∧ f (G.right e) ≤ price c (insert e T) := by
      unfold price at *
      rw [sum_insert h']
      rcases hm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> linarith [hc e,(he e).1,(he e).2]
    refine ⟨insert_subset hs hsub,hm.elim (fun h => h.2.symm ▸ hh.2)
      (fun h => h.1.symm ▸ hh.1),fun j hj => ?_⟩
    rcases mem_insert.mp hj with h|h
    · exact h.symm ▸ hh
    have hinc := price_mono hc (subset_insert e T)
    exact ⟨(h₁ j h).1.trans hinc,(h₁ j h).2.trans hinc⟩
  have hb : ∃ T, bound T v := by
    induction h with
    | start => exact ⟨∅,empty_subset _,by simpa [price] using hr,by simp⟩
    | step hs _ ih =>
      obtain ⟨T,ht⟩ := ih
      exact ⟨_,move ht hs (.inl ⟨rfl,rfl⟩)⟩
    | back hs _ ih =>
      obtain ⟨T,ht⟩ := ih
      exact ⟨_,move ht hs (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨T,ht,hf,_⟩ := hb
  exact hf.trans (price_mono hc ht)
end Network

namespace Pruning.Run
variable [Fintype R] [Fintype D] [LinearOrder D]
    {H : Run V E D R} {k : Finset E → Finset V → D} {i : D}
    {r : R} {v : D × Bool} {t : ℕ}

omit [Fintype D] [LinearOrder D] in
lemma pay_distance {l : D × Bool → ℝ} (hc : ∀ e, 0 ≤ c e)
    (he : H.G.part S (H.loc v) = H.G.part S (H.root r)) :
    A * l v ≤ price c S + H.shortfall c r l v := by
  let f := dist H.tail H.head (H.root r) (arcCost c) (A*l v)
  have hn : ∀ a, 0 ≤ arcCost c a := by rintro (e|e) <;> exact hc e
  have hr : f (H.root r) ≤ 0 := by
    simpa [price] using (dist_le (a:=H.tail) (b:=H.head) (l:=arcCost c) (M:=A*l v)
      (r:=H.root r) Route.stop)
  have hp := mem_part.mp (show H.loc v ∈ H.G.part S (H.root r) from
    by rw [← he]; exact H.G.self_part _ _)
  have hf := hp.price_bound hc f hr (fun e => ⟨dist_step hn (.inl e),dist_step hn (.inr e)⟩)
  change A*l v ≤ price c S + (A*l v - f (H.loc v))
  linarith only [hf]

lemma winner_active (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hw : H.G.meetTime L i < H.rayTime k L r v)
    {p : Phase V E} (hp : p ∈ L) (hi : i ∈ H.G.separated p.prior) :
    v ∈ H.labels k p.prior := by
  by_contra hn
  obtain ⟨t,he⟩ := hs.covers p hp
  rw [← he] at hi hn
  have hl : H.live t i := (mem_filter.mp hi).2
  apply hw.not_ge
  apply hist.on_phases
  intro b hb
  obtain ⟨s,he'⟩ := hs.covers b hb
  rw [← he']
  split
  next h =>
    rcases le_total s t with hst|hst
    · exact le_of_eq (ite_eq_left (show i ∈ H.G.separated (H.edges s) from
        mem_filter.mpr ⟨mem_univ _,hl.earlier hst⟩)).symm
    · exact (hn (mem_filter.mp (ray_earlier hk (prefix_all hs ho _) hst _ h)).1).elim
  · unfold delay; split <;> simp

lemma winner_credit (hist : H.G.History x P c L)
    (hs : ∀ a ∈ L, ∃ t, H.edges t = a.prior)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hne : i ≠ v.1)
    (hw : ∀ p ∈ L, i ∈ H.G.separated p.prior → v ∈ H.labels k p.prior) (r : R) :
    2 * H.G.meetTime L i + Record.net H.G L i (H.root r) ≤
      H.groupCredit k L (triple (i,v)) := by
  induction hist with
  | done => simp [meetTime,Record.net,Window.len,groupCredit,rootCredit,integrate]
  | @next P c dt e L hd _ _ _ ih =>
    obtain ⟨t,he⟩ := hs _ (List.mem_cons_self ..)
    change H.edges t = P at he
    have hphase : H.G.delay P i + earned H.G P i (H.root r) - H.G.third P i (H.root r) ≤
        H.groupUnits k P (triple (i,v)) := by
      rw [groupUnits,triple_count H k P hne]
      by_cases hl : i ∈ H.G.separated P
      · have hv : v ∈ H.labels k P := hw ⟨P,H.G.growing x P,dt,e⟩ (List.mem_cons_self ..) hl
        have h₀ := pair_lost (hk t) i (H.root r)
        rw [he] at h₀
        have hv' : H.labelUnit k P v = 1 := ite_eq_left hv
        refine le_trans ?_ (le_max_left _ _)
        unfold earned
        linarith only [h₀,hv']
      · simp only [earned,delay,missed,hl,ite_false,zero_add,sub_zero,sub_self]
        exact le_max_right _ _
    have hi := ih (fun u hu => hs _ (List.mem_cons_of_mem _ hu))
      (fun u hu => hw _ (List.mem_cons_of_mem _ hu))
    simp only [meetTime,Record.net,Window.len,groupCredit,rootCredit,integrate,List.map_cons,
      List.sum_cons] at hi ⊢
    linarith only [hi,mul_le_mul_of_nonneg_left hphase hd]


theorem winner_offer (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))
    (hw : H.G.meetTime L i < H.rayTime k L r v)
    (hc : H.connects S (triple (i,v))) :
    2 * H.G.meetTime L i ≤ price c S - Record.net H.G L i (H.root r) +
      H.offer k L c (i,v) := by
  have hn : i ≠ v.1 := by
    intro he
    exact hw.not_ge ((ray_time_le hist k r v).trans (label_time_le hist hs ho hk he.le))
  have hh := winner_credit hist hs.covers hk hn (fun p hp => winner_active hist hs ho hk hw hp) r
  obtain ⟨hm,hp⟩ := test_bound (u:=(i,v)) hn hc k L c
  rw [offer,ite_eq_left hm]
  linarith only [hh,hp.trans (le_max_left _ 0)]

end Pruning.Run
end ForestBCR
end
