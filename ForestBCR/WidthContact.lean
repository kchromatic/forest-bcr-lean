import ForestBCR.WidthPack

/-!
# Width comparison at a port and the direct contact

All qualifying probes at one location have the same owner. Which path
list is used there is determined by the endpoint opposite the root.
The other list supplies a completing path. The estimate applies for
every common lower bound on the root potentials of arc tails.
-/

noncomputable section
namespace ForestBCR.Pruning.Run
open Network Finset Width Routing
open scoped Classical
variable {V E D R I J : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype I] [Fintype J]
    {H : Run V E D R} {r : R} {k : Finset E → Finset V → D}
    {L : List (Phase V E)} {c x : E → ℝ} {P : Finset E}
    {U : Finset V} {t : ℕ}

namespace Probes
variable (d : H.Probes k L r I J)

def slots (i : I) := H.locations k r (d.name (d.idx i)) (d.v i)
def baseLength (i : I) := d.len i - H.usableTotal k L r (d.name (d.idx i)) (d.v i)
def price (c : E → ℝ) (i : I) := H.offer k L c (d.t i)
def target (c : E → ℝ) (i : I) := 3 * d.err i + d.price c i
def served (P : Finset E) (U : Finset V) := univ.filter (fun i => (P,U) ∈ d.slots i)

omit [Fintype I] [Fintype J] in
lemma target_nn (hist : H.G.History x P c L) (i : I) : 0 ≤ d.target c i := by
  have hn : 0 ≤ H.badTime k L r (d.level i) := by
    have hz : integrate L (fun _ => 0) = 0 := by simp [integrate]
    rw [← hz]
    exact hist.on_phases (fun _ _ => sum_nonneg fun _ _ => by split <;> simp)
  have he : 0 ≤ d.err i := add_nonneg (Window.len_nn hist _ _) hn
  exact add_nonneg (mul_nonneg (by norm_num) he) (H.offer_nn ..)

namespace Five
variable {d} (f : d.Five c) (hist : H.G.History x P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))

include hist hs ho hk

lemma price_at (i : I) {A B C : TripPath E}
    (hC : (f.child i).w C ≠ 0)
    (hA : (f.owner false (d.idx i)).w A ≠ 0)
    (hB : (f.owner true (d.idx i)).w B ≠ 0)
    {z : V} (hz : contact H.G (H.root r) z A B C) :
    d.baseLength i + H.G.phi L (H.root r) z - d.target c i ≤
      (f.child i).price C + (f.owner false (d.idx i)).price A +
        (f.owner true (d.idx i)).price B := by
  rw [f.op,f.op,f.cp,target,sub_add_eq_sub_sub]
  exact contact_price hist hs ho hk (d.owner i) (d.use i)
    ((f.ho false _).support _ hA) ((f.ho true _).support _ hB) (f.hc.support _ _ hC) hz

lemma root_end (i : I) :
    d.baseLength i * d.amt i ≤ d.target c i * d.amt i + f.paid i := by
  have he : d.amt i ≤ (f.child i).amount := by
    rw [ListCost.amount,f.hc.amount,amt,supply]
    linarith only [d.pos i]
  have hh : d.amt i * (d.baseLength i - d.target c i) ≤ f.paid i := by
    refine ListCost.direct (f.owner false _) (f.owner true _) (f.child i)
      (d.spent_nn i) (d.amt_nn i) he ?_
    intro C A B hC hA hB
    have h := f.price_at hist hs ho hk i hC.ne' hA.ne' hB.ne' (z:=H.root r) (.inl rfl)
    rw [phi_root,add_zero] at h
    exact h
  linarith only [hh]

lemma port_end (i : I) (b : Bool) (U : Finset V) {δ y : ℝ} (hd : 0 ≤ δ)
    {M : TripPath E → TripPath E → ℝ}
    (hm : Matches H.G.src H.G.dst (away (H.root r) U)
      (f.child i).w (f.owner b (d.idx i)).w
      (d.supply i - d.low (d.idx i)/5 - δ) M)
    (hy : y ≤ H.usableTotal k L r (d.name (d.idx i)) (d.v i))
    (hφ : ∀ z ∈ away (H.root r) U, y ≤ H.G.phi L (H.root r) z) :
    (d.baseLength i + y) * d.amt i ≤
      d.target c i * d.amt i + f.paid i + d.len i * δ := by
  have hsize : d.spent i + d.amt i - δ ≤ ∑ j, ∑ i, M j i := by
    refine le_trans (le_of_eq ?_) hm.size
    unfold supply spent amt; ring
  have hcost : d.baseLength i + y - d.target c i ≤ d.len i := by
    unfold baseLength
    linarith only [hy,d.target_nn hist i]
  have hh : d.amt i * (d.baseLength i + y - d.target c i) ≤
      f.debit b i + f.debit (!b) i + (f.child i).total + d.len i*δ := by
    refine ListCost.matched (f.owner b _) (f.owner (!b) _) (f.child i)
      (d.spent_nn i) (d.amt_nn i) hd (d.live i).le hcost hm.right hm.left hm.nn hsize ?_
    intro C A B hM hB
    obtain ⟨e,he,hA,hφ'⟩ := hm.port _ _ hM
    have hC : (f.child i).w C ≠ 0 := ne_of_gt <| lt_of_lt_of_le
      (lt_of_le_of_ne (hm.nn _ _) hM.symm) ((single_le_sum (fun j _ => hm.nn C j)
        (mem_univ A)).trans (hm.left C))
    have ha : (f.owner b (d.idx i)).w A ≠ 0 := ne_of_gt <| lt_of_lt_of_le
      (lt_of_le_of_ne (hm.nn _ _) hM.symm) ((single_le_sum (fun j _ => hm.nn j A)
        (mem_univ C)).trans (hm.right A))
    cases b
    · have h := f.price_at hist hs ho hk i hC ha hB.ne'
        (z:=H.G.src e) (.inr ⟨e,he,.inl hA,rfl⟩)
      simp only [Bool.not_false]
      linarith only [h,hφ _ hφ']
    · have h := f.price_at hist hs ho hk i hC hB.ne' ha
        (z:=H.G.src e) (.inr ⟨e,he,.inr hA,rfl⟩)
      simp only [Bool.not_true]
      linarith only [h,hφ _ hφ']
  unfold paid
  cases b <;> simp only [Bool.not_true,Bool.not_false] at hh <;> linarith only [hh]

lemma shared (hu : U ∈ H.parts t) :
    ∃ δ : I → ℝ, (∀ i, 0 ≤ δ i) ∧ (∑ i, δ i) ≤ H.directedGap (k (H.edges t)) r U ∧
      ∀ i ∈ d.served (H.edges t) U, ∀ y, y ≤ H.usableTotal k L r (d.name (d.idx i)) (d.v i) →
        (∀ z ∈ away (H.root r) U, y ≤ H.G.phi L (H.root r) z) →
        (d.baseLength i + y)*d.amt i ≤ d.target c i * d.amt i + f.paid i + d.len i * δ i := by
  let S := d.served (H.edges t) U
  rcases S.eq_empty_or_nonempty with h|⟨a,ha⟩
  · exact ⟨fun _ => 0,fun _ => le_rfl,by simpa using (hk t).directedGap hu r,
      fun i hi => (notMem_empty _ (h ▸ (show i ∈ S from hi))).elim⟩
  have good (i : I) (hi : i ∈ S) :
      k (H.edges t) U = d.name (d.idx i) ∧ H.loc (d.v i) ∈ away (H.root r) U := by
    obtain ⟨s,_,_,he,hv⟩ := at_location (mem_filter.mp hi).2
    exact ⟨he,hv⟩
  let j := d.idx a
  have he : k (H.edges t) U = d.name j := (good a ha).1
  have howner : ∃ b, H.tip (d.name j) b ∈ away (H.root r) U := by
    have h' := ((hk t).live _ hu).split ((hk t).arm _ hu)
    rw [he] at h'
    rcases split_opposite h' (H.root r) with h'|h'
    · exact ⟨false,away_mem.mpr h'⟩
    · exact ⟨true,away_mem.mpr h'⟩
  obtain ⟨b,hb⟩ := howner
  have hcost : outgoing H.G.src H.G.dst (arcs H.x r) (away (H.root r) U) =
      H.G.toward H.root H.x U r := arcs_out .. 
  have hp : d.shareOf j ≤ outgoing H.G.src H.G.dst (arcs H.x r) (away (H.root r) U) := by
    rw [hcost,shareOf,← he]
    exact sub_nonneg.mp ((hk t).directedGap hu r)
  obtain ⟨δ,hd,hδ,hmatch⟩ := match_subset (S:=S) f.hc (f.ho b j)
    (away_avoids U (H.root r)) hb (fun i hi => (good i hi).2) (div_nonneg (d.pos _).le (by norm_num)) hp
  refine ⟨δ,hd,?_,?_⟩
  · rw [hcost,shareOf,← he] at hδ; exact hδ
  · intro i hi y hy hφ
    have hij := d.inj ((good i hi).1.symm.trans he)
    obtain ⟨M,hm⟩ := hmatch i hi
    exact f.port_end hist hs ho hk i b U (M:=M) (hd i) (by rw [hij]; exact hm) hy hφ

end Five
end Probes
end ForestBCR.Pruning.Run
end
