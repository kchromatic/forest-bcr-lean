import ForestBCR.PortPlan

/-!
# Physical purchases associated to an offset matching

An owner buys both paths, so that either path can be used as an
initial offer. The shorter path alone suffices for the descent of a
winning child. The distinction is relevant to the excess terms.
-/

noncomputable section
namespace ForestBCR.Pruning.Run.Sheet.Children
open Network Finset ForestBCR.Window Routing Params Segments
open scoped Classical
variable {V E D R C T J I : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype C] [Fintype T] [LinearOrder J]
    [LinearOrder I] [Fintype I] {H : Run V E D R} {l : Lists H.G H.root H.x}
    {h : Family.Supplements H} {P : Finset E} {c : E → ℝ}
    {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
    {w : s.Rays v} {S : Finset (D × Bool)}
    {b : Sheet.Children w I} {m : b.Marks} {x θ : ℝ}

def holdings (o : Run.Owners R D E) : Finset E :=
  o.2.2.2.1.image und ∪ o.2.2.2.2.image und

def available (H : Run V E D R) (o : Run.Owners R D E) : Set (ℝ → V) :=
  {f | ∀ q, 0 < q → q ≤ 1 → H.G.part (holdings o) (f q) = H.G.part (holdings o) (H.root o.1)}

lemma buy (o : Run.Owners R D E) (hc : ∀ e, 0 ≤ c e) (hp : 0 < Owners.mass l h o) :
    funds c (price (arcCost c) o.2.2.2.1 + price (arcCost c) o.2.2.2.2) (fun t N =>
      (∀ u : D × Bool, some o.2.1 = some u.1 → H.holder N u = H.G.part N (H.root o.1)) ∧
      ∀ f ∈ available H o, H.G.part N (f t) = H.G.part N (H.root o.1)) := by
  refine funds.base (holdings o) ((price_union hc _ _).trans
    (add_le_add (arc_price hc _) (arc_price hc _))) (fun q hq hq' => ⟨?_,fun f hf => hf q hq hq'⟩)
  obtain ⟨ha,hb⟩ := Owners.pos l h hp
  have he := ((Family.source l h o.1 o.2.2.1).ends o.2.1).reach
    (ha.part (show _ ⊆ holdings o from subset_union_left)) (hb.part subset_union_right)
  rintro ⟨j,e⟩ hj
  change some o.2.1 = some j at hj
  rw [← Option.some.inj hj]
  cases e
  · exact he.1
  exact he.2

namespace EndsAt
variable {a : s.Owners l h} (z : EndsAt m c x θ)

def endpoint : Atom R D E T → ℝ → V :=
  Sum.elim (fun o => site (H.root o.1)) (fun e => z.stop e.1)

def offers : Atom R D E T → Set (ℝ → V) :=
  Sum.elim (available H) (fun e => z.offer e.1)

def charge : Atom R D E T → ℝ := Sum.elim (fun _ => 0) (fun e => z.cost e.1)

def failed (m : b.Marks) (x : ℝ) : Atom R D E T → Prop :=
  Sum.elim (fun _ => False) (fun e => e.2 = true ∧ m.occurs x e.1)

variable (u : Inventory w S) (p : OnOwners a z)

omit [Fintype I] in
lemma offered (p : OnOwners a z) (o : Run.Owners R D E) (t : T)
    (ht : 0 < b.transfer a x (.inl o) t) :
    z.stop t ∈ available H o := by
  obtain ⟨i,e,hi,he,hr⟩ := b.receives a x _ _ ht
  change (a i).accepts o e at hr
  intro q hq hq'
  have hh := p.onPath i t e _ _ hi he hr.2.2 q hq hq'
  rw [hr.1]
  refine enlarge hh ?_
  unfold OPath
  split
  · exact subset_union_left
  exact subset_union_right

lemma descent (u : Inventory w S) (p : OnOwners a z) (o : Run.Owners R D E) (t : T)
    (hp : 0 < Owners.mass l h o) (ht : 0 < b.transfer a x (.inl o) t)
    (hs : H.G.meetTime L o.2.1 < (v.v t).l) :
    (plan a z u).Descent c (.inl o) (z.stop t) := by
  obtain ⟨i,e,hi,he,hr⟩ := b.receives a x _ _ ht
  change (a i).accepts o e at hr
  obtain ⟨h₁,h₂,hlink⟩ := p.wins i t e _ _ hi he hr.2.2 hs
  have htag := hr.2.1.trans h₁
  have hon := p.onPath i t e _ _ hi he hr.2.2
  rw [h₂,← hr.1] at hlink hon
  have hf := Owners.pos l h hp
  dsimp only at hf
  rw [htag] at hf
  refine ⟨hlink,fun _ => htag,?_,?_,?_⟩
  · intro j hj
    rw [← Option.some.inj (show some o.2.1 = some j from hj)]
    exact hf.1
  · intro j hj
    rw [← Option.some.inj (show some o.2.1 = some j from hj)]
    exact hf.2
  exact fun _ _ => hon

lemma direct_descent (a : s.Owners l h) (u : Inventory w S) (t : T) (ht : (v.v t).full)
    (hn : ¬ m.occurs x t) :
    (plan a z u).Descent c (.inr (t,true)) (z.stop t) := by
  have he := z.direct t ht (fun i hi h => hn ⟨i,hi,h⟩)
  refine ⟨?_,fun _ => rfl,fun _ hh => (Option.some_ne_none _ hh.symm).elim,fun _ hh => (Option.some_ne_none _ hh.symm).elim,fun _ hh => (Option.some_ne_none _ hh.symm).elim⟩
  change link H.G c (0+0) (z.stop t) (site (H.root (w.row t)))
  rw [he]
  exact funds.base ∅ (by simp [ForestBCR.price]) (fun _ _ _ => rfl)


def routes (u : Inventory w S) (p : OnOwners a z) (hc : ∀ e, 0 ≤ c e) :
    (plan a z u).Routes c θ where
  stop := z.endpoint
  offer := z.offers
  cost := z.charge
  failed := failed m x
  nn _ t _ _ := u.nn t
  price y t _ ht := by
    rcases y with o|⟨j,e⟩
    · contradiction
    rw [← Option.some.inj (show some j = some t from ht)]
    have hh := z.price j
    rw [u.time] at hh
    exact hh
  base y _ hp := by
    rcases y with o|⟨t,e⟩
    · simp only [Plan.bill,plan,host,Sum.elim_inl,Option.some_ne_none,ite_false]
      exact buy o hc (show 0 < Owners.mass l h o from hp)
    simp only [Plan.bill,plan,host,Sum.elim_inr,ite_true]
    refine funds.base ∅ ?_ (fun _ _ _ =>
      ⟨fun _ h => (Option.some_ne_none _ h.symm).elim,fun f hf => ?_⟩)
    · simp [ForestBCR.price]
    rw [Set.mem_singleton_iff.mp hf]
  piece y hy _ := by
    rcases y with o|⟨t,e⟩
    · contradiction
    exact z.piece t
  takes y t hp := by
    obtain ⟨j,rfl,hj⟩ := b.taken a x hp
    rcases y with o|⟨r,e⟩
    · exact ⟨z.offered p o j hj,fun h => (Option.some_ne_none _ h).elim⟩
    obtain ⟨i,d,hi,he,hr⟩ := b.receives a x _ _ hj
    obtain ⟨ha,hb⟩ := z.parent i j d r hi he hr
    rw [u.time,u.time] at hb
    exact ⟨ha,fun _ => hb⟩
  wins y t q _ _ hp ht hq hf hn hs := by
    rcases y with o|⟨j,e⟩
    · contradiction
    obtain rfl := Option.some.inj (show some j = some t from ht)
    rcases hq with ⟨rfl,he⟩|⟨hq,hq'⟩
    · change e = true at he
      subst e
      exact z.direct_descent a u j hf (fun h => hn ⟨rfl,h⟩)
    rcases q with o|q
    · rcases e with _|_
      · refine z.descent u p o j hp hq ?_
        rw [u.time]
        exact hs
      exact (lt_irrefl _ hq).elim
    exact (hq' rfl).elim


lemma failed_total {G : Type} [Fintype G] (u : Inventory w S) (p : OnOwners a z)
    (hc : ∀ e, 0 ≤ c e) (f : (plan a z u).Fibres G) :
    (f.pieces (z.routes u p hc)).failures = m.loss a x := by
  rw [f.failure_total,sum_filter,Fintype.sum_sum_type,m.loss_eq]
  rw [sum_eq_zero (s:=(univ : Finset (Run.Owners R D E))) (fun o _ => ite_eq_right
    (fun h => Option.some_ne_none _ h.1)),zero_add]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool,u.time]
  simp [routes,plan,host,failed,matching,grams,Plan.span,forget,rowOf,post]

end EndsAt

theorem make_pieces (u : Inventory w S) (a : s.Owners l h) (z : EndsAt m c x θ)
    (o : OnOwners a z) (hc : ∀ e, 0 ≤ c e) :
    ∃ (G : Type) (_ : Fintype G) (f : H.Family G) (p : f.Pieces l k L c S v θ),
      p.failures = m.loss a x := by
  obtain ⟨G,inst,⟨f⟩⟩ := (plan a z u).split
  exact ⟨G,inst,f.family,f.pieces (z.routes u o hc),z.failed_total u o hc f⟩

end ForestBCR.Pruning.Run.Sheet.Children
end
