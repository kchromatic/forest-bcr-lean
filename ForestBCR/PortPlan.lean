import ForestBCR.PortAtoms

/-!
# Grouping plan at one offset

The token inventory describes the mass and index set of surviving
rays before matching. The pairing and conditional split preserve these
masses and both path marginals, and never identify distinct rays in a row.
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

structure Inventory (w : s.Rays v) (S : Finset (D × Bool)) : Prop where
  time : ∀ t, (v.v t).l = H.rayTime k L (w.row t) (w.label t)
  kept : ∀ t, w.label t ∈ S
  total : ∀ r u, u ∈ S → 0 < H.rayTime k L r u →
    ∑ t with w.row t = r ∧ w.label t = u, v.mass t = H.mass r u
  nn : ∀ t, (v.v t).full → 0 ≤ (v.v t).v

lemma Inventory.restored (u : Inventory w S) :
    Family.Restored H k L S v := ⟨w.row,w.label,u.time,u.kept,u.total⟩

lemma Inventory.bound (u : Inventory w S) (r j) :
    ∑ t with w.row t = r ∧ w.label t = j, v.mass t ≤ H.mass r j := by
  by_cases hh : ∃ t, w.row t = r ∧ w.label t = j
  · obtain ⟨t,rfl,rfl⟩ := hh
    exact (u.total _ _ (u.kept t) ((v.v t).pos.trans_eq (u.time t))).le
  rw [sum_eq_zero (fun t ht => (hh ⟨_,(mem_filter.mp ht).2⟩).elim)]
  exact H.valid.p _ _

def post (w : s.Rays v) : Parent R D E T → D × Bool :=
  Sum.elim (fun o => (o.2.1,false)) w.label

def host : Atom R D E T → Option D := Sum.elim (fun o => some o.2.1) (fun _ => none)
def num : Atom R D E T → Option T := Sum.elim (fun _ => none) (fun u => some u.1)
def mark : Atom R D E T → OTag := Sum.elim (fun o => o.2.2.1) (fun _ => none)
def left : Atom R D E T → AP E := Sum.elim (fun o => o.2.2.2.1) (fun _ => ∅)
def right : Atom R D E T → AP E := Sum.elim (fun o => o.2.2.2.2) (fun _ => ∅)

variable (a : s.Owners l h) (z : EndsAt m c x θ) (u : Inventory w S)

omit [Fintype I] in
lemma total_grams (b : Sheet.Children w I) (x : ℝ) (P : T → Prop) [DecidablePred P] :
    (∑ e : T × Bool, if P e.1 then b.grams a x (Sum.inr e) else 0) =
      ∑ t with P t, v.mass t := by
  rw [Fintype.sum_prod_type,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : P t <;> simp [grams,h]

def plan (a : s.Owners l h) (z : EndsAt m c x θ) (u : Inventory w S) : H.Plan l k L S v (Option I) (Atom R D E T) where
  d := matching a z
  row y := rowOf w (forget y)
  loc y := post w (forget y)
  owner := host
  token := num
  extra := h
  tag := mark
  left := left
  right := right
  own y hy := by
    cases y
    · exact trivial
    exact (hy rfl).elim
  same y q hp := by
    obtain ⟨t,rfl,ht⟩ := b.taken a x hp
    exact b.contact_row a x ht
  name y q hy hq hr hl := by
    rcases y with o|⟨t,e⟩
    · contradiction
    rcases q with o|⟨j,f⟩
    · contradiction
    have hh : b.name t = b.name j := b.inj
      (Prod.ext (by dsimp only; rw [b.atRow,b.atRow];exact hr)
        (by dsimp only; rw [b.label,b.label];exact hl))
    exact congrArg some hh
  supply r j := by
    rw [← Owners.supply l h,sum_filter,Fintype.sum_sum_type]
    simp [matching,host,forget,grams,rowOf,sum_filter]
  rays r j := by
    rw [sum_filter,Fintype.sum_sum_type]
    simp only [host,Sum.elim_inl,Sum.elim_inr,Option.some_ne_none,false_and,ite_false,sum_const_zero,
      zero_add,true_and]
    exact (total_grams a b x (fun t => w.row t = r ∧ w.label t = j)).trans_le (u.bound r j)
  priceA r j d Q := by
    rw [← Owners.left_sum l h,sum_filter,Fintype.sum_sum_type]
    simp [matching,host,forget,grams,rowOf,mark,left,sum_filter]
  priceB r j d Q := by
    rw [← Owners.right_sum l h,sum_filter,Fintype.sum_sum_type]
    simp [matching,host,forget,grams,rowOf,mark,right,sum_filter]
  occurrences t := by
    rw [sum_filter,Fintype.sum_sum_type]
    simp only [host,num,Sum.elim_inl,Sum.elim_inr,Option.some_ne_none,false_and,ite_false,sum_const_zero,
      zero_add,true_and,Option.some.injEq]
    exact (total_grams a b x (fun y => y = t)).trans (by simp [sum_filter])
  time y hy := by
    rcases y with o|⟨t,e⟩
    · contradiction
    exact ⟨t,rfl,u.time _⟩
  kept y hy := by
    rcases y with o|⟨t,e⟩
    · contradiction
    exact u.kept _

end ForestBCR.Pruning.Run.Sheet.Children
end
