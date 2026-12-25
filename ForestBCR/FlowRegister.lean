import ForestBCR.FlowParcel
/-! # Feeding the machine paths to the restoration proof -/
namespace ForestBCR.Flow
open Finset Routing Network ForestBCR.Poly Pruning
open scoped Classical
noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n)

def individual (r : Fin n) (u : Fin d × Bool) :=
  assigned (d:=1) (number G c p) (denominator (request G c p) r u) (single (request G c p) r u) 0

theorem individual_valid (hp : G.Valid id p.real) (r : Fin n) (u : Fin d × Bool) :
    Packing G.src G.dst (arcs p.real r) r (fun _ : Fin 1 => source G u)
      (fun _ => p.real.p u.1 r) (fun _ => individual G c p r u) := by
  have hh := (single_valid G c p r u hp).packing
    (show 0 < denominator (request G c p) r u from
      one_div_pos.mpr (Nat.cast_pos.mpr (denom_pos _)))
  rw [arcs_raw G c p r u hp,due_raw G c p r u hp] at hh
  have h (f : Fin 1 → Window.AP (Fin m) → ℝ) : (fun _ : Fin 1 => f 0) = f := by
    funext j
    rw [Subsingleton.elim j 0]
  unfold individual
  rw [h]
  exact hh

theorem seen (r : Fin n) (u : Fin d × Bool) (P : Window.AP (Fin m))
    (h : individual G c p r u P ≠ 0) :
    ∃ t : Fin (steps (request G c p) 1),
      picked (number G c p) (parcel (request G c p) r.val (stamp u) t.val).1 = P ∧
        0 < (parcel (request G c p) r.val (stamp u) t.val).2 := by
  unfold individual assigned at h
  obtain ⟨t,ht,ht'⟩ := exists_ne_zero_of_sum_ne_zero h
  have hn : (single (request G c p) r u t).2 ≠ 0 := fun he => ht' (by simp [he])
  have hd : 0 < denomination (request G c p) r.val (stamp u) := denom_pos _
  simp only [mem_filter] at ht
  have hyp := ht
  refine ⟨t,hyp.2.2,div_pos ?_ (Nat.cast_pos.mpr hd)⟩
  exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)

variable {J : Type} [LinearOrder (Fin d)] [LinearOrder J] [Fintype J]
    {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
    {L : List (Phase (Fin n) (Fin m))} {S : Finset (Fin d × Bool)} (b : H.Register k L S J)

def feed : H.Register k L S J :=
  { b with raw := fun i => individual G c p (b.row i) (b.label i) }

omit [Fintype J] in
theorem feed_weight (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id) (i : J) :
    (feed G c p b).wt i = individual G c p (b.row i) (b.label i) := by
  have hp := H.valid
  rw [hr,hg,hx] at hp
  have hh := individual_valid G c p hp (b.row i) (b.label i)
  apply ite_eq_left
  change b.Flow i (individual G c p (b.row i) (b.label i))
  have hl : H.loc (b.label i) = source G (b.label i) := by rw [Run.loc,Run.tip,hg];rfl
  unfold Run.Register.Flow Run.mass
  rw [hg,hr,hx,hl]
  refine ⟨hh.nn 0,hh.support 0,hh.amount 0,fun e => ?_⟩
  have hi := hh.cap e
  rw [Fintype.sum_unique] at hi
  refine le_trans (le_of_eq (sum_congr rfl fun P _ => ?_)) hi
  by_cases h : e ∈ P <;> simp [h]

theorem tag_bound (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id) :
    Fintype.card (feed G c p b).Tag ≤ Fintype.card J * (m+m+1) := by
  let a := request G c p
  let z := feed G c p b
  have aux (t : z.Tag) : ∃ i : Fin (steps a 1),
      picked (number G c p) (parcel a (b.row t.1).val (stamp (b.label t.1)) i.val).1 = t.2.val := by
    have hh := Ne.symm (Ne.symm t.2.property)
    generalize t.2.val = Q at hh ⊢
    rw [feed_weight G c p b hg hx hr] at hh
    obtain ⟨i,hi,_⟩ := seen G c p _ _ _ hh
    exact ⟨i,hi⟩
  choose i hi using aux
  let g (t : z.Tag) := (t.1,i t)
  have hinj : Function.Injective g := by
    rintro ⟨x,A⟩ ⟨y,B⟩ h
    obtain rfl : x = y := congrArg Prod.fst h
    have ha := hi ⟨x,A⟩
    rw [show i ⟨x,A⟩ = i ⟨x,B⟩ from congrArg Prod.snd h] at ha
    exact congrArg (Sigma.mk x) (Subtype.ext (ha.symm.trans (hi ⟨x,B⟩)))
  have hb := Fintype.card_le_of_injective g hinj
  simpa only [Fintype.card_prod,Fintype.card_fin,steps,a,oriented_len] using! hb

end
end ForestBCR.Flow
