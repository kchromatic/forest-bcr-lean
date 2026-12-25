import ForestBCR.FlowOwnerRun

/-!
# Deterministic owner positions

At the root part we use the first side of every live main owner.
Elsewhere we use the matching endpoint of the unique large-record
class, if present. On each path the least directed arc index leaving
the relevant shore is used. The order affects no capacity or mass.
-/
noncomputable section
namespace ForestBCR.Poly.OwnerIndex
open Network Finset Pruning Run Flow Window Params Routing
open scoped Classical

section General
variable {V E D R : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R] [LinearOrder D]
    (H : Run V E D R) (P : Finset E) (r : R) (u : D × Bool)

def firstExit {A : Type} [Fintype A] {k : ℕ} (f : A ≃ Fin k) (a b : A → V) (U : Finset V) :
    Router a b U where
  chosen Q e := Port a b U Q e ∧ ∀ j, Port a b U Q j → (f e).val ≤ (f j).val
  valid := fun h => h.1
  unique := fun h h' => f.injective (Fin.ext (le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)))
  total := by
    rintro Q ⟨e,he⟩
    let T := univ.filter (Port a b U Q)
    obtain ⟨i,hi,h⟩ := T.exists_min_image (fun x => (f x).val)
      ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    exact ⟨i,(mem_filter.mp hi).2,fun j hj => h j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

def shade : OTag :=
  if H.root r ∈ H.holder P u then none
  else if largeRecord (share H.x r) u.1 then some (ForestBCR.Record.colour (share H.x r) u.1)
  else none

def labels :=
  if H.root r ∈ H.holder P u then H.G.separated P
  else if largeRecord (share H.x r) u.1 then {u.1} else ∅

def chooseSeats (l : Lists H.G H.root H.x) (y : Family.Supplements H)
    (b : Bool) (hb : ∀ t, seatLoc l y r t b u.1 = H.loc u)
    (ho : H.G.PrefixAt P) (hl : l.outside P) (q : Router H.G.src H.G.dst (H.far r P u)) :
    Seats l y r P u where
  tag := shade H P r u
  side := if H.root r ∈ H.holder P u then true else b
  eligible := labels H P r u
  router := q
  valid := by
    intro j hj
    by_cases hr : H.root r ∈ H.holder P u
    · have hh : H.far r P u = (H.G.part P (H.root r))ᶜ := by
        unfold far away; rw [ite_eq_left hr,part_eq hr];rfl
      simp only [shade,labels,hr,ite_true] at hj ⊢
      rw [hh]
      exact mem_compl.mpr (hl r j hj)
    simp only [labels,hr,ite_false] at hj ⊢
    split at hj
    · rw [mem_singleton.mp hj,hb,far,away,ite_eq_right hr];exact H.G.self_part ..
    contradiction
  total := by
    by_cases hr : H.root r ∈ H.holder P u
    · simp only [labels,shade,ownerDeposit,hr,ite_true]
      exact sum_increment (fun i => H.valid.p i r) ho
    by_cases hx : largeRecord (share H.x r) u.1
    · simp only [labels,shade,ownerDeposit,hr,ite_false,hx,ite_true,sum_singleton,
        ForestBCR.Record.weight,Family.supply,ForestBCR.Record.extra,ForestBCR.Record.low,
        and_self]
      rfl
    simp [labels,shade,ownerDeposit,hr,hx,ForestBCR.Record.weight]
  root := fun hr => by simp [labels,shade,hr]
  other := by
    intro hr j hj
    simp only [labels,shade,hr,ite_false] at hj ⊢
    split at hj
    · next hx =>
      rw [mem_singleton.mp hj,ite_eq_left hx]
      exact ⟨rfl,hx,rfl⟩
    contradiction
end General

variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) (hp : G.Valid id p.real) {L : List (Phase (Fin n) (Fin m))}
    (hist : G.History p.real.total ∅ (realWeights c) L)
    (hlog : history (request G c p) = schedule L)
    (P : Finset (Fin m)) (hP : ∃ t ∈ L, t.prior = P)
    (r : Fin n) (u : Fin d × Bool)
local notation "ord" => priorityOrder (request G c p) d
local notation "H₀" => @mkRun _ _ _ _ _ _ _ _ ord _ _ _ _ _ hist hp
local notation "l₀" => main G c p hp
local notation "y₀" => extra G c p hp hist

def localSide (a : Request) (r : ℕ) (u : Tip) := decide (touch a r u.1 = u.2)

theorem localSide_eq :
    let _ := ord
    ∀ t, seatLoc (H:=H₀) l₀ y₀ r t (localSide (request G c p) r.val (stamp u)) u.1 = (H₀).loc u := by
  let _ := ord
  intro _ t
  rw [seatLoc_eq]
  change port G c p _ r u.1 = if u.2 then G.second u.1 else G.first u.1
  cases h : u.2 <;> rcases Bool.eq_false_or_eq_true (touch (request G c p) r.val u.1.val)
    with hh|hh <;> simp [localSide,stamp,port,h,hh]

def seats (hlog : history (request G c p) = schedule L) (P : Finset (Fin m))
    (hP : ∃ t ∈ L, t.prior = P) :
    let _ := ord
    Seats (H:=H₀) l₀ y₀ r P u :=
  let _ := ord
  chooseSeats H₀ P r u l₀ y₀ (localSide (request G c p) r.val (stamp u))
    (localSide_eq G c p hp hist r u)
    (by obtain ⟨t,ht,rfl⟩ := hP; exact priority_ordered G c p hist hlog t ht)
    (by obtain ⟨t,ht,rfl⟩ := hP; exact main_outside G c p hp hist hlog t ht)
    (firstExit (number G c p) G.src G.dst _)

end ForestBCR.Poly.OwnerIndex
