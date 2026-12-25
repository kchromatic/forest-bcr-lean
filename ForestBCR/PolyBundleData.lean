import ForestBCR.PolyBundleTree

/-!
# Local atom data suffice for the physical trial

For each positive atom the network at a threshold comprises its paired
paths or its walk. The local condition records the cost in the threshold
integral, the starting point and the available contacts. The computation
of the group, the common threshold and all output masks is internal.
-/
namespace ForestBCR.Poly.Bundle
open Finset Network Pruning Segments
open Couple (Matrix)
open scoped Classical
noncomputable section

variable {n m d : ℕ} {U I J T : Type}
    [LinearOrder (Fin d)] [Fintype U] [LinearOrder J]
    {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} {l : Window.Lists H.G H.root H.x}
    {L : List (Phase (Fin n) (Fin m))} {k : Finset (Fin m) → Finset (Fin n) → Fin d}
    {v : Ray.Tokens J T} {S : Finset (Fin d × Bool)} {c : Fin m → ℚ} {θ : ℝ}
    {p : H.Plan l k L S v I U} {z : p.Routes (realWeights c) θ}
    {a : Request} {t : Matrix} {w : Directory} {h : Couple.Describes p.d t}

def Covers (a : Request) (z : p.Routes (realWeights c) θ) (x : U) (v : Meta) :=
  funds (realWeights c) (toll z x) fun τ N =>
    ∀ q, agrees v.2.2.2 τ q → edges m (purchase a v q) ⊆ N ∧
      Reached z x τ (edges m (purchase a v q))

structure Physical (a : Request) (z : p.Routes (realWeights c) θ)
    (h : Couple.Describes p.d t) (w : Directory) : Prop where
  row : ∀ x, 0 < p.d.mass x → (entry w (h.name x)).1.1 = (p.row x).val
  owner : ∀ x, 0 < p.d.mass x → (entry w (h.name x)).2.1 = (p.owner x).isSome
  tag : ∀ x, 0 < p.d.mass x → ∀ u, p.owner x = some u → (entry w (h.name x)).1.2.1 = u.val
  loc : ∀ x, 0 < p.d.mass x → p.owner x = none → (entry w (h.name x)).1.2 = stamp (p.loc x)
  covers : ∀ x, 0 < p.d.mass x → Covers a z x (entry w (h.name x))

abbrev Group (t : Matrix) := Fin (Couple.split t).length
def names (t : Matrix) (i : Group t) := ((Couple.split t).get i).1
def fibres (p : H.Plan l k L S v I U) (h : Couple.Describes p.d t) : p.Fibres (Group t) :=
  Couple.Coding.fibres p (Couple.split_correct h)

local notation "f" => fibres p h

theorem member (i : Group t) (x : U) :
    x ∈ (f).members i ↔ 0 < p.d.mass x ∧ h.name x ∈ names t i :=
  h.coding.mem

theorem listed (i : Group t) (j : ℕ) :
    j ∈ names t i ↔ ∃ x ∈ (f).members i, h.name x = j := by
  constructor
  · intro hj
    obtain ⟨x,hx,rfl⟩ := (Couple.split_correct h).live _ (List.get_mem _ i) j hj
    exact ⟨_,(member i x).mpr ⟨hx,hj⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ((member i x).mp hx).2

theorem leader_eq (i : Group t) : leader t (names t i) = h.name ((f).leader i) := by
  have he (j) : j ∈ (names t i).filter (fun j => (Couple.row t j).1.1) ↔
      j = h.name ((f).leader i) := by
    rw [List.mem_filter,listed (p:=p) (h:=h)]
    constructor
    · rintro ⟨⟨x,hx,rfl⟩,ht⟩
      exact congrArg h.name ((f).unique hx ((h.terminal _ ((member i _).mp hx).1).mp ht))
    rintro rfl
    exact ⟨⟨_,(f).mem i,rfl⟩,(h.terminal _ ((member i _).mp ((f).mem i)).1).mpr ((f).stop i)⟩
  unfold leader
  generalize (names t i).filter _ = u at *
  cases u with
  | nil => simpa using (he _).mpr rfl
  | cons j u => exact (he _).mp List.mem_cons_self

variable (b : Physical a z h w)
include b

theorem marked_eq (i : Group t) (u : Fin d × Bool) :
    marked w (names t i) (stamp u) ↔ u ∈ (f).labels i := by
  simp only [marked,List.any_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    Run.Plan.Fibres.labels,Run.Plan.Fibres.rays,mem_image,mem_filter]
  constructor
  · rintro ⟨j,hj,hb,hl⟩
    obtain ⟨x,hx,rfl⟩ := (listed (p:=p) (h:=h) i j).mp hj
    have hp := ((member i _).mp hx).1
    rw [b.owner x hp,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at hb
    rw [b.loc x hp hb] at hl
    exact ⟨x,⟨hx,hb⟩,by simpa [stamp,Fin.val_inj,Prod.ext_iff] using hl⟩
  rintro ⟨x,⟨hx,hb⟩,rfl⟩
  obtain ⟨hp,hm⟩ := (member i _).mp hx
  exact ⟨_,hm,by rw [b.owner x hp,hb];rfl,b.loc x hp hb⟩

theorem flagged_eq (i : Group t) (u : Fin d × Bool) :
    Deletion.flagged (groupLabels d w (names t i)) (stamp u) ↔ u ∈ (f).labels i := by
  rw [← marked_eq b]
  obtain ⟨u,_|_⟩ := u <;>
    simp [stamp,Deletion.flagged,groupLabels,bits,List.map_range_eq_ofFn]

end
end ForestBCR.Poly.Bundle
