import ForestBCR.PolyBundleCost

/-! # Exact matching of the computed groups with the analytical family -/
namespace ForestBCR.Poly.Bundle
open Finset Network Pruning Segments
open Couple (Matrix)
open scoped Classical
noncomputable section

def index (a : Request) (v : Input) : Group v.1 ≃ Fin (groups a v).length :=
  finCongr (by simp [groups])

theorem lookup (a : Request) (v : Input) (i : Group v.1) :
    RayChoice.item (groups a v) (index a v i).val = package a v i.val := by
  simp only [RayChoice.item,groups,List.map_range_eq_ofFn]
  exact List.getD_ofFn _ i _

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

theorem item_eq (i : Group t) :
    RayChoice.item (groups req (t,w)) (index req (t,w) i).val =
      let m := entry w (h.name ((f).leader i))
      let block := if m.2.1 then m.1.2.1 else d + i.val
      (((m.1.1,block),groupLabels d w (names t i)),cheapest req w (names t i),
        (((Couple.split t).get i).2:ℚ)/Couple.scale t) := by
  have he : (req).1.1.2.length = d := by simp [request,config,encode]
  rw [lookup,package]
  simp only [he,List.getD_eq_getElem _ _ i.isLt,← List.get_eq_getElem,
    show ((Couple.split t).get i).1 = names t i from rfl,leader_eq (p:=p) (h:=h)]

include b
theorem encoded :
    RayChoice.Encodes (f).family (groups req (t,w)) (index req (t,w)) (network req w) := by
  have hpos (i) := ((member i _).mp ((f).mem i)).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i
    rw [item_eq (p:=p) (h:=h)]
    exact b.row _ (hpos i)
  · intro i
    rw [item_eq (p:=p) (h:=h)]
    change (if (entry w _).2.1 then _ else _) = _
    rw [b.owner _ (hpos i)]
    cases he : p.owner ((f).leader i) with
    | none =>
      simp only [RayChoice.code,Run.Family.block,Run.Plan.Fibres.family,he]
      rfl
    | some j =>
      simp only [RayChoice.code,Run.Family.block,Run.Plan.Fibres.family,he]
      exact b.tag _ (hpos i) _ he
  · intro i u
    rw [item_eq (p:=p) (h:=h)]
    exact flagged_eq b _ _
  · intro i
    rw [item_eq (p:=p) (h:=h)]
    rfl
  intro i
  rw [item_eq (p:=p) (h:=h)]
  change (((((Couple.split t).get i).2 : ℚ) / Couple.scale t : ℚ) : ℝ) = _
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  change _ = (1/(Couple.scale t:ℝ)) * ((Couple.split t).get i).2
  ring

end
end ForestBCR.Poly.Bundle
