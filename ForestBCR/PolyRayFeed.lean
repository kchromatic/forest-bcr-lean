import ForestBCR.PolyRayMass
/-! # Exact incidence between the path list and the sparse register -/
namespace ForestBCR.Poly.RayIndex
open Network Finset Pruning Flow
open scoped Classical
noncomputable section
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  (k : Finset (Fin m) → Finset (Fin n) → Fin d) (L : List (Phase (Fin n) (Fin m))) (s : Slot)
  (hord : ord = priorityOrder (request G c p) d)
  (hg : H.G = G) (hx : H.x = p.real) (hr : H.root = id)
  (hw : observe (clock (request G c p)) = phases L)
  (hs : H.Sync L) (hk : ∀ t, H.Primary t (k (H.edges t)))
local notation "reg" => register G c p k L s hord hg hx hr hw hs hk
local notation "tab" => feed G c p reg

def pathKey {J : Type} [LinearOrder J] (b : H.Register k L (Deletion.survivors d s) J)
    (t : b.Tag) := named G c p (b.row t.1) (b.label t.1) t.2.val

theorem pathKey_injective {J : Type} [LinearOrder J]
    (b : H.Register k L (Deletion.survivors d s) J) :
    Function.Injective (pathKey G c p k L s b) := by
  rintro ⟨i,P⟩ ⟨j,Q⟩ he
  have hh : key (b.row i,b.label i) = key (b.row j,b.label j) := congrArg Prod.fst he
  obtain rfl : i = j := b.unique _ _ (congrArg Prod.fst (key_injective hh))
    (congrArg Prod.snd (key_injective hh))
  have hv : pack (number G c p) P.val = pack (number G c p) Q.val := congrArg Prod.snd he
  have hp := congrArg (picked (number G c p)) hv
  rw [picked_pack,picked_pack] at hp
  exact congrArg (Sigma.mk i) (Subtype.ext hp)

theorem travel_eq {J : Type} [LinearOrder J]
    (b : H.Register k L (Deletion.survivors d s) J) (hg : H.G = G) (hr : H.root = id)
    (t : b.Tag) :
    ArcOrder.Sequence (number G c p) G.src G.dst (b.xrow t) (source G (b.name t))
      (b.path t) (travel (request G c p) (pathKey G c p k L s b t)) := by
  have h := b.valid t
  rw [hg,hr,id_eq,show H.loc (b.name t) = source G (b.name t) by
    rw [Run.loc,Run.tip,hg];rfl] at h
  have he := ArcOrder.arcs_correct G c p (b.xrow t) (b.name t)
    (pack (number G c p) (b.path t)) (by rw [picked_pack];exact h)
  rw [picked_pack] at he
  exact he

theorem weight_eq {J : Type} [LinearOrder J]
    (b : H.Register k L (Deletion.survivors d s) J) (hg : H.G = G)
    (hx : H.x = p.real) (hr : H.root = id)
    (t : (feed G c p b).Tag) :
    (mass (request G c p) (pathKey G c p k L s (feed G c p b) t) : ℝ) = (feed G c p b).mass t := by
  have hp := H.valid
  rw [hg,hx,hr] at hp
  rw [pathKey,mass_eq G c p _ _ _ hp,Run.Register.mass]
  exact (congrFun (feed_weight G c p b hg hx hr t.1) t.2.val).symm

theorem tags_nodup (a : Request) (b : Slot) : (tags a b).Nodup :=
  (List.nodup_dedup _).filter _

include hord hg hx hr hw hs hk
theorem mem_tags (x : PathKey) :
    let _ := order G c p k L s H
    x ∈ tags (request G c p) s ↔ ∃ t : (tab).Tag, pathKey G c p k L s tab t = x := by
  let _ := order G c p k L s H
  intro _
  have hp := H.valid
  rw [hg,hx,hr] at hp
  rw [tags,List.mem_filter,List.mem_dedup,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨j,hj,h⟩,hm⟩
    obtain ⟨i,rfl⟩ := (mem_names G c p k L s hord hg hx hr hw hs hk j).mp hj
    let P := picked (number G c p) x.2
    have he : x = named G c p ((reg).row i) ((reg).label i) P :=
      pool_canonical G c p i.val.1 i.val.2 h
    have hn : (tab).wt i P ≠ 0 := by
      rw [feed_weight G c p reg hg hx hr,← mass_eq G c p _ _ _ hp,← he]
      exact (Rat.cast_pos (K:=ℝ) |>.mpr hm).ne'
    exact ⟨⟨i,⟨P,hn⟩⟩,he.symm⟩
  rintro ⟨t,rfl⟩
  have hm := t.2.property
  have hv : 0 < (tab).mass t := lt_of_le_of_ne ((tab).nn t) (Ne.symm hm)
  refine ⟨⟨label k L s t.1,(mem_names G c p k L s hord hg hx hr hw hs hk _).mpr ⟨_,rfl⟩,?_⟩,
    Rat.cast_pos (K:=ℝ) |>.mp ((weight_eq G c p k L s reg hg hx hr t).symm ▸ hv)⟩
  unfold pathKey
  generalize he : t.2.val = P at hm ⊢
  rw [feed_weight G c p reg hg hx hr] at hm
  exact in_pool G c p _ _ P hm

end
end ForestBCR.Poly.RayIndex
