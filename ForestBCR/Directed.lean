import ForestBCR.Advance

/-! # The common mesh in either direction of travel -/
noncomputable section
namespace ForestBCR.Subdivision
open Network Finset Segments Params Restoration
open scoped Classical
variable {V E D I : Type} [Fintype V] [Fintype E] {G : Network V E D} {c x : E → ℝ}
    {L : List (Phase V E)} {P : Finset E} {r i : V} {s t M : ℝ} {e : E ⊕ E}

def coord (G : Network V E D) (L : List (Phase V E)) (r : V) (e : E ⊕ E) (i : V) (t : ℝ) :=
  progress G L (G.left (und e)) (G.right (und e)) r i (start e t)

def point (hist : G.History x P c L) (r : V) (e : E ⊕ E) (hs : Blend s) :=
  Sample.interior hist r (und e) (start_mem e hs)

variable (hist : G.History x P c L) (hm : 0 ≤ M)

theorem point_height (r : V) (e : E ⊕ E) (hs : Blend s) :
    (point hist r e hs).pt.z = height G L r e s :=
  (Node.edge_node hist (G.left (und e)) (G.right (und e)) r (start_mem e hs)).choose_spec.height

theorem point_coord (r : V) (e : E ⊕ E) (hs : Blend s) (i : V) :
    (point hist r e hs).pt.along i = coord G L r e i s :=
  (project hist (Node.edge_node hist (G.left (und e)) (G.right (und e)) r
    (start_mem e hs)).choose_spec i).1

theorem point_link (r : V) (e : E ⊕ E) (hs : Blend s) (ht : Blend t) (h : s ≤ t) :
    link G c ((t-s)*arcCost c e) (point hist r e hs).paint (point hist r e ht).paint := by
  cases e with
  | inl e => exact link.edge G c e hs.1 h ht.2
  | inr e =>
    have hu := (link.edge G c e (sub_nonneg.mpr ht.2) (sub_le_sub_left h 1)
      (sub_le_self 1 hs.1)).symm
    rw [show 1-s-(1-t) = t-s by ring] at hu
    exact hu

theorem point_ends (r : V) (e : E ⊕ E) (s : ℝ) (hs : Blend s) (h : s = 0 ∨ s = 1) (i : V) :
    let a := point hist r e hs
    let b := Sample.vertex hist r (if s = 0 then G.src e else G.dst e)
    link G c 0 a.paint b.paint ∧ a.pt.z = b.pt.z ∧ a.pt.along i = b.pt.along i := by
  dsimp only
  rw [point_height,point_coord,Sample.vertex_paint]
  have hi := altitude_ends hist (G.left (und e)) (G.right (und e)) i
  have hr := altitude_ends hist (G.left (und e)) (G.right (und e)) r
  have he (v : V) : (G.phi L r i + G.phi L i v - G.phi L r v)/2 =
      (Sample.vertex hist r v).pt.along i := by
    have hh := hist.stem_upper r v i
    rw [stem_comm G L r v i] at hh
    simp only [Sample.vertex,Node.along,Node.shared,min_eq_right hh]
    rw [sep_identity G L r i v];ring
  constructor
  · apply funds.base ∅ (by simp [price])
    intro u hu hu'
    rcases h with rfl|rfl <;> cases e <;>
      simp [Sample.paint,point,Sample.interior,start,between,site,hu',not_le.mpr hu,src,dst,und]
  · unfold coord height progress
    rcases h with rfl|rfl <;> cases e <;>
      simp only [start,Sum.elim_inl,Sum.elim_inr,sub_zero,sub_self,hr.1,hr.2,hi.1,hi.2,he,
        one_ne_zero,↓reduceIte] <;> exact ⟨rfl,rfl⟩

theorem rev_fixed {f : ℝ → ℝ} (h : Fixed f (1-t) (1-s)) : Fixed (fun u => f (1-u)) s t := by
  obtain ⟨p,hp⟩ := h
  refine ⟨(-p.1,p.1+p.2),fun u hu hu' => ?_⟩
  dsimp only
  rw [hp _ (sub_le_sub_left hu' _) (sub_le_sub_left hu _)]
  simp [val]; ring

theorem rev_stable {f : ℝ → Prop} (h : Stable f (1-t) (1-s)) : Stable (fun u => f (1-u)) s t := by
  intro u hu hu'
  dsimp only
  rw [h _ (sub_lt_sub_left hu' _) (sub_lt_sub_left hu _)]
  exact and_comm

variable [Fintype I]

def Regular (G : Network V E D) (c : E → ℝ) (L : List (Phase V E))
    (M : ℝ) (e : E ⊕ E) (r : V) (loc : I → V) (N : ℕ) (l : I → ℝ) (z : Partition) :=
  ∀ t ∈ z.ticks, ∀ j, Fixed (height G L r e) (z.lo t) t ∧
    Fixed (coord G L r e (loc j)) (z.lo t) t ∧
    Stable (fun s => small G c L M (G.left (und e)) (G.right (und e)) r (loc j) N (l j) (start e s))
      (z.lo t) t ∧
    Stable (fun s => big G c L M (G.left (und e)) (G.right (und e)) r (loc j) (l j) (start e s))
      (z.lo t) t

theorem mesh_exists (G : Network V E D) (c : E → ℝ) (L : List (Phase V E)) (M : ℝ)
    (e : E ⊕ E) (r : V) (loc : I → V) (N : ℕ) (l : I → ℝ) :
    ∃ z, Regular G c L M e r loc N l z := by
  obtain ⟨S,h₀,h₁,hb,hh⟩ := grid G c L M (und e) r loc N l
  let z : Partition := ⟨S.image (start e),by
    cases e with
    | inl e => exact ⟨mem_image_of_mem _ h₀,mem_image_of_mem _ h₁⟩
    | inr e => exact ⟨mem_image.mpr ⟨1,h₁,sub_self _⟩,mem_image.mpr ⟨0,h₀,sub_zero _⟩⟩,
    fun u hu => by
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact start_mem e (hb _ hv)⟩
  refine ⟨z,fun t ht j => ?_⟩
  obtain ⟨hlo,_,hg⟩ := z.left ht
  have hl := (z.valid _ hlo).1
  have hr := (z.valid _ (mem_filter.mp ht).1).2
  cases e with
  | inl e =>
    exact hh _ _ hl hr (fun v hv hv' h => hg v hv hv' (mem_image_of_mem _ h)) j
  | inr e =>
    have hgap : Gap S (1-t) (1-z.lo t) := by
      intro v hv hv' h
      exact hg (1-v) (by linarith) (by linarith) (mem_image_of_mem _ h)
    obtain ⟨ha,hb,hc,hd⟩ := hh _ _ (sub_nonneg.mpr hr) (sub_le_self _ hl) hgap j
    exact ⟨rev_fixed ha,rev_fixed hb,rev_stable hc,rev_stable hd⟩

end ForestBCR.Subdivision
