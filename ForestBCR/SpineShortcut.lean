import ForestBCR.SpineCover
import ForestBCR.Stops

/-!
# A single rounded spine for each shortcut test

Separate the branches at rejected inspections from the walk itself.
A jumped label is visited by the walk, so it has a branch of cost zero.
A single common threshold then produces one network with individual
branch costs. The deletion tests only need the network before attaching
the branches.
-/
noncomputable section
namespace ForestBCR.Poly.Deletion.Spine
open Network Finset Pruning Segments Params
open scoped Classical
variable {V E D R J U : Type} [Fintype V] [Fintype E] [Fintype D] [Fintype R]
    [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {S : Finset (D × Bool)}
    {c : E → ℝ} {X : Finset (Finset E)} {I : Finset J} {B : Finset E}


def View (G : Network V E D) (c : E → ℝ) (v : V) (loc : J → V) (I : Finset J) (z : ℝ)
    (B : Finset E) :=
  ∃ N : J → Finset E, (∀ j ∈ I, G.part (B ∪ N j) (loc j) = G.part (B ∪ N j) v) ∧
    price c B + ∑ j ∈ I, price c (N j) ≤ z

theorem Good.from_view (hp : Good H k L c S X) {l : J → D × Bool} {dur : J → ℝ}
    {u : D × Bool} (hu : u ∈ S) (hinj : Set.InjOn l ↑I)
    (hs : ∀ i ∈ I, l i ∈ S ∧ l i ≠ u) (hd : ∀ i ∈ I, dur i ≤ H.lifetime k L (l i))
    {a : ℝ} (ha : 0 ≤ a) (hm : ∀ i ∈ I, dur i ≤ a) (hl : a ≤ H.lifetime k L u)
    {w : ℝ} (h : ∃ B ∈ X, View H.G c (H.loc u) (fun j => H.loc (l j)) I w B) :
    A * ∑ i ∈ I, dur i ≤ w := by
  obtain ⟨B,hB,N,hn,hprice⟩ := h
  exact ((hp B hB).anchor hu hinj hs hd ha hm hl hn).trans hprice

namespace Cut
open Shortcut Shortcut.Data
variable [LinearOrder J] {d : Shortcut.Data J} {x : ℕ} {es : List (Action J)}
    {G : Network V E D} (f : d.Geometry) (p : ℕ → ℝ → V) (loc : J → V)

omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem branches (hc : ∀ e, 0 ≤ c e) (hf : f.physical p loc G c) (h : d.Legal x I es) :
    ∃ (q : J → ℝ → V) (g : J → ℝ), (∑ j ∈ Shortcut.Data.labels es, g j) = (es.map f.link).sum ∧
      (∀ j ∈ Shortcut.Data.labels es, Segments.link G c (g j) (site (loc j)) (q j)) ∧
      funds c (es.map f.cost).sum (fun t N => ∀ j ∈ Shortcut.Data.labels es,
        G.part N (q j t) = G.part N (p x t)) := by
  induction h with
  | finish =>
    exact ⟨fun _ => p 0,fun _ => 0,by simp [Shortcut.Data.labels],by simp [Shortcut.Data.labels],
      funds.base ∅ (by simp [ForestBCR.price]) (by simp [Shortcut.Data.labels])⟩
  | @keep x I es hx _ _ ih =>
    obtain ⟨q,g,hg,hl,hf'⟩ := ih
    refine ⟨q,g,by simpa [Geometry.link,Shortcut.Data.labels] using hg,hl,?_⟩
    refine funds.join hc (hf.1 x hx) hf' (by simp [Geometry.cost]) ?_
    intro t S T hs ht j hj
    exact (enlarge (ht j hj) subset_union_right).trans (enlarge hs.symm subset_union_left)
  | @jump x I es j _ hj he ih =>
    obtain ⟨q,g,hg,hl,hf'⟩ := ih
    have hn : j ∉ Shortcut.Data.labels es := fun h => notMem_erase _ _ (he.subset h)
    have hh := hf.2 j x hj
    let r (i : J) := if i = j then site (loc j) else q i
    refine ⟨r,fun i => if i = j then 0 else g i,?_,?_,?_⟩
    · rw [Shortcut.Data.labels,sum_insert hn]
      simp only [ite_true,zero_add,List.map_cons,List.sum_cons,Geometry.link]
      exact (sum_congr rfl fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi hn)).trans hg
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [r,ite_true]
        exact funds.base ∅ (by simp [ForestBCR.price]) (fun _ _ _ => rfl)
      simpa only [r,ite_eq_right (ne_of_mem_of_not_mem hi hn)] using hl i hi
    have hb := funds.join hc hh.1 hh.2 le_rfl (z:=fun t S =>
      G.part S (loc j) = G.part S (p x t) ∧ G.part S (p (d.last j) t) = G.part S (p x t))
      (fun _ _ _ ha hb => ⟨enlarge ha.symm subset_union_left,
        (enlarge hb.symm subset_union_right).trans (enlarge ha.symm subset_union_left)⟩)
    refine funds.join hc hb hf' (by simp [Geometry.cost]) ?_
    intro t S T hs ht i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [show r i = site (loc i) from ite_eq_left rfl]
      exact enlarge hs.1 subset_union_left
    rw [show r i = q i from ite_eq_right (ne_of_mem_of_not_mem hi hn)]
    exact (enlarge (ht i hi) subset_union_right).trans (enlarge hs.2 subset_union_left)
  | @reject x I es j _ hj he ih =>
    obtain ⟨q,g,hg,hl,hf'⟩ := ih
    have hn : j ∉ Shortcut.Data.labels es := fun h => notMem_erase _ _ (he.subset h)
    let r (i : J) := if i = j then p x else q i
    refine ⟨r,fun i => if i = j then f.distance j x else g i,?_,?_,?_⟩
    · rw [Shortcut.Data.labels,sum_insert hn]
      simp only [ite_true,List.map_cons,List.sum_cons,Geometry.link]
      exact congrArg (_ + ·) ((sum_congr rfl fun i hi =>
        ite_eq_right (ne_of_mem_of_not_mem hi hn)).trans hg)
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · simp only [r,ite_true];exact (hf.2 _ _ hj).1.symm
      simpa only [r,ite_eq_right (ne_of_mem_of_not_mem hi hn)] using hl i hi
    refine hf'.modify (by simp [Geometry.cost]) ?_
    intro t S hs i hi
    rcases mem_insert.mp hi with rfl|hi
    · simp [r]
    rw [show r i = q i from ite_eq_right (ne_of_mem_of_not_mem hi hn)]
    exact hs i hi


omit [Fintype E] [Fintype D] [LinearOrder D] in
theorem realize (hc : ∀ e, 0 ≤ c e) (hf : f.physical p loc G c) (h : d.Legal x I es)
    {u : V} (hu : p x = site u) :
    ∃ B, View G c u loc (Shortcut.Data.labels es) ((es.map f.cost).sum + (es.map f.link).sum) B := by
  obtain ⟨q,g,hg,hl,hf'⟩ := branches f p loc hc hf h
  have hh (j) (hj : j ∈ Shortcut.Data.labels es) :
      funds c (g j) (fun t S => G.part S (loc j) = G.part S (q j t)) := hl _ hj
  obtain ⟨t,B,N,hB,hN,hp⟩ := same_threshold (Q:=fun j t S => G.part S (loc j) = G.part S (q j t))
    hf' hh
  rw [hg] at hp
  rw [hu] at hB
  refine ⟨B,N,fun i hi => ?_,hp⟩
  exact (enlarge (hN i hi) subset_union_right).trans (enlarge (hB i hi) subset_union_left)

end Cut

open Restoration
variable [LinearOrder J]

def Includes (X : Finset (Finset E)) (H : Run V E D R) (c : E → ℝ)
    (u : D × Bool) (l : J → D × Bool) (f : Prefix J) (q : Rule) (I : Finset J) :=
  let es := (f.data q).run I
  ∃ B ∈ X, View H.G c (H.loc u) (fun j => H.loc (l j)) (Shortcut.Data.labels es)
    ((es.map (f.geom q).cost).sum + (es.map (f.geom q).link).sum) B

theorem Good.shortcut (hp : Good H k L c S X) (f : Prefix J) (q : Rule)
    {l : J → D × Bool} {i : D × Bool}
    (hi : i ∈ S) (hl : Set.InjOn l ↑I) (hs : ∀ j ∈ I, l j ∈ S ∧ l j ≠ i)
    {a : ℝ} (ha : 0 ≤ a) (hai : a ≤ H.lifetime k L i)
    (hd : ∀ j ∈ I, f.dur j ≤ a ∧ f.dur j ≤ H.lifetime k L (l j))
    (hf : Includes X H c i l f q I) : f.Packed q I := by
  have hr := (f.data q).legal_run I
  exact hp.from_view (I:=Shortcut.Data.labels ((f.data q).run I)) (l:=l) (dur:=f.dur)
    hi (fun _ hj _ hk => hl (hr.subset hj) (hr.subset hk))
    (fun j hj => hs j (hr.subset hj)) (fun j hj => (hd j (hr.subset hj)).2)
    ha (fun j hj => (hd j (hr.subset hj)).1) hai hf

variable {u : D × Bool} {r : R} {P : Finset E}
    (d : H.Previous k L r S u J)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (f : Trace H.G c L (H.root r) (H.loc u)) (q : Rule)

open Pruning.Run Pruning.Run.Previous

def Inspected (X : Finset (Finset E)) :=
  Includes X H c u d.label (d.scan hist hs ho hk f) q d.active

theorem one_inspection (hq : Trace.bounded q) :
    ∃ B, Inspected d hist hs ho hk f q {B} := by
  obtain ⟨B,hB⟩ := Cut.realize _ _ _ hist.cost_nonneg
    (f.physical hist cap_pos (d.prior hist hs ho hk) q hq)
    (((d.scan hist hs ho hk f).data q).legal_run d.active) f.start
  exact ⟨B,B,mem_singleton_self _,hB⟩

theorem check (hp : Good H k L c S X) (hv : Inspected d hist hs ho hk f q X) :
    (d.scan hist hs ho hk f).Packed q d.active := by
  apply hp.shortcut _ _ d.survives d.distinct d.good d.positive.le
    (ray_time_le hist k r u) _ hv
  intro j hj
  have he : Trace.time (d.prior hist hs ho hk) j = H.rayTime k L r (d.label j) := by
    simp [Trace.time,prior,hj]
  change Trace.time _ j ≤ _ ∧ Trace.time (d.prior hist hs ho hk) j ≤ _
  rw [he]
  exact ⟨(d.smaller j hj).2,ray_time_le hist k r _⟩

end ForestBCR.Poly.Deletion.Spine
end
