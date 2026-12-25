import ForestBCR.LocationSheet

/-!
Coordinate intervals of the separating sheet. On each route the cells
tile the whole interval. The root-side cells are read in reverse, so
a single base point chosen at the low coordinate belongs in the
closure of every window meeting the same cell.
-/
noncomputable section
namespace ForestBCR.Pruning.Run.Sheet
open Network Finset ForestBCR.Subdivision
open scoped Classical
variable {V E D R C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {P Q : Finset E} {r : R} {u : D × Bool} {U : Finset V}
    {k : Finset E → Finset V → D} {c : E → ℝ} {B : Finset ℝ} [Fintype C]
    {s : H.Sheet k L C} {i j : C} {t : ℝ}

def Along (s : H.Sheet k L C) (i : C) (r : R) (u : D × Bool) :=
  s.row i = r ∧ splits (s.part i) (H.loc u) (H.root r)

lemma active (s : H.Sheet k L C) (i) : s.part i ∈ H.G.act (s.phase i) :=
  (mem_filter.mp (s.live i)).2.1

variable (hist : H.G.History H.x.total P c L) (hs : H.Sync L)
    (ho : H.G.Ordered L) (hk : ∀ t, H.Primary t (k (H.edges t)))

include hs hk in
lemma bij (hm : ∃ p ∈ L, p.prior = Q) :
    Set.BijOn (H.holder Q) ↑(H.labels k Q) ↑(H.G.act Q) := by
  obtain ⟨p,hp,rfl⟩ := hm
  obtain ⟨t,he⟩ := hs.covers p hp
  rw [← he]; exact label_bijective (hk t)

include hs hk in
theorem total (s : H.Sheet k L C) (r : R) (u : D × Bool) :
    ∑ i with s.Along i r u, s.len i = H.G.phi L (H.root r) (H.loc u) := by
  let f (Q : Finset E) (z : R) (l : D × Bool) :=
    if z = r then side (H.holder Q l) (H.root r) (H.loc u) else 0
  trans ∑ i, s.len i * f (s.phase i) (s.row i) (s.label i)
  · rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    unfold f side Along part; split_ifs <;> simp <;> tauto
  rw [s.integrate]
  refine integrate_on fun p hp => ?_
  simp only [f,← ite_sum_zero,sum_ite_eq']
  have hb := bij hs hk (Q:=p.prior) ⟨p,hp,rfl⟩
  simp only [mem_univ,ite_true]
  exact sum_bij (fun u _ => H.holder p.prior u) (fun _ hu => hb.1 hu)
    (fun _ ha _ hb' => hb.2.1 ha hb') (fun _ hh => by obtain ⟨v,hv,he⟩ := hb.2.2 hh; exact ⟨v,hv,he⟩) (fun _ _ => rfl)

namespace Mosaic
variable (m : s.Mosaic B)

def lo (i : C) (u : D × Bool) := s.coordinate i (H.loc u)
  (if s.base i ∈ s.part i then m.right i else m.left i)
def hi (i : C) (u : D × Bool) := s.coordinate i (H.loc u)
  (if s.base i ∈ s.part i then m.left i else m.right i)

lemma region (i) : 0 ≤ m.left i ∧ m.left i < m.right i ∧
    m.right i ≤ observed L (s.phase i) ∧ m.right i - m.left i = s.len i := m.grid.1 i

include m
lemma positive (i) : 0 < s.len i := by
  obtain ⟨_,h,_,he⟩ := m.region i;linarith
lemma time (i) : 0 < observed L (s.phase i) := by
  obtain ⟨hl,hm,hr,_⟩ := m.region i
  exact (hl.trans_lt hm).trans_le hr

lemma length (i u) : m.hi i u - m.lo i u = s.len i := by
  have he := (m.region i).2.2.2
  unfold hi lo coordinate; split <;> linarith

lemma strict (i u) : m.lo i u < m.hi i u := sub_pos.mp (by rw [m.length]; exact m.positive i)

lemma clear (i u) : Gap B (m.lo i u) (m.hi i u) := by
  intro t hl ht he
  simp only [lo,hi,coordinate] at hl ht
  by_cases h : s.base i ∈ s.part i <;> simp only [h,ite_true,ite_false] at hl ht
  · have hh := m.grid.2.2 i (H.loc u)
      (H.G.phi L (s.base i) (H.loc u) - H.G.climb L (s.phase i) (s.base i) - t)
      (by linarith) (by linarith)
    exact hh (by simpa only [coordinate,h,ite_true,sub_sub_cancel] using he)
  · have hh := m.grid.2.2 i (H.loc u) (t-H.G.climb L (s.phase i) (H.loc u))
      (by linarith) (by linarith)
    exact hh (by simpa only [coordinate,h,ite_false,add_sub_cancel] using he)

lemma fits (h : s.Along i r u) :
    H.G.routeLo L (s.phase i) (s.part i) (H.root r) (H.loc u) ≤ m.lo i u ∧
    m.hi i u ≤ H.G.routeHi L (s.phase i) (s.part i) (H.root r) (H.loc u) := by
  obtain ⟨hl,_,hr,_⟩ := m.region i
  simp only [routeHi,routeLo,lo,hi,coordinate,base,h.1]
  split <;> constructor <;> linarith

include hist in
lemma bounds (h : s.Along i r u) :
    0 ≤ m.lo i u ∧ m.hi i u ≤ H.G.phi L (H.root r) (H.loc u) := by
  have hh := hist.route_bounds (s.active i) h.2
  exact ⟨hh.1.trans (m.fits h).1,(m.fits h).2.trans hh.2⟩

include hist hs hk in
lemma apart (hn : i ≠ j) (h : s.Along i r u) (h' : s.Along j r u) :
    m.hi i u ≤ m.lo j u ∨ m.hi j u ≤ m.lo i u := by
  by_cases he : (s.phase i,s.part i) = (s.phase j,s.part j)
  · obtain ⟨hp,hu⟩ := Prod.mk.inj he
    have hr := h.1.trans h'.1.symm
    have hv : s.label i = s.label j := by
      have hh := s.live i
      unfold part at hu
      rw [hp] at hh hu
      exact (bij hs hk (s.mem j)).2.1 hh (s.live j) hu
    have hb : s.base i = s.base j := congrArg H.root hr
    simp only [lo,hi,coordinate,hb,hp,hu]
    rcases m.grid.2.1 i j hn hp hr hv with h|h <;> split <;> first | left;linarith | right;linarith
  exact (hist.route_disjoint (s.active i) h.2 (s.active j) h'.2 he (m.time i) (m.time j)).imp
    (fun hh => (m.fits h).2.trans (hh.trans (m.fits h').1))
    (fun hh => (m.fits h').2.trans (hh.trans (m.fits h).1))

def mid (i : C) (u : D × Bool) := (m.lo i u + m.hi i u)/2

lemma interior (i u) : m.lo i u < m.mid i u ∧ m.mid i u < m.hi i u := by
  unfold mid;constructor <;> linarith [m.strict i u]
lemma avoids (i u) : m.mid i u ∉ B := m.clear i u _ (m.interior i u).1 (m.interior i u).2

def location (hist : H.G.History H.x.total P c L) (i : C) : H.G.Location L where
  phase := (s.mem i).choose
  part := s.part i
  offset := (m.left i + m.right i)/2
  onList := (s.mem i).choose_spec.1
  active := by rw [(s.mem i).choose_spec.2];exact s.active i
  pos := by obtain ⟨h,h',_⟩ := m.region i;linarith
  interior := by
    rw [← hist.seen_exact (s.mem i).choose_spec.1,(s.mem i).choose_spec.2]
    obtain ⟨_,h,h',_⟩ := m.region i;linarith

lemma loc_part (i) : (m.location hist i).part = s.part i := rfl
lemma loc_phase (i) : (m.location hist i).phase.prior = s.phase i := (s.mem i).choose_spec.2
lemma loc_coord (i u) : (m.location hist i).coord (s.base i) (H.loc u) = m.mid i u := by
  rw [(m.location hist i).position,m.loc_phase,m.loc_part]
  have he : (m.location hist i).offset = (m.left i + m.right i)/2 := rfl
  rw [he];unfold mid lo hi coordinate;split <;> ring

def depth (i : C) (u : D × Bool) := H.G.phi L (s.base i) (H.loc u) - m.lo i u

lemma depth_loc (i u) : m.depth i u = (m.location hist i).depth (s.base i) (H.loc u) + s.len i/2 := by
  rw [depth,Location.depth,m.loc_coord,mid];linarith [m.length i u]

include hist
lemma depth_eq {v} (h : s.Along i r u) (h' : s.Along i r v) :
    m.depth i u = m.depth i v := by
  rw [m.depth_loc hist,m.depth_loc hist]
  refine congrArg (· + s.len i/2) ((m.location hist i).depth_eq hist ?_ ?_)
  · rw [m.loc_part,base,h.1];exact h.2
  rw [m.loc_part,base,h.1];exact h'.2

include hs ho hk in
theorem initial (h : s.Along i r u) :
    m.mid i u < H.rayTime k L r u ↔ s.isRay i ∧ s.label i = u := by
  have he : s.base i = H.root r := congrArg _ h.1
  have hh := ray_initial hist hs ho hk (m.location hist i) (r:=r) (u:=u)
    (by rw [m.loc_part];exact h.2)
  rw [m.loc_phase,m.loc_part,← he,m.loc_coord] at hh
  rw [hh]
  constructor
  · rintro ⟨hu,hh⟩
    have hv := (bij hs hk (s.mem i)).2.1 (s.live i) (mem_filter.mp hu).1 hh.symm
    exact ⟨by unfold isRay;rw [hv,h.1];exact hu,hv⟩
  rintro ⟨hr,hu⟩;unfold isRay at hr;rw [h.1,hu] at hr;exact ⟨hr,by rw [← hu];rfl⟩

end Mosaic
end ForestBCR.Pruning.Run.Sheet
