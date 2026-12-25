import ForestBCR.WindowOffers
import ForestBCR.LocationOffset

/-! # All simultaneous contacts on the initial part of a parent's walk -/
noncomputable section
namespace ForestBCR.Pruning.Run.Traffic
open Network Finset Restoration Params Segments ForestBCR.Window
open scoped Classical
variable {V E D R J T C : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] {H : Run V E D R} {L : List (Phase V E)}
    {k : Finset E → Finset V → D} {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    [LinearOrder J] [Fintype J] [Fintype T] [Fintype C]
    {v : Ray.Tokens J T} {s : H.Sheet k L C}
variable (d : H.Traffic k L c S v)
    (hist : H.G.History H.x.total P c L) (hs : H.Sync L) (ho : H.G.Ordered L)
    (hk : ∀ t, H.Primary t (k (H.edges t)))
    (m : s.Mosaic d.grid) {i : C} {t : T} {e : E ⊕ E}

omit [Fintype J]

variable {u : T} {x θ : ℝ}

def Chosen (x θ : ℝ) :=
  ∀ i t e, (d.children hist hs ho hk m).Active x i t →
    (d.children hist hs ho hk m).hit i t = some e →
      d.PointAt m i t e ((1+θ)*(v.v t).l)

abbrev Request (C T E : Type) := C × T × (E ⊕ E)

def requests (x : ℝ) (u : T) : Finset (Request C T E) :=
  univ.filter (fun p => (d.children hist hs ho hk m).Active x p.1 p.2.1 ∧
    (d.children hist hs ho hk m).hit p.1 p.2.1 = some p.2.2 ∧
    (d.parents hist hs ho hk m).cross p.1 u = some p.2.2)

def coord (θ : ℝ) (u : T) (p : Request C T E) := m.lo p.1 (d.loc u) +
    ((1+θ)*(v.v p.2.1).l - m.lo p.1 (d.loc p.2.1))

def atTime (θ : ℝ) (u : T) (p : Request C T E) := d.time m p.1 u (d.coord m θ u p)
def contact (θ : ℝ) (u : T) (p : Request C T E) := d.paint u p.2.2 (d.coord m θ u p)

def offers (x θ : ℝ) (u : T) : Set (ℝ → V) :=
  (d.contact m θ u) '' (↑(d.requests hist hs ho hk m x u) : Set _)

theorem position_parent (hz : d.Chosen hist hs ho hk m x θ) (p : Request C T E)
    (hp : p ∈ d.requests hist hs ho hk m x u) :
    d.PointAt m p.1 u p.2.2 (d.coord m θ u p) ∧
    d.contact m θ u p = d.paint p.2.1 p.2.2 ((1+θ)*(v.v p.2.1).l) ∧
    d.coord m θ u p ≤ (v.v u).l ∧ m.mid p.1 (d.loc u) < (v.v u).l := by
  obtain ⟨_,ha,hh,hc⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := (d.par hist hs ho hk m).mp hc
  obtain ⟨h₃,_,h₄,h₅⟩ := hz _ _ _ ha hh
  have he : d.coord m θ u p ≤ m.hi p.1 (d.loc u) := by
    unfold coord
    linarith only [h₅,m.length p.1 (d.loc u),m.length p.1 (d.loc p.2.1)]
  refine ⟨⟨d.parent_ok hist m h₁,h₂,le_add_of_nonneg_right (sub_nonneg.mpr h₄),he⟩,
    d.equal hist m h₁.1 h₃.1 p.2.2 (by simp [coord]),?_,h₁.2.2.trans_le (initial_le _)⟩
  exact he.trans ((m.include_hi (d.init u) h₁.2.2).trans (initial_le u))

theorem serve (hz : d.Chosen hist hs ho hk m x θ) (ha : (d.children hist hs ho hk m).Active x i t)
    (he : (d.children hist hs ho hk m).hit i t = some e)
    (hu : (d.parents hist hs ho hk m).cross i u = some e) :
    d.paint t e ((1+θ)*(v.v t).l) ∈ d.offers hist hs ho hk m x θ u ∧ (v.v t).l < (v.v u).l := by
  have hp : (i,t,e) ∈ d.requests hist hs ho hk m x u :=
    mem_filter.mpr ⟨mem_univ _,ha,he,hu⟩
  obtain ⟨_,hh,_,hl⟩ := d.position_parent hist hs ho hk m hz _ hp
  refine ⟨⟨_,hp,hh⟩,?_⟩
  have hc := ((d.hit hist hs ho hk m).mp he).1.2
  have hp' := ((d.par hist hs ho hk m).mp hu).1
  have hr := hc.1.1.symm.trans hp'.1.1
  rw [hr] at hc
  exact m.longer hist hs ho hk hc ⟨hp'.1,hp'.2.1,hl⟩ (d.unit u).symm

theorem ordered_parent (hz : d.Chosen hist hs ho hk m x θ) (u : T) :
    OrderedLinks H.G c (d.requests hist hs ho hk m x u) (d.atTime m θ u) (d.contact m θ u) := by
  constructor
  intro p hp q hq h
  have hl := (d.position_parent hist hs ho hk m hz p hp).1
  have hr := (d.position_parent hist hs ho hk m hz q hq).1
  have hb : link H.G c (d.atTime m θ u q - d.atTime m θ u p)
        (d.contact m θ u p) (d.contact m θ u q) ∨
      link H.G c (d.atTime m θ u p - d.atTime m θ u q)
        (d.contact m θ u q) (d.contact m θ u p) := by
    by_cases he : p.1 = q.1
    · rcases le_total (d.coord m θ u p) (d.coord m θ u q) with h|h
      · exact Or.inl (d.links m hl hr (by rw [he]) h)
      · exact Or.inr (d.links m hr hl (by rw [he]) h)
    exact d.sorted hist hs hk m hl hr (fun h => (he h).elim)
  exact hb.elim id fun hh => hh.symm.up (by linarith)

theorem from_start (hz : d.Chosen hist hs ho hk m x θ) (u : T) (p : Request C T E)
    (hp : p ∈ d.requests hist hs ho hk m x u) :
    link H.G c (d.atTime m θ u p) (site (H.loc (d.loc u))) (d.contact m θ u p) :=
  (d.before m (d.position_parent hist hs ho hk m hz p hp).1).1

theorem to_end (hz : d.Chosen hist hs ho hk m x θ) (u : T) (p : Request C T E)
    (hp : p ∈ d.requests hist hs ho hk m x u) :
    link H.G c ((d.visit u).cost - d.atTime m θ u p)
      (d.contact m θ u p) (d.visit u).last.paint :=
  (d.after m (d.position_parent hist hs ho hk m hz p hp).1).1

end ForestBCR.Pruning.Run.Traffic
