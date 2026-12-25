import ForestBCR.PruningPorts
import ForestBCR.CenterTrials

/-!
Turning matches at an offset into center witnesses. Each piece
remembers its original physical path, including every arc. The
capacity of an attachment is checked separately for each label.
-/
noncomputable section
namespace ForestBCR.Pruning.Run
open Finset Network CenterTrials
open Params (A hG)
open scoped Classical
variable {V E D R W X : Type} [Fintype V] [Fintype E] [Fintype R]
    [Fintype D] [LinearOrder D] [Fintype W] [Fintype X]

abbrev PathIndex (R D E : Type) := R × (D × Bool) × Finset (E ⊕ E)

def chosenMass (S : Finset (D × Bool)) (w : R → D × Bool → Finset (E ⊕ E) → ℝ)
    (j : PathIndex R D E) := if j.2.1 ∈ S then w j.1 j.2.1 j.2.2 else 0

def dur (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (j : PathIndex R D E) := H.duration k L j.1 j.2.1

def pathGap (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (j : PathIndex R D E) :=
  H.deficit L j.1 (H.duration k L j.1) j.2.1

def toll (H : Run V E D R) (L : List (Phase V E)) (c : E → ℝ) (j : PathIndex R D E) :=
  H.extraCost c L j.1 j.2.2

def drop (H : Run V E D R) (L : List (Phase V E)) (j : PathIndex R D E) :=
  H.G.phi L (H.root j.1) (H.loc j.2.1)

/-- The finite matching at one offset. Only retained matches and direct
endings are indexed by W. The two other submasses are kept separately
to charge the two distinct loss terms. -/
structure Pieces (W : Type) [Fintype W] (H : Run V E D R) (k : Finset E → Finset V → D)
    (L : List (Phase V E)) (c : E → ℝ) (S : Finset (D × Bool))
    (w : R → D × Bool → Finset (E ⊕ E) → ℝ)
    (d : Trial D X (D × Bool)) (a : ℝ) where
  src : W → PathIndex R D E
  alt : W → Option ((D × Bool) × D × X)
  mass : W → ℝ
  nn : ∀ i, 0 ≤ mass i
  fail : PathIndex R D E → ℝ
  same : PathIndex R D E → ℝ
  fnn : ∀ j, 0 ≤ fail j
  snn : ∀ j, 0 ≤ same j
  balance : ∀ j, (∑ i with src i = j, mass i) + fail j + same j = chosenMass S w j
  discard : ∀ r u, ∑ T, same (r,u,T) ≤ increment (share H.x r) u.1
  cap : ∀ z, ∑ i with alt i = some z, mass i ≤ d.centers.wt z.2.1 z.2.2
  labels : ∀ i z, alt i = some z → z.1 = (src i).2.1 ∧ z.2.1 ≠ d.attach z.1
  direct : ∀ i, alt i = none → H.drop L (src i) ≤ (1+a) * H.dur k L (src i)
  link : ∀ i z, alt i = some z → ∃ height cost : ℝ,
      2 * min (H.dur k L (src i)) height - cost ≤ d.value z ∧
      cost ≤ (1+a)*H.dur k L (src i) + H.toll L c (src i) ∧
      (height < H.dur k L (src i) → H.drop L (src i) ≤ (1+a)*H.dur k L (src i) + height)

variable {H : Run V E D R} {L : List (Phase V E)} {k : Finset E → Finset V → D}
    {P : Finset E} {c : E → ℝ} {S : Finset (D × Bool)}
    {n : R → D × Bool → ℝ} {w : R → D × Bool → Finset (E ⊕ E) → ℝ}
    {d : Trial D X (D × Bool)} {a : ℝ}

namespace Pieces
variable (f : Pieces W H k L c S w d a)

def loss := ∑ j, f.fail j * H.dur k L j

lemma loss_nn (h : H.G.History H.x.total P c L) : 0 ≤ f.loss :=
  sum_nonneg fun _ _ => mul_nonneg (f.fnn _) (duration_nn h ..)

lemma mass_eq (b : PathIndex R D E → ℝ) :
    (∑ i, f.mass i * b (f.src i)) + (∑ j, f.fail j * b j) + (∑ j, f.same j * b j) =
      ∑ j, chosenMass S w j * b j := by
  rw [← sum_fiberwise univ f.src,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← f.balance,add_mul,add_mul,sum_mul]
  congr 2
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma mass_le (b : PathIndex R D E → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (∑ i, f.mass i * b (f.src i)) ≤ ∑ j, chosenMass S w j * b j := by
  rw [← f.mass_eq]
  exact (le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (f.fnn j) (hb _))).trans
    (le_add_of_nonneg_right (sum_nonneg fun j _ => mul_nonneg (f.snn j) (hb _)))

lemma total (hw : ∀ r, H.Maximizing k r (n r) (w r)) (u : D × Bool) :
    ∑ i with (f.src i).2.1 = u, f.mass i ≤ 1 := by
  have hh := f.mass_le (fun j => if j.2.1 = u then 1 else 0) (by intro j; split <;> simp)
  simp only [mul_ite,mul_one,mul_zero,← sum_filter] at hh
  refine hh.trans ?_
  rw [sum_filter,Fintype.sum_prod_type,← H.valid.mass u.1]
  refine sum_le_sum fun r _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [chosenMass]
  by_cases hu : u ∈ S
  · simpa [hu, Run.mass,(hw r).routes.amount] using (hw r).capacity u
  · simpa [hu] using H.valid.p u.1 r

def atCenter (u : D × Bool) (i : D) (x : X) :=
  ∑ j with f.alt j = some (u,i,x), f.mass j

lemma weights_le (hw : ∀ r, H.Maximizing k r (n r) (w r)) (u) :
    ∑ i ∈ univ.erase (d.attach u), ∑ x, f.atCenter u i x ≤ 1 := by
  have hn (i x) : 0 ≤ f.atCenter u i x := sum_nonneg fun _ _ => f.nn _
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => sum_nonneg (fun x _ => hn i x))).trans ?_
  rw [← Fintype.sum_prod_type' (fun i x => f.atCenter u i x)]
  let A := univ.filter fun i => (f.src i).2.1 = u
  let g (i) := (f.alt i).map Prod.snd
  refine le_trans ?_ (f.total hw u)
  change _ ≤ ∑ i ∈ A, f.mass i
  rw [← sum_fiberwise A g, Fintype.sum_option]
  refine le_trans ?_ (le_add_of_nonneg_left (sum_nonneg fun _ _ => f.nn _))
  apply sum_le_sum
  intro z _
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => f.nn _)
  intro i hi
  have he := (mem_filter.mp hi).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(f.labels i _ he).1.symm⟩,?_⟩
  simp [g,he]

def weights (hw : ∀ r, H.Maximizing k r (n r) (w r)) : d.Weights := fun u =>
  ⟨f.atCenter u,fun _ _ => sum_nonneg fun _ _ => f.nn _,fun i x => f.cap (u,i,x),f.weights_le hw u⟩

def links (hw : ∀ r, H.Maximizing k r (n r) (w r)) :
    Links ((D × Bool) × D × X) W (d.cap (f.weights hw)) d.value where
  alt := f.alt
  mass := f.mass
  nn := f.nn
  fit z := by
    unfold Trial.cap
    split
    · next he =>
        exact sum_nonpos fun i hi => ((f.labels i z (by simpa using hi)).2 he).elim
    · apply le_of_eq
      exact sum_congr (by ext; simp) fun _ _ => rfl


lemma gain (h : H.G.History H.x.total P c L) (ha : 0 ≤ a) (i) :
    (2*A-3-3*a)*H.dur k L (f.src i) - 2*H.pathGap k L (f.src i) - H.toll L c (f.src i) ≤
      ((f.alt i).map (fun z => max (d.value z) 0)).getD 0 := by
  let j := f.src i
  have hn : 0 ≤ H.dur k L j := duration_nn h .. 
  have hd : 0 ≤ H.pathGap k L j := le_max_right _ _
  have he : A * H.dur k L j - H.pathGap k L j ≤ H.drop L j :=
    sub_le_comm.mp (le_max_left _ _)
  cases hz : f.alt i with
  | none => exact direct_gain ha hn (extra_nn h ..) he (f.direct _ hz)
  | some z =>
    obtain ⟨height,cost,hv,hc,hl⟩ := f.link _ _ hz
    exact (matched_gain ha hn hd he hc hl).trans (hv.trans (le_max_left ..))

omit [Fintype W] [Fintype X] in
lemma total_paths (hw : ∀ r, H.Maximizing k r (n r) (w r)) (S) (b : R → D × Bool → ℝ) :
    (∑ j, chosenMass S w j * b j.1 j.2.1) = ∑ r, ∑ u ∈ S, n r u * b r u := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (sum_subset (s₁:=S) (s₂:=univ) (f:=fun u =>
    if u ∈ S then n r u * b r u else 0) (subset_univ _) (fun u _ hu => by simp [hu])).symm |>.trans ?_
  · refine sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · simp [chosenMass,hu,← sum_mul,(hw r).routes.amount]
    · simp [chosenMass,hu]
  · exact sum_congr rfl fun u hu => ite_eq_left hu

lemma available (h : H.G.History H.x.total P c L)
    (hw : ∀ r, H.Maximizing k r (n r) (w r)) :
    (∑ r, ∑ u ∈ S, n r u * H.duration k L r u) - f.loss - 2 * H.widthTotal k L ≤
      ∑ i, f.mass i * H.dur k L (f.src i) := by
  have hd : ∑ j, f.same j * H.dur k L j ≤ 2 * H.widthTotal k L := by
    refine le_trans ?_ (discard_bound h k (fun r u => ∑ T, f.same (r,u,T)) f.discard)
    rw [Fintype.sum_prod_type]
    refine le_of_eq (sum_congr rfl fun r _ => ?_)
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ => by rw [sum_mul]; rfl
  have he := f.mass_eq (H.dur k L)
  have he' : (∑ j, chosenMass S w j * H.dur k L j) =
      ∑ r, ∑ u ∈ S, n r u * H.duration k L r u := total_paths hw S (H.duration k L)
  unfold loss
  linarith only [hd,he,he']

lemma deficits (h : H.G.History H.x.total P c L) (hp : H.Packed k L c S)
    (hw : ∀ r, H.Maximizing k r (n r) (w r)) :
    ∑ i, f.mass i * H.pathGap k L (f.src i) ≤
      A * H.widthTotal k L + (H.G.stats H.root H.x c L).excess := by
  have he : (∑ j, chosenMass S w j * H.pathGap k L j) =
      ∑ r, ∑ u ∈ S, n r u * H.deficit L r (H.duration k L r) u :=
    total_paths hw S (fun r => H.deficit L r (H.duration k L r))
  exact (f.mass_le (H.pathGap k L) (fun j => le_max_right _ _)).trans (he.le.trans (deficit_rows h hw hp))

lemma excess (h : H.G.History H.x.total P c L) (hw : ∀ r, H.Maximizing k r (n r) (w r)) :
    ∑ i, f.mass i * H.toll L c (f.src i) ≤ (H.G.stats H.root H.x c L).excess := by
  refine le_trans (f.mass_le (H.toll L c) (fun _ => extra_nn h ..)) ?_
  rw [← h.excess H.root, Fintype.sum_prod_type]
  refine sum_le_sum fun r _ => ?_
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ ((hw r).routes.cost (h.toll_nn _))
  refine sum_le_sum fun u _ => sum_le_sum fun T _ => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by unfold chosenMass; split
                                      · exact le_rfl
                                      · exact (hw r).routes.nn _ _) (extra_nn h ..)

def toExterior (h : H.G.History H.x.total P c L) (hp : H.Packed k L c S)
    (hw : ∀ r, H.Maximizing k r (n r) (w r)) (ha : 0 ≤ a) :
    Exterior W d (∑ r, ∑ u ∈ S, n r u * H.duration k L r u)
      (H.widthTotal k L) (H.G.stats H.root H.x c L).excess a f.loss where
  w := f.weights hw
  links := f.links hw
  length i := H.dur k L (f.src i)
  gap i := H.pathGap k L (f.src i)
  extra i := H.toll L c (f.src i)
  gain := f.gain h ha
  available := f.available h hw
  deficits := f.deficits h hp hw
  excess := f.excess h hw

end Pieces

/-- Data from a finite partition of the attachment window. The port
charges are densities in physical length, the failure masses in the
pieces are indexed by normalized relative offsets. -/
structure Window (W X : Type) [Fintype W] [Fintype X] (H : Run V E D R)
    (k : Finset E → Finset V → D) (L : List (Phase V E)) (c : E → ℝ)
    (S : Finset (D × Bool)) (w : R → D × Bool → Finset (E ⊕ E) → ℝ) (t₀ : ℝ) where
  trial : Trial D X (D × Bool)
  sweep : Sweep hG
  parts : ∀ i, i ∈ range sweep.n → Pieces W H k L c S w trial (sweep.u i)
  loss : ℕ → ℝ
  actual : ∀ i hi, (parts i hi).loss = loss i
  rate : Finset E → R → Finset V → ℝ
  change : ∑ i ∈ range sweep.n, sweep.width i * loss i ≤ H.portLoss rate L
  rules : ∀ t r U, U ∈ H.parts t → H.PortRules k w rate t r U
  realized : trial.predicted ≤ t₀
  fixed :
    let s := H.G.stats H.root H.x c L;
    -(2*H.thirdTotal L + 2*s.F + 2*s.excess) ≤ trial.fixed

theorem window_bound {t₀ : ℝ} (h : H.G.History H.x.total P c L) (hs : H.Sync L)
    (hk : ∀ t, H.Primary t (k (H.edges t))) (hw : ∀ r, H.Maximizing k r (n r) (w r))
    (hp : H.Packed k L c S) (hd : ∑ u ∈ Sᶜ, H.lifetime k L u ≤ t₀/(2-A))
    (z : Window W X H k L c S w t₀) :
    let s := H.G.stats H.root H.x c L
    (2*A-3-3*hG/2)*(H.exteriorTotal k L - t₀/(2-A)) ≤ t₀/Params.q +
      Params.p/Params.q*(2*H.thirdTotal L + 2*s.F + 2*s.excess) +
      3*s.excess + 2*(A+1)*H.widthTotal k L + (s.F+2*H.widthTotal k L)/hG := by
  intro s
  have hwid : 0 ≤ H.widthTotal k L := integrate_nn h (fun _ => sum_nonneg fun _ _ => peak_nonneg ..)
  have he := (sub_le_sub_left hd (H.exteriorTotal k L)).trans (deleted h hs hk hw S)
  have hl := z.change.trans (port_integral h hs.covers hk hw z.rules)
  refine CenterTrials.exterior (W:=W) z.sweep z.realized z.fixed he hwid z.loss ?_ hl ?_
  · intro i hi
    rw [← z.actual i hi]
    exact (z.parts i hi).loss_nn h
  · intro i hi
    rw [← z.actual i hi]
    exact ⟨(z.parts i hi).toExterior h hp hw (z.sweep.inside hi).1.le⟩

end ForestBCR.Pruning.Run
