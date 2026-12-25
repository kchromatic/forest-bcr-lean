import ForestBCR.PolyGroupTasks
import ForestBCR.AtlasAxis

/-! # Maximizing the realized gain across all offsets -/

namespace ForestBCR.Poly.RangeTrial
open Turing.MultiTapeTM ComputableInPolyTime Network Pruning Finset
open scoped Classical

abbrev Scored := ℚ × Mask
abbrev elemEnc := encProd encRat maskEnc
abbrev scoresEnc := encList elemEnc

def comparePair (u v : Scored) := if decide (u.1 ≤ v.1) then v else u
def pick (l : List Scored) := l.foldl comparePair (0,[])

theorem pick_time : ComputableInPolyTime pick scoresEnc elemEnc := by
  let p := fst (encProd scoresEnc elemEnc) elemEnc
  let q := snd (encProd scoresEnc elemEnc) elemEnc
  have cmp := (rat_le' p.snd'.fst' q.fst').ite q p.snd'
  refine foldlWith_of_bounded_growth (step:=fun _ : List Scored => comparePair)
    id' id' (const (0,[])) cmp (id' (encIn:=scoresEnc)).polyBounded_length ?_
  intro x state a ha
  have hl := length_le_encList_of_mem elemEnc ha
  change (elemEnc a).length ≤ (scoresEnc x).length at hl
  unfold comparePair
  split
  · omega
  · omega

theorem dominates (l : List Scored) (x : Scored) (h : x ∈ l) : x.1 ≤ (pick l).1 := by
  suffices hh : ∀ u : Scored, u.1 ≤ (l.foldl comparePair u).1 ∧
      ∀ v ∈ l, v.1 ≤ (l.foldl comparePair u).1 from (hh _).2 x h
  clear h
  induction l with
  | nil => simp
  | cons a t ih =>
    intro u
    rw [List.foldl_cons]
    have h₀ : u.1 ≤ (comparePair u a).1 ∧ a.1 ≤ (comparePair u a).1 := by
      unfold comparePair
      split
      · exact ⟨by simpa using ‹decide (u.1 ≤ a.1) = true›,le_rfl⟩
      · exact ⟨le_rfl,le_of_not_ge (by simpa using ‹¬ decide (u.1 ≤ a.1) = true›)⟩
    refine ⟨h₀.1.trans (ih _).1,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|h
    · exact h₀.2.trans (ih _).1
    exact (ih _).2 v h

theorem pick_mem (l : List Scored) : pick l = (0,[]) ∨ pick l ∈ l := by
  suffices hh : ∀ u, l.foldl comparePair u = u ∨ l.foldl comparePair u ∈ l from hh _
  induction l with
  | nil => simp
  | cons a t ih =>
    intro u
    rw [List.foldl_cons]
    rcases ih (comparePair u a) with h|h
    · rw [h];unfold comparePair;split <;> simp
    · exact .inr (List.mem_cons_of_mem _ h)


def select (gain : Mask → ℚ) (l : List Mask) : Mask :=
  (pick (l.map (fun b => (gain b,b)))).2

/-- Only need an upper bound on the realized objective. The initial
    sentinel has score zero, so it causes no problem when t ≥ 0. -/
theorem select_bound (gain : Mask → ℚ) {l : List Mask} {t : ℝ} (ht : 0 ≤ t)
    (hu : (gain (select gain l) : ℝ) ≤ t) (b : Mask) (hb : b ∈ l) :
    (gain b : ℝ) ≤ t := by
  let scores := l.map fun u => (gain u,u)
  have he : (gain b,b) ∈ scores := List.mem_map.mpr ⟨_,hb,rfl⟩
  have hm : (gain b : ℝ) ≤ ((pick scores).1 : ℝ) :=
    Rat.cast_le.mpr (dominates scores _ he)
  refine hm.trans ?_
  rcases pick_mem scores with h|h
  · rw [h]; simpa using ht
  · obtain ⟨u,_,hu'⟩ := List.mem_map.mp h
    change (gain (pick scores).2 : ℝ) ≤ t at hu
    change (gain u,u) = pick scores at hu'
    rw [← hu'] at hu ⊢
    exact hu

theorem select_time {I : Type} {input : I ↪ List Bool} {l : I → List Mask}
    {gain : I → Mask → ℚ}
    (hl : ComputableInPolyTime l input (encList maskEnc))
    (hg : ComputableInPolyTime (fun z : I × Mask => gain z.1 z.2)
      (encProd input maskEnc) encRat) :
    ComputableInPolyTime (fun i => select (gain i) (l i)) input maskEnc := by
  have h := mapWithInput (f:=fun i u => (gain i u,u)) hl (hg.prod (snd _ _))
  exact (pick_time.comp h).snd'

def buy (a : Request) (y : GroupTrial.Data) := GroupTrial.purchase a.1.2.length y
def trialWith (gain : Request → Mask → ℚ) (w : Request → Slot → List GroupTrial.Data)
    (z : Request × Slot) : Mask :=
  select (gain z.1) ((w z.1 z.2).map (buy z.1))

theorem trialWith_bound {a : Request} {s : Slot} {t : ℝ}
    {w : Request → Slot → List GroupTrial.Data} {gain : Request → Mask → ℚ}
    {f : Mask → ℝ} (he : ∀ b, (gain a b : ℝ) = f b)
    {y : GroupTrial.Data} (hy : y ∈ w a s) (ht : 0 ≤ t)
    (hu : f (trialWith gain w (a,s)) ≤ t) : f (buy a y) ≤ t := by
  rw [← he] at hu ⊢
  exact select_bound (gain a) (l:=(w a s).map (buy a)) ht hu _
    (List.mem_map.mpr ⟨y,hy,rfl⟩)

