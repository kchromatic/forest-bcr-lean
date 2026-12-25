import ForestBCR.PolyPortChain

/-! # A sorted list of encoded contacts gives a physical walk

Equal records may have come from distinct names. Any identification of
a record with one of its sources is sufficient since the painted points
then coincide at every threshold. -/
namespace ForestBCR.Poly.GroupBit
open Finset Network Segments Scan
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Ticket := ℚ × Anchor
abbrev ticketEnc := encProd encRat anchorEnc
abbrev deckEnc := encList ticketEnc

def sorted (l : List Ticket) := l.insertionSort fun i j => i.1 ≤ j.1
def stations (l : List Ticket) := (sorted l).map Prod.snd

theorem stations_time : ComputableInPolyTime stations deckEnc walkEnc := by
  let p := fst (encProd deckEnc ticketEnc) ticketEnc
  have h : ComputableInPolyTime sorted deckEnc deckEnc :=
    insertionSortWithInput (r:=fun _ (i j : Ticket) => i.1 ≤ j.1) id'
      (rat_le' p.snd'.fst' (snd _ _).fst')
  exact (map (snd encRat anchorEnc)).comp h

open scoped Classical
noncomputable section
variable {n m d : ℕ} {R : Type} {S : Finset R} {point : R → ℝ → Fin n} {score time : R → ℝ}
    {l : List Ticket}

def assigned (score : R → ℝ) (point : R → ℝ → Fin n) (p : Ticket) (i : R) :=
  (p.1:ℝ) = score i ∧ paints p.2 (point i)

structure Describes (S : Finset R) (score time : R → ℝ) (point : R → ℝ → Fin n) (l : List Ticket) : Prop where
  sound : ∀ p ∈ l, ∃ i ∈ S, assigned score point p i
  covers : ∀ i ∈ S, ∃ p ∈ l, assigned score point p i
  order : ∀ i ∈ S, ∀ j ∈ S, score i ≤ score j → time i ≤ time j

theorem lift_list (hsound : ∀ p ∈ l, ∃ i ∈ S, assigned score point p i)
    (ho : l.Pairwise (fun i j => i.1 ≤ j.1)) :
    ∃ r : List R, (∀ i ∈ r, i ∈ S) ∧ r.Pairwise (fun i j => score i ≤ score j) ∧
      List.Forall₂ paints (l.map Prod.snd) (r.map point) ∧
      (∀ p ∈ l, ∃ i ∈ r, assigned score point p i) ∧
      (∀ i ∈ r, ∃ p ∈ l, assigned score point p i) := by
  induction l with
  | nil => exact ⟨[],by simp,List.Pairwise.nil,.nil,by simp,by simp⟩
  | cons p l ih =>
    obtain ⟨i,hi,hu⟩ := hsound p List.mem_cons_self
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp ho
    obtain ⟨r,hr,hord,hpaint,hleft,hright⟩ :=
      ih (fun q hq => hsound q (List.mem_cons_of_mem _ hq)) hl
    refine ⟨i :: r,?_,List.pairwise_cons.mpr ⟨?_,hord⟩,.cons hu.2 hpaint,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      exact hr _ hj
    · intro j hj
      obtain ⟨q,hq,he⟩ := hright j hj
      rw [← hu.1,← he.1]
      exact Rat.cast_le.mpr (hp q hq)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact ⟨i,List.mem_cons_self,hu⟩
      obtain ⟨j,hj,h⟩ := hleft _ hq
      exact ⟨j,List.mem_cons_of_mem _ hj,h⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨p,List.mem_cons_self,hu⟩
      obtain ⟨q,hq,h⟩ := hright _ hj
      exact ⟨q,List.mem_cons_of_mem _ hq,h⟩


variable (h : Describes S score time point l)
include h
theorem Describes.trace :
    ∃ (S' : Finset R) (r : List R), S' ⊆ S ∧ (∀ i, i ∈ r ↔ i ∈ S') ∧
      point '' (↑S' : Set R) = point '' (↑S : Set R) ∧
      r.Pairwise (fun i j => time i ≤ time j) ∧
      List.Forall₂ paints (stations l) (r.map point) := by
  let rel (i j : Ticket) := i.1 ≤ j.1
  let : Std.Total rel := ⟨fun i j => le_total _ _⟩
  let : IsTrans Ticket rel := ⟨fun _ _ _ hij hjk => le_trans hij hjk⟩
  have hs : (sorted l).Pairwise (fun i j => i.1 ≤ j.1) :=
    List.pairwise_insertionSort rel _
  obtain ⟨r,hr,hord,hpaint,hleft,_⟩ :=
    lift_list (l:=sorted l) (fun q hq => h.sound q (by simpa [sorted] using hq)) hs
  refine ⟨r.toFinset,r,fun i hi => hr i (List.mem_toFinset.mp hi),
    fun _ => List.mem_toFinset.symm,?_,?_,hpaint⟩
  · ext g
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,hr i (List.mem_toFinset.mp hi),rfl⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨p,hp,_,h₁⟩ := h.covers i hi
    obtain ⟨j,hj,_,h₂⟩ := hleft p (by simpa [sorted] using hp)
    refine ⟨j,List.mem_toFinset.mpr hj,?_⟩
    funext t
    exact Fin.ext ((h₂ t).symm.trans (h₁ t))
  · apply hord.imp_of_mem
    intro i j hi hj hij
    exact h.order i (hr i hi) j (hr j hj) hij

variable (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
    {u v : ℝ → Fin n} {a b : Anchor} {w : ℝ}
    (hc : ∀ i, 0 ≤ c i) (hp : OrderedLinks G (realWeights c) S time point)
    (hu : paints a u) (ha : ∀ i ∈ S, link G (realWeights c) (time i) u (point i))
include hc hp hu ha

theorem Describes.ended (hb : ∀ i ∈ S, link G (realWeights c) (w - time i) (point i) v)
    (he : link G (realWeights c) w u v) (hv : paints b v) :
    PortChain.Works G c p u v (point '' (↑S : Set R)) w (a::(stations l ++ [b])) := by
  obtain ⟨S',r,hsub,hmem,hpts,ho,hz⟩ := h.trace
  rw [← hpts]
  exact PortChain.ended G c p hc (time:=time)
    ⟨fun i hi j hj => hp.joins i (hsub hi) j (hsub hj)⟩ hmem
    (fun i hi => ha _ (hsub hi)) (fun i hi => hb _ (hsub hi)) he ho hu hz hv

theorem Describes.open_end (hb : ∀ i ∈ S, time i ≤ w) (he : 0 ≤ w) :
    PortChain.Works G c p u u (point '' (↑S : Set R)) w (a::stations l) := by
  obtain ⟨S',r,hsub,hmem,hpts,ho,hz⟩ := h.trace
  rw [← hpts]
  exact PortChain.open_end G c p hc (time:=time)
    ⟨fun i hi j hj => hp.joins i (hsub hi) j (hsub hj)⟩ hmem
    (fun i hi => ha _ (hsub hi)) (fun i hi => hb _ (hsub hi)) he ho hu hz

end
end ForestBCR.Poly.GroupBit

