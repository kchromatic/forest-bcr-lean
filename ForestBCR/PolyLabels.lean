import ForestBCR.PolyReduction
import ForestBCR.PolyClock
import ForestBCR.TriplePurchase

/-!
# Primary labels and exact group credits

The minimum-priority demand is determined by universal comparison over
the demand list, with no table indexed by vertex subsets. Group credits
are computed by a sum of the rational phase durations. The correctness
statement works for arbitrary lists without repeated labels, in particular
for candidate triples and groups of larger size.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset Pruning

abbrev Tip := ℕ × Bool
abbrev tipEnc := encProd encUnary encBool

def address (a : Request) (u : Tip) :=
  if u.2 then (endpoint a u.1).2 else (endpoint a u.1).1

def noRival (a : Request) (s : Mask) (u : Tip) (j : ℕ) :=
  met a j s || !(touches a s j (address a u)) || !(earlier a j u.1)

def primary (a : Request) (s : Mask) (u : Tip) :=
  !(met a u.1 s) && (List.range a.1.1.2.length).all (noRival a s u)

def tally (a : Request) (s : Mask) (l : List Tip) : ℚ :=
  (l.map fun u => if primary a s u then (1:ℚ) else 0).sum

def units (a : Request) (s : Mask) (l : List Tip) : ℚ :=
  max (tally a s l - 1) 0

def credit (a : Request) (l : List Tip) : ℚ :=
  2 * integralSum (clock a) (fun s => units a s l)

section Time
variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {s : I → Mask} {u : I → Tip}
    {l : I → List Tip} {j : I → ℕ}

theorem address_time (ha : ComputableInPolyTime a input requestEnc)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => address (a z) (u z)) input encUnary := by
  have e := endpoint_time ha hu.fst'
  exact hu.snd'.ite e.snd' e.fst'

theorem noRival_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun z => noRival (a z) (s z) (u z) (j z)) input encBool := by
  have b := bool_not.comp (touches_time ha hs hj (address_time ha hu))
  have c := bool_not.comp (earlier_time ha hj hu.fst')
  exact bool_or.comp ((bool_or.comp ((met_time ha hj hs).prod b)).prod c)

theorem primary_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => primary (a z) (s z) (u z)) input encBool := by
  let p := fst input encUnary
  have chk := noRival_time (ha.comp p) (hs.comp p) (hu.comp p) (snd input encUnary)
  have all := allWith chk id' (range.comp (length_list' ha.fst'.fst'.snd'))
  exact bool_and.comp ((bool_not.comp (met_time ha hu.fst' hs)).prod all)

theorem tally_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hl : ComputableInPolyTime l input (encList tipEnc)) :
    ComputableInPolyTime (fun z => tally (a z) (s z) (l z)) input encRat := by
  let p := fst input tipEnc
  have test := primary_time (ha.comp p) (hs.comp p) (snd input tipEnc)
  exact rat_sum.comp (mapWithInput (f := fun z t => if primary (a z) (s z) t then 1 else 0)
    hl (test.ite (const 1) (const 0)))

theorem units_time (ha : ComputableInPolyTime a input requestEnc)
    (hs : ComputableInPolyTime s input maskEnc)
    (hl : ComputableInPolyTime l input (encList tipEnc)) :
    ComputableInPolyTime (fun z => units (a z) (s z) (l z)) input encRat :=
  rat_max.comp ((rat_sub' (tally_time ha hs hl) (const 1)).prod (const 0))

theorem credit_time (ha : ComputableInPolyTime a input requestEnc)
    (hl : ComputableInPolyTime l input (encList tipEnc)) :
    ComputableInPolyTime (fun z => credit (a z) (l z)) input encRat := by
  let p := fst input maskEnc
  have x := units_time (ha.comp p) (snd input maskEnc) (hl.comp p)
  exact rat_mul' (const 2) (integralSum_time (f := fun z s => units (a z) s (l z))
    (clock_time.comp ha) x)

end Time

section Correct
open scoped Classical
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
  (p : RatPoint m d n) {H : Run (Fin n) (Fin m) (Fin d) (Fin n)}
  {s : Mask} {t : ℕ} {k : Finset (Fin m) → Finset (Fin n) → Fin d}

def stamp (u : Fin d × Bool) : Tip := (u.1.val,u.2)

theorem address_eq (hg : H.G = G) (u : Fin d × Bool) :
    address (request G c p) (stamp u) = (H.loc u).val := by
  simp only [address,stamp,endpoint_eq,Run.loc,Run.tip,hg]
  split <;> rfl

theorem noRival_eq (hg : H.G = G) (he : H.edges t = edges m s)
    (u : Fin d × Bool) (j : Fin d) :
    noRival (request G c p) s (stamp u) j.val = true ↔
      (H.live t j → H.arm t j (H.block t (H.loc u)) →
        @LE.le _ (priorityOrder (request G c p) d).toLE u.1 j) := by
  have hlt : (¬ @LT.lt _ (priorityOrder (request G c p) d).toLT j u.1) ↔
      @LE.le _ (priorityOrder (request G c p) d).toLE u.1 j :=
    @not_lt _ (priorityOrder (request G c p) d) j u.1
  simp only [noRival,address_eq G c p hg,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    met_live G c p hg he,touches_arm G c p hg he,show (stamp u).1 = u.1.val from rfl,earlier_eq,hlt]
  tauto

theorem primary_eq (hg : H.G = G) (he : H.edges t = edges m s) (u : Fin d × Bool) :
    let _ := priorityOrder (request G c p) d
    H.Primary t (k (H.edges t)) →
      (primary (request G c p) s (stamp u) = true ↔ u ∈ H.labels k (H.edges t)) := by
  let _ := priorityOrder (request G c p) d
  intro _ hk
  have len : (request G c p).1.1.2.length = d := by simp [request,config,encode]
  have hcomp :
      (∀ j < d, noRival (request G c p) s (stamp u) j = true) ↔
      ∀ j : Fin d, H.live t j → H.arm t j (H.block t (H.loc u)) →
        @LE.le _ (priorityOrder (request G c p) d).toLE u.1 j :=
    ⟨fun h j => (noRival_eq G c p hg he u j).mp (h _ j.isLt),
      fun h j hj => (noRival_eq G c p hg he u ⟨j,hj⟩).mpr (h _)⟩
  simp only [primary,len,Bool.and_eq_true,List.all_eq_true,List.mem_range,hcomp,
    Bool.not_eq_true',← Bool.not_eq_true,show (stamp u).1 = u.1.val from rfl,
    met_live G c p hg he,not_not,Run.label_iff]
  have arm : H.arm t u.1 (H.block t (H.loc u)) := ⟨u.2,rfl⟩
  constructor
  · rintro ⟨hl,hh⟩
    have hu := hl.mem arm
    exact ⟨hu,@le_antisymm _ (priorityOrder (request G c p) d).toPartialOrder _ _
      (hk.first _ hu _ hl arm) (hh _ (hk.live _ hu) (hk.arm _ hu))⟩
  · rintro ⟨hu,h⟩
    exact ⟨h ▸ hk.live _ hu, fun j hl ha => h ▸ hk.first _ hu j hl ha⟩

theorem count_inter {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (S : Finset α) (b : α → Bool) (hb : ∀ i, b i = true ↔ i ∈ S) :
    (((l.map fun i => if b i then (1:ℚ) else 0).sum : ℚ) : ℝ) = ((l.toFinset ∩ S).card : ℝ) := by
  rw [← List.sum_toFinset _ hl,← filter_mem_eq_inter, Finset.card_filter]
  simp only [hb]
  push_cast
  simp only [apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]

theorem units_eq (hg : H.G = G) (he : H.edges t = edges m s) {l : List (Fin d × Bool)}
    (hl : l.Nodup) :
    let _ := priorityOrder (request G c p) d
    H.Primary t (k (H.edges t)) →
      (units (request G c p) s (l.map stamp) : ℝ) = H.groupUnits k (H.edges t) l.toFinset := by
  let _ := priorityOrder (request G c p) d
  intro _ hk
  have h (u : Fin d × Bool) := primary_eq G c p hg he u hk
  have hh := @count_inter _ (@instDecidableEqProd (Fin d) Bool
      (priorityOrder (request G c p) d).toDecidableEq _) l hl (H.labels k (H.edges t)) _ h
  rw [units,tally,List.map_map,Run.groupUnits,Run.members]
  rw [Rat.cast_max,Rat.cast_sub,Rat.cast_one,Rat.cast_zero]
  have hh' := congrArg (fun r : ℝ => max (r - 1) 0) hh
  refine hh'.trans ?_
  congr 4
  ext i
  simp

theorem credit_eq (hg : H.G = G) {L : List (Phase (Fin n) (Fin m))}
    (hw : observe (clock (request G c p)) = phases L)
    {l : List (Fin d × Bool)} (hl : l.Nodup) :
    let _ := priorityOrder (request G c p) d
    H.Sync L → (∀ t, H.Primary t (k (H.edges t))) →
      (credit (request G c p) (l.map stamp) : ℝ) = H.groupCredit k L l.toFinset := by
  let _ := priorityOrder (request G c p) d
  intro _ hs hk
  rw [credit,Run.groupCredit,Rat.cast_mul,Rat.cast_ofNat]
  refine congrArg (2 * ·) (integralSum_correct hw ?_)
  intro P hP
  obtain ⟨j,hj⟩ := hs.covers _ hP
  rw [← hj]
  exact units_eq G c p hg (edges_mask _).symm hl (hk j)

end Correct
end ForestBCR.Poly
