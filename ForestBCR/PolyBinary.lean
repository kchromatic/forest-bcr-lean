import ForestBCR.PolyThree

/-!
# Binary input labels and explicit finite-state machine bounds

This is the input-facing version of the machine. Vertex counts and all
endpoint identifiers use binary numerals. Rationals are encoded by a
signed binary numerator and a positive binary denominator. Lists and
tuples are framed by the library's injective encodings. The bound is in
the length of the resulting Boolean word including all framing overhead.

An input containing a feasible point supplies one row per vertex. A
binary integer can be converted to an internal unary array index after
capping it by the length of that list. The cap changes no valid input
and bounds the running time on all encoded values. No complexity claim
is made on words outside the image of the input encoding.
-/
namespace ForestBCR.Poly
open Turing.MultiTapeTM ComputableInPolyTime Network Finset

abbrev binaryLink := encProd encNat encNat
abbrev binaryLinks := encList binaryLink
abbrev binaryData := encProd (encProd encNat binaryLinks) binaryLinks
abbrev binarySource := encProd binaryData costsEnc
abbrev binaryRequest := encProd binarySource (encProd rowsEnc (encList costsEnc))

def capLink (n : ℕ) (u : ℕ × ℕ) := (min n u.1,min n u.2)

def unpack (a : Request) : Request :=
  let n := a.2.1.length
  ((((min n a.1.1.1.1,a.1.1.1.2.map (capLink n)),a.1.1.2.map (capLink n)),a.1.2),a.2)

theorem capLink_time {I : Type} {input : I ↪ List Bool} {n : I → ℕ} {u : I → ℕ × ℕ}
    (hn : ComputableInPolyTime n input encUnary) (hu : ComputableInPolyTime u input binaryLink) :
    ComputableInPolyTime (fun z => capLink (n z) (u z)) input linkEnc :=
  (binary_min_unary' hn hu.fst').prod (binary_min_unary' hn hu.snd')

theorem unpack_time : ComputableInPolyTime unpack binaryRequest requestEnc := by
  let a := id' (encIn := binaryRequest)
  have n := length_list' a.snd'.fst'
  have cap := capLink_time (n.comp (fst binaryRequest binaryLink)) (snd _ _)
  have m := binary_min_unary' n a.fst'.fst'.fst'.fst'
  have e := mapWithInput (f := fun z => capLink z.2.1.length) a.fst'.fst'.fst'.snd' cap
  have d := mapWithInput (f := fun z => capLink z.2.1.length) a.fst'.fst'.snd' cap
  exact (((m.prod e).prod d).prod a.fst'.snd').prod a.snd'

theorem unpack_eq {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
    (p : RatPoint m d n) : unpack (request G c p) = request G c p := by
  have h (x : Fin n) : min n x.val = x.val := Nat.min_eq_right x.isLt.le
  simp only [unpack,request,config,encode,links,RatPoint.rows,List.length_ofFn,
    min_self,List.map_ofFn,Function.comp_def,capLink,h]

/-- An explicit finite number of tapes and finite state space with common
polynomial clocks for time and space. Both alphabets are binary. -/
def BitTime {I : Type} (A : I → Mask) (input : I ↪ List Bool) : Prop :=
  ∃ (C d k : ℕ) (State : Type) (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
    ∀ a, let bound := C * ((input a).length + 1) ^ d
         tm.ComputesInTimeAndSpace (input a) (maskEnc (A a)) bound bound

theorem bit_time {I : Type} {A : I → Mask} {input : I ↪ List Bool}
    (h : ComputableInPolyTime A input maskEnc) : BitTime A input :=
  computableInPolyTime_exists_timeAndSpace h

theorem triple_bits : BitTime (purchase3 ∘ unpack) binaryRequest :=
  bit_time (purchase3_time.comp unpack_time)

theorem isolated_bits : BitTime (buy ∘ unpack) binaryRequest :=
  bit_time (buy_time.comp unpack_time)

def binaryRound (Q : OtherPlans) := execute (withTriples Q) ∘ unpack

theorem binaryRound_time (Q : OtherPlans)
    (ht : ∀ j, ComputableInPolyTime (Q j) requestEnc maskEnc) :
    BitTime (binaryRound Q) binaryRequest :=
  bit_time ((execute_time (withTriples_time ht)).comp unpack_time)

/-- This intermediate reduction has four purchase builder parameters.
See GeneralBit for the unconditional theorem on binary inputs. -/
theorem conditional_binary (Q : OtherPlans)
    (ht : ∀ j, ComputableInPolyTime (Q j) requestEnc maskEnc) :
    BitTime (binaryRound Q) binaryRequest ∧
    ∀ {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ)
      (p : RatPoint m d n), (∀ e, 0 ≤ c e) → ∀ hp : G.Valid id p.real, Remaining Q G c p hp →
      let F := edges m (binaryRound Q (request G c p))
      G.feasible F ∧ G.forest F ∧
      price (realWeights c) F ≤ (2 - (1:ℝ)/115000) * budget (realWeights c) p.real.total := by
  refine ⟨binaryRound_time Q ht,?_⟩
  intro n m d G c p hc hp hb
  rw [binaryRound,Function.comp_apply,unpack_eq]
  have h := remaining_suffices hc hp hb
  obtain ⟨hf,hg,hb'⟩ := execute_correct hc hp h
  have hn := hp.budget_nonneg (c := realWeights c) (fun e => Rat.cast_nonneg.mpr (hc e))
  exact ⟨hf,hg,hb'.trans (mul_le_mul_of_nonneg_right (by norm_num) hn)⟩

end ForestBCR.Poly
