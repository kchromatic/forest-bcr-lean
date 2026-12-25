import ForestBCR.AtlasClimb
namespace ForestBCR.Poly.Atlas
open Turing.MultiTapeTM ComputableInPolyTime Pruning Network Finset
open scoped Classical

def within (a : Request) (i : Row) (v : ℕ) :=
  same a i.1.1 (address a i.1.2.2) v

def along (a : Request) (i : Row) (r : ℕ) (u : Tip) :=
  decide (i.1.2.1 = r) && (within a i (address a u) != within a i r)

def loc (a : Request) (i : Row) (u : Tip) (x y : ℚ) :=
  if within a i i.1.2.1 then
    Chart.sep a i.1.2.1 (address a u) - height a i.1.1 i.1.2.1 - y
  else height a i.1.1 (address a u) + x
def lo (a : Request) (i : Row) (u : Tip) := loc a i u i.2.1 i.2.2
def hi (a : Request) (i : Row) (u : Tip) := loc a i u i.2.2 i.2.1
def mid (a : Request) (i : Row) (u : Tip) := (lo a i u + hi a i u) / 2
def inside (a : Request) (i : Row) (r : ℕ) (u : Tip) (x y : ℚ) :=
  along a i r u && (decide (x < mid a i u) && decide (mid a i u < y))

variable {I : Type} {input : I ↪ List Bool} {a : I → Request} {i : I → Row} {r : I → ℕ}
    {u : I → Tip} {x y : I → ℚ}

theorem within_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hr : ComputableInPolyTime r input encUnary) :
    ComputableInPolyTime (fun z => within (a z) (i z) (r z)) input encBool :=
  same_time ha hi.fst'.fst' (address_time ha hi.fst'.snd'.snd') hr

theorem along_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hr : ComputableInPolyTime r input encUnary)
    (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => along (a z) (i z) (r z) (u z)) input encBool :=
  bool_and.comp ((hi.fst'.snd'.fst'.decide_eq' hr).prod
    ((within_time ha hi (address_time ha hu)).bne (within_time ha hi hr)))

theorem loc_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hu : ComputableInPolyTime u input tipEnc)
    (hx : ComputableInPolyTime x input encRat) (hy : ComputableInPolyTime y input encRat) :
    ComputableInPolyTime (fun z => loc (a z) (i z) (u z) (x z) (y z)) input encRat := by
  have v := address_time ha hu
  have j := hi.fst'.snd'.fst'
  exact (within_time ha hi j).ite
    (rat_sub' (rat_sub' (Chart.sep_time ha j v) (height_time ha hi.fst'.fst' j)) hy)
    (rat_add' (height_time ha hi.fst'.fst' v) hx)

theorem lo_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => lo (a z) (i z) (u z)) input encRat :=
  loc_time ha hi hu hi.snd'.fst' hi.snd'.snd'

theorem hi_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => Atlas.hi (a z) (i z) (u z)) input encRat :=
  loc_time ha hi hu hi.snd'.snd' hi.snd'.fst'

theorem mid_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hu : ComputableInPolyTime u input tipEnc) :
    ComputableInPolyTime (fun z => mid (a z) (i z) (u z)) input encRat :=
  rat_div' (rat_add' (lo_time ha hi hu) (hi_time ha hi hu)) (const 2)

theorem inside_time (ha : ComputableInPolyTime a input requestEnc)
    (hi : ComputableInPolyTime i input rowEnc) (hr : ComputableInPolyTime r input encUnary)
    (hu : ComputableInPolyTime u input tipEnc)
    (hx : ComputableInPolyTime x input encRat) (hy : ComputableInPolyTime y input encRat) :
    ComputableInPolyTime (fun z => inside (a z) (i z) (r z) (u z) (x z) (y z)) input encBool :=
  bool_and.comp ((along_time ha hi hr hu).prod (bool_and.comp
    ((rat_lt' hx (mid_time ha hi hu)).prod (rat_lt' (mid_time ha hi hu) hy))))
variable {n m d : ℕ} (G : Network (Fin n) (Fin m) (Fin d)) (c : Fin m → ℚ) (p : RatPoint m d n)
  {H : Run (Fin n) (Fin m) (Fin d) (Fin n)} [ord : LinearOrder (Fin d)]
  {k : Finset (Fin m) → Finset (Fin n) → Fin d} {L : List (Phase (Fin n) (Fin m))}
  {B : Finset ℝ} {C : Type} [Fintype C] {s : H.Sheet k L C}
  {g : s.Mosaic B} {w : List Row} {f : C → Row}
  (hg : H.G = G) (hr : H.root = id) (hw : observe (clock (request G c p)) = phases L)
  (hf : Represents g w f)
local notation "A" => request G c p

include hg hf in
theorem within_eq (j : C) (v : Fin n) :
    within A (f j) v.val = true ↔ v ∈ s.part j := by
  rw [within,hf.phase,hf.label,address_eq G c p hg,same_eq,edges_mask,
    Run.Sheet.part,Run.holder,hg,mem_part_iff_eq (G.mem_parts _ _),eq_comm]

include hg hr hf
theorem along_eq (j : C) (r : Fin n) (u : Fin d × Bool) :
    along A (f j) r.val (stamp u) = true ↔ s.Along j r u := by
  rw [along,hf.row,address_eq G c p hg,Bool.and_eq_true,decide_eq_true_eq,
    Fin.val_inj,Run.Sheet.Along,splits,hr,id_eq,← within_eq G c p hg hf,← within_eq G c p hg hf]
  cases within A (f j) (H.loc u).val <;> cases within A (f j) r.val <;> simp

include hw
theorem lo_eq (j : C) (u : Fin d × Bool) :
    (lo A (f j) (stamp u) : ℝ) = g.lo j u := by
  rw [lo,loc,hf.row,hf.phase,address_eq G c p hg,apply_ite Rat.cast,
    Rat.cast_sub,Rat.cast_sub,Rat.cast_add,Chart.sep_eq G c p hw,height_eq G c p hw,
    height_eq G c p hw,hf.left,hf.right,Run.Sheet.Mosaic.lo,
    Run.Sheet.coordinate,Run.Sheet.base,hr,id_eq,hg]
  simp only [within_eq G c p hg hf]
  split <;> simp_all only

theorem hi_eq (j : C) (u : Fin d × Bool) :
    (hi A (f j) (stamp u) : ℝ) = g.hi j u := by
  rw [hi,loc,hf.row,hf.phase,address_eq G c p hg,apply_ite Rat.cast,
    Rat.cast_sub,Rat.cast_sub,Rat.cast_add,Chart.sep_eq G c p hw,height_eq G c p hw,
    height_eq G c p hw,hf.left,hf.right,Run.Sheet.Mosaic.hi,
    Run.Sheet.coordinate,Run.Sheet.base,hr,id_eq,hg]
  simp only [within_eq G c p hg hf]
  split <;> simp_all only

theorem mid_eq (j : C) (u : Fin d × Bool) :
    (mid A (f j) (stamp u) : ℝ) = g.mid j u := by
  rw [mid,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,lo_eq G c p hg hr hw hf,
    hi_eq G c p hg hr hw hf,Run.Sheet.Mosaic.mid]

theorem inside_eq (j : C) (r : Fin n) (u : Fin d × Bool) (x y : ℚ) :
    inside A (f j) r.val (stamp u) x y = true ↔ g.Inside j r u x y := by
  rw [inside,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    along_eq G c p hg hr hf,Run.Sheet.Mosaic.Inside,← mid_eq G c p hg hr hw hf,
    Rat.cast_lt,Rat.cast_lt]

