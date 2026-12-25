import ForestBCR.ChartPoint

/-!
# A finite rational representation of piecewise affine functions

Lists may contain redundant lines and cuts. All comparisons retain their
equality points, even when the feasible region consists of a single point.
-/
namespace ForestBCR.Poly.Aff
open Subdivision Turing.MultiTapeTM ComputableInPolyTime
open scoped Classical
abbrev Coeff := ℚ × ℚ
abbrev Form := List Coeff × Costs
abbrev coeffEnc := encProd encRat encRat
abbrev formEnc := encProd (encList coeffEnc) costsEnc

def zeroAt (q : Coeff) := (0-q.2)/q.1
def linear (q : Coeff) : Form := ([q],[])
def num (c : ℚ) := linear (0,c)
def sub (x y : Form) : Form :=
  (x.1.flatMap (fun p => y.1.map (fun q => (p.1-q.1,p.2-q.2))),x.2 ++ y.2)
def scale (c : ℚ) (x : Form) : Form := (x.1.map fun p => (c*p.1,c*p.2),x.2)
def add (x y : Form) := sub x (scale (0-1) y)
def cuts (x : Form) := x.2 ++ x.1.map zeroAt
def tests (x y : Form) := cuts (sub x y)
def upper (p q : Coeff) : Form :=
  ([p,q],tests (linear p) (linear q) ++ tests (linear q) (linear p))

section Time
variable {I : Type} {input : I ↪ List Bool} {x y : I → Form} {a b : I → Coeff} {c : I → ℚ}

theorem zeroAt_time : ComputableInPolyTime zeroAt coeffEnc encRat :=
  rat_div' (rat_sub' (const 0) (snd encRat encRat)) (fst _ _)

theorem linear_time (ha : ComputableInPolyTime a input coeffEnc) :
    ComputableInPolyTime (fun z => linear (a z)) input formEnc :=
  (ha.cons' (const [])).prod (const [])

theorem num_time (hc : ComputableInPolyTime c input encRat) :
    ComputableInPolyTime (fun z => num (c z)) input formEnc :=
  linear_time ((const 0).prod hc)

theorem sub_time (hx : ComputableInPolyTime x input formEnc)
    (hy : ComputableInPolyTime y input formEnc) :
    ComputableInPolyTime (fun z => sub (x z) (y z)) input formEnc := by
  let p := fst input coeffEnc
  let q := fst (encProd input coeffEnc) coeffEnc
  let r := snd (encProd input coeffEnc) coeffEnc
  have t := (rat_sub' q.snd'.fst' r.fst').prod (rat_sub' q.snd'.snd' r.snd')
  have u := mapWithInput (f := fun z : I × Coeff => fun v : Coeff =>
    (z.2.1-v.1,z.2.2-v.2)) (hy.fst'.comp p) t
  exact (flatMapWithInput (f:=fun z l => (y z).1.map fun v => (l.1-v.1,l.2-v.2))
    hx.fst' u).prod (listAppend' hx.snd' hy.snd')

theorem scale_time (hc : ComputableInPolyTime c input encRat)
    (hx : ComputableInPolyTime x input formEnc) :
    ComputableInPolyTime (fun z => scale (c z) (x z)) input formEnc := by
  have q := hc.comp (fst input coeffEnc)
  let t := snd input coeffEnc
  exact (mapWithInput (f:=fun z p => (c z*p.1,c z*p.2)) hx.fst'
    ((rat_mul' q t.fst').prod (rat_mul' q t.snd'))).prod hx.snd'

theorem add_time (hx : ComputableInPolyTime x input formEnc)
    (hy : ComputableInPolyTime y input formEnc) :
    ComputableInPolyTime (fun z => add (x z) (y z)) input formEnc :=
  sub_time hx (scale_time (const _) hy)

theorem cuts_time (hx : ComputableInPolyTime x input formEnc) :
    ComputableInPolyTime (fun z => cuts (x z)) input costsEnc :=
  listAppend' hx.snd' (mapWithInput (f:=fun _ => zeroAt) hx.fst'
    (zeroAt_time.comp (snd input coeffEnc)))

theorem tests_time (hx : ComputableInPolyTime x input formEnc)
    (hy : ComputableInPolyTime y input formEnc) :
    ComputableInPolyTime (fun z => tests (x z) (y z)) input costsEnc :=
  cuts_time (sub_time hx hy)

theorem upper_time (ha : ComputableInPolyTime a input coeffEnc)
    (hb : ComputableInPolyTime b input coeffEnc) :
    ComputableInPolyTime (fun z => upper (a z) (b z)) input formEnc := by
  have u := linear_time ha
  have v := linear_time hb
  exact (ha.cons' (hb.cons' (const []))).prod (listAppend' (tests_time u v) (tests_time v u))
end Time

section Correct
def Clear (s : Costs) (l h : ℝ) := ∀ t ∈ s, ¬ (l < (t:ℝ) ∧ (t:ℝ) < h)
noncomputable def cast (q : Coeff) : Line := (q.1,q.2)
def Models (x : Form) (f : ℝ → ℝ) :=
  ∀ l h, l < h → Clear x.2 l h → ∃ p ∈ x.1, ∀ t, l ≤ t → t ≤ h → f t = val (cast p) t
variable {s t : Costs} {x y : Form} {f g : ℝ → ℝ} {l h : ℝ}

theorem clear_append : Clear (s++t) l h ↔ Clear s l h ∧ Clear t l h := by
  simp only [Clear,List.mem_append]
  exact ⟨fun z => ⟨fun u hu => z u (.inl hu),fun u hu => z u (.inr hu)⟩,
    fun ⟨a,b⟩ u hu => hu.elim (a u) (b u)⟩

theorem Models.fixed (hf : Models x f) (hl : l < h) (hs : Clear x.2 l h) : Fixed f l h := by
  obtain ⟨p,_,hp⟩ := hf _ _ hl hs
  exact ⟨_,hp⟩

theorem line (p : Coeff) : Models (linear p) (val (cast p)) :=
  fun _ _ _ _ => ⟨p,by simp [linear],fun _ _ _ => rfl⟩

theorem constant (c : ℚ) : Models (num c) (fun _ => (c:ℝ)) := by
  have he : val (cast (0,c)) = fun _ => (c:ℝ) := by funext t; simp [val,cast]
  rw [← he]; exact line _

theorem Models.sub (hf : Models x f) (hg : Models y g) :
    Models (Aff.sub x y) (fun t => f t - g t) := by
  intro l h hl hs
  obtain ⟨hx,hy⟩ := clear_append.mp hs
  obtain ⟨p,hp,he⟩ := hf _ _ hl hx
  obtain ⟨q,hq,hd⟩ := hg _ _ hl hy
  refine ⟨(p.1-q.1,p.2-q.2),List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr ⟨_,hq,rfl⟩⟩,?_⟩
  intro t ht ht'
  simp only [he _ ht ht',hd _ ht ht',val,cast,Rat.cast_sub]
  ring

theorem Models.scale (c : ℚ) (hf : Models x f) :
    Models (Aff.scale c x) (fun t => (c:ℝ)*f t) := by
  intro l h hl hs
  obtain ⟨p,hp,he⟩ := hf _ _ hl hs
  refine ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
  intro t ht ht'
  simp only [he _ ht ht',val,cast,Rat.cast_mul]
  ring

theorem Models.add (hf : Models x f) (hg : Models y g) :
    Models (Aff.add x y) (fun t => f t + g t) := by
  simpa only [Aff.add,Rat.cast_neg,Rat.cast_sub,Rat.cast_zero,Rat.cast_one,zero_sub,neg_mul,one_mul,sub_neg_eq_add]
    using hf.sub (hg.scale (0-1))

theorem Models.sign (hf : Models x f) (hl : l < h) (hs : Clear (cuts x) l h) :
    Stable (fun t => f t ≤ 0) l h := by
  obtain ⟨hx,hy⟩ := clear_append.mp hs
  obtain ⟨q,hq,he⟩ := hf _ _ hl hx
  have hh : ¬ (l < root (cast q) ∧ root (cast q) < h) := by
    simpa [root,cast,zeroAt] using hy _ (List.mem_map.mpr ⟨_,hq,rfl⟩)
  intro t ha hb
  dsimp only
  rw [he l le_rfl hl.le,he h hl.le le_rfl,he t ha.le hb.le]
  constructor
  · intro ht
    have hu := no_zero _ hh ha hb ht
    exact ⟨hu _ le_rfl hl.le,hu _ hl.le le_rfl⟩
  · rintro ⟨h₁,h₂⟩
    unfold val at *
    rcases le_total 0 (cast q).1 with hu|hu
    · linarith only [mul_le_mul_of_nonneg_left hb.le hu,h₂]
    · linarith only [mul_le_mul_of_nonpos_left ha.le hu,h₁]

theorem Models.compare (hf : Models x f) (hg : Models y g) (hl : l < h)
    (hs : Clear (tests x y) l h) : Stable (fun t => f t ≤ g t) l h := by
  simpa only [sub_nonpos] using (hf.sub hg).sign hl hs

theorem maximum (p q : Coeff) :
    Models (upper p q) (fun t => max (val (cast p) t) (val (cast q) t)) := by
  intro l h hl hs
  obtain ⟨hs₁,hs₂⟩ := clear_append.mp hs
  have aux {a b : ℝ → ℝ} (ha : Stable (fun t => a t ≤ b t) l h)
      (hm : a ((l+h)/2) ≤ b ((l+h)/2)) : ∀ t, l ≤ t → t ≤ h → a t ≤ b t := by
    have hh := (ha _ (by linarith : l < (l+h)/2) (by linarith)).mp hm
    intro t ht hu
    rcases ht.eq_or_lt with rfl|ht
    · exact hh.1
    rcases hu.eq_or_lt with rfl|hu
    · exact hh.2
    exact (ha _ ht hu).mpr hh
  rcases le_total (val (cast p) ((l+h)/2)) (val (cast q) ((l+h)/2)) with hp|hq
  · refine ⟨q,by simp [upper],fun t ht hu => max_eq_right ?_⟩
    exact aux ((line p).compare (line q) hl hs₁) hp t ht hu
  refine ⟨p,by simp [upper],fun t ht hu => max_eq_left ?_⟩
  exact aux ((line q).compare (line p) hl hs₂) hq t ht hu

end Correct
end ForestBCR.Poly.Aff
