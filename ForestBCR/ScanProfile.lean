import ForestBCR.ScanExact
import ForestBCR.Regions

/-!
# Generating a scan from rational path samples

Each row gives a duration together with projection, off-route height
and distance at each sample. Contact and coverage are distinct, since a
single sample can be an isolated contact. The last contact is read by
filtering the reversed list of sample indices.
-/

namespace ForestBCR.Poly.Scan
open Turing.MultiTapeTM ComputableInPolyTime

abbrev Point := ℚ × ℚ × ℚ
abbrev pointEnc := encProd encRat (encProd encRat encRat)
abbrev Frame := ℚ × List Point
abbrev frameEnc := encProd encRat (encList pointEnc)
abbrev Profile := Costs × Costs × List Frame
abbrev profileEnc := encProd costsEnc (encProd costsEnc (encList frameEnc))

def sample (v : Frame) (t : ℕ) := v.2.getD t (0,0,0)
def gamma (n : ℕ) := ((List.range n).map fun _ => (1:ℚ) - 137/2860).prod
def constants (b : Bool) : ℚ × ℚ :=
  if b then (1-137/2860,13/10) else
    (1-2431957336640/700003424539109,1+62192035/2451281382)

def hit (b : Bool) (n : ℕ) (v : Frame) (t : ℕ) :=
  let p := sample v t
  if b then
    decide (p.1 + gamma n * p.2.1 ≤ v.1) && decide (p.2.2 + p.2.1 ≤ 13/10*v.1)
  else
    decide (p.1 ≤ 1188/1000*v.1) && decide (p.2.2 ≤ 306/1000*v.1 + (p.1-p.2.1))

def last (b : Bool) (n m : ℕ) (v : Frame) :=
  (((List.range (m+1)).filter (hit b n v)).reverse).getD 0 0

def jumpScore (b : Bool) (v : Frame) (t : ℕ) :=
  let p := sample v t
  let w := 1188/1000 - (p.1-p.2.1) / v.1
  if b then 13/10 * ((2*(13/10)+1)*v.1) - 3/10 * (1985/1000*v.1)
  else (1+62192035/2451281382) * (2*(1494/1000 - w)*v.1) +
    6382866750/581869823 * (min w (341/1000)*v.1) -
      62192035/2451281382 * (1985/1000*v.1)

def makeRow (b : Bool) (n m : ℕ) (v : Frame) : Item :=
  let l := last b n m v
  (l,(List.range m).map fun t => hit b n v t && hit b n v (t+1),
     (List.range m).map fun t => hit b n v t && decide (t < l),
     (List.range m).map (jumpScore b v))

def raw (p : Profile) (t : ℕ) :=
  p.1.getD t 0 - (p.2.1.getD t 0 - p.2.1.getD (t+1) 0)

def compile (b : Bool) (p : Profile) : Input :=
  ((constants b,(List.range p.1.length).map (raw p)),
    p.2.2.map (makeRow b p.2.2.length p.1.length))

section Time
variable {I : Type} {input : I ↪ List Bool} {b : I → Bool} {p : I → Profile}
    {v : I → Frame} {t n m : I → ℕ}

theorem sample_time (hv : ComputableInPolyTime v input frameEnc)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun z => sample (v z) (t z)) input pointEnc :=
  listGetDWithInput hv.snd' ht (0,0,0)

theorem gamma_time : ComputableInPolyTime gamma encUnary encRat :=
  rat_prod.comp (listTabulate id' (const (1-137/2860)))

theorem hit_time (hb : ComputableInPolyTime b input encBool)
    (hn : ComputableInPolyTime n input encUnary) (hv : ComputableInPolyTime v input frameEnc)
    (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun z => hit (b z) (n z) (v z) (t z)) input encBool := by
  have y := sample_time hv ht
  have a := rat_le' (rat_add' y.fst' (rat_mul' (gamma_time.comp hn) y.snd'.fst')) hv.fst'
  have c := rat_le' (rat_add' y.snd'.snd' y.snd'.fst') (rat_mul' (const (13/10)) hv.fst')
  have d := rat_le' y.fst' (rat_mul' (const (1188/1000)) hv.fst')
  have e := rat_le' y.snd'.snd' (rat_add' (rat_mul' (const (306/1000)) hv.fst')
    (rat_sub' y.fst' y.snd'.fst'))
  exact hb.ite (bool_and.comp (a.prod c)) (bool_and.comp (d.prod e))

theorem last_time (hb : ComputableInPolyTime b input encBool)
    (hn : ComputableInPolyTime n input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hv : ComputableInPolyTime v input frameEnc) :
    ComputableInPolyTime (fun z => last (b z) (n z) (m z) (v z)) input encUnary := by
  let p := fst input encUnary
  have h := hit_time (hb.comp p) (hn.comp p) (hv.comp p) (snd _ _)
  have f := filterWith h id' (range.comp (unary_add' hm (const 1)))
  exact listGetDWithInput ((listReverse encUnary).comp f) (const 0) 0

theorem jumpScore_time (hb : ComputableInPolyTime b input encBool)
    (hv : ComputableInPolyTime v input frameEnc) (ht : ComputableInPolyTime t input encUnary) :
    ComputableInPolyTime (fun z => jumpScore (b z) (v z) (t z)) input encRat := by
  have y := sample_time hv ht
  have w := rat_sub' (const (1188/1000)) (rat_div' (rat_sub' y.fst' y.snd'.fst') hv.fst')
  have e := rat_mul' (const 2) (rat_sub' (const (1494/1000)) w)
  have k := rat_min.comp (w.prod (const (341/1000)))
  have a := rat_mul' (const (1985/1000)) hv.fst'
  have g := rat_sub' (rat_mul' (const (13/10)) (rat_mul' (const (2*(13/10)+1)) hv.fst'))
    (rat_mul' (const (3/10)) a)
  have f := rat_add' (rat_mul' (const (1+62192035/2451281382)) (rat_mul' e hv.fst'))
    (rat_mul' (const (6382866750/581869823)) (rat_mul' k hv.fst'))
  exact hb.ite g (rat_sub' f (rat_mul' (const (62192035/2451281382)) a))


theorem makeRow_time (hb : ComputableInPolyTime b input encBool)
    (hn : ComputableInPolyTime n input encUnary) (hm : ComputableInPolyTime m input encUnary)
    (hv : ComputableInPolyTime v input frameEnc) :
    ComputableInPolyTime (fun z => makeRow (b z) (n z) (m z) (v z)) input itemEnc := by
  let p := fst input encUnary
  let t := snd input encUnary
  have l := last_time hb hn hm hv
  have h := hit_time (hb.comp p) (hn.comp p) (hv.comp p) t
  have h' := hit_time (hb.comp p) (hn.comp p) (hv.comp p) (unary_add' t (const 1))
  have g := jumpScore_time (hb.comp p) (hv.comp p) t
  exact l.prod ((listTabulate hm (bool_and.comp (h.prod h'))).prod
    ((listTabulate hm (bool_and.comp (h.prod (unary_lt' t (l.comp p))))).prod (listTabulate hm g)))

theorem compile_time (hb : ComputableInPolyTime b input encBool)
    (hp : ComputableInPolyTime p input profileEnc) :
    ComputableInPolyTime (fun z => compile (b z) (p z)) input inputEnc := by
  let q := fst input encUnary
  let t := snd input encUnary
  let w := fst input frameEnc
  have l := length_list' hp.fst'
  have r := makeRow_time (hb.comp w) ((length_list' hp.snd'.snd').comp w)
    (l.comp w) (snd _ _)
  have f := listGetDWithInput (hp.fst'.comp q) t 0
  have h := hp.snd'.fst'.comp q
  have g := rat_sub' (listGetDWithInput h t 0) (listGetDWithInput h (unary_add' t (const 1)) 0)
  have k : ComputableInPolyTime (fun z => constants (b z)) input (encProd encRat encRat) :=
    hb.ite (const _) (const _)
  exact (k.prod (listTabulate l (rat_sub' f g))).prod (mapWithInput
    (f:=fun z => makeRow (b z) (p z).2.2.length (p z).1.length) hp.snd'.snd' r)

end Time
end ForestBCR.Poly.Scan
