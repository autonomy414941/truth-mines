module

public import Init.Data.Nat.Sqrt.Basic

/-! # Directed binary arithmetic for the two exterior radial charts

The mesh is fixed, so the denominator is not simplified by a gcd after each
operation. All products and divisions round outwards. Square roots use the
integer square root. No floating-point arithmetic or external tables enter
the checker.
-/

@[expose] public section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

def scale : Int := 67108864

structure I where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

namespace I

def int (n : Int) : I := ⟨n*scale,n*scale⟩
def add (x y : I) : I := ⟨x.lo+y.lo,x.hi+y.hi⟩
def neg (x : I) : I := ⟨-x.hi,-x.lo⟩
def sub (x y : I) : I := x.add y.neg
def meet (x y : I) : I := ⟨max x.lo y.lo,min x.hi y.hi⟩
def empty (x : I) : Bool := x.hi < x.lo
def smul (n : Int) (x : I) : I :=
  if n < 0 then ⟨n*x.hi,n*x.lo⟩ else ⟨n*x.lo,n*x.hi⟩
def divide (x : I) (n : Int) : I := ⟨x.lo/n,-((-x.hi)/n)⟩
def mul (x y : I) : I :=
  let a := x.lo*y.lo
  let b := x.lo*y.hi
  let c := x.hi*y.lo
  let d := x.hi*y.hi
  (⟨min (min a b) (min c d),max (max a b) (max c d)⟩ : I).divide scale
def sq (x : I) : I :=
  let l := max 0 (max x.lo (-x.hi))
  let u := max (-x.lo) x.hi
  (⟨l*l,u*u⟩ : I).divide scale
/-- Used when the denominator is entirely positive. -/
def quot (x y : I) : I :=
  let l := x.lo*scale / (if x.lo < 0 then y.lo else y.hi)
  let u := -((-x.hi * scale) / (if x.hi < 0 then y.hi else y.lo))
  ⟨l,u⟩
/-- Newton's decreasing upper iterates with structural fuel. The integer
postcondition is checked explicitly; failing it uses the library square root. -/
def rootGuess (n : Nat) : Nat → Nat → Nat
  | 0, g => g
  | k+1, g => rootGuess n k (min g ((g+n/g)/2))

def certifiedRoot (n : Nat) : Nat :=
  let y := rootGuess n 5 (1 <<< (n.log2 / 2 + 1))
  if y*y ≤ n && n < (y+1)*(y+1) then y else Nat.sqrt n

def root (x : I) : I :=
  ⟨Int.ofNat (certifiedRoot (x.lo * scale).toNat),
   Int.ofNat (certifiedRoot (x.hi * scale).toNat) + 1⟩

end I

structure CI where
  re : I
  im : I
namespace CI

def add (x y : CI) : CI := ⟨x.re.add y.re, x.im.add y.im⟩
def smul (n : Int) (x : CI) : CI := ⟨x.re.smul n, x.im.smul n⟩
def divide (x : CI) (n : Int) : CI := ⟨x.re.divide n,x.im.divide n⟩
def conj (x : CI) : CI := ⟨x.re,x.im.neg⟩
def mul (x y : CI) : CI :=
  ⟨(x.re.mul y.re).sub (x.im.mul y.im),(x.re.mul y.im).add (x.im.mul y.re)⟩
def norm2 (x : CI) : I := x.re.sq.add x.im.sq

end CI

/-- Four independent bounded variables: horizon ratio, nonnegative spin,
absolute polar cosine and the signed real part of the logarithmic derivative. -/
structure Box where
  p : I
  a : I
  z : I
  r : I
  deriving Repr, DecidableEq

def whole : Box :=
  ⟨⟨0,scale⟩,⟨0,scale⟩,⟨0,scale⟩,⟨-4*scale,4*scale⟩⟩

/-- The restricted interval for the selected quadratic root, using its product
with the other root as a second, cancellation-free enclosure. -/
def rootRange (plus : Bool) (f g b discriminant : I) : I :=
  let u := I.smul (if plus then 1 else -1) discriminant.root
  let t := (I.meet ⟨0,32*scale⟩ ((b.add u).quot f))
  let other := b.sub u
  if 0 < other.lo then t.meet (g.quot other)
  else if other.hi < 0 then t.meet (g.neg.quot other.neg)
  else t

/-- Coarse angular-independent estimate near the horizon or polar edge. -/
def largeTest (b h : Int) : Bool :=
  let m₁ := 360*scale*scale-60*b*b-(h+3*b)*(h+3*b)-240*scale*scale/128
  let m₂ := 1440*scale*scale-240*b*b-(5*h+11*b)*(5*h+11*b)-960*scale*scale/128
  let mc := 44*h*scale+20*b*scale+5*b*h+3*b*b
  0 < m₁ && 0 < m₂ && 4*m₁*m₂ > 240*mc*mc

/-- Check the determinant directly without a square root of its off-diagonal. -/
def directTest (L H B : CI) (n : I) : Bool :=
  let k₁ := ((I.smul 18 n).sub (I.smul 3 B.norm2)).sub
    (((H.add (CI.smul 3 B)).norm2).divide 20)
  let k₂ := (((I.smul 15 n).divide 2).sub ((I.smul 5 B.norm2).divide 4)).sub
    ((((CI.smul 5 H).add (CI.smul 11 B)).norm2).divide 192)
  let k := (L.mul ((CI.smul 11 H).add (CI.smul 5 B))).add
    (B.conj.mul (((CI.smul 5 H.conj).add (CI.smul 3 B.conj)).divide 4))
  let u := (k₁.sub ((I.smul 12 n).divide 128)).lo
  let v := (k₂.sub ((I.smul 5 n).divide 128)).lo
  0 < u && 0 < v && 4*u*v > scale*k.norm2.hi

/-- Fixed rational norm pairs that pass the preceding coarse test. They are
chosen once, not fitted to the input box. -/
def weights : List (Int × Int) := [(1,61),(2,57),(3,53),(4,48),(5,44),(6,39),(7,34),(8,28),(9,23),(10,17),(11,11),(12,4)]

def usable (nn bb hh gg : Int) (w : Int × Int) : Bool :=
  64*bb ≤ w.1*w.1*nn &&
  (1024*hh ≤ w.2*w.2*nn || (32 ≤ w.2 && 1024*gg ≤ (w.2-32)*(w.2-32)*nn))

def coarse (nn bb hh gg : Int) : Bool :=
  weights.any (usable nn bb hh gg)

def fieldTest (L G B : CI) (n : I) : Bool :=
  let H := G.add (CI.smul (-1) L)
  if n.lo ≤ scale/16 then false else
    coarse n.lo (min scale B.norm2.hi) H.norm2.hi (min scale G.norm2.hi) ||
      directTest L H B n

/-- The polar half of the test, including boxes with an axis edge. -/
def angularTest (z R ap zz sig h x : I) : Bool := Id.run do
  let o := I.int 1
  let l := h.mul ap.sq
  let y := ((o.sub zz).mul (o.add (l.mul zz))).root
  let j := z.mul (o.add (l.mul ((I.smul 2 zz).sub o)))
  if 8*y.hi < j.lo then return true
  let i : I := ⟨max 0 (j.lo * scale / (2*y.hi)), 4*scale⟩
  let i := if 0 < y.lo then i.meet (j.quot (I.smul 2 y)) else i
  if i.empty then return true
  let L : CI := ⟨R,i⟩
  let B : CI := ⟨(ap.mul y).quot sig,((ap.mul (z.mul x)).quot sig).neg⟩
  let G : CI := ⟨x.quot sig,((ap.sq.mul (z.mul y)).quot sig).neg⟩
  return fieldTest L G B (L.norm2.add (h.mul sig))

/-- One box on one real radial branch. An inconsistent interval is rejected
as empty; otherwise the Hermitian minor estimates must pass. -/
def test (plus : Bool) (b : Box) : Bool := Id.run do
  let o := I.int 1
  let p := b.p; let a := b.a; let z := b.z; let R := b.r
  let m := o.sub p; let aa := a.sq; let pp := p.sq; let ap := a.mul p
  let zz := z.sq; let n := (o.add p).add ((o.add aa).mul pp)
  let sig := o.add (ap.sq.mul zz)
  let f := ((I.int 4).sub (pp.mul p)).add ((aa.mul pp).mul ((I.int 2).sub p))
  let g := ((I.int (-2)).sub p).add ((aa.mul p).mul
    (((I.int 3).add (I.smul 2 p)).add (pp.mul (o.add aa))))
  let b := I.smul 2 (n.mul R)
  let d := b.sq.sub (f.mul g)
  if f.lo ≤ 0 || n.lo ≤ 0 || sig.lo ≤ 0 then return false
  if d.hi < 0 then return true
  let t := rootRange plus f g b d
  if t.empty then return true
  let tt := t.sq
  let h := I.meet ⟨0,scale⟩ ((((o.sub (aa.mul p)).sub (m.mul tt))).quot n)
  if h.empty then return true
  let ev := ((o.add (I.smul 2 p)).sub (aa.mul
    ((o.add (I.smul 2 p)).add (pp.mul ((I.int 3).add aa))))).add
    (tt.mul (pp.mul ((I.int 3).add aa)))
  if ev.hi < 0 then return true
  let x := I.meet (m.mul t) ⟨0,scale⟩
  return angularTest z R ap zz sig h x

def width (i : I) (weight : Int) : Int := (i.hi-i.lo)*weight
def halves (i : I) : I × I :=
  let m := (i.lo+i.hi)/2
  (⟨i.lo,m⟩,⟨m,i.hi⟩)

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
