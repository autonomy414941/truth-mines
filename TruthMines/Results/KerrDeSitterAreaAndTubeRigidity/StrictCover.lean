module
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.DyadicCover
public import TruthMines.Core.Verification.PureKernelStreamEngine

/-! # Strict evaluation of the small directed-interval checker
The normalizers alter evaluation order only. Equality with the already audited
real-semantic checker is proved below.
-/
@[expose] public section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

def withZ (v : Int) (k : Int → Bool) : Bool :=
  match v with
  | .ofNat n => TruthMines.Core.Verification.PureKernelStream.withNat n fun u => k (.ofNat u)
  | .negSucc n => TruthMines.Core.Verification.PureKernelStream.withNat n fun u => k (.negSucc u)

theorem withZ_eq (v : Int) (k : Int → Bool) : withZ v k = k v := by cases v <;> rfl
def withI (i : I) (k : I → Bool) : Bool :=
  withZ i.lo fun l => withZ i.hi fun h => k ⟨l,h⟩
theorem withI_eq (i : I) (k : I → Bool) : withI i k = k i := by simp only [withI, withZ_eq]
def withCI (i : CI) (k : CI → Bool) : Bool :=
  withI i.re fun r => withI i.im fun l => k ⟨r,l⟩
theorem withCI_eq (i : CI) (k : CI → Bool) : withCI i k = k i := by simp only [withCI, withI_eq]

def strictDirect (L H B : CI) (n : I) : Bool :=
  withI (((I.smul 18 n).sub (I.smul 3 B.norm2)).sub (((H.add (CI.smul 3 B)).norm2).divide 20)) fun k₁ =>
  withI ((((I.smul 15 n).divide 2).sub ((I.smul 5 B.norm2).divide 4)).sub ((((CI.smul 5 H).add (CI.smul 11 B)).norm2).divide 192)) fun k₂ =>
  withCI ((L.mul ((CI.smul 11 H).add (CI.smul 5 B))).add (B.conj.mul (((CI.smul 5 H.conj).add (CI.smul 3 B.conj)).divide 4))) fun k =>
  withZ ((k₁.sub ((I.smul 12 n).divide 128)).lo) fun u =>
  withZ ((k₂.sub ((I.smul 5 n).divide 128)).lo) fun v =>
  0 < u && 0 < v && 4*u*v > scale*k.norm2.hi

def strictField (L G B : CI) (n : I) : Bool :=
  withCI (G.add (CI.smul (-1) L)) fun H =>
  if n.lo ≤ scale/16 then false else
    coarse n.lo (min scale B.norm2.hi) H.norm2.hi (min scale G.norm2.hi) ||
      strictDirect L H B n

def strictAngular (z R ap zz sig h x : I) : Bool :=
  let o := I.int 1
  withI (h.mul ap.sq) fun l =>
  withI (((o.sub zz).mul (o.add (l.mul zz))).root) fun y =>
  withI (z.mul (o.add (l.mul ((I.smul 2 zz).sub o)))) fun j =>
  if 8*y.hi < j.lo then true else
  withI (⟨max 0 (j.lo * scale / (2*y.hi)), 4*scale⟩) fun i =>
  withI (if 0 < y.lo then i.meet (j.quot (I.smul 2 y)) else i) fun i =>
  if i.empty then true else
  withCI (⟨R,i⟩) fun L =>
  withCI (⟨(ap.mul y).quot sig,((ap.mul (z.mul x)).quot sig).neg⟩) fun B =>
  withCI (⟨x.quot sig,((ap.sq.mul (z.mul y)).quot sig).neg⟩) fun G =>
  withI (L.norm2.add (h.mul sig)) fun nn => strictField L G B nn

def strictTest (plus : Bool) (box : Box) : Bool :=
  let o := I.int 1
  let p := box.p
  let a := box.a
  let z := box.z
  let R := box.r
  withI (o.sub p) fun m =>
  withI (a.sq) fun aa =>
  withI (p.sq) fun pp =>
  withI (a.mul p) fun ap =>
  withI (z.sq) fun zz =>
  withI ((o.add p).add ((o.add aa).mul pp)) fun n =>
  withI (o.add (ap.sq.mul zz)) fun sig =>
  withI (((I.int 4).sub (pp.mul p)).add ((aa.mul pp).mul ((I.int 2).sub p))) fun f =>
  withI (((I.int (-2)).sub p).add ((aa.mul p).mul (((I.int 3).add (I.smul 2 p)).add (pp.mul (o.add aa))))) fun g =>
  withI (I.smul 2 (n.mul R)) fun b =>
  withI (b.sq.sub (f.mul g)) fun d =>
  if f.lo ≤ 0 || n.lo ≤ 0 || sig.lo ≤ 0 then false else
  if d.hi < 0 then true else
  withI (rootRange plus f g b d) fun t =>
  if t.empty then true else
  withI (t.sq) fun tt =>
  withI (I.meet ⟨0,scale⟩ ((((o.sub (aa.mul p)).sub (m.mul tt))).quot n)) fun h =>
  if h.empty then true else
  withI (((o.add (I.smul 2 p)).sub (aa.mul ((o.add (I.smul 2 p)).add (pp.mul ((I.int 3).add aa))))).add (tt.mul (pp.mul ((I.int 3).add aa)))) fun ev =>
  if ev.hi < 0 then true else
  withI (I.meet (m.mul t) ⟨0,scale⟩) fun x =>
  strictAngular z R ap zz sig h x

theorem strictDirect_eq (L H B : CI) (n : I) : strictDirect L H B n = directTest L H B n := by
  simp only [strictDirect,withZ_eq,withI_eq,withCI_eq]; rfl

theorem strictField_eq (L G B : CI) (n : I) : strictField L G B n = fieldTest L G B n := by
  simp only [strictField,withCI_eq,strictDirect_eq]; rfl

theorem strictAngular_eq (z R ap zz sig h x : I) :
    strictAngular z R ap zz sig h x = angularTest z R ap zz sig h x := by
  simp only [strictAngular,withI_eq,withCI_eq,strictField_eq]; rfl

theorem strictTest_eq (s : Bool) (b : Box) : strictTest s b = test s b := by
  simp only [strictTest,withI_eq,strictAngular_eq]; rfl

def withBox (b : Box) (k : Box → Bool) : Bool :=
  withI b.p fun p => withI b.a fun a => withI b.z fun z => withI b.r fun r => k ⟨p,a,z,r⟩

theorem withBox_eq (b : Box) (k : Box → Bool) : withBox b k = k b := by
  simp only [withBox,withI_eq]

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
