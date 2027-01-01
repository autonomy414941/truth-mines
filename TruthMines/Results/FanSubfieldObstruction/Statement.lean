module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import TruthMines.Core.LinearAlgebra.ArcMatrix
public import TruthMines.Results.ArcMatrixKernelRigidity.Statement
import Mathlib.Tactic.Ring

/-!
# Statements for Subfield-Arc Obstructions and GF(81) Lift Rigidity

Defines the explicit `F9` field model, the `glynn10`/`glynnLift` and `NrcSecant.normalLift`
configurations, `NrcSecant.ReciprocalClass`, and the three settled claims:

* `Claim.fanSystemD32NineArcRigidity_refuted`
* `Claim.glynnTenArcLiftKernelExclusionGF81`
* `Claim.rationalNormalQuarticLiftRigidityGF81`
-/

@[expose] public section

open TruthMines.Core.LinearAlgebra.ArcMatrix.ProjectiveArcs

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction

section ExplicitF9

/-- Explicit computable model of `GF(9) = ZMod 3[i] / (i^2 + 1)`. -/
@[ext]
structure F9 where
  re : ZMod 3
  im : ZMod 3
  deriving DecidableEq

namespace F9

/-- Norm `a^2 + b^2` in `ZMod 3`. For every nonzero element of `F9`, the norm is `1` or `2`,
which equals its own inverse in `ZMod 3`. -/
def norm (x : F9) : ZMod 3 :=
  x.re * x.re + x.im * x.im

def zero : F9 := ⟨0, 0⟩
def one : F9 := ⟨1, 0⟩
def add (x y : F9) : F9 := ⟨x.re + y.re, x.im + y.im⟩
def neg (x : F9) : F9 := ⟨-x.re, -x.im⟩
def sub (x y : F9) : F9 := ⟨x.re - y.re, x.im - y.im⟩
def mul (x y : F9) : F9 := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def inv (x : F9) : F9 :=
  let n := x.norm
  ⟨n * x.re, -(n * x.im)⟩

instance : Zero F9 := ⟨zero⟩
instance : One F9 := ⟨one⟩
instance : Add F9 := ⟨add⟩
instance : Neg F9 := ⟨neg⟩
instance : Sub F9 := ⟨sub⟩
instance : Mul F9 := ⟨mul⟩
instance : Inv F9 := ⟨inv⟩
instance : NatCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩
instance : IntCast F9 := ⟨fun n => ⟨(n : ZMod 3), 0⟩⟩

instance : CommRing F9 where
  add := (· + ·)
  add_assoc := fun a b c => F9.ext (add_assoc a.re b.re c.re) (add_assoc a.im b.im c.im)
  zero := 0
  zero_add := fun a => F9.ext (zero_add a.re) (zero_add a.im)
  add_zero := fun a => F9.ext (add_zero a.re) (add_zero a.im)
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg := fun a b => F9.ext (sub_eq_add_neg a.re b.re) (sub_eq_add_neg a.im b.im)
  zsmul := zsmulRec
  neg_add_cancel := fun a => F9.ext (neg_add_cancel a.re) (neg_add_cancel a.im)
  add_comm := fun a b => F9.ext (add_comm a.re b.re) (add_comm a.im b.im)
  mul := (· * ·)
  left_distrib := fun a b c => F9.ext
    (by show a.re * (b.re + c.re) - a.im * (b.im + c.im) = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring)
    (by show a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)
  right_distrib := fun a b c => F9.ext
    (by show (a.re + b.re) * c.re - (a.im + b.im) * c.im = (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); ring)
    (by show (a.re + b.re) * c.im + (a.im + b.im) * c.re = (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); ring)
  zero_mul := fun a => F9.ext (by show 0 * a.re - 0 * a.im = 0; ring) (by show 0 * a.im + 0 * a.re = 0; ring)
  mul_zero := fun a => F9.ext (by show a.re * 0 - a.im * 0 = 0; ring) (by show a.re * 0 + a.im * 0 = 0; ring)
  mul_assoc := fun a b c => F9.ext
    (by show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); ring)
    (by show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); ring)
  one := 1
  one_mul := fun a => F9.ext (by show 1 * a.re - 0 * a.im = a.re; ring) (by show 1 * a.im + 0 * a.re = a.im; ring)
  mul_one := fun a => F9.ext (by show a.re * 1 - a.im * 0 = a.re; ring) (by show a.re * 0 + a.im * 1 = a.im; ring)
  npow := npowRec
  mul_comm := fun a b => F9.ext
    (by show a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring)
    (by show a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
  natCast := Nat.cast
  natCast_zero := F9.ext Nat.cast_zero rfl
  natCast_succ := fun n => F9.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast := Int.cast
  intCast_ofNat := fun n => F9.ext (Int.cast_natCast n) rfl
  intCast_negSucc := fun n => F9.ext (Int.cast_negSucc n) neg_zero.symm

instance : Field F9 where
  inv := F9.inv
  div := fun x y => x * F9.inv y
  div_eq_mul_inv := fun _ _ => rfl
  zpow := zpowRec
  nnqsmul := _
  qsmul := _
  exists_pair_ne := ⟨0, 1, by decide⟩
  inv_zero := F9.ext (by change (0 * 0 + 0 * 0) * 0 = 0; ring) (by change -((0 * 0 + 0 * 0) * 0) = 0; ring)
  mul_inv_cancel := fun x hx => by
    have hne : x.re ≠ 0 ∨ x.im ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (F9.ext h.1 h.2)
    have hnn : (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im) = 1 :=
      (by decide : ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 → (a * a + b * b) * (a * a + b * b) = 1)
        x.re x.im hne
    refine F9.ext ?_ ?_
    · change x.re * ((x.re * x.re + x.im * x.im) * x.re) -
        x.im * -((x.re * x.re + x.im * x.im) * x.im) = 1
      calc x.re * ((x.re * x.re + x.im * x.im) * x.re) -
              x.im * -((x.re * x.re + x.im * x.im) * x.im)
          = (x.re * x.re + x.im * x.im) * (x.re * x.re + x.im * x.im) := by ring
        _ = 1 := hnn
    · change x.re * -((x.re * x.re + x.im * x.im) * x.im) +
        x.im * ((x.re * x.re + x.im * x.im) * x.re) = 0
      ring

end F9

end ExplicitF9

section ProjectedGlynnArc

/-- Enumeration of the 9 elements of `F9`. -/
def fin9ToF9 (k : Fin 9) : F9 :=
  ⟨((k.val % 3 : ℕ) : ZMod 3), ((k.val / 3 : ℕ) : ZMod 3)⟩

/-- Primitive 8th root of unity `η = 1 + i ∈ F9` (`η^4 = -1`). -/
def glynnEta : F9 := ⟨1, 1⟩

end ProjectedGlynnArc

section GlynnLiftDefinitions

open TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

/-- The full 10-point Glynn configuration, including the point at infinity. -/
def glynn10 (i : Fin 10) : Fin 5 → F9 :=
  if h : i.val < 9 then
    let t := fin9ToF9 ⟨i.val, h⟩
    ![1, t, t^2 + glynnEta * t^6, t^3, t^4]
  else ![0, 0, 0, 0, 1]

/-- Ten prescribed points in the quotient by the first coordinate point. -/
def glynnLift (φ : F9 →+* K) (height : Fin 10 → K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun i => Fin.cons (height i) (fun j => φ (glynn10 i j)))

/-- The finite exclusion tested by the height pencil, for every height and embedding. -/
def GlynnLiftExclusionStatement : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (glynnLift φ h) → ∀ y, InChowdhuryLeftKernel (glynnLift φ h) 2 y →
      ∀ C, C.card = 5 → y C = 0

end GlynnLiftDefinitions

namespace NrcSecant

open TruthMines.ArcMatrixKernelRigidity

def node : Fin 9 → F9 := fin9ToF9

def base (u : Fin 10) : Fin 5 → F9 :=
  if h : u.val < 9 then
    let x := node ⟨u.val,h⟩
    ![1,x,x^2,x^3,x^4]
  else ![0,0,0,0,1]

variable {K : Type*} [Field K]

/-- Lift the complete quartic NRC, including its point at infinity, by an arbitrary height. -/
def normalLift (φ : F9 →+* K) (h : Fin 10 → K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun u => Fin.cons (h u) (fun j => φ (base u j)))

def coord (φ : F9 →+* K) (c : Fin 5 → K) (u : Fin 10) : K :=
  ∑ j, c j * φ (base u j)

/-- A reciprocal height in the quotient by the five coordinate functions and scaling. -/
def ReciprocalClass (φ : F9 →+* K) (h : Fin 10 → K) : Prop :=
  ∃ s : K, (∀ x : F9, s ≠ φ x) ∧ ∃ a : K, a ≠ 0 ∧ ∃ c : Fin 5 → K,
    ∀ u : Fin 10, h u = coord φ c u + a *
      (if hu : u.val < 9 then (φ (node ⟨u.val,hu⟩) - s)⁻¹ else 0)

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Restricted parent rigidity for every admissible height, quantified before quotienting. -/
def FullNormalHeightRigidity.Statement : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (normalLift φ h) →
      ((∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) ↔
        ReciprocalClass φ h)

/-- H4*(6) on every GF(81) arc with the given full normal 10-arc projection. -/
def FullNormalH4.Statement : Prop :=
  ∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    IsArc (normalLift φ h) →
    (∃ y, InChowdhuryLeftKernel (normalLift φ h) 2 y ∧ ∃ C, C.card = 5 ∧ y C ≠ 0) →
    LiesOnNRC (normalLift φ h)

end NrcSecant

end TruthMines.FanSubfieldObstruction

namespace TruthMines.Results.FanSubfieldObstruction

open Matrix TruthMines.ArcMatrixKernelRigidity TruthMines.FanSubfieldObstruction

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Refutation of proposed normal-rational-curve rigidity of Fan's reduced matching system
`D_3^{(2)}(9)` on 9-arcs in `PG(3, K)` in characteristic three: unconditionally refuted over
every field `GaloisField 3 (2 * m)` (`m ≥ 1`) by the projected Glynn 9-arc. -/
def Claim.fanSystemD32NineArcRigidity_refuted : Prop :=
  ¬ ∀ (K : Type) [Field K] [CharP K 3] (v : Fin 9 → Fin 4 → K), IsArc v →
    (∃ y : Finset (Fin 9) → K,
      (∃ C : Finset (Fin 9), C.card = 3 ∧ y C ≠ 0) ∧
      InChowdhuryLeftKernel v 2 y ∧
      InFanKernelD v 2 y) →
    LiesOnNRC v

/-- Complete exclusion of nontrivial degree-two Chowdhury left-kernel vectors across all
`1,387,584` projective `GF(81)` 11-arc lifts of the 10-point `GF(9)` Glynn non-NRC arc. -/
def Claim.glynnTenArcLiftKernelExclusionGF81 : Prop :=
  GlynnLiftExclusionStatement

/-- Complete classification and height rigidity across all `1,554,192` projective `GF(81)`
11-arc lifts in the `GF(9)`-subfield projection family over the 10-point `GF(9)`-rational
normal quartic in `PG(5, 81)` (one point above Fan's unconditional 10-point rank range at
`p = 3, k = 6, e = 2`, `arXiv:2610.03740v2` §4.4): a nontrivial left-kernel vector of
`TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury` at lift `e = 2` exists if and only if the 11-arc belongs to
one of the `72` reciprocal classes, and if and only if all 11 points lie on a degree-five
normal rational curve in `PG(5, 81)`. -/
def Claim.rationalNormalQuarticLiftRigidityGF81 : Prop :=
  NrcSecant.FullNormalHeightRigidity.Statement ∧
  NrcSecant.FullNormalH4.Statement ∧
  (∀ (φ : F9 →+* GaloisField 3 4) (h : Fin 10 → GaloisField 3 4),
    TruthMines.Core.LinearAlgebra.ArcMatrix.IsArc (Matrix.of (NrcSecant.normalLift φ h)) →
      ((∃ y : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 11 5 → GaloisField 3 4,
          (∃ C : TruthMines.Core.LinearAlgebra.ArcMatrix.Row 11 5, y C ≠ 0) ∧
          (TruthMines.Core.LinearAlgebra.ArcMatrix.chowdhury (Matrix.of (NrcSecant.normalLift φ h)) 2)ᵀ.mulVec y = 0) ↔
        LiesOnNRC (NrcSecant.normalLift φ h)))

end TruthMines.Results.FanSubfieldObstruction
