import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalEulerMass
import Mathlib.Tactic.FieldSimp

/-! Algebra of the two-point transform in degree two. -/
set_option autoImplicit false
noncomputable section

namespace Projection.Addition
variable {K : Type*} [Field K]

def rootEq (Y R a u : K) : Prop :=
  (1-u*Y)*(1-u*R)*(Y+R-a) = u*(1-Y^2)*(1-R^2)

def sectionF (Y u G : K) := 1+(1-u*Y)*(G-1)
def level (Y R : K) (n : ℕ) := (R/Y)^n

def split (Y R : K) : ℕ → K
  | 0 => 1/(1-R)
  | n+1 => 1+R/Y*split Y R n

theorem depth (Y R : K) (hy : Y ≠ 0) (hr : 1-R ≠ 0) (n : ℕ) :
    (Y-R)*split Y R n + R*(1-Y)/(1-R)*level Y R n = Y := by
  induction n with
  | zero => simp [split,level]; field_simp; ring
  | succ n ih =>
    have h : level Y R (n+1) = level Y R n * (R/Y) := pow_succ _ _
    rw [split,h]
    field_simp at ih ⊢
    linear_combination R*ih

/-- Change-of-basis relation simultaneously at every possible conductor. -/
theorem multiply (Y R a u G : K) (n : ℕ)
    (hy : Y ≠ 0) (hr : 1-R ≠ 0) (hy' : 1-Y^2 ≠ 0)
    (hu : 1-u*Y ≠ 0) (h : rootEq Y R a u) :
    let L := (1-R^2)*split Y R n
    let B := (1-Y)*(1+R)*level Y R n
    let k := Y*(Y+R-a)/(1-Y^2)
    (u*R)*(L+B*(G-1))+(1-u*R)*(k+L*G) =
      (1-R^2)/(1-u*Y)*sectionF Y u (split Y R n)*sectionF Y u G := by
  intro L B k
  have hk : (1-u*R)*k = u*Y*(1-R^2)/(1-u*Y) := by
    unfold rootEq at h
    dsimp [k]
    field_simp
    linear_combination h
  have hb : R*B + (Y-R)*L = Y*(1-R^2) := by
    dsimp [B,L]
    have hh := depth Y R hy hr n
    field_simp at hh
    linear_combination (1+R)*hh
  have hv :
      u*R*(L+B*(G-1))+(1-u*R)*(k+L*G) =
        L+(1-u*R)*k+((1-u*Y)*L+u*Y*(1-R^2))*(G-1) := by
    linear_combination u*(G-1)*hb
  rw [hv,hk]
  unfold sectionF
  dsimp [L]
  field_simp
  ring

def mean (Y R a : K) := (1-a*Y/(1+Y*R))/(1-Y^2)

theorem fourier (Y R a u : K)
    (hy : 1-Y^2 ≠ 0) (hr : 1-R^2 ≠ 0) (hq : 1+Y*R ≠ 0)
    (h : rootEq Y R a u) :
    sectionF R u (mean Y R a)*(1-u*Y) = sectionF Y u (mean R Y a)*(1-u*R) := by
  unfold rootEq at h
  have hm : mean Y R a - mean R Y a = (Y-R)*(Y+R-a)/((1-Y^2)*(1-R^2)) := by
    unfold mean
    rw [show 1+R*Y = 1+Y*R by ring]
    field_simp
    ring
  have h' : (1-u*Y)*(1-u*R)*(mean Y R a - mean R Y a) = u*(Y-R) := by
    rw [hm]
    field_simp
    linear_combination (Y-R)*h
  unfold sectionF
  linear_combination h'

/-- Functional equation on a quadratic algebra with fixed conductor power. -/
theorem localReflection (Y R u G H : K) (h : R*(1-G)*H = Y*(1-H)*G) :
    sectionF R u G * H = sectionF Y u H * G := by
  unfold sectionF
  linear_combination u*h

/-- The relation is preserved when the order index is multiplied by p. -/
theorem addLayer (Y R G H : K) (hy : Y ≠ 0) (hr : R ≠ 0)
    (h : R*(1-G)*H = Y*(1-H)*G) :
    let G' := 1+Y/R*G
    let H' := 1+R/Y*H
    R*(1-G')*H' = Y*(1-H')*G' := by
  dsimp
  field_simp
  linear_combination R*Y*h

end Projection.Addition
