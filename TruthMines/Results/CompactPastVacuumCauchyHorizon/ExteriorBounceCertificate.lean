module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ODEInterface
public import TruthMines.Core.Verification.IntervalBnB
public import TruthMines.VacuumTrappedSurfaces.SeedCert
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite entrance enclosure for the polynomial vacuum exterior

Use a rescaled radial variable `τ` with `dξ/dτ = r > 0`, so no division
by the radial velocity is needed at the minimal sphere. The construction
uses the resulting polynomial five-state system. This module verifies
all time slabs of the finite entrance enclosure by integer arithmetic
and proves real soundness of each interval operation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle
open scoped Manifold ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.CompactPastVacuumCauchyHorizon

namespace ExteriorODE

/-- Proper-distance radius derivative in rescaled time. -/
def radiusRate (r p : ℝ) : ℝ := r*p

/-- Acceleration of the proper-distance radius. -/
def velocityRate (r p v P T ρ : ℝ) : ℝ :=
  (1-p^2+r^2*v^2*P*(P*(T^2-ρ^2)-T^2))/2

def amplitudeRate (p v T ρ : ℝ) : ℝ :=
  (3*T-p*(2*T^2-2*ρ^2+3/2))*v

def piRate (p P T ρ : ℝ) : ℝ :=
  ((4*T^2-4*ρ^2)*p-3*T)*P-2*T^2*p+2*T

def torsionRate (p T ρ : ℝ) : ℝ :=
  2*p*T^3-T^2-(2*ρ^2+3/2)*p*T-2*ρ^2+4*ρ-1/2

/-- The square-root-free polynomial field in a single radial variable.
The last argument is a freely chosen smooth control, not extra geometric data. -/
def field (ρ : ℝ) (s : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![radiusRate (s 0) (s 1),
    velocityRate (s 0) (s 1) (s 2) (s 3) (s 4) ρ,
    amplitudeRate (s 1) (s 2) (s 4) ρ,
    piRate (s 1) (s 3) (s 4) ρ,
    torsionRate (s 1) (s 4) ρ]

/-- The interior Kasner state satisfies the same ODE exactly; the
radius merely contracts exponentially in the rescaled coordinate. -/
theorem kasner_field (r : ℝ) :
    field (1/2) ![r,-1,3,4/3,-1] = ![-r,0,0,0,0] := by
  funext i
  fin_cases i <;> norm_num [field,radiusRate,velocityRate,amplitudeRate,piRate,torsionRate]

/-- Radial eigen-component of the second form is (A₀+A₂ θ²). -/
def radial₀ (v P T ρ : ℝ) : ℝ :=
  v*((T^2-ρ^2-1/4)*P+1/4-ρ^2)

def radial₂ (v T ρ : ℝ) : ℝ := v*(-T^2+ρ^2-1/4)

/-- Angular second form `(E₀+E₂ θ²) γ - S₂ dθ ⊗ dθ` in a
unit-sphere frame; the mixed covector is `-v T θ dθ`. -/
def angular₀ (v P ρ : ℝ) : ℝ := v*(P-1+2*ρ)/2

def angular₂ (v ρ : ℝ) : ℝ := v*(1-2*ρ)/2

def angularRank (v ρ : ℝ) : ℝ := 2*v*ρ

/-- The scalar Hamiltonian difference is angularly constant. The
norm of (dθ) on the unit sphere has square (1-θ²); the two-dimensional
angular tensor contributes (2h²-2h S₂ (1-θ²)+S₂² (1-θ²)^2). -/
theorem hamiltonian_algebra (v P T ρ θ : ℝ) :
    let k := radial₀ v P T ρ + radial₂ v T ρ * θ^2
    let h := angular₀ v P ρ + angular₂ v ρ * θ^2
    let S := angularRank v ρ
    k^2 + 2*(v*T*θ)^2*(1-θ^2) + 2*h^2 - 2*h*S*(1-θ^2) +
      S^2*(1-θ^2)^2 - (k+2*h-S*(1-θ^2))^2 =
        -2*v^2*P*(P*(T^2-ρ^2)-T^2) := by
  dsimp [radial₀,radial₂,angular₀,angular₂,angularRank]
  ring

/-- The same expression is precisely the warped metric scalar numerator,
including at a zero of the radial velocity. -/
theorem scalar_numerator (r p v P T ρ : ℝ) :
    2*(1-p^2-2*velocityRate r p v P T ρ) =
      r^2*(-2*v^2*P*(P*(T^2-ρ^2)-T^2)) := by
  unfold velocityRate
  ring

/-- The degree-zero radial momentum equation, in rescaled radial time. -/
theorem momentum_radial₀ (p v P T ρ : ℝ) :
    -(amplitudeRate p v T ρ * (P-1) + v*piRate p P T ρ) +
      p*(2*radial₀ v P T ρ-v*(P-1))-v*T = 0 := by
  unfold amplitudeRate piRate radial₀
  ring

/-- The degree-two radial momentum equation. -/
theorem momentum_radial₂ (p v T ρ : ℝ) :
    -amplitudeRate p v T ρ + p*(2*radial₂ v T ρ-v)+3*v*T = 0 := by
  unfold amplitudeRate radial₂
  ring

/-- The angular momentum equation. -/
theorem momentum_angular (p v T ρ : ℝ) :
    -(amplitudeRate p v T ρ*T+v*torsionRate p T ρ)-3*p*v*T+
      v*(2*T^2-2*ρ^2+4*ρ-1/2)=0 := by
  unfold amplitudeRate torsionRate
  ring

/-! The finite entrance bounce is checked with the existing exact
rational interval arithmetic. Every product or reciprocal is then rounded
outward to a decimal grid; this avoids unbounded rational denominators. -/

namespace BounceInterval

open TruthMines.IntervalBnB


open TruthMines.VacuumTrappedSurfaces (edivLo edivHi edivLo_le_div div_le_edivHi)

/-- Fixed-grid endpoints. The integer program is deliberately separate
from real interval semantics, so the kernel need not normalize growing
rational denominators during the finite enclosure check. -/
structure Ivl where
  l : ℤ
  h : ℤ
  deriving DecidableEq

def mesh : ℤ := 1000000000
def D : ℚ := 1000000000
def Ivl.lo (I : Ivl) : ℚ := (I.l:ℚ)/D
def Ivl.hi (I : Ivl) : ℚ := (I.h:ℚ)/D
def Ivl.realInterval (I : Ivl) : Interval := ⟨I.lo,I.hi⟩
abbrev Ivl.Contains (I : Ivl) (x : ℝ) : Prop := I.realInterval.Contains x

theorem mesh_pos : (0:ℤ)<mesh := by decide
theorem D_pos : (0:ℚ)<D := by norm_num [D]
theorem DR_pos : (0:ℝ)<(D:ℝ) := by exact_mod_cast D_pos
theorem cast_mesh : (mesh:ℝ)=(D:ℝ) := by norm_num [mesh,D]

theorem lo_real (I : Ivl) : (I.lo:ℝ)=(I.l:ℝ)/(mesh:ℝ) := by
  unfold Ivl.lo
  push_cast
  rw [cast_mesh]
theorem hi_real (I : Ivl) : (I.hi:ℝ)=(I.h:ℝ)/(mesh:ℝ) := by
  unfold Ivl.hi
  push_cast
  rw [cast_mesh]

def point (x : ℚ) : Ivl := ⟨⌊x*D⌋,⌈x*D⌉⟩
def add (I J : Ivl) : Ivl := ⟨I.l+J.l,I.h+J.h⟩
def sub (I J : Ivl) : Ivl := ⟨I.l-J.h,I.h-J.l⟩
def mulLo (I J : Ivl) : ℤ :=
  min (min (I.l*J.l) (I.l*J.h)) (min (I.h*J.l) (I.h*J.h))
def mulHi (I J : Ivl) : ℤ :=
  max (max (I.l*J.l) (I.l*J.h)) (max (I.h*J.l) (I.h*J.h))
def mul (I J : Ivl) : Ivl :=
  ⟨edivLo (mulLo I J) mesh,edivHi (mulHi I J) mesh⟩
def inv (I : Ivl) : Ivl :=
  ⟨edivLo (mesh*mesh) I.h,edivHi (mesh*mesh) I.l⟩
def div (I J : Ivl) : Ivl := mul I (inv J)
def sqRoot (I : Ivl) : Ivl :=
  ⟨(Nat.sqrt (Int.toNat (I.l*mesh)):ℤ),((Nat.sqrt (Int.toNat (I.h*mesh))+1:ℕ):ℤ)⟩

theorem point_contains (x : ℚ) : (point x).Contains (x : ℝ) := by
  have hl : (⌊x*D⌋:ℚ)/D≤x := (div_le_iff₀ D_pos).2 (Int.floor_le _)
  have hu : x≤(⌈x*D⌉:ℚ)/D := (le_div_iff₀ D_pos).2 (Int.le_ceil _)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem point_nat_contains (n : ℕ) : (point (n:ℚ)).Contains (n:ℝ) := by
  simpa only [Rat.cast_natCast] using point_contains (n:ℚ)

theorem point_one_contains : (point 1).Contains (1:ℝ) := by
  simpa using point_nat_contains 1

theorem point_three_half_contains : (point (3/2)).Contains (3/2:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using point_contains (3/2)

theorem point_half_contains : (point (1/2)).Contains (1/2:ℝ) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using point_contains (1/2)

theorem add_contains {I J : Ivl} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (add I J).Contains (x+y) := by
  have h := Interval.contains_add hx hy
  change ((I.lo+J.lo:ℚ):ℝ)≤x+y ∧ x+y≤((I.hi+J.hi:ℚ):ℝ) at h
  change ((add I J).lo:ℝ)≤x+y ∧ x+y≤((add I J).hi:ℝ)
  simp only [Ivl.lo,Ivl.hi,add] at h ⊢
  push_cast at h ⊢
  constructor
  · convert h.1 using 1
    ring
  · convert h.2 using 1
    ring

theorem sub_contains {I J : Ivl} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (sub I J).Contains (x-y) := by
  have h := Interval.contains_sub hx hy
  change ((I.lo-J.hi:ℚ):ℝ)≤x-y ∧ x-y≤((I.hi-J.lo:ℚ):ℝ) at h
  change ((sub I J).lo:ℝ)≤x-y ∧ x-y≤((sub I J).hi:ℝ)
  simp only [Ivl.lo,Ivl.hi,sub] at h ⊢
  push_cast at h ⊢
  constructor
  · convert h.1 using 1
    ring
  · convert h.2 using 1
    ring

theorem mul_contains {I J : Ivl} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (mul I J).Contains (x*y) := by
  have h := Interval.contains_mul hx hy
  have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
  have hl : ((edivLo (mulLo I J) mesh):ℝ)/(mesh:ℝ)≤
      ((mulLo I J):ℝ)/((mesh:ℝ)^2) := by
    convert div_le_div_of_nonneg_right (edivLo_le_div _ _ mesh_pos) hm.le using 1
    ring
  have hu : ((mulHi I J):ℝ)/((mesh:ℝ)^2)≤
      ((edivHi (mulHi I J) mesh):ℝ)/(mesh:ℝ) := by
    convert div_le_div_of_nonneg_right (div_le_edivHi _ _ mesh_pos) hm.le using 1
    ring
  change ((mul I J).lo:ℝ)≤x*y ∧ x*y≤((mul I J).hi:ℝ)
  rw [lo_real,hi_real]
  change ((edivLo (mulLo I J) mesh):ℝ)/(mesh:ℝ)≤x*y ∧
    x*y≤((edivHi (mulHi I J) mesh):ℝ)/(mesh:ℝ)
  constructor
  · apply le_trans hl
    have h' := h.1
    change ((min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)):ℚ):ℝ)≤x*y at h'
    push_cast at h'
    simp only [lo_real,hi_real] at h'
    have hdiv (u v : ℝ) : u/(mesh:ℝ)*(v/(mesh:ℝ))=u*v/(mesh:ℝ)^2 := by ring
    simp_rw [hdiv] at h'
    unfold mulLo
    push_cast
    simp only [min_div_div_right (show 0≤(mesh:ℝ)^2 by positivity)] at h'
    exact h'
  · apply le_trans _ hu
    have h' := h.2
    change x*y≤((max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi)):ℚ):ℝ) at h'
    push_cast at h'
    simp only [lo_real,hi_real] at h'
    have hdiv (u v : ℝ) : u/(mesh:ℝ)*(v/(mesh:ℝ))=u*v/(mesh:ℝ)^2 := by ring
    simp_rw [hdiv] at h'
    unfold mulHi
    push_cast
    simp only [max_div_div_right (show 0≤(mesh:ℝ)^2 by positivity)] at h'
    exact h'

theorem inv_contains {I : Ivl} {x : ℝ} (hp : 0<I.lo) (hx : I.Contains x) :
    (inv I).Contains x⁻¹ := by
  have hI : 0<(I.lo:ℝ) := by exact_mod_cast hp
  have hIh : 0<(I.hi:ℝ) := hI.trans_le (hx.1.trans hx.2)
  have hml : 0<I.l := by
    rw [lo_real] at hI
    have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
    exact_mod_cast ((div_pos_iff_of_pos_right hm).mp hI)
  have hmh : 0<I.h := by
    rw [hi_real] at hIh
    have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
    exact_mod_cast ((div_pos_iff_of_pos_right hm).mp hIh)
  have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
  have h := Interval.contains_inv hx
    (show I.realInterval.inv?=some ⟨I.hi⁻¹,I.lo⁻¹⟩ by simp [Interval.inv?,Ivl.realInterval,hp])
  have hl := div_le_div_of_nonneg_right (edivLo_le_div (mesh*mesh) I.h hmh) hm.le
  have hu := div_le_div_of_nonneg_right (div_le_edivHi (mesh*mesh) I.l hml) hm.le
  push_cast at hl hu
  have he : ∀ v:ℝ,v≠0 → (((mesh:ℝ)*(mesh:ℝ))/v)/(mesh:ℝ)= (v/(mesh:ℝ))⁻¹ := by
    intro v hv
    field_simp [hm.ne',hv]
  change ((inv I).lo:ℝ)≤x⁻¹ ∧ x⁻¹≤((inv I).hi:ℝ)
  rw [lo_real,hi_real]
  change ((edivLo (mesh*mesh) I.h):ℝ)/(mesh:ℝ)≤x⁻¹ ∧
    x⁻¹≤((edivHi (mesh*mesh) I.l):ℝ)/(mesh:ℝ)
  rw [he _ (by exact_mod_cast hmh.ne')] at hl
  rw [he _ (by exact_mod_cast hml.ne')] at hu
  have h₁ := h.1
  have h₂ := h.2
  change ((I.hi⁻¹:ℚ):ℝ)≤x⁻¹ at h₁
  change x⁻¹≤((I.lo⁻¹:ℚ):ℝ) at h₂
  push_cast at h₁ h₂
  rw [hi_real] at h₁
  rw [lo_real] at h₂
  exact ⟨hl.trans h₁,h₂.trans hu⟩

theorem div_contains {I J : Ivl} {x y : ℝ} (hp : 0<J.lo)
    (hx : I.Contains x) (hy : J.Contains y) : (div I J).Contains (x/y) := by
  simpa only [div,div_eq_mul_inv] using mul_contains hx (inv_contains hp hy)

theorem root_contains {I : Ivl} {x : ℝ} (hlo : 0≤I.lo) (hx : I.Contains x) :
    (sqRoot I).Contains (Real.sqrt x) := by
  have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
  have hI : 0≤(I.lo:ℝ) := by exact_mod_cast hlo
  have hx0 : 0≤x := hI.trans hx.1
  have hIh : 0≤(I.hi:ℝ) := hx0.trans hx.2
  have hl0 : 0≤I.l := by
    rw [lo_real] at hI
    rw [le_div_iff₀ hm,zero_mul] at hI
    exact_mod_cast hI
  have hu0 : 0≤I.h := by
    rw [hi_real] at hIh
    rw [le_div_iff₀ hm,zero_mul] at hIh
    exact_mod_cast hIh
  let l := Int.toNat (I.l*mesh)
  let u := Int.toNat (I.h*mesh)
  have hlr : (l:ℝ)=(I.l:ℝ)*(mesh:ℝ) := by
    dsimp [l]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (mul_nonneg hl0 mesh_pos.le)]
    push_cast; rfl
  have hur : (u:ℝ)=(I.h:ℝ)*(mesh:ℝ) := by
    dsimp [u]
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (mul_nonneg hu0 mesh_pos.le)]
    push_cast; rfl
  have hls : (Nat.sqrt l:ℝ)^2≤(l:ℝ) := by exact_mod_cast Nat.sqrt_le' l
  have hus : (u:ℝ)<((Nat.sqrt u:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' u
  have hx₁ : (I.lo:ℝ)≤x := hx.1
  have hx₂ : x≤(I.hi:ℝ) := hx.2
  rw [lo_real] at hx₁
  rw [hi_real] at hx₂
  have hxx := Real.sq_sqrt hx0
  have h1 : (Nat.sqrt l:ℝ)^2≤(Real.sqrt x*(mesh:ℝ))^2 := by
    rw [mul_pow,hxx]
    rw [hlr] at hls
    have hq := (div_le_iff₀ hm).1 hx₁
    nlinarith [mul_le_mul_of_nonneg_right hq hm.le]
  have h2 : (Real.sqrt x*(mesh:ℝ))^2≤((Nat.sqrt u:ℝ)+1)^2 := by
    rw [mul_pow,hxx]
    rw [hur] at hus
    have hq := (le_div_iff₀ hm).1 hx₂
    nlinarith [mul_le_mul_of_nonneg_right hq hm.le]
  change ((sqRoot I).lo:ℝ)≤Real.sqrt x ∧ Real.sqrt x≤((sqRoot I).hi:ℝ)
  rw [lo_real,hi_real]
  change (((Nat.sqrt l:ℕ):ℤ):ℝ)/(mesh:ℝ)≤Real.sqrt x ∧
    Real.sqrt x≤((((Nat.sqrt u+1:ℕ):ℤ):ℝ))/(mesh:ℝ)
  have hlcast : (((Nat.sqrt l:ℕ):ℤ):ℝ)=(Nat.sqrt l:ℝ) := by norm_cast
  have hucast : ((((Nat.sqrt u+1:ℕ):ℤ):ℝ))=(Nat.sqrt u:ℝ)+1 := by push_cast; rfl
  rw [hlcast,hucast]
  exact ⟨(div_le_iff₀ hm).2 ((sq_le_sq₀ (by positivity) (by positivity)).1 h1),
    (le_div_iff₀ hm).2 ((sq_le_sq₀ (by positivity) (by positivity)).1 h2)⟩

end BounceInterval

namespace BounceInterval

structure Box3 where
  x : Ivl
  P : Ivl
  z : Ivl
  deriving DecidableEq

def gridInterval (lo hi : ℤ) : Ivl := ⟨lo,hi⟩

def gridBox (xl xh Pl Ph zl zh : ℤ) : Box3 :=
  ⟨gridInterval xl xh,gridInterval Pl Ph,gridInterval zl zh⟩

def init : Box3 := gridBox 1000000000 1000000000 1333333333 1333333334 1000000000 1000000000

/-- Bounds on the three absolute rates in units of 1/100. -/
structure Rates where
  x : ℤ
  P : ℤ
  z : ℤ
  deriving DecidableEq

def stepWidth (n : ℕ) : ℚ := (n:ℚ)/2000

def widen (I : Ivl) (n : ℕ) (M : ℤ) : Ivl :=
  ⟨I.l-5000*(n:ℤ)*M,I.h+5000*(n:ℤ)*M⟩

def enlarged (B : Box3) (n : ℕ) (M : Rates) : Box3 :=
  ⟨widen B.x n M.x,widen B.P n M.P,widen B.z n M.z⟩

def velocityBox (j n : ℕ) : Ivl :=
  gridInterval (max (-1000000000) (-1000000000+4000000*((j:ℤ)-1)))
    (min 1000000000 (-1000000000+4000000*((j:ℤ)+(n:ℤ))))

def accelerationBox (j n : ℕ) : Ivl :=
  if j=0 ∨ 500<j+n then gridInterval 0 8000000000 else point 8

local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul
local infixl:70 " ⊡ " => div
local notation "q" => point

/-- In the prescribed radial-velocity portion, `p_dot` is known and the
feedback eliminates the radicand from the Hamiltonian equation. -/
def stepK (p pd : Ivl) : Ivl := q 2 ⊠ pd ⊞ p ⊠ p ⊟ q 1
def stepD (K z : Ivl) : Ivl := K ⊡ (q 576 ⊠ z)
def stepRad (X2 P d : Ivl) : Ivl := X2 ⊠ (q 1 ⊟ q 1 ⊡ P) ⊟ d
def stepFx (p x X2 P d R : Ivl) : Ivl :=
  p ⊠ x ⊠ (q 2 ⊠ X2 ⊡ P ⊞ q 2 ⊠ d ⊟ q (3/2)) ⊞ q 3 ⊠ X2
    ⊟ q 2 ⊠ X2 ⊡ P ⊟ q 2 ⊠ d ⊟ q 4 ⊠ R ⊞ q (1/2)
def stepFP (p x X2 P d : Ivl) : Ivl :=
  q 2 ⊠ p ⊠ X2 ⊞ q 4 ⊠ p ⊠ d ⊠ P ⊞ x ⊠ (q 3 ⊠ P ⊟ q 2)
def stepFz (p x P z K : Ivl) : Ivl :=
  q 4 ⊠ p ⊠ K ⊡ q 576 ⊟ p ⊠ z ⊟ q 4 ⊠ x ⊠ z ⊡ P

def enclosure (j n : ℕ) (B : Box3) (M : Rates) : Ivl × Box3 :=
  let U := enlarged B n M
  let p := velocityBox j n
  let pd := accelerationBox j n
  let x := U.x
  let P := U.P
  let z := U.z
  let K := stepK p pd
  let d := stepD K z
  let X2 := x ⊠ x
  let rad := stepRad X2 P d
  let R := sqRoot rad
  (rad,⟨stepFx p x X2 P d R,stepFP p x X2 P d,stepFz p x P z K⟩)

def boxWithin (I : Ivl) (l h : ℤ) : Bool := decide (l≤I.l ∧ I.h≤h)

def strictBound (I : Ivl) (M : ℤ) : Bool :=
  decide (-10000000*M<I.l ∧ I.h<10000000*M)

def validStep (j n : ℕ) (B : Box3) (M : Rates) : Bool :=
  let U := enlarged B n M
  let (rad,F) := enclosure j n B M
  decide (0<M.x ∧ 0<M.P ∧ 0<M.z) &&
  boxWithin U.x 800000000 1200000000 &&
  boxWithin U.P 1300000000 2100000000 &&
  boxWithin U.z 450000000 1100000000 &&
  decide ((210000000:ℤ)≤rad.l) &&
  strictBound F.x M.x && strictBound F.P M.P && strictBound F.z M.z

def advance (j n : ℕ) (B : Box3) (M : Rates) : Box3 :=
  let F := (enclosure j n B M).2
  ⟨B.x ⊞ q (stepWidth n) ⊠ F.x,B.P ⊞ q (stepWidth n) ⊠ F.P,B.z ⊞ q (stepWidth n) ⊠ F.z⟩

/-- Each constructor checks one whole time slab; no recursive numeric
evaluation of a previous slab is needed by the kernel. -/
inductive CheckedChain : ℕ → Box3 → ℕ → Box3 → Prop
  | done (j : ℕ) (B : Box3) : CheckedChain j B j B
  | next {j n k : ℕ} {B B' C : Box3} (M : Rates) :
      0<n → validStep j n B M=true → advance j n B M=B' →
      CheckedChain (j+n) B' k C → CheckedChain j B k C


end BounceInterval

namespace BounceInterval

open TruthMines.IntervalBnB
local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul
local infixl:70 " ⊡ " => div

/-- The real three-state feedback field, evaluated before discretization. -/
def feedbackRad (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  let d := K/(576*z)
  x*x*(1-1/P)-d

def feedbackX (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  let d := K/(576*z)
  let R := Real.sqrt (feedbackRad p pd x P z)
  p*x*(2*(x*x)/P+2*d-3/2)+3*(x*x)-2*(x*x)/P-2*d-4*R+1/2

def feedbackP (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  let d := K/(576*z)
  2*p*(x*x)+4*p*d*P+x*(3*P-2)

def feedbackZ (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  4*p*K/576-p*z-4*x*z/P

theorem validStep_bounds {j n : ℕ} {B : Box3} {M : Rates}
    (h : validStep j n B M=true) :
    let U := enlarged B n M
    let R := (enclosure j n B M).1
    let F := (enclosure j n B M).2
    (4/5:ℚ)≤U.x.lo ∧ U.x.hi≤6/5 ∧
    (13/10:ℚ)≤U.P.lo ∧ U.P.hi≤21/10 ∧
    (9/20:ℚ)≤U.z.lo ∧ U.z.hi≤11/10 ∧
    (21/100:ℚ)≤R.lo ∧
    -(M.x:ℚ)/100<F.x.lo ∧ F.x.hi<(M.x:ℚ)/100 ∧
    -(M.P:ℚ)/100<F.P.lo ∧ F.P.hi<(M.P:ℚ)/100 ∧
    -(M.z:ℚ)/100<F.z.lo ∧ F.z.hi<(M.z:ℚ)/100 ∧
    0<M.x ∧ 0<M.P ∧ 0<M.z := by
  have low (I : Ivl) (z : ℤ) (hz : z≤I.l) : (z:ℚ)/D≤I.lo :=
    div_le_div_of_nonneg_right (by exact_mod_cast hz) D_pos.le
  have high (I : Ivl) (z : ℤ) (hz : I.h≤z) : I.hi≤(z:ℚ)/D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hz) D_pos.le
  have low' (I : Ivl) (z : ℤ) (hz : z<I.l) : (z:ℚ)/D<I.lo :=
    div_lt_div_of_pos_right (by exact_mod_cast hz) D_pos
  have high' (I : Ivl) (z : ℤ) (hz : I.h<z) : I.hi<(z:ℚ)/D :=
    div_lt_div_of_pos_right (by exact_mod_cast hz) D_pos
  simp only [validStep,boxWithin,strictBound,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨hm1,hm2,hm3,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  dsimp only
  exact ⟨by convert low _ _ h1 using 1; norm_num [D],
    by convert high _ _ h2 using 1; norm_num [D],
    by convert low _ _ h3 using 1; norm_num [D],
    by convert high _ _ h4 using 1; norm_num [D],
    by convert low _ _ h5 using 1; norm_num [D],
    by convert high _ _ h6 using 1; norm_num [D],
    by convert low _ _ h7 using 1; norm_num [D],
    by convert low' _ _ h8 using 1; norm_num [D]; ring,
    by convert high' _ _ h9 using 1; norm_num [D]; ring,
    by convert low' _ _ h10 using 1; norm_num [D]; ring,
    by convert high' _ _ h11 using 1; norm_num [D]; ring,
    by convert low' _ _ h12 using 1; norm_num [D]; ring,
    by convert high' _ _ h13 using 1; norm_num [D]; ring,
    hm1,hm2,hm3⟩

/-- All four real quantities lie in their rational enclosure. This is a
compositional proof, not an assumption on the trajectory. -/
theorem enclosure_contains {j n : ℕ} {B : Box3} {M : Rates} (h : validStep j n B M=true)
    {p pd x P z : ℝ} (hp : (velocityBox j n).Contains p) (hpd : (accelerationBox j n).Contains pd)
    (hx : (enlarged B n M).x.Contains x) (hP : (enlarged B n M).P.Contains P)
    (hz : (enlarged B n M).z.Contains z) :
    (enclosure j n B M).1.Contains (feedbackRad p pd x P z) ∧
      (enclosure j n B M).2.x.Contains (feedbackX p pd x P z) ∧
      (enclosure j n B M).2.P.Contains (feedbackP p pd x P z) ∧
      (enclosure j n B M).2.z.Contains (feedbackZ p pd x P z) := by
  let I := velocityBox j n
  let J := accelerationBox j n
  let U := enlarged B n M
  let KI := point 2 ⊠ J ⊞ I ⊠ I ⊟ point 1
  let ZI := point 576 ⊠ U.z
  let dI := KI ⊡ ZI
  let RI := U.x ⊠ U.x ⊠ (point 1 ⊟ point 1 ⊡ U.P) ⊟ dI
  obtain ⟨hxl,hxh,hPl,hPh,hzl,hzh,hrad,hfxl,hfxh,hfPl,hfPh,hfzl,hfzh,_,_,_⟩ := validStep_bounds h
  have hpP : 0<U.P.lo := by linarith
  have hpZ : 0<U.z.lo := by linarith
  have hK : KI.Contains (2*pd+p*p-1) := by
    simpa [KI,I,J,Rat.cast_ofNat] using
      sub_contains (add_contains (mul_contains (point_nat_contains 2) hpd) (mul_contains hp hp))
        point_one_contains
  have hZI : 0<ZI.lo := by
    have hzorder : U.z.l≤U.z.h := by
      have ho : U.z.lo≤U.z.hi := by exact_mod_cast hz.1.trans hz.2
      unfold Ivl.lo Ivl.hi at ho
      exact_mod_cast ((div_le_div_iff_of_pos_right D_pos).mp ho)
    have hzl : 0<U.z.l := by
      unfold Ivl.lo at hpZ
      exact_mod_cast ((div_pos_iff_of_pos_right D_pos).mp hpZ)
    have hpt : point 576 = ⟨576000000000,576000000000⟩ := by decide +kernel
    have he : ZI.lo=(576:ℚ)*U.z.lo := by
      unfold ZI mul Ivl.lo
      rw [hpt]
      change ((TruthMines.VacuumTrappedSurfaces.edivLo (mulLo ⟨576000000000,576000000000⟩ U.z) mesh:ℤ):ℚ)/D =
        576*((U.z.l:ℚ)/D)
      have hm : mulLo ⟨576000000000,576000000000⟩ U.z = (576*U.z.l)*mesh := by
        unfold mulLo
        simp only [min_eq_left (mul_le_mul_of_nonneg_left hzorder (by decide : (0:ℤ)≤576000000000)),min_self]
        unfold mesh
        ring
      rw [hm,TruthMines.VacuumTrappedSurfaces.edivLo,Int.mul_ediv_cancel _ mesh_pos.ne']
      push_cast
      ring
    rw [he]
    positivity
  have hden : ZI.Contains (576*z) := by
    simpa [ZI,U,Rat.cast_ofNat] using mul_contains (point_nat_contains 576) hz
  have hd : dI.Contains ((2*pd+p*p-1)/(576*z)) := div_contains hZI hK hden
  have hR : RI.Contains (feedbackRad p pd x P z) := by
    unfold feedbackRad
    exact sub_contains (mul_contains (mul_contains hx hx)
      (sub_contains point_one_contains (div_contains hpP point_one_contains hP))) hd
  have hrad' : (21/100:ℚ)≤RI.lo := hrad
  have hsqrt : (sqRoot RI).Contains (Real.sqrt (feedbackRad p pd x P z)) :=
    root_contains (by linarith [hrad']) hR
  have hx2 := mul_contains hx hx
  refine ⟨hR,?_,?_,?_⟩
  · unfold feedbackX
    exact add_contains (sub_contains (sub_contains (sub_contains
      (add_contains (mul_contains (mul_contains hp hx)
        (sub_contains (add_contains (div_contains hpP (mul_contains (point_nat_contains 2) hx2) hP)
          (mul_contains (point_nat_contains 2) hd)) point_three_half_contains))
        (mul_contains (point_nat_contains 3) hx2))
      (div_contains hpP (mul_contains (point_nat_contains 2) hx2) hP))
      (mul_contains (point_nat_contains 2) hd)) (mul_contains (point_nat_contains 4) hsqrt)) point_half_contains
  · unfold feedbackP
    exact add_contains (add_contains (mul_contains (mul_contains (point_nat_contains 2) hp) hx2)
      (mul_contains (mul_contains (mul_contains (point_nat_contains 4) hp) hd) hP))
      (mul_contains hx (sub_contains (mul_contains (point_nat_contains 3) hP) (point_nat_contains 2)))
  · unfold feedbackZ
    exact sub_contains (sub_contains
      (div_contains (by norm_num [point,Ivl.lo,D])
        (mul_contains (mul_contains (point_nat_contains 4) hp) hK) (point_nat_contains 576))
      (mul_contains hp hz))
      (div_contains hpP (mul_contains (mul_contains (point_nat_contains 4) hx) hz) hP)

end BounceInterval


namespace BounceInterval

def checkpoint1 : Box3 := gridBox 999943720 1000057926 1333258860 1333337686 998940128 999002346
def rates1 : Rates := ⟨13,16,213⟩
def checkpoint2 : Box3 := gridBox 999923293 1000112212 1332646749 1333074030 990211035 990733512
def rates2 : Rates := ⟨3,17,220⟩
def checkpoint3 : Box3 := gridBox 999910064 1000174275 1332302262 1333076962 981433604 982420147
def rates3 : Rates := ⟨3,10,221⟩
def checkpoint4 : Box3 := gridBox 999900309 1000247643 1332226034 1333352017 972610846 974068689
def rates4 : Rates := ⟨3,8,222⟩
def checkpoint5 : Box3 := gridBox 999884909 1000340984 1332415784 1333907764 963743789 965687419
def rates5 : Rates := ⟨4,15,223⟩
def checkpoint6 : Box3 := gridBox 999865157 1000452427 1332875338 1334746858 954837408 957280654
def rates6 : Rates := ⟨4,22,224⟩
def checkpoint7 : Box3 := gridBox 999837231 1000584963 1333606386 1335874193 945895377 948853869
def rates7 : Rates := ⟨5,30,225⟩
def checkpoint8 : Box3 := gridBox 999802855 1000735885 1334613346 1337292132 936922894 940410938
def rates8 : Rates := ⟨5,37,226⟩
def checkpoint9 : Box3 := gridBox 999758773 1000907209 1335898625 1339005162 927924476 931956250
def rates9 : Rates := ⟨6,44,226⟩
def checkpoint10 : Box3 := gridBox 999705080 1001097449 1337465779 1341016815 918903927 923494792
def rates10 : Rates := ⟨6,52,227⟩
def checkpoint11 : Box3 := gridBox 999639007 1001307744 1339317894 1343331211 909865962 915030486
def rates11 : Rates := ⟨7,59,227⟩
def checkpoint12 : Box3 := gridBox 999560443 1001536425 1341458661 1345952060 900814263 906568143
def rates12 : Rates := ⟨7,67,228⟩
def checkpoint13 : Box3 := gridBox 999465783 1001785081 1343890887 1348884080 891753070 898111835
def rates13 : Rates := ⟨8,75,228⟩
def checkpoint14 : Box3 := gridBox 999355395 1002051195 1346618896 1352130663 882686819 889665304
def rates14 : Rates := ⟨8,83,228⟩
def checkpoint15 : Box3 := gridBox 999227563 1002334126 1349646392 1355695963 873619460 881232590
def rates15 : Rates := ⟨8,91,228⟩
def checkpoint16 : Box3 := gridBox 999078435 1002635159 1352976490 1359584862 864554441 872818038
def rates16 : Rates := ⟨9,99,228⟩
def checkpoint17 : Box3 := gridBox 998908088 1002951531 1356613731 1363801004 855495950 864425099
def rates17 : Rates := ⟨9,107,228⟩
def checkpoint18 : Box3 := gridBox 998712540 1003284304 1360561449 1368349361 846447282 856057892
def rates18 : Rates := ⟨10,115,228⟩
def checkpoint19 : Box3 := gridBox 998491121 1003631116 1364823859 1373234210 837412686 847719403
def rates19 : Rates := ⟨10,124,227⟩
def checkpoint20 : Box3 := gridBox 998242258 1003990312 1369405578 1378459552 828395452 839413390
def rates20 : Rates := ⟨10,132,227⟩
def checkpoint21 : Box3 := gridBox 997961250 1004363161 1374309793 1384030954 819398863 831143359
def rates21 : Rates := ⟨11,141,226⟩
def checkpoint22 : Box3 := gridBox 997648245 1004746886 1379541871 1389951967 810426410 822912468
def rates22 : Rates := ⟨11,149,226⟩
def checkpoint23 : Box3 := gridBox 997300373 1005140775 1385105758 1396227694 801481581 814723604
def rates23 : Rates := ⟨11,158,225⟩
def checkpoint24 : Box3 := gridBox 996915201 1005543428 1391005949 1402862821 792567531 806579785
def rates24 : Rates := ⟨11,167,224⟩
def checkpoint25 : Box3 := gridBox 996488313 1005955252 1397246509 1409862577 783686942 798484259
def rates25 : Rates := ⟨12,176,223⟩
def checkpoint26 : Box3 := gridBox 996016507 1006375300 1403831617 1417232218 774842001 790440535
def rates26 : Rates := ⟨13,186,223⟩
def checkpoint27 : Box3 := gridBox 995497614 1006801412 1410766509 1424976054 766036322 782450530
def rates27 : Rates := ⟨14,195,222⟩
def checkpoint28 : Box3 := gridBox 994926494 1007234243 1418055077 1433099846 757272045 774517333
def rates28 : Rates := ⟨16,205,221⟩
def checkpoint29 : Box3 := gridBox 994302607 1007669692 1425703165 1441607517 748552906 766642313
def rates29 : Rates := ⟨17,214,219⟩
def checkpoint30 : Box3 := gridBox 993622522 1008106398 1433715277 1450504421 739880750 758828412
def rates30 : Rates := ⟨18,224,218⟩
def checkpoint31 : Box3 := gridBox 992881424 1008544200 1442096058 1459795849 731257706 751078070
def rates31 : Rates := ⟨20,234,217⟩
def checkpoint32 : Box3 := gridBox 992077228 1008979301 1450851035 1469486298 722686482 743392970
def rates32 : Rates := ⟨21,244,216⟩
def checkpoint33 : Box3 := gridBox 991194521 1009411349 1459985012 1479591260 714165234 735774854
def rates33 : Rates := ⟨23,254,214⟩
def checkpoint34 : Box3 := gridBox 990226420 1009848389 1469493260 1490119299 705694666 728229983
def rates34 : Rates := ⟨25,265,213⟩
def checkpoint35 : Box3 := gridBox 989166097 1010294521 1479376165 1501077375 697276375 720761706
def rates35 : Rates := ⟨28,275,212⟩
def checkpoint36 : Box3 := gridBox 988009188 1010748341 1489636703 1512472749 688912430 713371432
def rates36 : Rates := ⟨30,286,210⟩
def checkpoint37 : Box3 := gridBox 986747819 1011211759 1500277315 1524313325 680603464 706061701
def rates37 : Rates := ⟨33,297,209⟩
def checkpoint38 : Box3 := gridBox 985375223 1011685460 1511300176 1536607261 672350539 698834430
def rates38 : Rates := ⟨36,309,208⟩
def checkpoint39 : Box3 := gridBox 983887106 1012167531 1522708720 1549361376 664155780 691690371
def rates39 : Rates := ⟨38,320,206⟩
def checkpoint40 : Box3 := gridBox 982272452 1012662590 1534503680 1562585371 656018973 684632195
def rates40 : Rates := ⟨42,332,205⟩
def checkpoint41 : Box3 := gridBox 980525897 1013169529 1546687508 1576287039 647941789 677660653
def rates41 : Rates := ⟨45,344,203⟩
def checkpoint42 : Box3 := gridBox 978639884 1013689295 1559261868 1590474987 639924561 670777532
def rates42 : Rates := ⟨48,356,202⟩
def checkpoint43 : Box3 := gridBox 976604730 1014224817 1572227530 1605158721 631968168 663983912
def rates43 : Rates := ⟨52,368,200⟩
def checkpoint44 : Box3 := gridBox 974411730 1014777964 1585584952 1620347984 624072520 657281560
def rates44 : Rates := ⟨56,381,199⟩
def checkpoint45 : Box3 := gridBox 972052329 1015350344 1599334724 1636052292 616238547 650671137
def rates45 : Rates := ⟨60,394,197⟩
def checkpoint46 : Box3 := gridBox 969515548 1015945891 1613476302 1652282300 608465848 644154333
def rates46 : Rates := ⟨65,407,196⟩
def checkpoint47 : Box3 := gridBox 966793965 1016564927 1628010072 1669047498 600755388 637731426
def rates47 : Rates := ⟨69,420,194⟩
def checkpoint48 : Box3 := gridBox 963875460 1017212378 1642934052 1686359830 593106392 631404075
def rates48 : Rates := ⟨74,434,193⟩
def checkpoint49 : Box3 := gridBox 960749865 1017891168 1658246922 1704230365 585519356 625172640
def rates49 : Rates := ⟨79,448,191⟩
def checkpoint50 : Box3 := gridBox 957404479 1018606715 1673945953 1722671574 577993456 619038504
def rates50 : Rates := ⟨85,462,190⟩
def checkpoint51 : Box3 := gridBox 953829832 1019361187 1690028940 1741695140 570529068 613001804
def rates51 : Rates := ⟨90,477,188⟩
def checkpoint52 : Box3 := gridBox 950012407 1020160776 1706491903 1761314547 563125665 607063344
def rates52 : Rates := ⟨96,492,186⟩
def checkpoint53 : Box3 := gridBox 945938027 1021012359 1723330012 1781544052 555782122 601224308
def rates53 : Rates := ⟨103,507,185⟩
def checkpoint54 : Box3 := gridBox 941594090 1021921256 1740538566 1802397546 548498424 595484757
def rates54 : Rates := ⟨110,522,183⟩
def checkpoint55 : Box3 := gridBox 936967022 1022893830 1758111517 1823890240 541273337 589845672
def rates55 : Rates := ⟨117,538,182⟩
def checkpoint56 : Box3 := gridBox 932042814 1023936941 1776042025 1846038031 534106029 584307542
def rates56 : Rates := ⟨124,555,181⟩
def checkpoint57 : Box3 := gridBox 926805301 1025059693 1794321925 1868858114 526995995 578870455
def rates57 : Rates := ⟨132,572,179⟩
def checkpoint58 : Box3 := gridBox 921239539 1026270127 1812942860 1892367758 519941847 573535152
def rates58 : Rates := ⟨140,589,178⟩
def checkpoint59 : Box3 := gridBox 915328148 1027578850 1831894602 1916586154 512942901 568301634
def rates59 : Rates := ⟨149,606,176⟩
def checkpoint60 : Box3 := gridBox 909054330 1028996091 1851165725 1941533762 505997344 563170725
def rates60 : Rates := ⟨158,625,175⟩
def checkpoint61 : Box3 := gridBox 902401669 1030531918 1870745139 1967230543 499104125 558142544
def rates61 : Rates := ⟨167,643,174⟩
def checkpoint62 : Box3 := gridBox 895350310 1032200067 1890618239 1993700404 492262086 553217121
def rates62 : Rates := ⟨177,663,172⟩
def checkpoint63 : Box3 := gridBox 887882381 1034012630 1910771374 2020966194 485469485 548394950
def rates63 : Rates := ⟨187,682,171⟩
def checkpoint64 : Box3 := gridBox 885087666 1034600804 1918562321 2031259186 483003548 546586090
def rates64 : Rates := ⟨188,688,166⟩
def checkpoint65 : Box3 := gridBox 884036133 1034835171 1920996086 2034691464 482137677 545982600
def rates65 : Rates := ⟨212,688,175⟩
theorem check1 : validStep 0 1 init rates1=true ∧ advance 0 1 init rates1=checkpoint1 := by
  have hU : enlarged init 1 rates1 = gridBox (999935000) (1000065000) (1333253333) (1333413334) (998935000) (1001065000) := by decide +kernel
  have hP : velocityBox 0 1 = gridInterval (-1000000000) (-996000000) := by decide +kernel
  have hPD : accelerationBox 0 1 = gridInterval (0) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-1000000000) (-996000000)) (gridInterval (0) (8000000000)) = gridInterval (-7984000) (16000000000) := by decide +kernel
  have hd : stepD (gridInterval (-7984000) (16000000000)) (gridInterval (998935000) (1001065000)) = gridInterval (-13876) (27807408) := by decide +kernel
  have hX2 : mul (gridInterval (999935000) (1000065000)) (gridInterval (999935000) (1000065000)) = gridInterval (999870004) (1000130005) := by decide +kernel
  have hRAD : stepRad (gridInterval (999870004) (1000130005)) (gridInterval (1333253333) (1333413334)) (gridInterval (-13876) (27807408)) = gridInterval (222115095) (250091382) := by decide +kernel
  have hR : sqRoot (gridInterval (222115095) (250091382)) = gridInterval (471290881) (500091374) := by decide +kernel
  have hFX : stepFx (gridInterval (-1000000000) (-996000000)) (gridInterval (999935000) (1000065000)) (gridInterval (999870004) (1000130005)) (gridInterval (1333253333) (1333413334)) (gridInterval (-13876) (27807408)) (gridInterval (471290881) (500091374)) = gridInterval (-112558802) (115851974) := by decide +kernel
  have hFP : stepFP (gridInterval (-1000000000) (-996000000)) (gridInterval (999935000) (1000065000)) (gridInterval (999870004) (1000130005)) (gridInterval (1333253333) (1333413334)) (gridInterval (-13876) (27807408)) = gridInterval (-148945071) (8702981) := by decide +kernel
  have hFZ : stepFz (gridInterval (-1000000000) (-996000000)) (gridInterval (999935000) (1000065000)) (gridInterval (1333253333) (1333413334)) (gridInterval (998935000) (1001065000)) (gridInterval (-7984000) (16000000000)) = gridInterval (-2119742332) (-1995309973) := by decide +kernel
  have hE : enclosure 0 1 init rates1 = (gridInterval (222115095) (250091382),gridBox (-112558802) (115851974) (-148945071) (8702981) (-2119742332) (-1995309973)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check2 : validStep 1 8 checkpoint1 rates2=true ∧ advance 1 8 checkpoint1 rates2=checkpoint2 := by
  have hU : enlarged checkpoint1 8 rates2 = gridBox (999823720) (1000177926) (1332578860) (1334017686) (990140128) (1007802346) := by decide +kernel
  have hP : velocityBox 1 8 = gridInterval (-1000000000) (-964000000) := by decide +kernel
  have hPD : accelerationBox 1 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-1000000000) (-964000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15929296000) (16000000000) := by decide +kernel
  have hd : stepD (gridInterval (15929296000) (16000000000)) (gridInterval (990140128) (1007802346)) = gridInterval (27440920) (28054400) := by decide +kernel
  have hX2 : mul (gridInterval (999823720) (1000177926)) (gridInterval (999823720) (1000177926)) = gridInterval (999647471) (1000355884) := by decide +kernel
  have hRAD : stepRad (gridInterval (999647471) (1000355884)) (gridInterval (1332578860) (1334017686)) (gridInterval (27440920) (28054400)) = gridInterval (221432985) (223032939) := by decide +kernel
  have hR : sqRoot (gridInterval (221432985) (223032939)) = gridInterval (470566663) (472263633) := by decide +kernel
  have hFX : stepFx (gridInterval (-1000000000) (-964000000)) (gridInterval (999823720) (1000177926)) (gridInterval (999647471) (1000355884)) (gridInterval (1332578860) (1334017686)) (gridInterval (27440920) (28054400)) (gridInterval (470566663) (472263633)) = gridInterval (-5106735) (13571494) := by decide +kernel
  have hFP : stepFP (gridInterval (-1000000000) (-964000000)) (gridInterval (999823720) (1000177926)) (gridInterval (999647471) (1000355884)) (gridInterval (1332578860) (1334017686)) (gridInterval (27440920) (28054400)) = gridInterval (-153027614) (-65914131) := by decide +kernel
  have hFZ : stepFz (gridInterval (-1000000000) (-964000000)) (gridInterval (999823720) (1000177926)) (gridInterval (1332578860) (1334017686)) (gridInterval (990140128) (1007802346)) (gridInterval (15929296000) (16000000000)) = gridInterval (-2182273151) (-2067208631) := by decide +kernel
  have hE : enclosure 1 8 checkpoint1 rates2 = (gridInterval (221432985) (223032939),gridBox (-5106735) (13571494) (-153027614) (-65914131) (-2182273151) (-2067208631)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check3 : validStep 9 8 checkpoint2 rates3=true ∧ advance 9 8 checkpoint2 rates3=checkpoint3 := by
  have hU : enlarged checkpoint2 8 rates3 = gridBox (999803293) (1000232212) (1332246749) (1333474030) (981371035) (999573512) := by decide +kernel
  have hP : velocityBox 9 8 = gridInterval (-968000000) (-932000000) := by decide +kernel
  have hPD : accelerationBox 9 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-968000000) (-932000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15868624000) (15937024000) := by decide +kernel
  have hd : stepD (gridInterval (15868624000) (15937024000)) (gridInterval (981371035) (999573512)) = gridInterval (27561435) (28193664) := by decide +kernel
  have hX2 : mul (gridInterval (999803293) (1000232212)) (gridInterval (999803293) (1000232212)) = gridInterval (999606624) (1000464478) := by decide +kernel
  have hRAD : stepRad (gridInterval (999606624) (1000464478)) (gridInterval (1332246749) (1333474030)) (gridInterval (27561435) (28193664)) = gridInterval (221096529) (222633856) := by decide +kernel
  have hR : sqRoot (gridInterval (221096529) (222633856)) = gridInterval (470209026) (471840923) := by decide +kernel
  have hFX : stepFx (gridInterval (-968000000) (-932000000)) (gridInterval (999803293) (1000232212)) (gridInterval (999606624) (1000464478)) (gridInterval (1332246749) (1333474030)) (gridInterval (27561435) (28193664)) (gridInterval (470209026) (471840923)) = gridInterval (-3307110) (15515572) := by decide +kernel
  have hFP : stepFP (gridInterval (-968000000) (-932000000)) (gridInterval (999803293) (1000232212)) (gridInterval (999606624) (1000464478)) (gridInterval (1332246749) (1333474030)) (gridInterval (27561435) (28193664)) = gridInterval (-86121606) (732807) := by decide +kernel
  have hFZ : stepFz (gridInterval (-968000000) (-932000000)) (gridInterval (999803293) (1000232212)) (gridInterval (1332246749) (1333474030)) (gridInterval (981371035) (999573512)) (gridInterval (15868624000) (15937024000)) = gridInterval (-2194357680) (-2078341492) := by decide +kernel
  have hE : enclosure 9 8 checkpoint2 rates3 = (gridInterval (221096529) (222633856),gridBox (-3307110) (15515572) (-86121606) (732807) (-2194357680) (-2078341492)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check4 : validStep 17 8 checkpoint3 rates4=true ∧ advance 17 8 checkpoint3 rates4=checkpoint4 := by
  have hU : enlarged checkpoint3 8 rates4 = gridBox (999790064) (1000294275) (1331982262) (1333396962) (972553604) (991300147) := by decide +kernel
  have hP : velocityBox 17 8 = gridInterval (-936000000) (-900000000) := by decide +kernel
  have hPD : accelerationBox 17 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-936000000) (-900000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15810000000) (15876096000) := by decide +kernel
  have hd : stepD (gridInterval (15810000000) (15876096000)) (gridInterval (972553604) (991300147)) = gridInterval (27688796) (28340515) := by decide +kernel
  have hX2 : mul (gridInterval (999790064) (1000294275)) (gridInterval (999790064) (1000294275)) = gridInterval (999580172) (1000588637) := by decide +kernel
  have hRAD : stepRad (gridInterval (999580172) (1000588637)) (gridInterval (1331982262) (1333396962)) (gridInterval (27688796) (28340515)) = gridInterval (220794098) (222494175) := by decide +kernel
  have hR : sqRoot (gridInterval (220794098) (222494175)) = gridInterval (469887324) (471692883) := by decide +kernel
  have hFX : stepFx (gridInterval (-936000000) (-900000000)) (gridInterval (999790064) (1000294275)) (gridInterval (999580172) (1000588637)) (gridInterval (1331982262) (1333396962)) (gridInterval (27688796) (28340515)) (gridInterval (469887324) (471692883)) = gridInterval (-2438523) (18341976) := by decide +kernel
  have hFP : stepFP (gridInterval (-936000000) (-900000000)) (gridInterval (999790064) (1000294275)) (gridInterval (999580172) (1000588637)) (gridInterval (1331982262) (1333396962)) (gridInterval (27688796) (28340515)) = gridInterval (-19056769) (68763639) := by decide +kernel
  have hFZ : stepFz (gridInterval (-936000000) (-900000000)) (gridInterval (999790064) (1000294275)) (gridInterval (1331982262) (1333396962)) (gridInterval (972553604) (991300147)) (gridInterval (15810000000) (15876096000)) = gridInterval (-2205689431) (-2087864642) := by decide +kernel
  have hE : enclosure 17 8 checkpoint3 rates4 = (gridInterval (220794098) (222494175),gridBox (-2438523) (18341976) (-19056769) (68763639) (-2205689431) (-2087864642)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check5 : validStep 25 8 checkpoint4 rates5=true ∧ advance 25 8 checkpoint4 rates5=checkpoint5 := by
  have hU : enlarged checkpoint4 8 rates5 = gridBox (999740309) (1000407643) (1331626034) (1333952017) (963690846) (982988689) := by decide +kernel
  have hP : velocityBox 25 8 = gridInterval (-904000000) (-868000000) := by decide +kernel
  have hPD : accelerationBox 25 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-904000000) (-868000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15753424000) (15817216000) := by decide +kernel
  have hd : stepD (gridInterval (15753424000) (15817216000)) (gridInterval (963690846) (982988689)) = gridInterval (27822988) (28495079) := by decide +kernel
  have hX2 : mul (gridInterval (999740309) (1000407643)) (gridInterval (999740309) (1000407643)) = gridInterval (999480685) (1000815453) := by decide +kernel
  have hRAD : stepRad (gridInterval (999480685) (1000815453)) (gridInterval (1331626034) (1333952017)) (gridInterval (27822988) (28495079)) = gridInterval (220414003) (222729008) := by decide +kernel
  have hR : sqRoot (gridInterval (220414003) (222729008)) = gridInterval (469482697) (471941743) := by decide +kernel
  have hFX : stepFx (gridInterval (-904000000) (-868000000)) (gridInterval (999740309) (1000407643)) (gridInterval (999480685) (1000815453)) (gridInterval (1331626034) (1333952017)) (gridInterval (27822988) (28495079)) (gridInterval (469482697) (471941743)) = gridInterval (-3849987) (23335110) := by decide +kernel
  have hFP : stepFP (gridInterval (-904000000) (-868000000)) (gridInterval (999740309) (1000407643)) (gridInterval (999480685) (1000815453)) (gridInterval (1331626034) (1333952017)) (gridInterval (27822988) (28495079)) = gridInterval (47437687) (138936668) := by decide +kernel
  have hFZ : stepFz (gridInterval (-904000000) (-868000000)) (gridInterval (999740309) (1000407643)) (gridInterval (1331626034) (1333952017)) (gridInterval (963690846) (982988689)) (gridInterval (15753424000) (15817216000)) = gridInterval (-2216764019) (-2095317582) := by decide +kernel
  have hE : enclosure 25 8 checkpoint4 rates5 = (gridInterval (220414003) (222729008),gridBox (-3849987) (23335110) (47437687) (138936668) (-2216764019) (-2095317582)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check6 : validStep 33 8 checkpoint5 rates6=true ∧ advance 33 8 checkpoint5 rates6=checkpoint6 := by
  have hU : enlarged checkpoint5 8 rates6 = gridBox (999724909) (1000500984) (1331535784) (1334787764) (954783789) (974647419) := by decide +kernel
  have hP : velocityBox 33 8 = gridInterval (-872000000) (-836000000) := by decide +kernel
  have hPD : accelerationBox 33 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-872000000) (-836000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15698896000) (15760384000) := by decide +kernel
  have hd : stepD (gridInterval (15698896000) (15760384000)) (gridInterval (954783789) (974647419)) = gridInterval (27963972) (28657580) := by decide +kernel
  have hX2 : mul (gridInterval (999724909) (1000500984)) (gridInterval (999724909) (1000500984)) = gridInterval (999449893) (1001002219) := by decide +kernel
  have hRAD : stepRad (gridInterval (999449893) (1001002219)) (gridInterval (1331535784) (1334787764)) (gridInterval (27963972) (28657580)) = gridInterval (220192963) (223104628) := by decide +kernel
  have hR : sqRoot (gridInterval (220192963) (223104628)) = gridInterval (469247230) (472339527) := by decide +kernel
  have hFX : stepFx (gridInterval (-872000000) (-836000000)) (gridInterval (999724909) (1000500984)) (gridInterval (999449893) (1001002219)) (gridInterval (1331535784) (1334787764)) (gridInterval (27963972) (28657580)) (gridInterval (469247230) (472339527)) = gridInterval (-4937771) (27860528) := by decide +kernel
  have hFP : stepFP (gridInterval (-872000000) (-836000000)) (gridInterval (999724909) (1000500984)) (gridInterval (999449893) (1001002219)) (gridInterval (1331535784) (1334787764)) (gridInterval (27963972) (28657580)) = gridInterval (114888548) (209773288) := by decide +kernel
  have hFZ : stepFz (gridInterval (-872000000) (-836000000)) (gridInterval (999724909) (1000500984)) (gridInterval (1331535784) (1334787764)) (gridInterval (954783789) (974647419)) (gridInterval (15698896000) (15760384000)) = gridInterval (-2226595038) (-2101691428) := by decide +kernel
  have hE : enclosure 33 8 checkpoint5 rates6 = (gridInterval (220192963) (223104628),gridBox (-4937771) (27860528) (114888548) (209773288) (-2226595038) (-2101691428)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check7 : validStep 41 8 checkpoint6 rates7=true ∧ advance 41 8 checkpoint6 rates7=checkpoint7 := by
  have hU : enlarged checkpoint6 8 rates7 = gridBox (999665157) (1000652427) (1331675338) (1335946858) (945837408) (966280654) := by decide +kernel
  have hP : velocityBox 41 8 = gridInterval (-840000000) (-804000000) := by decide +kernel
  have hPD : accelerationBox 41 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-840000000) (-804000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15646416000) (15705600000) := by decide +kernel
  have hd : stepD (gridInterval (15646416000) (15705600000)) (gridInterval (945837408) (966280654)) = gridInterval (28111821) (28828085) := by decide +kernel
  have hX2 : mul (gridInterval (999665157) (1000652427)) (gridInterval (999665157) (1000652427)) = gridInterval (999330426) (1001305280) := by decide +kernel
  have hRAD : stepRad (gridInterval (999330426) (1001305280)) (gridInterval (1331675338) (1335946858)) (gridInterval (28111821) (28828085)) = gridInterval (220071362) (223683647) := by decide +kernel
  have hR : sqRoot (gridInterval (220071362) (223683647)) = gridInterval (469117641) (472952056) := by decide +kernel
  have hFX : stepFx (gridInterval (-840000000) (-804000000)) (gridInterval (999665157) (1000652427)) (gridInterval (999330426) (1001305280)) (gridInterval (1331675338) (1335946858)) (gridInterval (28111821) (28828085)) (gridInterval (469117641) (472952056)) = gridInterval (-6981379) (33134000) := by decide +kernel
  have hFP : stepFP (gridInterval (-840000000) (-804000000)) (gridInterval (999665157) (1000652427)) (gridInterval (999330426) (1001305280)) (gridInterval (1331675338) (1335946858)) (gridInterval (28111821) (28828085)) = gridInterval (182762148) (281833627) := by decide +kernel
  have hFZ : stepFz (gridInterval (-840000000) (-804000000)) (gridInterval (999665157) (1000652427)) (gridInterval (1331675338) (1335946858)) (gridInterval (945837408) (966280654)) (gridInterval (15646416000) (15705600000)) = gridInterval (-2235507561) (-2106696309) := by decide +kernel
  have hE : enclosure 41 8 checkpoint6 rates7 = (gridInterval (220071362) (223683647),gridBox (-6981379) (33134000) (182762148) (281833627) (-2235507561) (-2106696309)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check8 : validStep 49 8 checkpoint7 rates8=true ∧ advance 49 8 checkpoint7 rates8=checkpoint8 := by
  have hU : enlarged checkpoint7 8 rates8 = gridBox (999637231) (1000784963) (1332126386) (1337354193) (936855377) (957893869) := by decide +kernel
  have hP : velocityBox 49 8 = gridInterval (-808000000) (-772000000) := by decide +kernel
  have hPD : accelerationBox 49 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-808000000) (-772000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15595984000) (15652864000) := by decide +kernel
  have hd : stepD (gridInterval (15595984000) (15652864000)) (gridInterval (936855377) (957893869)) = gridInterval (28266551) (29006745) := by decide +kernel
  have hX2 : mul (gridInterval (999637231) (1000784963)) (gridInterval (999637231) (1000784963)) = gridInterval (999274593) (1001570543) := by decide +kernel
  have hRAD : stepRad (gridInterval (999274593) (1001570543)) (gridInterval (1332126386) (1337354193)) (gridInterval (28266551) (29006745)) = gridInterval (220132873) (224384561) := by decide +kernel
  have hR : sqRoot (gridInterval (220132873) (224384561)) = gridInterval (469183197) (473692476) := by decide +kernel
  have hFX : stepFx (gridInterval (-808000000) (-772000000)) (gridInterval (999637231) (1000784963)) (gridInterval (999274593) (1001570543)) (gridInterval (1332126386) (1337354193)) (gridInterval (28266551) (29006745)) (gridInterval (469183197) (473692476)) = gridInterval (-8593995) (37730273) := by decide +kernel
  have hFP : stepFP (gridInterval (-808000000) (-772000000)) (gridInterval (999637231) (1000784963)) (gridInterval (999274593) (1001570543)) (gridInterval (1332126386) (1337354193)) (gridInterval (28266551) (29006745)) = gridInterval (251740246) (354484542) := by decide +kernel
  have hFZ : stepFz (gridInterval (-808000000) (-772000000)) (gridInterval (999637231) (1000784963)) (gridInterval (1332126386) (1337354193)) (gridInterval (936855377) (957893869)) (gridInterval (15595984000) (15652864000)) = gridInterval (-2243120683) (-2110732971) := by decide +kernel
  have hE : enclosure 49 8 checkpoint7 rates8 = (gridInterval (220132873) (224384561),gridBox (-8593995) (37730273) (251740246) (354484542) (-2243120683) (-2110732971)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check9 : validStep 57 8 checkpoint8 rates9=true ∧ advance 57 8 checkpoint8 rates9=checkpoint9 := by
  have hU : enlarged checkpoint8 8 rates9 = gridBox (999562855) (1000975885) (1332853346) (1339052132) (927882894) (949450938) := by decide +kernel
  have hP : velocityBox 57 8 = gridInterval (-776000000) (-740000000) := by decide +kernel
  have hPD : accelerationBox 57 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-776000000) (-740000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15547600000) (15602176000) := by decide +kernel
  have hd : stepD (gridInterval (15547600000) (15602176000)) (gridInterval (927882894) (949450938)) = gridInterval (28429439) (29192389) := by decide +kernel
  have hX2 : mul (gridInterval (999562855) (1000975885)) (gridInterval (999562855) (1000975885)) = gridInterval (999125901) (1001952723) := by decide +kernel
  have hRAD : stepRad (gridInterval (999125901) (1001952723)) (gridInterval (1332853346) (1339052132)) (gridInterval (28429439) (29192389)) = gridInterval (220319231) (225268083) := by decide +kernel
  have hR : sqRoot (gridInterval (220319231) (225268083)) = gridInterval (469381754) (474624150) := by decide +kernel
  have hFX : stepFx (gridInterval (-776000000) (-740000000)) (gridInterval (999562855) (1000975885)) (gridInterval (999125901) (1001952723)) (gridInterval (1332853346) (1339052132)) (gridInterval (28429439) (29192389)) (gridInterval (469381754) (474624150)) = gridInterval (-11020397) (42830999) := by decide +kernel
  have hFP : stepFP (gridInterval (-776000000) (-740000000)) (gridInterval (999562855) (1000975885)) (gridInterval (999125901) (1001952723)) (gridInterval (1332853346) (1339052132)) (gridInterval (28429439) (29192389)) = gridInterval (321319983) (428257449) := by decide +kernel
  have hFZ : stepFz (gridInterval (-776000000) (-740000000)) (gridInterval (999562855) (1000975885)) (gridInterval (1332853346) (1339052132)) (gridInterval (927882894) (949450938)) (gridInterval (15547600000) (15602176000)) = gridInterval (-2249604328) (-2113672120) := by decide +kernel
  have hE : enclosure 57 8 checkpoint8 rates9 = (gridInterval (220319231) (225268083),gridBox (-11020397) (42830999) (321319983) (428257449) (-2249604328) (-2113672120)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check10 : validStep 65 8 checkpoint9 rates10=true ∧ advance 65 8 checkpoint9 rates10=checkpoint10 := by
  have hU : enlarged checkpoint9 8 rates10 = gridBox (999518773) (1001147209) (1333818625) (1341085162) (918844476) (941036250) := by decide +kernel
  have hP : velocityBox 65 8 = gridInterval (-744000000) (-708000000) := by decide +kernel
  have hPD : accelerationBox 65 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-744000000) (-708000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15501264000) (15553536000) := by decide +kernel
  have hd : stepD (gridInterval (15501264000) (15553536000)) (gridInterval (918844476) (941036250)) = gridInterval (28598157) (29387645) := by decide +kernel
  have hX2 : mul (gridInterval (999518773) (1001147209)) (gridInterval (999518773) (1001147209)) = gridInterval (999037777) (1002295735) := by decide +kernel
  have hRAD : stepRad (gridInterval (999037777) (1002295735)) (gridInterval (1333818625) (1341085162)) (gridInterval (28598157) (29387645)) = gridInterval (220644413) (226320930) := by decide +kernel
  have hR : sqRoot (gridInterval (220644413) (226320930)) = gridInterval (469728020) (475731994) := by decide +kernel
  have hFX : stepFx (gridInterval (-744000000) (-708000000)) (gridInterval (999518773) (1001147209)) (gridInterval (999037777) (1002295735)) (gridInterval (1333818625) (1341085162)) (gridInterval (28598157) (29387645)) (gridInterval (469728020) (475731994)) = gridInterval (-13423053) (47559875) := by decide +kernel
  have hFP : stepFP (gridInterval (-744000000) (-708000000)) (gridInterval (999518773) (1001147209)) (gridInterval (999037777) (1002295735)) (gridInterval (1333818625) (1341085162)) (gridInterval (28598157) (29387645)) = gridInterval (391788533) (502913148) := by decide +kernel
  have hFZ : stepFz (gridInterval (-744000000) (-708000000)) (gridInterval (999518773) (1001147209)) (gridInterval (1333818625) (1341085162)) (gridInterval (918844476) (941036250)) (gridInterval (15501264000) (15553536000)) = gridInterval (-2255137209) (-2115364651) := by decide +kernel
  have hE : enclosure 65 8 checkpoint9 rates10 = (gridInterval (220644413) (226320930),gridBox (-13423053) (47559875) (391788533) (502913148) (-2255137209) (-2115364651)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check11 : validStep 73 8 checkpoint10 rates11=true ∧ advance 73 8 checkpoint10 rates11=checkpoint11 := by
  have hU : enlarged checkpoint10 8 rates11 = gridBox (999425080) (1001377449) (1335105779) (1343376815) (909823927) (932574792) := by decide +kernel
  have hP : velocityBox 73 8 = gridInterval (-712000000) (-676000000) := by decide +kernel
  have hPD : accelerationBox 73 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-712000000) (-676000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15456976000) (15506944000) := by decide +kernel
  have hd : stepD (gridInterval (15456976000) (15506944000)) (gridInterval (909823927) (932574792)) = gridInterval (28775201) (29590103) := by decide +kernel
  have hX2 : mul (gridInterval (999425080) (1001377449)) (gridInterval (999425080) (1001377449)) = gridInterval (998850490) (1002756796) := by decide +kernel
  have hRAD : stepRad (gridInterval (998850490) (1002756796)) (gridInterval (1335105779) (1343376815)) (gridInterval (28775201) (29590103)) = gridInterval (221117051) (227536678) := by decide +kernel
  have hR : sqRoot (gridInterval (221117051) (227536678)) = gridInterval (470230848) (477008049) := by decide +kernel
  have hFX : stepFx (gridInterval (-712000000) (-676000000)) (gridInterval (999425080) (1001377449)) (gridInterval (998850490) (1002756796)) (gridInterval (1335105779) (1343376815)) (gridInterval (28775201) (29590103)) (gridInterval (470230848) (477008049)) = gridInterval (-16518234) (52573537) := by decide +kernel
  have hFP : stepFP (gridInterval (-712000000) (-676000000)) (gridInterval (999425080) (1001377449)) (gridInterval (998850490) (1002756796)) (gridInterval (1335105779) (1343376815)) (gridInterval (28775201) (29590103)) = gridInterval (463028885) (578598884) := by decide +kernel
  have hFZ : stepFz (gridInterval (-712000000) (-676000000)) (gridInterval (999425080) (1001377449)) (gridInterval (1335105779) (1343376815)) (gridInterval (909823927) (932574792)) (gridInterval (15456976000) (15506944000)) = gridInterval (-2259491099) (-2116076604) := by decide +kernel
  have hE : enclosure 73 8 checkpoint10 rates11 = (gridInterval (221117051) (227536678),gridBox (-16518234) (52573537) (463028885) (578598884) (-2259491099) (-2116076604)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check12 : validStep 81 8 checkpoint11 rates12=true ∧ advance 81 8 checkpoint11 rates12=checkpoint12 := by
  have hU : enlarged checkpoint11 8 rates12 = gridBox (999359007) (1001587744) (1336637894) (1346011211) (900745962) (924150486) := by decide +kernel
  have hP : velocityBox 81 8 = gridInterval (-680000000) (-644000000) := by decide +kernel
  have hPD : accelerationBox 81 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-680000000) (-644000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15414736000) (15462400000) := by decide +kernel
  have hd : stepD (gridInterval (15414736000) (15462400000)) (gridInterval (900745962) (924150486)) = gridInterval (28958153) (29802462) := by decide +kernel
  have hX2 : mul (gridInterval (999359007) (1001587744)) (gridInterval (999359007) (1001587744)) = gridInterval (998718424) (1003178009) := by decide +kernel
  have hRAD : stepRad (gridInterval (998718424) (1003178009)) (gridInterval (1336637894) (1346011211)) (gridInterval (28958153) (29802462)) = gridInterval (221728986) (228922938) := by decide +kernel
  have hR : sqRoot (gridInterval (221728986) (228922938)) = gridInterval (470881074) (478458920) := by decide +kernel
  have hFX : stepFx (gridInterval (-680000000) (-644000000)) (gridInterval (999359007) (1001587744)) (gridInterval (998718424) (1003178009)) (gridInterval (1336637894) (1346011211)) (gridInterval (28958153) (29802462)) (gridInterval (470881074) (478458920)) = gridInterval (-19640773) (57170100) := by decide +kernel
  have hFP : stepFP (gridInterval (-680000000) (-644000000)) (gridInterval (999359007) (1001587744)) (gridInterval (998718424) (1003178009)) (gridInterval (1336637894) (1346011211)) (gridInterval (28958153) (29802462)) = gridInterval (535191949) (655212069) := by decide +kernel
  have hFZ : stepFz (gridInterval (-680000000) (-644000000)) (gridInterval (999359007) (1001587744)) (gridInterval (1336637894) (1346011211)) (gridInterval (900745962) (924150486)) (gridInterval (15414736000) (15462400000)) = gridInterval (-2262924738) (-2115585898) := by decide +kernel
  have hE : enclosure 81 8 checkpoint11 rates12 = (gridInterval (221728986) (228922938),gridBox (-19640773) (57170100) (535191949) (655212069) (-2262924738) (-2115585898)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check13 : validStep 89 8 checkpoint12 rates13=true ∧ advance 89 8 checkpoint12 rates13=checkpoint13 := by
  have hU : enlarged checkpoint12 8 rates13 = gridBox (999240443) (1001856425) (1338458661) (1348952060) (891694263) (915688143) := by decide +kernel
  have hP : velocityBox 89 8 = gridInterval (-648000000) (-612000000) := by decide +kernel
  have hPD : accelerationBox 89 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-648000000) (-612000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15374544000) (15419904000) := by decide +kernel
  have hd : stepD (gridInterval (15374544000) (15419904000)) (gridInterval (891694263) (915688143)) = gridInterval (29149566) (30022261) := by decide +kernel
  have hX2 : mul (gridInterval (999240443) (1001856425)) (gridInterval (999240443) (1001856425)) = gridInterval (998481462) (1003716297) := by decide +kernel
  have hRAD : stepRad (gridInterval (998481462) (1003716297)) (gridInterval (1338458661) (1348952060)) (gridInterval (29149566) (30022261)) = gridInterval (222465700) (230495592) := by decide +kernel
  have hR : sqRoot (gridInterval (222465700) (230495592)) = gridInterval (471662697) (480099565) := by decide +kernel
  have hFX : stepFx (gridInterval (-648000000) (-612000000)) (gridInterval (999240443) (1001856425)) (gridInterval (998481462) (1003716297)) (gridInterval (1338458661) (1348952060)) (gridInterval (29149566) (30022261)) (gridInterval (471662697) (480099565)) = gridInterval (-23664787) (62163805) := by decide +kernel
  have hFP : stepFP (gridInterval (-648000000) (-612000000)) (gridInterval (999240443) (1001856425)) (gridInterval (998481462) (1003716297)) (gridInterval (1338458661) (1348952060)) (gridInterval (29149566) (30022261)) = gridInterval (608056520) (733004790) := by decide +kernel
  have hFZ : stepFz (gridInterval (-648000000) (-612000000)) (gridInterval (999240443) (1001856425)) (gridInterval (1338458661) (1348952060)) (gridInterval (891694263) (915688143)) (gridInterval (15374544000) (15419904000)) = gridInterval (-2265298069) (-2114077105) := by decide +kernel
  have hE : enclosure 89 8 checkpoint12 rates13 = (gridInterval (222465700) (230495592),gridBox (-23664787) (62163805) (608056520) (733004790) (-2265298069) (-2114077105)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check14 : validStep 97 8 checkpoint13 rates14=true ∧ advance 97 8 checkpoint13 rates14=checkpoint14 := by
  have hU : enlarged checkpoint13 8 rates14 = gridBox (999145783) (1002105081) (1340570887) (1352204080) (882633070) (907231835) := by decide +kernel
  have hP : velocityBox 97 8 = gridInterval (-616000000) (-580000000) := by decide +kernel
  have hPD : accelerationBox 97 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-616000000) (-580000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15336400000) (15379456000) := by decide +kernel
  have hd : stepD (gridInterval (15336400000) (15379456000)) (gridInterval (882633070) (907231835)) = gridInterval (29348271) (30250914) := by decide +kernel
  have hX2 : mul (gridInterval (999145783) (1002105081)) (gridInterval (999145783) (1002105081)) = gridInterval (998292295) (1004214594) := by decide +kernel
  have hRAD : stepRad (gridInterval (998292295) (1004214594)) (gridInterval (1340570887) (1352204080)) (gridInterval (29348271) (30250914)) = gridInterval (223364389) (232216151) := by decide +kernel
  have hR : sqRoot (gridInterval (223364389) (232216151)) = gridInterval (472614418) (481888111) := by decide +kernel
  have hFX : stepFx (gridInterval (-616000000) (-580000000)) (gridInterval (999145783) (1002105081)) (gridInterval (998292295) (1004214594)) (gridInterval (1340570887) (1352204080)) (gridInterval (29348271) (30250914)) (gridInterval (472614418) (481888111)) = gridInterval (-27596809) (66528458) := by decide +kernel
  have hFP : stepFP (gridInterval (-616000000) (-580000000)) (gridInterval (999145783) (1002105081)) (gridInterval (998292295) (1004214594)) (gridInterval (1340570887) (1352204080)) (gridInterval (29348271) (30250914)) = gridInterval (682002369) (811645740) := by decide +kernel
  have hFZ : stepFz (gridInterval (-616000000) (-580000000)) (gridInterval (999145783) (1002105081)) (gridInterval (1340570887) (1352204080)) (gridInterval (882633070) (907231835)) (gridInterval (15336400000) (15379456000)) = gridInterval (-2266562662) (-2111632810) := by decide +kernel
  have hE : enclosure 97 8 checkpoint13 rates14 = (gridInterval (223364389) (232216151),gridBox (-27596809) (66528458) (682002369) (811645740) (-2266562662) (-2111632810)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check15 : validStep 105 8 checkpoint14 rates15=true ∧ advance 105 8 checkpoint14 rates15=checkpoint15 := by
  have hU : enlarged checkpoint14 8 rates15 = gridBox (999035395) (1002371195) (1342978896) (1355770663) (873566819) (898785304) := by decide +kernel
  have hP : velocityBox 105 8 = gridInterval (-584000000) (-548000000) := by decide +kernel
  have hPD : accelerationBox 105 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-584000000) (-548000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15300304000) (15341056000) := by decide +kernel
  have hd : stepD (gridInterval (15300304000) (15341056000)) (gridInterval (873566819) (898785304)) = gridInterval (29554357) (30488554) := by decide +kernel
  have hX2 : mul (gridInterval (999035395) (1002371195)) (gridInterval (999035395) (1002371195)) = gridInterval (998071720) (1004748013) := by decide +kernel
  have hRAD : stepRad (gridInterval (998071720) (1004748013)) (gridInterval (1342978896) (1355770663)) (gridInterval (29554357) (30488554)) = gridInterval (224405649) (234103707) := by decide +kernel
  have hR : sqRoot (gridInterval (224405649) (234103707)) = gridInterval (473714733) (483842647) := by decide +kernel
  have hFX : stepFx (gridInterval (-584000000) (-548000000)) (gridInterval (999035395) (1002371195)) (gridInterval (998071720) (1004748013)) (gridInterval (1342978896) (1355770663)) (gridInterval (29554357) (30488554)) (gridInterval (473714733) (483842647)) = gridInterval (-31957796) (70732749) := by decide +kernel
  have hFP : stepFP (gridInterval (-584000000) (-548000000)) (gridInterval (999035395) (1002371195)) (gridInterval (998071720) (1004748013)) (gridInterval (1342978896) (1355770663)) (gridInterval (29554357) (30488554)) = gridInterval (756874186) (891324981) := by decide +kernel
  have hFZ : stepFz (gridInterval (-584000000) (-548000000)) (gridInterval (999035395) (1002371195)) (gridInterval (1342978896) (1355770663)) (gridInterval (873566819) (898785304)) (gridInterval (15300304000) (15341056000)) = gridInterval (-2266839696) (-2108178597) := by decide +kernel
  have hE : enclosure 105 8 checkpoint14 rates15 = (gridInterval (224405649) (234103707),gridBox (-31957796) (70732749) (756874186) (891324981) (-2266839696) (-2108178597)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check16 : validStep 113 8 checkpoint15 rates16=true ∧ advance 113 8 checkpoint15 rates16=checkpoint16 := by
  have hU : enlarged checkpoint15 8 rates16 = gridBox (998867563) (1002694126) (1345686392) (1359655963) (864499460) (890352590) := by decide +kernel
  have hP : velocityBox 113 8 = gridInterval (-552000000) (-516000000) := by decide +kernel
  have hPD : accelerationBox 113 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-552000000) (-516000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15266256000) (15304704000) := by decide +kernel
  have hd : stepD (gridInterval (15266256000) (15304704000)) (gridInterval (864499460) (890352590)) = gridInterval (29767886) (30735320) := by decide +kernel
  have hX2 : mul (gridInterval (998867563) (1002694126)) (gridInterval (998867563) (1002694126)) = gridInterval (997736408) (1005395511) := by decide +kernel
  have hRAD : stepRad (gridInterval (997736408) (1005395511)) (gridInterval (1345686392) (1359655963)) (gridInterval (29767886) (30735320)) = gridInterval (225568006) (236179164) := by decide +kernel
  have hR : sqRoot (gridInterval (225568006) (236179164)) = gridInterval (474940002) (485982679) := by decide +kernel
  have hFX : stepFx (gridInterval (-552000000) (-516000000)) (gridInterval (998867563) (1002694126)) (gridInterval (997736408) (1005395511)) (gridInterval (1345686392) (1359655963)) (gridInterval (29767886) (30735320)) (gridInterval (474940002) (485982679)) = gridInterval (-37281789) (75258051) := by decide +kernel
  have hFP : stepFP (gridInterval (-552000000) (-516000000)) (gridInterval (998867563) (1002694126)) (gridInterval (997736408) (1005395511)) (gridInterval (1345686392) (1359655963)) (gridInterval (29767886) (30735320)) = gridInterval (832524558) (972224714) := by decide +kernel
  have hFZ : stepFz (gridInterval (-552000000) (-516000000)) (gridInterval (998867563) (1002694126)) (gridInterval (1345686392) (1359655963)) (gridInterval (864499460) (890352590)) (gridInterval (15266256000) (15304704000)) = gridInterval (-2266254590) (-2103638174) := by decide +kernel
  have hE : enclosure 113 8 checkpoint15 rates16 = (gridInterval (225568006) (236179164),gridBox (-37281789) (75258051) (832524558) (972224714) (-2266254590) (-2103638174)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check17 : validStep 121 8 checkpoint16 rates17=true ∧ advance 121 8 checkpoint16 rates17=checkpoint17 := by
  have hU : enlarged checkpoint16 8 rates17 = gridBox (998718435) (1002995159) (1348696490) (1363864862) (855434441) (881938038) := by decide +kernel
  have hP : velocityBox 121 8 = gridInterval (-520000000) (-484000000) := by decide +kernel
  have hPD : accelerationBox 121 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-520000000) (-484000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15234256000) (15270400000) := by decide +kernel
  have hd : stepD (gridInterval (15234256000) (15270400000)) (gridInterval (855434441) (881938038)) = gridInterval (29988907) (30991415) := by decide +kernel
  have hX2 : mul (gridInterval (998718435) (1002995159)) (gridInterval (998718435) (1002995159)) = gridInterval (997438512) (1005999289) := by decide +kernel
  have hRAD : stepRad (gridInterval (997438512) (1005999289)) (gridInterval (1348696490) (1363864862)) (gridInterval (29988907) (30991415)) = gridInterval (226889665) (238401169) := by decide +kernel
  have hR : sqRoot (gridInterval (226889665) (238401169)) = gridInterval (476329366) (488263422) := by decide +kernel
  have hFX : stepFx (gridInterval (-520000000) (-484000000)) (gridInterval (998718435) (1002995159)) (gridInterval (997438512) (1005999289)) (gridInterval (1348696490) (1363864862)) (gridInterval (29988907) (30991415)) (gridInterval (476329366) (488263422)) = gridInterval (-42586661) (79092922) := by decide +kernel
  have hFP : stepFP (gridInterval (-520000000) (-484000000)) (gridInterval (998718435) (1002995159)) (gridInterval (997438512) (1005999289)) (gridInterval (1348696490) (1363864862)) (gridInterval (29988907) (30991415)) = gridInterval (909310358) (1054035440) := by decide +kernel
  have hFZ : stepFz (gridInterval (-520000000) (-484000000)) (gridInterval (998718435) (1002995159)) (gridInterval (1348696490) (1363864862)) (gridInterval (855434441) (881938038)) (gridInterval (15234256000) (15270400000)) = gridInterval (-2264622577) (-2098234944) := by decide +kernel
  have hE : enclosure 121 8 checkpoint16 rates17 = (gridInterval (226889665) (238401169),gridBox (-42586661) (79092922) (909310358) (1054035440) (-2264622577) (-2098234944)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check18 : validStep 129 8 checkpoint17 rates18=true ∧ advance 129 8 checkpoint17 rates18=checkpoint18 := by
  have hU : enlarged checkpoint17 8 rates18 = gridBox (998508088) (1003351531) (1352013731) (1368401004) (846375950) (873545099) := by decide +kernel
  have hP : velocityBox 129 8 = gridInterval (-488000000) (-452000000) := by decide +kernel
  have hPD : accelerationBox 129 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-488000000) (-452000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15204304000) (15238144000) := by decide +kernel
  have hd : stepD (gridInterval (15204304000) (15238144000)) (gridInterval (846375950) (873545099)) = gridInterval (30217505) (31256939) := by decide +kernel
  have hX2 : mul (gridInterval (998508088) (1003351531)) (gridInterval (998508088) (1003351531)) = gridInterval (997018401) (1006714295) := by decide +kernel
  have hRAD : stepRad (gridInterval (997018401) (1006714295)) (gridInterval (1352013731) (1368401004)) (gridInterval (30217505) (31256939)) = gridInterval (228329305) (240810181) := by decide +kernel
  have hR : sqRoot (gridInterval (228329305) (240810181)) = gridInterval (477838157) (490724140) := by decide +kernel
  have hFX : stepFx (gridInterval (-488000000) (-452000000)) (gridInterval (998508088) (1003351531)) (gridInterval (997018401) (1006714295)) (gridInterval (1352013731) (1368401004)) (gridInterval (30217505) (31256939)) (gridInterval (477838157) (490724140)) = gridInterval (-48886924) (83193085) := by decide +kernel
  have hFP : stepFP (gridInterval (-488000000) (-452000000)) (gridInterval (998508088) (1003351531)) (gridInterval (997018401) (1006714295)) (gridInterval (1352013731) (1368401004)) (gridInterval (30217505) (31256939)) = gridInterval (986929611) (1137089130) := by decide +kernel
  have hFZ : stepFz (gridInterval (-488000000) (-452000000)) (gridInterval (998508088) (1003351531)) (gridInterval (1352013731) (1368401004)) (gridInterval (846375950) (873545099)) (gridInterval (15204304000) (15238144000)) = gridInterval (-2262166971) (-2091801784) := by decide +kernel
  have hE : enclosure 129 8 checkpoint17 rates18 = (gridInterval (228329305) (240810181),gridBox (-48886924) (83193085) (986929611) (1137089130) (-2262166971) (-2091801784)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check19 : validStep 137 8 checkpoint18 rates19=true ∧ advance 137 8 checkpoint18 rates19=checkpoint19 := by
  have hU : enlarged checkpoint18 8 rates19 = gridBox (998312540) (1003684304) (1355601449) (1373309361) (837367282) (865137892) := by decide +kernel
  have hP : velocityBox 137 8 = gridInterval (-456000000) (-420000000) := by decide +kernel
  have hPD : accelerationBox 137 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-456000000) (-420000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15176400000) (15207936000) := by decide +kernel
  have hd : stepD (gridInterval (15176400000) (15207936000)) (gridInterval (837367282) (865137892)) = gridInterval (30455149) (31530584) := by decide +kernel
  have hX2 : mul (gridInterval (998312540) (1003684304)) (gridInterval (998312540) (1003684304)) = gridInterval (996627927) (1007382183) := by decide +kernel
  have hRAD : stepRad (gridInterval (996627927) (1007382183)) (gridInterval (1355601449) (1373309361)) (gridInterval (30455149) (31530584)) = gridInterval (229904909) (243383515) := by decide +kernel
  have hR : sqRoot (gridInterval (229904909) (243383515)) = gridInterval (479484002) (493339149) := by decide +kernel
  have hFX : stepFx (gridInterval (-456000000) (-420000000)) (gridInterval (998312540) (1003684304)) (gridInterval (996627927) (1007382183)) (gridInterval (1355601449) (1373309361)) (gridInterval (30455149) (31530584)) (gridInterval (479484002) (493339149)) = gridInterval (-55354565) (86702837) := by decide +kernel
  have hFP : stepFP (gridInterval (-456000000) (-420000000)) (gridInterval (998312540) (1003684304)) (gridInterval (996627927) (1007382183)) (gridInterval (1355601449) (1373309361)) (gridInterval (30455149) (31530584)) = gridInterval (1065602671) (1221212212) := by decide +kernel
  have hFZ : stepFz (gridInterval (-456000000) (-420000000)) (gridInterval (998312540) (1003684304)) (gridInterval (1355601449) (1373309361)) (gridInterval (837367282) (865137892)) (gridInterval (15176400000) (15207936000)) = gridInterval (-2258648934) (-2084622345) := by decide +kernel
  have hE : enclosure 137 8 checkpoint18 rates19 = (gridInterval (229904909) (243383515),gridBox (-55354565) (86702837) (1065602671) (1221212212) (-2258648934) (-2084622345)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check20 : validStep 145 8 checkpoint19 rates20=true ∧ advance 145 8 checkpoint19 rates20=checkpoint20 := by
  have hU : enlarged checkpoint19 8 rates20 = gridBox (998091121) (1004031116) (1359543859) (1378514210) (828332686) (856799403) := by decide +kernel
  have hP : velocityBox 145 8 = gridInterval (-424000000) (-388000000) := by decide +kernel
  have hPD : accelerationBox 145 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-424000000) (-388000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15150544000) (15179776000) := by decide +kernel
  have hd : stepD (gridInterval (15150544000) (15179776000)) (gridInterval (828332686) (856799403)) = gridInterval (30699153) (31815460) := by decide +kernel
  have hX2 : mul (gridInterval (998091121) (1004031116)) (gridInterval (998091121) (1004031116)) = gridInterval (996185885) (1008078482) := by decide +kernel
  have hRAD : stepRad (gridInterval (996185885) (1008078482)) (gridInterval (1359543859) (1378514210)) (gridInterval (30699153) (31815460)) = gridInterval (231635045) (246100338) := by decide +kernel
  have hR : sqRoot (gridInterval (231635045) (246100338)) = gridInterval (481284785) (496085011) := by decide +kernel
  have hFX : stepFx (gridInterval (-424000000) (-388000000)) (gridInterval (998091121) (1004031116)) (gridInterval (996185885) (1008078482)) (gridInterval (1359543859) (1378514210)) (gridInterval (30699153) (31815460)) (gridInterval (481284785) (496085011)) = gridInterval (-62215677) (89798804) := by decide +kernel
  have hFP : stepFP (gridInterval (-424000000) (-388000000)) (gridInterval (998091121) (1004031116)) (gridInterval (996185885) (1008078482)) (gridInterval (1359543859) (1378514210)) (gridInterval (30699153) (31815460)) = gridInterval (1145429889) (1306335423) := by decide +kernel
  have hFZ : stepFz (gridInterval (-424000000) (-388000000)) (gridInterval (998091121) (1004031116)) (gridInterval (1359543859) (1378514210)) (gridInterval (828332686) (856799403)) (gridInterval (15150544000) (15179776000)) = gridInterval (-2254308494) (-2076503372) := by decide +kernel
  have hE : enclosure 145 8 checkpoint19 rates20 = (gridInterval (231635045) (246100338),gridBox (-62215677) (89798804) (1145429889) (1306335423) (-2254308494) (-2076503372)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check21 : validStep 153 8 checkpoint20 rates21=true ∧ advance 153 8 checkpoint20 rates21=checkpoint21 := by
  have hU : enlarged checkpoint20 8 rates21 = gridBox (997802258) (1004430312) (1363765578) (1384099552) (819355452) (848453390) := by decide +kernel
  have hP : velocityBox 153 8 = gridInterval (-392000000) (-356000000) := by decide +kernel
  have hPD : accelerationBox 153 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-392000000) (-356000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15126736000) (15153664000) := by decide +kernel
  have hd : stepD (gridInterval (15126736000) (15153664000)) (gridInterval (819355452) (848453390)) = gridInterval (30952417) (32108720) := by decide +kernel
  have hX2 : mul (gridInterval (997802258) (1004430312)) (gridInterval (997802258) (1004430312)) = gridInterval (995609346) (1008880252) := by decide +kernel
  have hRAD : stepRad (gridInterval (995609346) (1008880252)) (gridInterval (1363765578) (1384099552)) (gridInterval (30952417) (32108720)) = gridInterval (233456281) (249020547) := by decide +kernel
  have hR : sqRoot (gridInterval (233456281) (249020547)) = gridInterval (483173137) (499019586) := by decide +kernel
  have hFX : stepFx (gridInterval (-392000000) (-356000000)) (gridInterval (997802258) (1004430312)) (gridInterval (995609346) (1008880252)) (gridInterval (1363765578) (1384099552)) (gridInterval (30952417) (32108720)) (gridInterval (483173137) (499019586)) = gridInterval (-70251764) (93212081) := by decide +kernel
  have hFP : stepFP (gridInterval (-392000000) (-356000000)) (gridInterval (997802258) (1004430312)) (gridInterval (995609346) (1008880252)) (gridInterval (1363765578) (1384099552)) (gridInterval (30952417) (32108720)) = gridInterval (1226053954) (1392850497) := by decide +kernel
  have hFZ : stepFz (gridInterval (-392000000) (-356000000)) (gridInterval (997802258) (1004430312)) (gridInterval (1363765578) (1384099552)) (gridInterval (819355452) (848453390)) (gridInterval (15126736000) (15153664000)) = gridInterval (-2249147028) (-2067507882) := by decide +kernel
  have hE : enclosure 153 8 checkpoint20 rates21 = (gridInterval (233456281) (249020547),gridBox (-70251764) (93212081) (1226053954) (1392850497) (-2249147028) (-2067507882)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check22 : validStep 161 8 checkpoint21 rates22=true ∧ advance 161 8 checkpoint21 rates22=checkpoint22 := by
  have hU : enlarged checkpoint21 8 rates22 = gridBox (997521250) (1004803161) (1368349793) (1389990954) (810358863) (840183359) := by decide +kernel
  have hP : velocityBox 161 8 = gridInterval (-360000000) (-324000000) := by decide +kernel
  have hPD : accelerationBox 161 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-360000000) (-324000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15104976000) (15129600000) := by decide +kernel
  have hd : stepD (gridInterval (15104976000) (15129600000)) (gridInterval (810358863) (840183359)) = gridInterval (31212121) (32413625) := by decide +kernel
  have hX2 : mul (gridInterval (997521250) (1004803161)) (gridInterval (997521250) (1004803161)) = gridInterval (995048644) (1009629393) := by decide +kernel
  have hRAD : stepRad (gridInterval (995048644) (1009629393)) (gridInterval (1368349793) (1389990954)) (gridInterval (31212121) (32413625)) = gridInterval (235446218) (252060465) := by decide +kernel
  have hR : sqRoot (gridInterval (235446218) (252060465)) = gridInterval (485228006) (502056237) := by decide +kernel
  have hFX : stepFx (gridInterval (-360000000) (-324000000)) (gridInterval (997521250) (1004803161)) (gridInterval (995048644) (1009629393)) (gridInterval (1368349793) (1389990954)) (gridInterval (31212121) (32413625)) (gridInterval (485228006) (502056237)) = gridInterval (-78251226) (95931069) := by decide +kernel
  have hFP : stepFP (gridInterval (-360000000) (-324000000)) (gridInterval (997521250) (1004803161)) (gridInterval (995048644) (1009629393)) (gridInterval (1368349793) (1389990954)) (gridInterval (31212121) (32413625)) = gridInterval (1308019634) (1480253080) := by decide +kernel
  have hFZ : stepFz (gridInterval (-360000000) (-324000000)) (gridInterval (997521250) (1004803161)) (gridInterval (1368349793) (1389990954)) (gridInterval (810358863) (840183359)) (gridInterval (15104976000) (15129600000)) = gridInterval (-2243113034) (-2057722905) := by decide +kernel
  have hE : enclosure 161 8 checkpoint21 rates22 = (gridInterval (235446218) (252060465),gridBox (-78251226) (95931069) (1308019634) (1480253080) (-2243113034) (-2057722905)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check23 : validStep 169 8 checkpoint22 rates23=true ∧ advance 169 8 checkpoint22 rates23=checkpoint23 := by
  have hU : enlarged checkpoint22 8 rates23 = gridBox (997208245) (1005186886) (1373221871) (1396271967) (801426410) (831912468) := by decide +kernel
  have hP : velocityBox 169 8 = gridInterval (-328000000) (-292000000) := by decide +kernel
  have hPD : accelerationBox 169 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-328000000) (-292000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15085264000) (15107584000) := by decide +kernel
  have hd : stepD (gridInterval (15085264000) (15107584000)) (gridInterval (801426410) (831912468)) = gridInterval (31481301) (32727212) := by decide +kernel
  have hX2 : mul (gridInterval (997208245) (1005186886)) (gridInterval (997208245) (1005186886)) = gridInterval (994424283) (1010400676) := by decide +kernel
  have hRAD : stepRad (gridInterval (994424283) (1010400676)) (gridInterval (1373221871) (1396271967)) (gridInterval (31481301) (32727212)) = gridInterval (237542944) (255277636) := by decide +kernel
  have hR : sqRoot (gridInterval (237542944) (255277636)) = gridInterval (487383774) (505250073) := by decide +kernel
  have hFX : stepFx (gridInterval (-328000000) (-292000000)) (gridInterval (997208245) (1005186886)) (gridInterval (994424283) (1010400676)) (gridInterval (1373221871) (1396271967)) (gridInterval (31481301) (32727212)) (gridInterval (487383774) (505250073)) = gridInterval (-86967821) (98472065) := by decide +kernel
  have hFP : stepFP (gridInterval (-328000000) (-292000000)) (gridInterval (997208245) (1005186886)) (gridInterval (994424283) (1010400676)) (gridInterval (1373221871) (1396271967)) (gridInterval (31481301) (32727212)) = gridInterval (1390971911) (1568931673) := by decide +kernel
  have hFZ : stepFz (gridInterval (-328000000) (-292000000)) (gridInterval (997208245) (1005186886)) (gridInterval (1373221871) (1396271967)) (gridInterval (801426410) (831912468)) (gridInterval (15085264000) (15107584000)) = gridInterval (-2236207012) (-2047216129) := by decide +kernel
  have hE : enclosure 169 8 checkpoint22 rates23 = (gridInterval (237542944) (255277636),gridBox (-86967821) (98472065) (1390971911) (1568931673) (-2236207012) (-2047216129)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check24 : validStep 177 8 checkpoint23 rates24=true ∧ advance 177 8 checkpoint23 rates24=checkpoint24 := by
  have hU : enlarged checkpoint23 8 rates24 = gridBox (996860373) (1005580775) (1378425758) (1402907694) (792521581) (823683604) := by decide +kernel
  have hP : velocityBox 177 8 = gridInterval (-296000000) (-260000000) := by decide +kernel
  have hPD : accelerationBox 177 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-296000000) (-260000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15067600000) (15087616000) := by decide +kernel
  have hd : stepD (gridInterval (15067600000) (15087616000)) (gridInterval (792521581) (823683604)) = gridInterval (31758583) (33051189) := by decide +kernel
  have hX2 : mul (gridInterval (996860373) (1005580775)) (gridInterval (996860373) (1005580775)) = gridInterval (993730603) (1011192696) := by decide +kernel
  have hRAD : stepRad (gridInterval (993730603) (1011192696)) (gridInterval (1378425758) (1402907694)) (gridInterval (31758583) (33051189)) = gridInterval (239762383) (258650630) := by decide +kernel
  have hR : sqRoot (gridInterval (239762383) (258650630)) = gridInterval (489655371) (508577064) := by decide +kernel
  have hFX : stepFx (gridInterval (-296000000) (-260000000)) (gridInterval (996860373) (1005580775)) (gridInterval (993730603) (1011192696)) (gridInterval (1378425758) (1402907694)) (gridInterval (31758583) (33051189)) (gridInterval (489655371) (508577064)) = gridInterval (-96292860) (100663103) := by decide +kernel
  have hFP : stepFP (gridInterval (-296000000) (-260000000)) (gridInterval (996860373) (1005580775)) (gridInterval (993730603) (1011192696)) (gridInterval (1378425758) (1402907694)) (gridInterval (31758583) (33051189)) = gridInterval (1475047785) (1658781634) := by decide +kernel
  have hFZ : stepFz (gridInterval (-296000000) (-260000000)) (gridInterval (996860373) (1005580775)) (gridInterval (1378425758) (1402907694)) (gridInterval (792521581) (823683604)) (gridInterval (15067600000) (15087616000)) = gridInterval (-2228512453) (-2035954809) := by decide +kernel
  have hE : enclosure 177 8 checkpoint23 rates24 = (gridInterval (239762383) (258650630),gridBox (-96292860) (100663103) (1475047785) (1658781634) (-2228512453) (-2035954809)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check25 : validStep 185 8 checkpoint24 rates25=true ∧ advance 185 8 checkpoint24 rates25=checkpoint25 := by
  have hU : enlarged checkpoint24 8 rates25 = gridBox (996435201) (1006023428) (1383965949) (1409902821) (783647531) (815499785) := by decide +kernel
  have hP : velocityBox 185 8 = gridInterval (-264000000) (-228000000) := by decide +kernel
  have hPD : accelerationBox 185 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-264000000) (-228000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15051984000) (15069696000) := by decide +kernel
  have hd : stepD (gridInterval (15051984000) (15069696000)) (gridInterval (783647531) (815499785)) = gridInterval (32044048) (33385767) := by decide +kernel
  have hX2 : mul (gridInterval (996435201) (1006023428)) (gridInterval (996435201) (1006023428)) = gridInterval (992883109) (1012083138) := by decide +kernel
  have hRAD : stepRad (gridInterval (992883109) (1012083138)) (gridInterval (1383965949) (1409902821)) (gridInterval (32044048) (33385767)) = gridInterval (242078599) (262200157) := by decide +kernel
  have hR : sqRoot (gridInterval (242078599) (262200157)) = gridInterval (492014836) (512054838) := by decide +kernel
  have hFX : stepFx (gridInterval (-264000000) (-228000000)) (gridInterval (996435201) (1006023428)) (gridInterval (992883109) (1012083138)) (gridInterval (1383965949) (1409902821)) (gridInterval (32044048) (33385767)) (gridInterval (492014836) (512054838)) = gridInterval (-106721942) (102955832) := by decide +kernel
  have hFP : stepFP (gridInterval (-264000000) (-228000000)) (gridInterval (996435201) (1006023428)) (gridInterval (992883109) (1012083138)) (gridInterval (1383965949) (1409902821)) (gridInterval (32044048) (33385767)) = gridInterval (1560140220) (1749938998) := by decide +kernel
  have hFZ : stepFz (gridInterval (-264000000) (-228000000)) (gridInterval (996435201) (1006023428)) (gridInterval (1383965949) (1409902821)) (gridInterval (783647531) (815499785)) (gridInterval (15051984000) (15069696000)) = gridInterval (-2220147125) (-2023881653) := by decide +kernel
  have hE : enclosure 185 8 checkpoint24 rates25 = (gridInterval (242078599) (262200157),gridBox (-106721942) (102955832) (1560140220) (1749938998) (-2220147125) (-2023881653)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check26 : validStep 193 8 checkpoint25 rates26=true ∧ advance 193 8 checkpoint25 rates26=checkpoint26 := by
  have hU : enlarged checkpoint25 8 rates26 = gridBox (995968313) (1006475252) (1389806509) (1417302577) (774766942) (807404259) := by decide +kernel
  have hP : velocityBox 193 8 = gridInterval (-232000000) (-196000000) := by decide +kernel
  have hPD : accelerationBox 193 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-232000000) (-196000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15038416000) (15053824000) := by decide +kernel
  have hd : stepD (gridInterval (15038416000) (15053824000)) (gridInterval (774766942) (807404259)) = gridInterval (32336158) (33732880) := by decide +kernel
  have hX2 : mul (gridInterval (995968313) (1006475252)) (gridInterval (995968313) (1006475252)) = gridInterval (991952880) (1012992433) := by decide +kernel
  have hRAD : stepRad (gridInterval (991952880) (1012992433)) (gridInterval (1389806509) (1417302577)) (gridInterval (32336158) (33732880)) = gridInterval (244485480) (265923621) := by decide +kernel
  have hR : sqRoot (gridInterval (244485480) (265923621)) = gridInterval (494454729) (515677827) := by decide +kernel
  have hFX : stepFx (gridInterval (-232000000) (-196000000)) (gridInterval (995968313) (1006475252)) (gridInterval (991952880) (1012992433)) (gridInterval (1389806509) (1417302577)) (gridInterval (32336158) (33732880)) (gridInterval (494454729) (515677827)) = gridInterval (-117951420) (105011790) := by decide +kernel
  have hFP : stepFP (gridInterval (-232000000) (-196000000)) (gridInterval (995968313) (1006475252)) (gridInterval (991952880) (1012992433)) (gridInterval (1389806509) (1417302577)) (gridInterval (32336158) (33732880)) = gridInterval (1646277216) (1842410129) := by decide +kernel
  have hFZ : stepFz (gridInterval (-232000000) (-196000000)) (gridInterval (995968313) (1006475252)) (gridInterval (1389806509) (1417302577)) (gridInterval (774766942) (807404259)) (gridInterval (15038416000) (15053824000)) = gridInterval (-2211235167) (-2010931226) := by decide +kernel
  have hE : enclosure 193 8 checkpoint25 rates26 = (gridInterval (244485480) (265923621),gridBox (-117951420) (105011790) (1646277216) (1842410129) (-2211235167) (-2010931226)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check27 : validStep 201 8 checkpoint26 rates27=true ∧ advance 201 8 checkpoint26 rates27=checkpoint27 := by
  have hU : enlarged checkpoint26 8 rates27 = gridBox (995456507) (1006935300) (1396031617) (1425032218) (765962001) (799320535) := by decide +kernel
  have hP : velocityBox 201 8 = gridInterval (-200000000) (-164000000) := by decide +kernel
  have hPD : accelerationBox 201 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-200000000) (-164000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15026896000) (15040000000) := by decide +kernel
  have hd : stepD (gridInterval (15026896000) (15040000000)) (gridInterval (765962001) (799320535)) = gridInterval (32638162) (34089319) := by decide +kernel
  have hX2 : mul (gridInterval (995456507) (1006935300)) (gridInterval (995456507) (1006935300)) = gridInterval (990933657) (1013918699) := by decide +kernel
  have hRAD : stepRad (gridInterval (990933657) (1013918699)) (gridInterval (1396031617) (1425032218)) (gridInterval (32638162) (34089319)) = gridInterval (247022550) (269774730) := by decide +kernel
  have hR : sqRoot (gridInterval (247022550) (269774730)) = gridInterval (497013631) (519398431) := by decide +kernel
  have hFX : stepFx (gridInterval (-200000000) (-164000000)) (gridInterval (995456507) (1006935300)) (gridInterval (990933657) (1013918699)) (gridInterval (1396031617) (1425032218)) (gridInterval (32638162) (34089319)) (gridInterval (497013631) (519398431)) = gridInterval (-129723128) (106527813) := by decide +kernel
  have hFP : stepFP (gridInterval (-200000000) (-164000000)) (gridInterval (995456507) (1006935300)) (gridInterval (990933657) (1013918699)) (gridInterval (1396031617) (1425032218)) (gridInterval (32638162) (34089319)) = gridInterval (1733723073) (1935958971) := by decide +kernel
  have hFZ : stepFz (gridInterval (-200000000) (-164000000)) (gridInterval (995456507) (1006935300)) (gridInterval (1396031617) (1425032218)) (gridInterval (765962001) (799320535)) (gridInterval (15026896000) (15040000000)) = gridInterval (-2201419655) (-1997501418) := by decide +kernel
  have hE : enclosure 201 8 checkpoint26 rates27 = (gridInterval (247022550) (269774730),gridBox (-129723128) (106527813) (1733723073) (1935958971) (-2201419655) (-1997501418)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check28 : validStep 209 8 checkpoint27 rates28=true ∧ advance 209 8 checkpoint27 rates28=checkpoint28 := by
  have hU : enlarged checkpoint27 8 rates28 = gridBox (994857614) (1007441412) (1402566509) (1433176054) (757196322) (791290530) := by decide +kernel
  have hP : velocityBox 209 8 = gridInterval (-168000000) (-132000000) := by decide +kernel
  have hPD : accelerationBox 209 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-168000000) (-132000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15017424000) (15028224000) := by decide +kernel
  have hd : stepD (gridInterval (15017424000) (15028224000)) (gridInterval (757196322) (791290530)) = gridInterval (32948588) (34456953) := by decide +kernel
  have hX2 : mul (gridInterval (994857614) (1007441412)) (gridInterval (994857614) (1007441412)) = gridInterval (989741672) (1014938199) := by decide +kernel
  have hRAD : stepRad (gridInterval (989741672) (1014938199)) (gridInterval (1402566509) (1433176054)) (gridInterval (32948588) (34456953)) = gridInterval (249620020) (273815486) := by decide +kernel
  have hR : sqRoot (gridInterval (249620020) (273815486)) = gridInterval (499619875) (523273816) := by decide +kernel
  have hFX : stepFx (gridInterval (-168000000) (-132000000)) (gridInterval (994857614) (1007441412)) (gridInterval (989741672) (1014938199)) (gridInterval (1402566509) (1433176054)) (gridInterval (32948588) (34456953)) (gridInterval (499619875) (523273816)) = gridInterval (-142779920) (108207580) := by decide +kernel
  have hFP : stepFP (gridInterval (-168000000) (-132000000)) (gridInterval (994857614) (1007441412)) (gridInterval (989741672) (1014938199)) (gridInterval (1402566509) (1433176054)) (gridInterval (32948588) (34456953)) = gridInterval (1822142151) (2030947854) := by decide +kernel
  have hFZ : stepFz (gridInterval (-168000000) (-132000000)) (gridInterval (994857614) (1007441412)) (gridInterval (1402566509) (1433176054)) (gridInterval (757196322) (791290530)) (gridInterval (15017424000) (15028224000)) = gridInterval (-2191069079) (-1983299470) := by decide +kernel
  have hE : enclosure 209 8 checkpoint27 rates28 = (gridInterval (249620020) (273815486),gridBox (-142779920) (108207580) (1822142151) (2030947854) (-2191069079) (-1983299470)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check29 : validStep 217 8 checkpoint28 rates29=true ∧ advance 217 8 checkpoint28 rates29=checkpoint29 := by
  have hU : enlarged checkpoint28 8 rates29 = gridBox (994246494) (1007914243) (1409495077) (1441659846) (748512045) (783277333) := by decide +kernel
  have hP : velocityBox 217 8 = gridInterval (-136000000) (-100000000) := by decide +kernel
  have hPD : accelerationBox 217 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-136000000) (-100000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15010000000) (15018496000) := by decide +kernel
  have hd : stepD (gridInterval (15010000000) (15018496000)) (gridInterval (748512045) (783277333)) = gridInterval (33269214) (34834155) := by decide +kernel
  have hX2 : mul (gridInterval (994246494) (1007914243)) (gridInterval (994246494) (1007914243)) = gridInterval (988526090) (1015891122) := by decide +kernel
  have hRAD : stepRad (gridInterval (988526090) (1015891122)) (gridInterval (1409495077) (1441659846)) (gridInterval (33269214) (34834155)) = gridInterval (252358452) (277954213) := by decide +kernel
  have hR : sqRoot (gridInterval (252358452) (277954213)) = gridInterval (502352915) (527213632) := by decide +kernel
  have hFX : stepFx (gridInterval (-136000000) (-100000000)) (gridInterval (994246494) (1007914243)) (gridInterval (988526090) (1015891122)) (gridInterval (1409495077) (1441659846)) (gridInterval (33269214) (34834155)) (gridInterval (502352915) (527213632)) = gridInterval (-155971520) (108862107) := by decide +kernel
  have hFP : stepFP (gridInterval (-136000000) (-100000000)) (gridInterval (994246494) (1007914243)) (gridInterval (988526090) (1015891122)) (gridInterval (1409495077) (1441659846)) (gridInterval (33269214) (34834155)) = gridInterval (1912022102) (2126917658) := by decide +kernel
  have hFZ : stepFz (gridInterval (-136000000) (-100000000)) (gridInterval (994246494) (1007914243)) (gridInterval (1409495077) (1441659846)) (gridInterval (748512045) (783277333)) (gridInterval (15010000000) (15018496000)) = gridInterval (-2179784555) (-1968755224) := by decide +kernel
  have hE : enclosure 217 8 checkpoint28 rates29 = (gridInterval (252358452) (277954213),gridBox (-155971520) (108862107) (1912022102) (2126917658) (-2179784555) (-1968755224)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check30 : validStep 225 8 checkpoint29 rates30=true ∧ advance 225 8 checkpoint29 rates30=checkpoint30 := by
  have hU : enlarged checkpoint29 8 rates30 = gridBox (993582607) (1008389692) (1416743165) (1450567517) (739832906) (775362313) := by decide +kernel
  have hP : velocityBox 225 8 = gridInterval (-104000000) (-68000000) := by decide +kernel
  have hPD : accelerationBox 225 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-104000000) (-68000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15004624000) (15010816000) := by decide +kernel
  have hd : stepD (gridInterval (15004624000) (15010816000)) (gridInterval (739832906) (775362313)) = gridInterval (33596793) (35224772) := by decide +kernel
  have hX2 : mul (gridInterval (993582607) (1008389692)) (gridInterval (993582607) (1008389692)) = gridInterval (987206396) (1016849771) := by decide +kernel
  have hRAD : stepRad (gridInterval (987206396) (1016849771)) (gridInterval (1416743165) (1450567517)) (gridInterval (33596793) (35224772)) = gridInterval (255167676) (282251640) := by decide +kernel
  have hR : sqRoot (gridInterval (255167676) (282251640)) = gridInterval (505141243) (531273602) := by decide +kernel
  have hFX : stepFx (gridInterval (-104000000) (-68000000)) (gridInterval (993582607) (1008389692)) (gridInterval (987206396) (1016849771)) (gridInterval (1416743165) (1450567517)) (gridInterval (33596793) (35224772)) (gridInterval (505141243) (531273602)) = gridInterval (-170021204) (109176251) := by decide +kernel
  have hFP : stepFP (gridInterval (-104000000) (-68000000)) (gridInterval (993582607) (1008389692)) (gridInterval (987206396) (1016849771)) (gridInterval (1416743165) (1450567517)) (gridInterval (33596793) (35224772)) = gridInterval (2003028234) (2224225881) := by decide +kernel
  have hFZ : stepFz (gridInterval (-104000000) (-68000000)) (gridInterval (993582607) (1008389692)) (gridInterval (1416743165) (1450567517)) (gridInterval (739832906) (775362313)) (gridInterval (15004624000) (15010816000)) = gridInterval (-2168038813) (-1953475459) := by decide +kernel
  have hE : enclosure 225 8 checkpoint29 rates30 = (gridInterval (255167676) (282251640),gridBox (-170021204) (109176251) (2003028234) (2224225881) (-2168038813) (-1953475459)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check31 : validStep 233 8 checkpoint30 rates31=true ∧ advance 233 8 checkpoint30 rates31=checkpoint31 := by
  have hU : enlarged checkpoint30 8 rates31 = gridBox (992822522) (1008906398) (1424355277) (1459864421) (731200750) (767508412) := by decide +kernel
  have hP : velocityBox 233 8 = gridInterval (-72000000) (-36000000) := by decide +kernel
  have hPD : accelerationBox 233 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-72000000) (-36000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15001296000) (15005184000) := by decide +kernel
  have hd : stepD (gridInterval (15001296000) (15005184000)) (gridInterval (731200750) (767508412)) = gridInterval (33933066) (35627244) := by decide +kernel
  have hX2 : mul (gridInterval (992822522) (1008906398)) (gridInterval (992822522) (1008906398)) = gridInterval (985696560) (1017892120) := by decide +kernel
  have hRAD : stepRad (gridInterval (985696560) (1017892120)) (gridInterval (1424355277) (1459864421)) (gridInterval (33933066) (35627244)) = gridInterval (258039331) (286707923) := by decide +kernel
  have hR : sqRoot (gridInterval (258039331) (286707923)) = gridInterval (507975718) (535451140) := by decide +kernel
  have hFX : stepFx (gridInterval (-72000000) (-36000000)) (gridInterval (992822522) (1008906398)) (gridInterval (985696560) (1017892120)) (gridInterval (1424355277) (1459864421)) (gridInterval (33933066) (35627244)) (gridInterval (507975718) (535451140)) = gridInterval (-185274438) (109450336) := by decide +kernel
  have hFP : stepFP (gridInterval (-72000000) (-36000000)) (gridInterval (992822522) (1008906398)) (gridInterval (985696560) (1017892120)) (gridInterval (1424355277) (1459864421)) (gridInterval (33933066) (35627244)) = gridInterval (2095195331) (2322856802) := by decide +kernel
  have hFZ : stepFz (gridInterval (-72000000) (-36000000)) (gridInterval (992822522) (1008906398)) (gridInterval (1424355277) (1459864421)) (gridInterval (731200750) (767508412)) (gridInterval (15001296000) (15005184000)) = gridInterval (-2155760840) (-1937585586) := by decide +kernel
  have hE : enclosure 233 8 checkpoint30 rates31 = (gridInterval (258039331) (286707923),gridBox (-185274438) (109450336) (2095195331) (2322856802) (-2155760840) (-1937585586)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check32 : validStep 241 8 checkpoint31 rates32=true ∧ advance 241 8 checkpoint31 rates32=checkpoint32 := by
  have hU : enlarged checkpoint31 8 rates32 = gridBox (992041424) (1009384200) (1432336058) (1469555849) (722617706) (759718070) := by decide +kernel
  have hP : velocityBox 241 8 = gridInterval (-40000000) (-4000000) := by decide +kernel
  have hPD : accelerationBox 241 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-40000000) (-4000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15000016000) (15001600000) := by decide +kernel
  have hd : stepD (gridInterval (15000016000) (15001600000)) (gridInterval (722617706) (759718070)) = gridInterval (34278096) (36041810) := by decide +kernel
  have hX2 : mul (gridInterval (992041424) (1009384200)) (gridInterval (992041424) (1009384200)) = gridInterval (984146186) (1018856464) := by decide +kernel
  have hRAD : stepRad (gridInterval (984146186) (1018856464)) (gridInterval (1432336058) (1469555849)) (gridInterval (34278096) (36041810)) = gridInterval (261012697) (291269255) := by decide +kernel
  have hR : sqRoot (gridInterval (261012697) (291269255)) = gridInterval (510894017) (539693668) := by decide +kernel
  have hFX : stepFx (gridInterval (-40000000) (-4000000)) (gridInterval (992041424) (1009384200)) (gridInterval (984146186) (1018856464)) (gridInterval (1432336058) (1469555849)) (gridInterval (34278096) (36041810)) (gridInterval (510894017) (539693668)) = gridInterval (-201048862) (108775195) := by decide +kernel
  have hFP : stepFP (gridInterval (-40000000) (-4000000)) (gridInterval (992041424) (1009384200)) (gridInterval (984146186) (1018856464)) (gridInterval (1432336058) (1469555849)) (gridInterval (34278096) (36041810)) = gridInterval (2188744267) (2422612233) := by decide +kernel
  have hFZ : stepFz (gridInterval (-40000000) (-4000000)) (gridInterval (992041424) (1009384200)) (gridInterval (1432336058) (1469555849)) (gridInterval (722617706) (759718070)) (gridInterval (15000016000) (15001600000)) = gridInterval (-2142805966) (-1921275180) := by decide +kernel
  have hE : enclosure 241 8 checkpoint31 rates32 = (gridInterval (261012697) (291269255),gridBox (-201048862) (108775195) (2188744267) (2422612233) (-2142805966) (-1921275180)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check33 : validStep 249 8 checkpoint32 rates33=true ∧ advance 249 8 checkpoint32 rates33=checkpoint33 := by
  have hU : enlarged checkpoint32 8 rates33 = gridBox (991157228) (1009899301) (1440691035) (1479646298) (714126482) (751952970) := by decide +kernel
  have hP : velocityBox 249 8 = gridInterval (-8000000) (28000000) := by decide +kernel
  have hPD : accelerationBox 249 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (-8000000) (28000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (14999776000) (15000784000) := by decide +kernel
  have hd : stepD (gridInterval (14999776000) (15000784000)) (gridInterval (714126482) (751952970)) = gridInterval (34631512) (36468376) := by decide +kernel
  have hX2 : mul (gridInterval (991157228) (1009899301)) (gridInterval (991157228) (1009899301)) = gridInterval (982392650) (1019896599) := by decide +kernel
  have hRAD : stepRad (gridInterval (982392650) (1019896599)) (gridInterval (1440691035) (1479646298)) (gridInterval (34631512) (36468376)) = gridInterval (264034384) (295981034) := by decide +kernel
  have hR : sqRoot (gridInterval (264034384) (295981034)) = gridInterval (513842761) (544041390) := by decide +kernel
  have hFX : stepFx (gridInterval (-8000000) (28000000)) (gridInterval (991157228) (1009899301)) (gridInterval (982392650) (1019896599)) (gridInterval (1440691035) (1479646298)) (gridInterval (34631512) (36468376)) (gridInterval (513842761) (544041390)) = gridInterval (-220676623) (108011792) := by decide +kernel
  have hFP : stepFP (gridInterval (-8000000) (28000000)) (gridInterval (991157228) (1009899301)) (gridInterval (982392650) (1019896599)) (gridInterval (1440691035) (1479646298)) (gridInterval (34631512) (36468376)) = gridInterval (2283494464) (2526240450) := by decide +kernel
  have hFZ : stepFz (gridInterval (-8000000) (28000000)) (gridInterval (991157228) (1009899301)) (gridInterval (1440691035) (1479646298)) (gridInterval (714126482) (751952970)) (gridInterval (14999776000) (15000784000)) = gridInterval (-2130311759) (-1904529237) := by decide +kernel
  have hE : enclosure 249 8 checkpoint32 rates33 = (gridInterval (264034384) (295981034),gridBox (-220676623) (108011792) (2283494464) (2526240450) (-2130311759) (-1904529237)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check34 : validStep 257 8 checkpoint33 rates34=true ∧ advance 257 8 checkpoint33 rates34=checkpoint34 := by
  have hU : enlarged checkpoint33 8 rates34 = gridBox (990194521) (1010411349) (1449385012) (1490191260) (705645234) (744294854) := by decide +kernel
  have hP : velocityBox 257 8 = gridInterval (24000000) (60000000) := by decide +kernel
  have hPD : accelerationBox 257 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (24000000) (60000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15000576000) (15003600000) := by decide +kernel
  have hd : stepD (gridInterval (15000576000) (15003600000)) (gridInterval (705645234) (744294854)) = gridInterval (34989713) (36913628) := by decide +kernel
  have hX2 : mul (gridInterval (990194521) (1010411349)) (gridInterval (990194521) (1010411349)) = gridInterval (980485189) (1020931095) := by decide +kernel
  have hRAD : stepRad (gridInterval (980485189) (1020931095)) (gridInterval (1449385012) (1490191260)) (gridInterval (34989713) (36913628)) = gridInterval (267087961) (300840670) := by decide +kernel
  have hR : sqRoot (gridInterval (267087961) (300840670)) = gridInterval (516805534) (548489444) := by decide +kernel
  have hFX : stepFx (gridInterval (24000000) (60000000)) (gridInterval (990194521) (1010411349)) (gridInterval (980485189) (1020931095)) (gridInterval (1449385012) (1490191260)) (gridInterval (34989713) (36913628)) (gridInterval (516805534) (548489444)) = gridInterval (-242025188) (109259765) := by decide +kernel
  have hFP : stepFP (gridInterval (24000000) (60000000)) (gridInterval (990194521) (1010411349)) (gridInterval (980485189) (1020931095)) (gridInterval (1449385012) (1490191260)) (gridInterval (34989713) (36913628)) = gridInterval (2377062041) (2632009527) := by decide +kernel
  have hFZ : stepFz (gridInterval (24000000) (60000000)) (gridInterval (990194521) (1010411349)) (gridInterval (1449385012) (1490191260)) (gridInterval (705645234) (744294854)) (gridInterval (15000576000) (15003600000)) = gridInterval (-2117641921) (-1886217847) := by decide +kernel
  have hE : enclosure 257 8 checkpoint33 rates34 = (gridInterval (267087961) (300840670),gridBox (-242025188) (109259765) (2377062041) (2632009527) (-2117641921) (-1886217847)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check35 : validStep 265 8 checkpoint34 rates35=true ∧ advance 265 8 checkpoint34 rates35=checkpoint35 := by
  have hU : enlarged checkpoint34 8 rates35 = gridBox (989106420) (1010968389) (1458493260) (1501119299) (697214666) (736709983) := by decide +kernel
  have hP : velocityBox 265 8 = gridInterval (56000000) (92000000) := by decide +kernel
  have hPD : accelerationBox 265 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (56000000) (92000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15003136000) (15008464000) := by decide +kernel
  have hd : stepD (gridInterval (15003136000) (15008464000)) (gridInterval (697214666) (736709983)) = gridInterval (35355985) (37372081) := by decide +kernel
  have hX2 : mul (gridInterval (989106420) (1010968389)) (gridInterval (989106420) (1010968389)) = gridInterval (978331510) (1022057084) := by decide +kernel
  have hRAD : stepRad (gridInterval (978331510) (1022057084)) (gridInterval (1458493260) (1501119299)) (gridInterval (35355985) (37372081)) = gridInterval (270177096) (305837770) := by decide +kernel
  have hR : sqRoot (gridInterval (270177096) (305837770)) = gridInterval (519785625) (553026013) := by decide +kernel
  have hFX : stepFx (gridInterval (56000000) (92000000)) (gridInterval (989106420) (1010968389)) (gridInterval (978331510) (1022057084)) (gridInterval (1458493260) (1501119299)) (gridInterval (35355985) (37372081)) (gridInterval (519785625) (553026013)) = gridInterval (-265080555) (111532946) := by decide +kernel
  have hFP : stepFP (gridInterval (56000000) (92000000)) (gridInterval (989106420) (1010968389)) (gridInterval (978331510) (1022057084)) (gridInterval (1458493260) (1501119299)) (gridInterval (35355985) (37372081)) = gridInterval (2470726316) (2739518988) := by decide +kernel
  have hFZ : stepFz (gridInterval (56000000) (92000000)) (gridInterval (989106420) (1010968389)) (gridInterval (1458493260) (1501119299)) (gridInterval (697214666) (736709983)) (gridInterval (15003136000) (15008464000)) = gridInterval (-2104572721) (-1867069386) := by decide +kernel
  have hE : enclosure 265 8 checkpoint34 rates35 = (gridInterval (270177096) (305837770),gridBox (-265080555) (111532946) (2470726316) (2739518988) (-2104572721) (-1867069386)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check36 : validStep 273 8 checkpoint35 rates36=true ∧ advance 273 8 checkpoint35 rates36=checkpoint36 := by
  have hU : enlarged checkpoint35 8 rates36 = gridBox (987966097) (1011494521) (1467936165) (1512517375) (688876375) (729161706) := by decide +kernel
  have hP : velocityBox 273 8 = gridInterval (88000000) (124000000) := by decide +kernel
  have hPD : accelerationBox 273 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (88000000) (124000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15007744000) (15015376000) := by decide +kernel
  have hd : stepD (gridInterval (15007744000) (15015376000)) (gridInterval (688876375) (729161706)) = gridInterval (35732958) (37841871) := by decide +kernel
  have hX2 : mul (gridInterval (987966097) (1011494521)) (gridInterval (987966097) (1011494521)) = gridInterval (976077008) (1023121167) := by decide +kernel
  have hRAD : stepRad (gridInterval (976077008) (1023121167)) (gridInterval (1467936165) (1512517375)) (gridInterval (35732958) (37841871)) = gridInterval (273303628) (310952234) := by decide +kernel
  have hR : sqRoot (gridInterval (273303628) (310952234)) = gridInterval (522784494) (557630912) := by decide +kernel
  have hFX : stepFx (gridInterval (88000000) (124000000)) (gridInterval (987966097) (1011494521)) (gridInterval (976077008) (1023121167)) (gridInterval (1467936165) (1512517375)) (gridInterval (35732958) (37841871)) (gridInterval (522784494) (557630912)) = gridInterval (-289227240) (113454777) := by decide +kernel
  have hFP : stepFP (gridInterval (88000000) (124000000)) (gridInterval (987966097) (1011494521)) (gridInterval (976077008) (1023121167)) (gridInterval (1467936165) (1512517375)) (gridInterval (35732958) (37841871)) = gridInterval (2565134551) (2848843422) := by decide +kernel
  have hFZ : stepFz (gridInterval (88000000) (124000000)) (gridInterval (987966097) (1011494521)) (gridInterval (1467936165) (1512517375)) (gridInterval (688876375) (729161706)) (gridInterval (15007744000) (15015376000)) = gridInterval (-2090986191) (-1847568719) := by decide +kernel
  have hE : enclosure 273 8 checkpoint35 rates36 = (gridInterval (273303628) (310952234),gridBox (-289227240) (113454777) (2565134551) (2848843422) (-2090986191) (-1847568719)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check37 : validStep 281 8 checkpoint36 rates37=true ∧ advance 281 8 checkpoint36 rates37=checkpoint37 := by
  have hU : enlarged checkpoint36 8 rates37 = gridBox (986689188) (1012068341) (1477756703) (1524352749) (680552430) (721731432) := by decide +kernel
  have hP : velocityBox 281 8 = gridInterval (120000000) (156000000) := by decide +kernel
  have hPD : accelerationBox 281 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (120000000) (156000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15014400000) (15024336000) := by decide +kernel
  have hd : stepD (gridInterval (15014400000) (15024336000)) (gridInterval (680552430) (721731432)) = gridInterval (36116838) (38327577) := by decide +kernel
  have hX2 : mul (gridInterval (986689188) (1012068341)) (gridInterval (986689188) (1012068341)) = gridInterval (973555553) (1024282327) := by decide +kernel
  have hRAD : stepRad (gridInterval (973555553) (1024282327)) (gridInterval (1477756703) (1524352749)) (gridInterval (36116838) (38327577)) = gridInterval (276421589) (316219756) := by decide +kernel
  have hR : sqRoot (gridInterval (276421589) (316219756)) = gridInterval (525758108) (562334204) := by decide +kernel
  have hFX : stepFx (gridInterval (120000000) (156000000)) (gridInterval (986689188) (1012068341)) (gridInterval (973555553) (1024282327)) (gridInterval (1477756703) (1524352749)) (gridInterval (36116838) (38327577)) (gridInterval (525758108) (562334204)) = gridInterval (-315342133) (115854399) := by decide +kernel
  have hFP : stepFP (gridInterval (120000000) (156000000)) (gridInterval (986689188) (1012068341)) (gridInterval (973555553) (1024282327)) (gridInterval (1477756703) (1524352749)) (gridInterval (36116838) (38327577)) = gridInterval (2660153151) (2960143923) := by decide +kernel
  have hFZ : stepFz (gridInterval (120000000) (156000000)) (gridInterval (986689188) (1012068341)) (gridInterval (1477756703) (1524352749)) (gridInterval (680552430) (721731432)) (gridInterval (15014400000) (15024336000)) = gridInterval (-2077241280) (-1827432789) := by decide +kernel
  have hE : enclosure 281 8 checkpoint36 rates37 = (gridInterval (276421589) (316219756),gridBox (-315342133) (115854399) (2660153151) (2960143923) (-2077241280) (-1827432789)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check38 : validStep 289 8 checkpoint37 rates38=true ∧ advance 289 8 checkpoint37 rates38=checkpoint38 := by
  have hU : enlarged checkpoint37 8 rates38 = gridBox (985307819) (1012651759) (1487917315) (1536673325) (672283464) (714381701) := by decide +kernel
  have hP : velocityBox 289 8 = gridInterval (152000000) (188000000) := by decide +kernel
  have hPD : accelerationBox 289 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (152000000) (188000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15023104000) (15035344000) := by decide +kernel
  have hd : stepD (gridInterval (15023104000) (15035344000)) (gridInterval (672283464) (714381701)) = gridInterval (36509567) (38827423) := by decide +kernel
  have hX2 : mul (gridInterval (985307819) (1012651759)) (gridInterval (985307819) (1012651759)) = gridInterval (970831498) (1025463586) := by decide +kernel
  have hRAD : stepRad (gridInterval (970831498) (1025463586)) (gridInterval (1487917315) (1536673325)) (gridInterval (36509567) (38827423)) = gridInterval (279527295) (321627029) := by decide +kernel
  have hR : sqRoot (gridInterval (279527295) (321627029)) = gridInterval (528703409) (567121706) := by decide +kernel
  have hFX : stepFx (gridInterval (152000000) (188000000)) (gridInterval (985307819) (1012651759)) (gridInterval (970831498) (1025463586)) (gridInterval (1487917315) (1536673325)) (gridInterval (36509567) (38827423)) (gridInterval (528703409) (567121706)) = gridInterval (-343148843) (118425028) := by decide +kernel
  have hFP : stepFP (gridInterval (152000000) (188000000)) (gridInterval (985307819) (1012651759)) (gridInterval (970831498) (1025463586)) (gridInterval (1487917315) (1536673325)) (gridInterval (36509567) (38827423)) = gridInterval (2755715344) (3073483759) := by decide +kernel
  have hFZ : stepFz (gridInterval (152000000) (188000000)) (gridInterval (985307819) (1012651759)) (gridInterval (1487917315) (1536673325)) (gridInterval (672283464) (714381701)) (gridInterval (15023104000) (15035344000)) = gridInterval (-2063231223) (-1806817771) := by decide +kernel
  have hE : enclosure 289 8 checkpoint37 rates38 = (gridInterval (279527295) (321627029),gridBox (-343148843) (118425028) (2755715344) (3073483759) (-2063231223) (-1806817771)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check39 : validStep 297 8 checkpoint38 rates39=true ∧ advance 297 8 checkpoint38 rates39=checkpoint39 := by
  have hU : enlarged checkpoint38 8 rates39 = gridBox (983855223) (1013205460) (1498500176) (1549407261) (664110539) (707074430) := by decide +kernel
  have hP : velocityBox 297 8 = gridInterval (184000000) (220000000) := by decide +kernel
  have hPD : accelerationBox 297 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (184000000) (220000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15033856000) (15048400000) := by decide +kernel
  have hd : stepD (gridInterval (15033856000) (15048400000)) (gridInterval (664110539) (707074430)) = gridInterval (36913288) (39339377) := by decide +kernel
  have hX2 : mul (gridInterval (983855223) (1013205460)) (gridInterval (983855223) (1013205460)) = gridInterval (967971099) (1026585305) := by decide +kernel
  have hRAD : stepRad (gridInterval (967971099) (1026585305)) (gridInterval (1498500176) (1549407261)) (gridInterval (36913288) (39339377)) = gridInterval (282671771) (327105544) := by decide +kernel
  have hR : sqRoot (gridInterval (282671771) (327105544)) = gridInterval (531668854) (571931416) := by decide +kernel
  have hFX : stepFx (gridInterval (184000000) (220000000)) (gridInterval (983855223) (1013205460)) (gridInterval (967971099) (1026585305)) (gridInterval (1498500176) (1549407261)) (gridInterval (36913288) (39339377)) (gridInterval (531668854) (571931416)) = gridInterval (-372029012) (120517719) := by decide +kernel
  have hFP : stepFP (gridInterval (184000000) (220000000)) (gridInterval (983855223) (1013205460)) (gridInterval (967971099) (1026585305)) (gridInterval (1498500176) (1549407261)) (gridInterval (36913288) (39339377)) = gridInterval (2852136113) (3188528696) := by decide +kernel
  have hFZ : stepFz (gridInterval (184000000) (220000000)) (gridInterval (983855223) (1013205460)) (gridInterval (1498500176) (1549407261)) (gridInterval (664110539) (707074430)) (gridInterval (15033856000) (15048400000)) = gridInterval (-2048689700) (-1786014958) := by decide +kernel
  have hE : enclosure 297 8 checkpoint38 rates39 = (gridInterval (282671771) (327105544),gridBox (-372029012) (120517719) (2852136113) (3188528696) (-2048689700) (-1786014958)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check40 : validStep 305 8 checkpoint39 rates40=true ∧ advance 305 8 checkpoint39 rates40=checkpoint40 := by
  have hU : enlarged checkpoint39 8 rates40 = gridBox (982207106) (1013847531) (1509428720) (1562641376) (655955780) (699890371) := by decide +kernel
  have hP : velocityBox 305 8 = gridInterval (216000000) (252000000) := by decide +kernel
  have hPD : accelerationBox 305 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (216000000) (252000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15046656000) (15063504000) := by decide +kernel
  have hd : stepD (gridInterval (15046656000) (15063504000)) (gridInterval (655955780) (699890371)) = gridInterval (37323937) (39868426) := by decide +kernel
  have hX2 : mul (gridInterval (982207106) (1013847531)) (gridInterval (982207106) (1013847531)) = gridInterval (964730799) (1027886817) := by decide +kernel
  have hRAD : stepRad (gridInterval (964730799) (1027886817)) (gridInterval (1509428720) (1562641376)) (gridInterval (37323937) (39868426)) = gridInterval (285725998) (332774835) := by decide +kernel
  have hR : sqRoot (gridInterval (285725998) (332774835)) = gridInterval (534533439) (576866393) := by decide +kernel
  have hFX : stepFx (gridInterval (216000000) (252000000)) (gridInterval (982207106) (1013847531)) (gridInterval (964730799) (1027886817)) (gridInterval (1509428720) (1562641376)) (gridInterval (37323937) (39868426)) (gridInterval (534533439) (576866393)) = gridInterval (-403663257) (123764604) := by decide +kernel
  have hFP : stepFP (gridInterval (216000000) (252000000)) (gridInterval (982207106) (1013847531)) (gridInterval (964730799) (1027886817)) (gridInterval (1509428720) (1562641376)) (gridInterval (37323937) (39868426)) = gridInterval (2948740214) (3305998651) := by decide +kernel
  have hFZ : stepFz (gridInterval (216000000) (252000000)) (gridInterval (982207106) (1013847531)) (gridInterval (1509428720) (1562641376)) (gridInterval (655955780) (699890371)) (gridInterval (15046656000) (15063504000)) = gridInterval (-2034201554) (-1764544214) := by decide +kernel
  have hE : enclosure 305 8 checkpoint39 rates40 = (gridInterval (285725998) (332774835),gridBox (-403663257) (123764604) (2948740214) (3305998651) (-2034201554) (-1764544214)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check41 : validStep 313 8 checkpoint40 rates41=true ∧ advance 313 8 checkpoint40 rates41=checkpoint41 := by
  have hU : enlarged checkpoint40 8 rates41 = gridBox (980472452) (1014462590) (1520743680) (1576345371) (647898973) (692752195) := by decide +kernel
  have hP : velocityBox 313 8 = gridInterval (248000000) (284000000) := by decide +kernel
  have hPD : accelerationBox 313 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (248000000) (284000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15061504000) (15080656000) := by decide +kernel
  have hd : stepD (gridInterval (15061504000) (15080656000)) (gridInterval (647898973) (692752195)) = gridInterval (37745725) (40410156) := by decide +kernel
  have hX2 : mul (gridInterval (980472452) (1014462590)) (gridInterval (980472452) (1014462590)) = gridInterval (961326229) (1029134347) := by decide +kernel
  have hRAD : stepRad (gridInterval (961326229) (1029134347)) (gridInterval (1520743680) (1576345371)) (gridInterval (37745725) (40410156)) = gridInterval (288773890) (338527666) := by decide +kernel
  have hR : sqRoot (gridInterval (288773890) (338527666)) = gridInterval (537376860) (581831304) := by decide +kernel
  have hFX : stepFx (gridInterval (248000000) (284000000)) (gridInterval (980472452) (1014462590)) (gridInterval (961326229) (1029134347)) (gridInterval (1520743680) (1576345371)) (gridInterval (37745725) (40410156)) (gridInterval (537376860) (581831304)) = gridInterval (-436638561) (126734556) := by decide +kernel
  have hFP : stepFP (gridInterval (248000000) (284000000)) (gridInterval (980472452) (1014462590)) (gridInterval (961326229) (1029134347)) (gridInterval (1520743680) (1576345371)) (gridInterval (37745725) (40410156)) = gridInterval (3045957118) (3425416967) := by decide +kernel
  have hFZ : stepFz (gridInterval (248000000) (284000000)) (gridInterval (980472452) (1014462590)) (gridInterval (1520743680) (1576345371)) (gridInterval (647898973) (692752195)) (gridInterval (15061504000) (15080656000)) = gridInterval (-2019295829) (-1742885544) := by decide +kernel
  have hE : enclosure 313 8 checkpoint40 rates41 = (gridInterval (288773890) (338527666),gridBox (-436638561) (126734556) (3045957118) (3425416967) (-2019295829) (-1742885544)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check42 : validStep 321 8 checkpoint41 rates42=true ∧ advance 321 8 checkpoint41 rates42=checkpoint42 := by
  have hU : enlarged checkpoint41 8 rates42 = gridBox (978605897) (1015089529) (1532447508) (1590527039) (639861789) (685740653) := by decide +kernel
  have hP : velocityBox 321 8 = gridInterval (280000000) (316000000) := by decide +kernel
  have hPD : accelerationBox 321 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (280000000) (316000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15078400000) (15099856000) := by decide +kernel
  have hd : stepD (gridInterval (15078400000) (15099856000)) (gridInterval (639861789) (685740653)) = gridInterval (38174452) (40969836) := by decide +kernel
  have hX2 : mul (gridInterval (978605897) (1015089529)) (gridInterval (978605897) (1015089529)) = gridInterval (957669501) (1030406752) := by decide +kernel
  have hRAD : stepRad (gridInterval (957669501) (1030406752)) (gridInterval (1532447508) (1590527039)) (gridInterval (38174452) (40969836)) = gridInterval (291771570) (344392480) := by decide +kernel
  have hR : sqRoot (gridInterval (291771570) (344392480)) = gridInterval (540158837) (586849623) := by decide +kernel
  have hFX : stepFx (gridInterval (280000000) (316000000)) (gridInterval (978605897) (1015089529)) (gridInterval (957669501) (1030406752)) (gridInterval (1532447508) (1590527039)) (gridInterval (38174452) (40969836)) (gridInterval (540158837) (586849623)) = gridInterval (-471503010) (129941491) := by decide +kernel
  have hFP : stepFP (gridInterval (280000000) (316000000)) (gridInterval (978605897) (1015089529)) (gridInterval (957669501) (1030406752)) (gridInterval (1532447508) (1590527039)) (gridInterval (38174452) (40969836)) = gridInterval (3143590014) (3546986871) := by decide +kernel
  have hFZ : stepFz (gridInterval (280000000) (316000000)) (gridInterval (978605897) (1015089529)) (gridInterval (1532447508) (1590527039)) (gridInterval (639861789) (685740653)) (gridInterval (15078400000) (15099856000)) = gridInterval (-2004306751) (-1720780279) := by decide +kernel
  have hE : enclosure 321 8 checkpoint41 rates42 = (gridInterval (291771570) (344392480),gridBox (-471503010) (129941491) (3143590014) (3546986871) (-2004306751) (-1720780279)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check43 : validStep 329 8 checkpoint42 rates43=true ∧ advance 329 8 checkpoint42 rates43=checkpoint43 := by
  have hU : enlarged checkpoint42 8 rates43 = gridBox (976559884) (1015769295) (1544541868) (1605194987) (631924561) (678777532) := by decide +kernel
  have hP : velocityBox 329 8 = gridInterval (312000000) (348000000) := by decide +kernel
  have hPD : accelerationBox 329 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (312000000) (348000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15097344000) (15121104000) := by decide +kernel
  have hd : stepD (gridInterval (15097344000) (15121104000)) (gridInterval (631924561) (678777532)) = gridInterval (38614506) (41542814) := by decide +kernel
  have hX2 : mul (gridInterval (976559884) (1015769295)) (gridInterval (976559884) (1015769295)) = gridInterval (953669207) (1031787261) := by decide +kernel
  have hRAD : stepRad (gridInterval (953669207) (1031787261)) (gridInterval (1544541868) (1605194987)) (gridInterval (38614506) (41542814)) = gridInterval (294681682) (350392739) := by decide +kernel
  have hR : sqRoot (gridInterval (294681682) (350392739)) = gridInterval (542845909) (591939811) := by decide +kernel
  have hFX : stepFx (gridInterval (312000000) (348000000)) (gridInterval (976559884) (1015769295)) (gridInterval (953669207) (1031787261)) (gridInterval (1544541868) (1605194987)) (gridInterval (38614506) (41542814)) (gridInterval (542845909) (591939811)) = gridInterval (-508788256) (133880253) := by decide +kernel
  have hFP : stepFP (gridInterval (312000000) (348000000)) (gridInterval (976559884) (1015769295)) (gridInterval (953669207) (1031787261)) (gridInterval (1544541868) (1605194987)) (gridInterval (38614506) (41542814)) = gridInterval (3241415566) (3670933256) := by decide +kernel
  have hFZ : stepFz (gridInterval (312000000) (348000000)) (gridInterval (976559884) (1015769295)) (gridInterval (1544541868) (1605194987)) (gridInterval (631924561) (678777532)) (gridInterval (15097344000) (15121104000)) = gridInterval (-1989098198) (-1698405222) := by decide +kernel
  have hE : enclosure 329 8 checkpoint42 rates43 = (gridInterval (294681682) (350392739),gridBox (-508788256) (133880253) (3241415566) (3670933256) (-1989098198) (-1698405222)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check44 : validStep 337 8 checkpoint43 rates44=true ∧ advance 337 8 checkpoint43 rates44=checkpoint44 := by
  have hU : enlarged checkpoint43 8 rates44 = gridBox (974364730) (1016464817) (1556987530) (1620398721) (624008168) (671943912) := by decide +kernel
  have hP : velocityBox 337 8 = gridInterval (344000000) (380000000) := by decide +kernel
  have hPD : accelerationBox 337 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (344000000) (380000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15118336000) (15144400000) := by decide +kernel
  have hd : stepD (gridInterval (15118336000) (15144400000)) (gridInterval (624008168) (671943912)) = gridInterval (39061456) (42134644) := by decide +kernel
  have hX2 : mul (gridInterval (974364730) (1016464817)) (gridInterval (974364730) (1016464817)) = gridInterval (949386627) (1033200725) := by decide +kernel
  have hRAD : stepRad (gridInterval (949386627) (1033200725)) (gridInterval (1556987530) (1620398721)) (gridInterval (39061456) (42134644)) = gridInterval (297493324) (356517979) := by decide +kernel
  have hR : sqRoot (gridInterval (297493324) (356517979)) = gridInterval (545429485) (597091266) := by decide +kernel
  have hFX : stepFx (gridInterval (344000000) (380000000)) (gridInterval (974364730) (1016464817)) (gridInterval (949386627) (1033200725)) (gridInterval (1556987530) (1620398721)) (gridInterval (39061456) (42134644)) (gridInterval (545429485) (597091266)) = gridInterval (-548249974) (138286648) := by decide +kernel
  have hFP : stepFP (gridInterval (344000000) (380000000)) (gridInterval (974364730) (1016464817)) (gridInterval (949386627) (1033200725)) (gridInterval (1556987530) (1620398721)) (gridInterval (39061456) (42134644)) = gridInterval (3339355583) (3797315670) := by decide +kernel
  have hFZ : stepFz (gridInterval (344000000) (380000000)) (gridInterval (974364730) (1016464817)) (gridInterval (1556987530) (1620398721)) (gridInterval (624008168) (671943912)) (gridInterval (15118336000) (15144400000)) = gridInterval (-1973911981) (-1675588077) := by decide +kernel
  have hE : enclosure 337 8 checkpoint43 rates44 = (gridInterval (297493324) (356517979),gridBox (-548249974) (138286648) (3339355583) (3797315670) (-1973911981) (-1675588077)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check45 : validStep 345 8 checkpoint44 rates45=true ∧ advance 345 8 checkpoint44 rates45=checkpoint45 := by
  have hU : enlarged checkpoint44 8 rates45 = gridBox (972011730) (1017177964) (1569824952) (1636107984) (616192520) (665161560) := by decide +kernel
  have hP : velocityBox 345 8 = gridInterval (376000000) (412000000) := by decide +kernel
  have hPD : accelerationBox 345 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (376000000) (412000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15141376000) (15169744000) := by decide +kernel
  have hd : stepD (gridInterval (15141376000) (15169744000)) (gridInterval (616192520) (665161560)) = gridInterval (39519884) (42740481) := by decide +kernel
  have hX2 : mul (gridInterval (972011730) (1017177964)) (gridInterval (972011730) (1017177964)) = gridInterval (944806803) (1034651011) := by decide +kernel
  have hRAD : stepRad (gridInterval (944806803) (1034651011)) (gridInterval (1569824952) (1636107984)) (gridInterval (39519884) (42740481)) = gridInterval (300211444) (362745600) := by decide +kernel
  have hR : sqRoot (gridInterval (300211444) (362745600)) = gridInterval (547915544) (602283655) := by decide +kernel
  have hFX : stepFx (gridInterval (376000000) (412000000)) (gridInterval (972011730) (1017177964)) (gridInterval (944806803) (1034651011)) (gridInterval (1569824952) (1636107984)) (gridInterval (39519884) (42740481)) (gridInterval (547915544) (602283655)) = gridInterval (-589850152) (143094846) := by decide +kernel
  have hFP : stepFP (gridInterval (376000000) (412000000)) (gridInterval (972011730) (1017177964)) (gridInterval (944806803) (1034651011)) (gridInterval (1569824952) (1636107984)) (gridInterval (39519884) (42740481)) = gridInterval (3437443163) (3926076886) := by decide +kernel
  have hFZ : stepFz (gridInterval (376000000) (412000000)) (gridInterval (972011730) (1017177964)) (gridInterval (1569824952) (1636107984)) (gridInterval (616192520) (665161560)) (gridInterval (15141376000) (15169744000)) = gridInterval (-1958493241) (-1652605909) := by decide +kernel
  have hE : enclosure 345 8 checkpoint44 rates45 = (gridInterval (300211444) (362745600),gridBox (-589850152) (143094846) (3437443163) (3926076886) (-1958493241) (-1652605909)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check46 : validStep 353 8 checkpoint45 rates46=true ∧ advance 353 8 checkpoint45 rates46=checkpoint46 := by
  have hU : enlarged checkpoint45 8 rates46 = gridBox (969452329) (1017950344) (1583054724) (1652332292) (608398547) (658511137) := by decide +kernel
  have hP : velocityBox 353 8 = gridInterval (408000000) (444000000) := by decide +kernel
  have hPD : accelerationBox 353 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (408000000) (444000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15166464000) (15197136000) := by decide +kernel
  have hd : stepD (gridInterval (15166464000) (15197136000)) (gridInterval (608398547) (658511137)) = gridInterval (39985138) (43366183) := by decide +kernel
  have hX2 : mul (gridInterval (969452329) (1017950344)) (gridInterval (969452329) (1017950344)) = gridInterval (939837818) (1036222903) := by decide +kernel
  have hRAD : stepRad (gridInterval (939837818) (1036222903)) (gridInterval (1583054724) (1652332292)) (gridInterval (39985138) (43366183)) = gridInterval (302785387) (369110336) := by decide +kernel
  have hR : sqRoot (gridInterval (302785387) (369110336)) = gridInterval (550259381) (607544514) := by decide +kernel
  have hFX : stepFx (gridInterval (408000000) (444000000)) (gridInterval (969452329) (1017950344)) (gridInterval (939837818) (1036222903)) (gridInterval (1583054724) (1652332292)) (gridInterval (39985138) (43366183)) (gridInterval (550259381) (607544514)) = gridInterval (-634195030) (148886650) := by decide +kernel
  have hFP : stepFP (gridInterval (408000000) (444000000)) (gridInterval (969452329) (1017950344)) (gridInterval (939837818) (1036222903)) (gridInterval (1583054724) (1652332292)) (gridInterval (39985138) (43366183)) = gridInterval (3535394683) (4057501820) := by decide +kernel
  have hFZ : stepFz (gridInterval (408000000) (444000000)) (gridInterval (969452329) (1017950344)) (gridInterval (1583054724) (1652332292)) (gridInterval (608398547) (658511137)) (gridInterval (15166464000) (15197136000)) = gridInterval (-1943174745) (-1629201128) := by decide +kernel
  have hE : enclosure 353 8 checkpoint45 rates46 = (gridInterval (302785387) (369110336),gridBox (-634195030) (148886650) (3535394683) (4057501820) (-1943174745) (-1629201128)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check47 : validStep 361 8 checkpoint46 rates47=true ∧ advance 361 8 checkpoint46 rates47=checkpoint47 := by
  have hU : enlarged checkpoint46 8 rates47 = gridBox (966755548) (1018705891) (1596676302) (1669082300) (600705848) (651914333) := by decide +kernel
  have hP : velocityBox 361 8 = gridInterval (440000000) (476000000) := by decide +kernel
  have hPD : accelerationBox 361 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (440000000) (476000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15193600000) (15226576000) := by decide +kernel
  have hd : stepD (gridInterval (15193600000) (15226576000)) (gridInterval (600705848) (651914333)) = gridInterval (40462030) (44006617) := by decide +kernel
  have hX2 : mul (gridInterval (966755548) (1018705891)) (gridInterval (966755548) (1018705891)) = gridInterval (934616289) (1037761693) := by decide +kernel
  have hRAD : stepRad (gridInterval (934616289) (1037761693)) (gridInterval (1596676302) (1669082300)) (gridInterval (40462030) (44006617)) = gridInterval (305258534) (375543809) := by decide +kernel
  have hR : sqRoot (gridInterval (305258534) (375543809)) = gridInterval (552502066) (612816294) := by decide +kernel
  have hFX : stepFx (gridInterval (440000000) (476000000)) (gridInterval (966755548) (1018705891)) (gridInterval (934616289) (1037761693)) (gridInterval (1596676302) (1669082300)) (gridInterval (40462030) (44006617)) (gridInterval (552502066) (612816294)) = gridInterval (-680395641) (154758803) := by decide +kernel
  have hFP : stepFP (gridInterval (440000000) (476000000)) (gridInterval (966755548) (1018705891)) (gridInterval (934616289) (1037761693)) (gridInterval (1596676302) (1669082300)) (gridInterval (40462030) (44006617)) = gridInterval (3633442641) (4191299333) := by decide +kernel
  have hFZ : stepFz (gridInterval (440000000) (476000000)) (gridInterval (966755548) (1018705891)) (gridInterval (1596676302) (1669082300)) (gridInterval (600705848) (651914333)) (gridInterval (15193600000) (15226576000)) = gridInterval (-1927614851) (-1605726787) := by decide +kernel
  have hE : enclosure 361 8 checkpoint46 rates47 = (gridInterval (305258534) (375543809),gridBox (-680395641) (154758803) (3633442641) (4191299333) (-1927614851) (-1605726787)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check48 : validStep 369 8 checkpoint47 rates48=true ∧ advance 369 8 checkpoint47 rates48=checkpoint48 := by
  have hU : enlarged checkpoint47 8 rates48 = gridBox (963833965) (1019524927) (1610650072) (1686407498) (593035388) (645451426) := by decide +kernel
  have hP : velocityBox 369 8 = gridInterval (472000000) (508000000) := by decide +kernel
  have hPD : accelerationBox 369 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (472000000) (508000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15222784000) (15258064000) := by decide +kernel
  have hd : stepD (gridInterval (15222784000) (15258064000)) (gridInterval (593035388) (645451426)) = gridInterval (40945665) (44667998) := by decide +kernel
  have hX2 : mul (gridInterval (963833965) (1019524927)) (gridInterval (963833965) (1019524927)) = gridInterval (928975912) (1039431077) := by decide +kernel
  have hRAD : stepRad (gridInterval (928975912) (1039431077)) (gridInterval (1610650072) (1686407498)) (gridInterval (40945665) (44667998)) = gridInterval (307537125) (382127221) := by decide +kernel
  have hR : sqRoot (gridInterval (307537125) (382127221)) = gridInterval (554560298) (618164397) := by decide +kernel
  have hFX : stepFx (gridInterval (472000000) (508000000)) (gridInterval (963833965) (1019524927)) (gridInterval (928975912) (1039431077)) (gridInterval (1610650072) (1686407498)) (gridInterval (40945665) (44667998)) (gridInterval (554560298) (618164397)) = gridInterval (-729626122) (161862679) := by decide +kernel
  have hFP : stepFP (gridInterval (472000000) (508000000)) (gridInterval (963833965) (1019524927)) (gridInterval (928975912) (1039431077)) (gridInterval (1610650072) (1686407498)) (gridInterval (40945665) (44667998)) = gridInterval (3730995037) (4328082969) := by decide +kernel
  have hFZ : stepFz (gridInterval (472000000) (508000000)) (gridInterval (963833965) (1019524927)) (gridInterval (1610650072) (1686407498)) (gridInterval (593035388) (645451426)) (gridInterval (15222784000) (15258064000)) = gridInterval (-1912248879) (-1581837767) := by decide +kernel
  have hE : enclosure 369 8 checkpoint47 rates48 = (gridInterval (307537125) (382127221),gridBox (-729626122) (161862679) (3730995037) (4328082969) (-1912248879) (-1581837767)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check49 : validStep 377 8 checkpoint48 rates49=true ∧ advance 377 8 checkpoint48 rates49=checkpoint49 := by
  have hU : enlarged checkpoint48 8 rates49 = gridBox (960715460) (1020372378) (1625014052) (1704279830) (585466392) (639044075) := by decide +kernel
  have hP : velocityBox 377 8 = gridInterval (504000000) (540000000) := by decide +kernel
  have hPD : accelerationBox 377 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (504000000) (540000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15254016000) (15291600000) := by decide +kernel
  have hd : stepD (gridInterval (15254016000) (15291600000)) (gridInterval (585466392) (639044075)) = gridInterval (41441058) (45344916) := by decide +kernel
  have hX2 : mul (gridInterval (960715460) (1020372378)) (gridInterval (960715460) (1020372378)) = gridInterval (922974195) (1041159790) := by decide +kernel
  have hRAD : stepRad (gridInterval (922974195) (1041159790)) (gridInterval (1625014052) (1704279830)) (gridInterval (41441058) (45344916)) = gridInterval (309650070) (388809790) := by decide +kernel
  have hR : sqRoot (gridInterval (309650070) (388809790)) = gridInterval (556462101) (623546142) := by decide +kernel
  have hFX : stepFx (gridInterval (504000000) (540000000)) (gridInterval (960715460) (1020372378)) (gridInterval (922974195) (1041159790)) (gridInterval (1625014052) (1704279830)) (gridInterval (41441058) (45344916)) (gridInterval (556462101) (623546142)) = gridInterval (-781398516) (169697417) := by decide +kernel
  have hFP : stepFP (gridInterval (504000000) (540000000)) (gridInterval (960715460) (1020372378)) (gridInterval (922974195) (1041159790)) (gridInterval (1625014052) (1704279830)) (gridInterval (41441058) (45344916)) = gridInterval (3828217513) (4467633728) := by decide +kernel
  have hFZ : stepFz (gridInterval (504000000) (540000000)) (gridInterval (960715460) (1020372378)) (gridInterval (1625014052) (1704279830)) (gridInterval (585466392) (639044075)) (gridInterval (15254016000) (15291600000)) = gridInterval (-1896758833) (-1557858902) := by decide +kernel
  have hE : enclosure 377 8 checkpoint48 rates49 = (gridInterval (309650070) (388809790),gridBox (-781398516) (169697417) (3828217513) (4467633728) (-1896758833) (-1557858902)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check50 : validStep 385 8 checkpoint49 rates50=true ∧ advance 385 8 checkpoint49 rates50=checkpoint50 := by
  have hU : enlarged checkpoint49 8 rates50 = gridBox (957349865) (1021291168) (1639766922) (1722710365) (577919356) (632772640) := by decide +kernel
  have hP : velocityBox 385 8 = gridInterval (536000000) (572000000) := by decide +kernel
  have hPD : accelerationBox 385 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (536000000) (572000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15287296000) (15327184000) := by decide +kernel
  have hd : stepD (gridInterval (15287296000) (15327184000)) (gridInterval (577919356) (632772640)) = gridInterval (41943096) (46043965) := by decide +kernel
  have hX2 : mul (gridInterval (957349865) (1021291168)) (gridInterval (957349865) (1021291168)) = gridInterval (916518764) (1043035650) := by decide +kernel
  have hRAD : stepRad (gridInterval (916518764) (1043035650)) (gridInterval (1639766922) (1722710365)) (gridInterval (41943096) (46043965)) = gridInterval (311542458) (395630562) := by decide +kernel
  have hR : sqRoot (gridInterval (311542458) (395630562)) = gridInterval (558159885) (628991703) := by decide +kernel
  have hFX : stepFx (gridInterval (536000000) (572000000)) (gridInterval (957349865) (1021291168)) (gridInterval (916518764) (1043035650)) (gridInterval (1639766922) (1722710365)) (gridInterval (41943096) (46043965)) (gridInterval (558159885) (628991703)) = gridInterval (-836346291) (178886638) := by decide +kernel
  have hFP : stepFP (gridInterval (536000000) (572000000)) (gridInterval (957349865) (1021291168)) (gridInterval (916518764) (1043035650)) (gridInterval (1639766922) (1722710365)) (gridInterval (41943096) (46043965)) = gridInterval (3924757984) (4610302203) := by decide +kernel
  have hFZ : stepFz (gridInterval (536000000) (572000000)) (gridInterval (957349865) (1021291168)) (gridInterval (1639766922) (1722710365)) (gridInterval (577919356) (632772640)) (gridInterval (15287296000) (15327184000)) = gridInterval (-1881474869) (-1533534197) := by decide +kernel
  have hE : enclosure 385 8 checkpoint49 rates50 = (gridInterval (311542458) (395630562),gridBox (-836346291) (178886638) (3924757984) (4610302203) (-1881474869) (-1533534197)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check51 : validStep 393 8 checkpoint50 rates51=true ∧ advance 393 8 checkpoint50 rates51=checkpoint51 := by
  have hU : enlarged checkpoint50 8 rates51 = gridBox (953804479) (1022206715) (1654865953) (1741751574) (570473456) (626558504) := by decide +kernel
  have hP : velocityBox 393 8 = gridInterval (568000000) (604000000) := by decide +kernel
  have hPD : accelerationBox 393 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (568000000) (604000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15322624000) (15364816000) := by decide +kernel
  have hd : stepD (gridInterval (15322624000) (15364816000)) (gridInterval (570473456) (626558504)) = gridInterval (42456968) (46759468) := by decide +kernel
  have hX2 : mul (gridInterval (953804479) (1022206715)) (gridInterval (953804479) (1022206715)) = gridInterval (909742984) (1044906569) := by decide +kernel
  have hRAD : stepRad (gridInterval (909742984) (1044906569)) (gridInterval (1654865953) (1741751574)) (gridInterval (42456968) (46759468)) = gridInterval (313245343) (402532492) := by decide +kernel
  have hR : sqRoot (gridInterval (313245343) (402532492)) = gridInterval (559683252) (634454484) := by decide +kernel
  have hFX : stepFx (gridInterval (568000000) (604000000)) (gridInterval (953804479) (1022206715)) (gridInterval (909742984) (1044906569)) (gridInterval (1654865953) (1741751574)) (gridInterval (42456968) (46759468)) (gridInterval (559683252) (634454484)) = gridInterval (-893661505) (188617812) := by decide +kernel
  have hFP : stepFP (gridInterval (568000000) (604000000)) (gridInterval (953804479) (1022206715)) (gridInterval (909742984) (1044906569)) (gridInterval (1654865953) (1741751574)) (gridInterval (42456968) (46759468)) = gridInterval (4020746806) (4755891371) := by decide +kernel
  have hFZ : stepFz (gridInterval (568000000) (604000000)) (gridInterval (953804479) (1022206715)) (gridInterval (1654865953) (1741751574)) (gridInterval (570473456) (626558504)) (gridInterval (15322624000) (15364816000)) = gridInterval (-1866096821) (-1509175007) := by decide +kernel
  have hE : enclosure 393 8 checkpoint50 rates51 = (gridInterval (313245343) (402532492),gridBox (-893661505) (188617812) (4020746806) (4755891371) (-1866096821) (-1509175007)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check52 : validStep 401 8 checkpoint51 rates52=true ∧ advance 401 8 checkpoint51 rates52=checkpoint52 := by
  have hU : enlarged checkpoint51 8 rates52 = gridBox (949989832) (1023201187) (1670348940) (1761375140) (563089068) (620441804) := by decide +kernel
  have hP : velocityBox 401 8 = gridInterval (600000000) (636000000) := by decide +kernel
  have hPD : accelerationBox 401 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (600000000) (636000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15360000000) (15404496000) := by decide +kernel
  have hd : stepD (gridInterval (15360000000) (15404496000)) (gridInterval (563089068) (620441804)) = gridInterval (42980121) (47495004) := by decide +kernel
  have hX2 : mul (gridInterval (949989832) (1023201187)) (gridInterval (949989832) (1023201187)) = gridInterval (902480680) (1046940670) := by decide +kernel
  have hRAD : stepRad (gridInterval (902480680) (1046940670)) (gridInterval (1670348940) (1761375140)) (gridInterval (42980121) (47495004)) = gridInterval (314690975) (409572310) := by decide +kernel
  have hR : sqRoot (gridInterval (314690975) (409572310)) = gridInterval (560973239) (639978367) := by decide +kernel
  have hFX : stepFx (gridInterval (600000000) (636000000)) (gridInterval (949989832) (1023201187)) (gridInterval (902480680) (1046940670)) (gridInterval (1670348940) (1761375140)) (gridInterval (42980121) (47495004)) (gridInterval (560973239) (639978367)) = gridInterval (-954356189) (199897244) := by decide +kernel
  have hFP : stepFP (gridInterval (600000000) (636000000)) (gridInterval (949989832) (1023201187)) (gridInterval (902480680) (1046940670)) (gridInterval (1670348940) (1761375140)) (gridInterval (42980121) (47495004)) = gridInterval (4115740996) (4904851749) := by decide +kernel
  have hFZ : stepFz (gridInterval (600000000) (636000000)) (gridInterval (949989832) (1023201187)) (gridInterval (1670348940) (1761375140)) (gridInterval (563089068) (620441804)) (gridInterval (15360000000) (15404496000)) = gridInterval (-1850850506) (-1484615197) := by decide +kernel
  have hE : enclosure 401 8 checkpoint51 rates52 = (gridInterval (314690975) (409572310),gridBox (-954356189) (199897244) (4115740996) (4904851749) (-1850850506) (-1484615197)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check53 : validStep 409 8 checkpoint52 rates53=true ∧ advance 409 8 checkpoint52 rates53=checkpoint53 := by
  have hU : enlarged checkpoint52 8 rates53 = gridBox (945892407) (1024280776) (1686211903) (1781594547) (555725665) (614463344) := by decide +kernel
  have hP : velocityBox 409 8 = gridInterval (632000000) (668000000) := by decide +kernel
  have hPD : accelerationBox 409 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (632000000) (668000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15399424000) (15446224000) := by decide +kernel
  have hd : stepD (gridInterval (15399424000) (15446224000)) (gridInterval (555725665) (614463344)) = gridInterval (43509686) (48254684) := by decide +kernel
  have hX2 : mul (gridInterval (945892407) (1024280776)) (gridInterval (945892407) (1024280776)) = gridInterval (894712445) (1049151109) := by decide +kernel
  have hRAD : stepRad (gridInterval (894712445) (1049151109)) (gridInterval (1686211903) (1781594547)) (gridInterval (43509686) (48254684)) = gridInterval (315852773) (416758218) := by decide +kernel
  have hR : sqRoot (gridInterval (315852773) (416758218)) = gridInterval (562007805) (645568136) := by decide +kernel
  have hFX : stepFx (gridInterval (632000000) (668000000)) (gridInterval (945892407) (1024280776)) (gridInterval (894712445) (1049151109)) (gridInterval (1686211903) (1781594547)) (gridInterval (43509686) (48254684)) (gridInterval (562007805) (645568136)) = gridInterval (-1018594981) (212895543) := by decide +kernel
  have hFP : stepFP (gridInterval (632000000) (668000000)) (gridInterval (945892407) (1024280776)) (gridInterval (894712445) (1049151109)) (gridInterval (1686211903) (1781594547)) (gridInterval (43509686) (48254684)) = gridInterval (4209527461) (5057376060) := by decide +kernel
  have hFZ : stepFz (gridInterval (632000000) (668000000)) (gridInterval (945892407) (1024280776)) (gridInterval (1686211903) (1781594547)) (gridInterval (555725665) (614463344)) (gridInterval (15399424000) (15446224000)) = gridInterval (-1835885592) (-1459759013) := by decide +kernel
  have hE : enclosure 409 8 checkpoint52 rates53 = (gridInterval (315852773) (416758218),gridBox (-1018594981) (212895543) (4209527461) (5057376060) (-1835885592) (-1459759013)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check54 : validStep 417 8 checkpoint53 rates54=true ∧ advance 417 8 checkpoint53 rates54=checkpoint54 := by
  have hU : enlarged checkpoint53 8 rates54 = gridBox (941538027) (1025412359) (1702450012) (1802424052) (548462122) (608544308) := by decide +kernel
  have hP : velocityBox 417 8 = gridInterval (664000000) (700000000) := by decide +kernel
  have hPD : accelerationBox 417 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (664000000) (700000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15440896000) (15490000000) := by decide +kernel
  have hd : stepD (gridInterval (15440896000) (15490000000)) (gridInterval (548462122) (608544308)) = gridInterval (44051193) (49032310) := by decide +kernel
  have hX2 : mul (gridInterval (941538027) (1025412359)) (gridInterval (941538027) (1025412359)) = gridInterval (886493856) (1051470506) := by decide +kernel
  have hRAD : stepRad (gridInterval (886493856) (1051470506)) (gridInterval (1702450012) (1802424052)) (gridInterval (44051193) (49032310)) = gridInterval (316745019) (424054648) := by decide +kernel
  have hR : sqRoot (gridInterval (316745019) (424054648)) = gridInterval (562801047) (651194785) := by decide +kernel
  have hFX : stepFx (gridInterval (664000000) (700000000)) (gridInterval (941538027) (1025412359)) (gridInterval (886493856) (1051470506)) (gridInterval (1702450012) (1802424052)) (gridInterval (44051193) (49032310)) (gridInterval (562801047) (651194785)) = gridInterval (-1085984127) (227224096) := by decide +kernel
  have hFP : stepFP (gridInterval (664000000) (700000000)) (gridInterval (941538027) (1025412359)) (gridInterval (886493856) (1051470506)) (gridInterval (1702450012) (1802424052)) (gridInterval (44051193) (49032310)) = gridInterval (4302138658) (5213373331) := by decide +kernel
  have hFZ : stepFz (gridInterval (664000000) (700000000)) (gridInterval (941538027) (1025412359)) (gridInterval (1702450012) (1802424052)) (gridInterval (548462122) (608544308)) (gridInterval (15440896000) (15490000000)) = gridInterval (-1820924484) (-1434887861) := by decide +kernel
  have hE : enclosure 417 8 checkpoint53 rates54 = (gridInterval (316745019) (424054648),gridBox (-1085984127) (227224096) (4302138658) (5213373331) (-1820924484) (-1434887861)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check55 : validStep 425 8 checkpoint54 rates55=true ∧ advance 425 8 checkpoint54 rates55=checkpoint55 := by
  have hU : enlarged checkpoint54 8 rates55 = gridBox (936914090) (1026601256) (1719018566) (1823917546) (541218424) (602764757) := by decide +kernel
  have hP : velocityBox 425 8 = gridInterval (696000000) (732000000) := by decide +kernel
  have hPD : accelerationBox 425 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (696000000) (732000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15484416000) (15535824000) := by decide +kernel
  have hd : stepD (gridInterval (15484416000) (15535824000)) (gridInterval (541218424) (602764757)) = gridInterval (44598927) (49835553) := by decide +kernel
  have hX2 : mul (gridInterval (936914090) (1026601256)) (gridInterval (936914090) (1026601256)) = gridInterval (877808012) (1053910139) := by decide +kernel
  have hRAD : stepRad (gridInterval (877808012) (1053910139)) (gridInterval (1719018566) (1823917546)) (gridInterval (44598927) (49835553)) = gridInterval (317327588) (431483481) := by decide +kernel
  have hR : sqRoot (gridInterval (317327588) (431483481)) = gridInterval (563318371) (656874023) := by decide +kernel
  have hFX : stepFx (gridInterval (696000000) (732000000)) (gridInterval (936914090) (1026601256)) (gridInterval (877808012) (1053910139)) (gridInterval (1719018566) (1823917546)) (gridInterval (44598927) (49835553)) (gridInterval (563318371) (656874023)) = gridInterval (-1156766994) (243143408) := by decide +kernel
  have hFP : stepFP (gridInterval (696000000) (732000000)) (gridInterval (936914090) (1026601256)) (gridInterval (877808012) (1053910139)) (gridInterval (1719018566) (1823917546)) (gridInterval (44598927) (49835553)) = gridInterval (4393237928) (5373173376) := by decide +kernel
  have hFZ : stepFz (gridInterval (696000000) (732000000)) (gridInterval (936914090) (1026601256)) (gridInterval (1719018566) (1823917546)) (gridInterval (541218424) (602764757)) (gridInterval (15484416000) (15535824000)) = gridInterval (-1806271643) (-1409771424) := by decide +kernel
  have hE : enclosure 425 8 checkpoint54 rates55 = (gridInterval (317327588) (431483481),gridBox (-1156766994) (243143408) (4393237928) (5373173376) (-1806271643) (-1409771424)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check56 : validStep 433 8 checkpoint55 rates56=true ∧ advance 433 8 checkpoint55 rates56=checkpoint56 := by
  have hU : enlarged checkpoint55 8 rates56 = gridBox (932007022) (1027853830) (1735911517) (1846090240) (534033337) (597085672) := by decide +kernel
  have hP : velocityBox 433 8 = gridInterval (728000000) (764000000) := by decide +kernel
  have hPD : accelerationBox 433 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (728000000) (764000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15529984000) (15583696000) := by decide +kernel
  have hd : stepD (gridInterval (15529984000) (15583696000)) (gridInterval (534033337) (597085672)) = gridInterval (45155618) (50661692) := by decide +kernel
  have hX2 : mul (gridInterval (932007022) (1027853830)) (gridInterval (932007022) (1027853830)) = gridInterval (868637089) (1056483496) := by decide +kernel
  have hRAD : stepRad (gridInterval (868637089) (1056483496)) (gridInterval (1735911517) (1846090240)) (gridInterval (45155618) (50661692)) = gridInterval (317582904) (439046268) := by decide +kernel
  have hR : sqRoot (gridInterval (317582904) (439046268)) = gridInterval (563544944) (662605666) := by decide +kernel
  have hFX : stepFx (gridInterval (728000000) (764000000)) (gridInterval (932007022) (1027853830)) (gridInterval (868637089) (1056483496)) (gridInterval (1735911517) (1846090240)) (gridInterval (45155618) (50661692)) (gridInterval (563544944) (662605666)) = gridInterval (-1231051851) (260777514) := by decide +kernel
  have hFP : stepFP (gridInterval (728000000) (764000000)) (gridInterval (932007022) (1027853830)) (gridInterval (868637089) (1056483496)) (gridInterval (1735911517) (1846090240)) (gridInterval (45155618) (50661692)) = gridInterval (4482627216) (5536947519) := by decide +kernel
  have hFZ : stepFz (gridInterval (728000000) (764000000)) (gridInterval (932007022) (1027853830)) (gridInterval (1735911517) (1846090240)) (gridInterval (534033337) (597085672)) (gridInterval (15529984000) (15583696000)) = gridInterval (-1791826843) (-1384532659) := by decide +kernel
  have hE : enclosure 433 8 checkpoint55 rates56 = (gridInterval (317582904) (439046268),gridBox (-1231051851) (260777514) (4482627216) (5536947519) (-1791826843) (-1384532659)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check57 : validStep 441 8 checkpoint56 rates57=true ∧ advance 441 8 checkpoint56 rates57=checkpoint57 := by
  have hU : enlarged checkpoint56 8 rates57 = gridBox (926762814) (1029216941) (1753162025) (1868918031) (526946029) (591467542) := by decide +kernel
  have hP : velocityBox 441 8 = gridInterval (760000000) (796000000) := by decide +kernel
  have hPD : accelerationBox 441 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (760000000) (796000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15577600000) (15633616000) := by decide +kernel
  have hd : stepD (gridInterval (15577600000) (15633616000)) (gridInterval (526946029) (591467542)) = gridInterval (45724306) (51507544) := by decide +kernel
  have hX2 : mul (gridInterval (926762814) (1029216941)) (gridInterval (926762814) (1029216941)) = gridInterval (858889313) (1059287512) := by decide +kernel
  have hRAD : stepRad (gridInterval (858889313) (1059287512)) (gridInterval (1753162025) (1868918031)) (gridInterval (45724306) (51507544)) = gridInterval (317473077) (446771355) := by decide +kernel
  have hR : sqRoot (gridInterval (317473077) (446771355)) = gridInterval (563447492) (668409572) := by decide +kernel
  have hFX : stepFx (gridInterval (760000000) (796000000)) (gridInterval (926762814) (1029216941)) (gridInterval (858889313) (1059287512)) (gridInterval (1753162025) (1868918031)) (gridInterval (45724306) (51507544)) (gridInterval (563447492) (668409572)) = gridInterval (-1309378005) (280687820) := by decide +kernel
  have hFP : stepFP (gridInterval (760000000) (796000000)) (gridInterval (926762814) (1029216941)) (gridInterval (858889313) (1059287512)) (gridInterval (1753162025) (1868918031)) (gridInterval (45724306) (51507544)) = gridInterval (4569975076) (5705020732) := by decide +kernel
  have hFZ : stepFz (gridInterval (760000000) (796000000)) (gridInterval (926762814) (1029216941)) (gridInterval (1753162025) (1868918031)) (gridInterval (526946029) (591467542)) (gridInterval (15577600000) (15633616000)) = gridInterval (-1777508416) (-1359271987) := by decide +kernel
  have hE : enclosure 441 8 checkpoint56 rates57 = (gridInterval (317473077) (446771355),gridBox (-1309378005) (280687820) (4569975076) (5705020732) (-1777508416) (-1359271987)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check58 : validStep 449 8 checkpoint57 rates58=true ∧ advance 449 8 checkpoint57 rates58=checkpoint58 := by
  have hU : enlarged checkpoint57 8 rates58 = gridBox (921205301) (1030659693) (1770761925) (1892418114) (519875995) (585990455) := by decide +kernel
  have hP : velocityBox 449 8 = gridInterval (792000000) (828000000) := by decide +kernel
  have hPD : accelerationBox 449 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (792000000) (828000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15627264000) (15685584000) := by decide +kernel
  have hd : stepD (gridInterval (15627264000) (15685584000)) (gridInterval (519875995) (585990455)) = gridInterval (46298816) (52381569) := by decide +kernel
  have hX2 : mul (gridInterval (921205301) (1030659693)) (gridInterval (921205301) (1030659693)) = gridInterval (848619206) (1062259403) := by decide +kernel
  have hRAD : stepRad (gridInterval (848619206) (1062259403)) (gridInterval (1770761925) (1892418114)) (gridInterval (46298816) (52381569)) = gridInterval (316998054) (454636748) := by decide +kernel
  have hR : sqRoot (gridInterval (316998054) (454636748)) = gridInterval (563025802) (674267565) := by decide +kernel
  have hFX : stepFx (gridInterval (792000000) (828000000)) (gridInterval (921205301) (1030659693)) (gridInterval (848619206) (1062259403)) (gridInterval (1770761925) (1892418114)) (gridInterval (46298816) (52381569)) (gridInterval (563025802) (674267565)) = gridInterval (-1391440314) (302608381) := by decide +kernel
  have hFP : stepFP (gridInterval (792000000) (828000000)) (gridInterval (921205301) (1030659693)) (gridInterval (848619206) (1062259403)) (gridInterval (1770761925) (1892418114)) (gridInterval (46298816) (52381569)) = gridInterval (4655233919) (5877410778) := by decide +kernel
  have hFZ : stepFz (gridInterval (792000000) (828000000)) (gridInterval (921205301) (1030659693)) (gridInterval (1770761925) (1892418114)) (gridInterval (519875995) (585990455)) (gridInterval (15627264000) (15685584000)) = gridInterval (-1763536867) (-1333825975) := by decide +kernel
  have hE : enclosure 449 8 checkpoint57 rates58 = (gridInterval (316998054) (454636748),gridBox (-1391440314) (302608381) (4655233919) (5877410778) (-1763536867) (-1333825975)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check59 : validStep 457 8 checkpoint58 rates59=true ∧ advance 457 8 checkpoint58 rates59=checkpoint59 := by
  have hU : enlarged checkpoint58 8 rates59 = gridBox (915279539) (1032230127) (1788702860) (1916607758) (512901847) (580575152) := by decide +kernel
  have hP : velocityBox 457 8 = gridInterval (824000000) (860000000) := by decide +kernel
  have hPD : accelerationBox 457 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (824000000) (860000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15678976000) (15739600000) := by decide +kernel
  have hd : stepD (gridInterval (15678976000) (15739600000)) (gridInterval (512901847) (580575152)) = gridInterval (46885296) (53276658) := by decide +kernel
  have hX2 : mul (gridInterval (915279539) (1032230127)) (gridInterval (915279539) (1032230127)) = gridInterval (837736634) (1065499036) := by decide +kernel
  have hRAD : stepRad (gridInterval (837736634) (1065499036)) (gridInterval (1788702860) (1916607758)) (gridInterval (46885296) (53276658)) = gridInterval (316111289) (462684114) := by decide +kernel
  have hR : sqRoot (gridInterval (316111289) (462684114)) = gridInterval (562237751) (680208876) := by decide +kernel
  have hFX : stepFx (gridInterval (824000000) (860000000)) (gridInterval (915279539) (1032230127)) (gridInterval (837736634) (1065499036)) (gridInterval (1788702860) (1916607758)) (gridInterval (46885296) (53276658)) (gridInterval (562237751) (680208876)) = gridInterval (-1477847693) (327180665) := by decide +kernel
  have hFP : stepFP (gridInterval (824000000) (860000000)) (gridInterval (915279539) (1032230127)) (gridInterval (837736634) (1065499036)) (gridInterval (1788702860) (1916607758)) (gridInterval (46885296) (53276658)) = gridInterval (4737935572) (6054598867) := by decide +kernel
  have hFZ : stepFz (gridInterval (824000000) (860000000)) (gridInterval (915279539) (1032230127)) (gridInterval (1788702860) (1916607758)) (gridInterval (512901847) (580575152)) (gridInterval (15678976000) (15739600000)) = gridInterval (-1749736405) (-1308379540) := by decide +kernel
  have hE : enclosure 457 8 checkpoint58 rates59 = (gridInterval (316111289) (462684114),gridBox (-1477847693) (327180665) (4737935572) (6054598867) (-1749736405) (-1308379540)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check60 : validStep 465 8 checkpoint59 rates60=true ∧ advance 465 8 checkpoint59 rates60=checkpoint60 := by
  have hU : enlarged checkpoint59 8 rates60 = gridBox (909008148) (1033898850) (1806894602) (1941586154) (505942901) (575301634) := by decide +kernel
  have hP : velocityBox 465 8 = gridInterval (856000000) (892000000) := by decide +kernel
  have hPD : accelerationBox 465 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (856000000) (892000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15732736000) (15795664000) := by decide +kernel
  have hd : stepD (gridInterval (15732736000) (15795664000)) (gridInterval (505942901) (575301634)) = gridInterval (47477306) (54201826) := by decide +kernel
  have hX2 : mul (gridInterval (909008148) (1033898850)) (gridInterval (909008148) (1033898850)) = gridInterval (826295813) (1068946833) := by decide +kernel
  have hRAD : stepRad (gridInterval (826295813) (1068946833)) (gridInterval (1806894602) (1941586154)) (gridInterval (47477306) (54201826)) = gridInterval (314792375) (470916142) := by decide +kernel
  have hR : sqRoot (gridInterval (314792375) (470916142)) = gridInterval (561063610) (686233300) := by decide +kernel
  have hFX : stepFx (gridInterval (856000000) (892000000)) (gridInterval (909008148) (1033898850)) (gridInterval (826295813) (1068946833)) (gridInterval (1806894602) (1941586154)) (gridInterval (47477306) (54201826)) (gridInterval (561063610) (686233300)) = gridInterval (-1568454348) (354310173) := by decide +kernel
  have hFP : stepFP (gridInterval (856000000) (892000000)) (gridInterval (909008148) (1033898850)) (gridInterval (826295813) (1068946833)) (gridInterval (1806894602) (1941586154)) (gridInterval (47477306) (54201826)) = gridInterval (4817780815) (6236901982) := by decide +kernel
  have hFZ : stepFz (gridInterval (856000000) (892000000)) (gridInterval (909008148) (1033898850)) (gridInterval (1806894602) (1941586154)) (gridInterval (505942901) (575301634)) (gridInterval (15732736000) (15795664000)) = gridInterval (-1736389122) (-1282727284) := by decide +kernel
  have hE : enclosure 465 8 checkpoint59 rates60 = (gridInterval (314792375) (470916142),gridBox (-1568454348) (354310173) (4817780815) (6236901982) (-1736389122) (-1282727284)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check61 : validStep 473 8 checkpoint60 rates61=true ∧ advance 473 8 checkpoint60 rates61=checkpoint61 := by
  have hU : enlarged checkpoint60 8 rates61 = gridBox (902374330) (1035676091) (1825445725) (1967253762) (499037344) (570130725) := by decide +kernel
  have hP : velocityBox 473 8 = gridInterval (888000000) (924000000) := by decide +kernel
  have hPD : accelerationBox 473 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (888000000) (924000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15788544000) (15853776000) := by decide +kernel
  have hd : stepD (gridInterval (15788544000) (15853776000)) (gridInterval (499037344) (570130725)) = gridInterval (48077853) (55154035) := by decide +kernel
  have hX2 : mul (gridInterval (902374330) (1035676091)) (gridInterval (902374330) (1035676091)) = gridInterval (814279431) (1072624966) := by decide +kernel
  have hRAD : stepRad (gridInterval (814279431) (1072624966)) (gridInterval (1825445725) (1967253762)) (gridInterval (48077853) (55154035)) = gridInterval (313053831) (479307355) := by decide +kernel
  have hR : sqRoot (gridInterval (313053831) (479307355)) = gridInterval (559512136) (692320270) := by decide +kernel
  have hFX : stepFx (gridInterval (888000000) (924000000)) (gridInterval (902374330) (1035676091)) (gridInterval (814279431) (1072624966)) (gridInterval (1825445725) (1967253762)) (gridInterval (48077853) (55154035)) (gridInterval (559512136) (692320270)) = gridInterval (-1663165112) (383956719) := by decide +kernel
  have hFP : stepFP (gridInterval (888000000) (924000000)) (gridInterval (902374330) (1035676091)) (gridInterval (814279431) (1072624966)) (gridInterval (1825445725) (1967253762)) (gridInterval (48077853) (55154035)) = gridInterval (4894853688) (6424195145) := by decide +kernel
  have hFZ : stepFz (gridInterval (888000000) (924000000)) (gridInterval (902374330) (1035676091)) (gridInterval (1825445725) (1967253762)) (gridInterval (499037344) (570130725)) (gridInterval (15788544000) (15853776000)) = gridInterval (-1723304594) (-1257045386) := by decide +kernel
  have hE : enclosure 473 8 checkpoint60 rates61 = (gridInterval (313053831) (479307355),gridBox (-1663165112) (383956719) (4894853688) (6424195145) (-1723304594) (-1257045386)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check62 : validStep 481 8 checkpoint61 rates62=true ∧ advance 481 8 checkpoint61 rates62=checkpoint62 := by
  have hU : enlarged checkpoint61 8 rates62 = gridBox (895321669) (1037611918) (1844225139) (1993750543) (492224125) (565022544) := by decide +kernel
  have hP : velocityBox 481 8 = gridInterval (920000000) (956000000) := by decide +kernel
  have hPD : accelerationBox 481 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (920000000) (956000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15846400000) (15913936000) := by decide +kernel
  have hd : stepD (gridInterval (15846400000) (15913936000)) (gridInterval (492224125) (565022544)) = gridInterval (48690282) (56129646) := by decide +kernel
  have hX2 : mul (gridInterval (895321669) (1037611918)) (gridInterval (895321669) (1037611918)) = gridInterval (801600890) (1076638493) := by decide +kernel
  have hRAD : stepRad (gridInterval (801600890) (1076638493)) (gridInterval (1844225139) (1993750543)) (gridInterval (48690282) (56129646)) = gridInterval (310816670) (487941591) := by decide +kernel
  have hR : sqRoot (gridInterval (310816670) (487941591)) = gridInterval (557509345) (698528161) := by decide +kernel
  have hFX : stepFx (gridInterval (920000000) (956000000)) (gridInterval (895321669) (1037611918)) (gridInterval (801600890) (1076638493)) (gridInterval (1844225139) (1993750543)) (gridInterval (48690282) (56129646)) (gridInterval (557509345) (698528161)) = gridInterval (-1762839548) (417037012) := by decide +kernel
  have hFP : stepFP (gridInterval (920000000) (956000000)) (gridInterval (895321669) (1037611918)) (gridInterval (801600890) (1076638493)) (gridInterval (1844225139) (1993750543)) (gridInterval (48690282) (56129646)) = gridInterval (4968275184) (6617465091) := by decide +kernel
  have hFZ : stepFz (gridInterval (920000000) (956000000)) (gridInterval (895321669) (1037611918)) (gridInterval (1844225139) (1993750543)) (gridInterval (492224125) (565022544)) (gridInterval (15846400000) (15913936000)) = gridInterval (-1710509728) (-1231355898) := by decide +kernel
  have hE : enclosure 481 8 checkpoint61 rates62 = (gridInterval (310816670) (487941591),gridBox (-1762839548) (417037012) (4968275184) (6617465091) (-1710509728) (-1231355898)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check63 : validStep 489 8 checkpoint62 rates63=true ∧ advance 489 8 checkpoint62 rates63=checkpoint63 := by
  have hU : enlarged checkpoint62 8 rates63 = gridBox (887870310) (1039680067) (1863338239) (2020980404) (485422086) (560057121) := by decide +kernel
  have hP : velocityBox 489 8 = gridInterval (952000000) (988000000) := by decide +kernel
  have hPD : accelerationBox 489 8 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (952000000) (988000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15906304000) (15976144000) := by decide +kernel
  have hd : stepD (gridInterval (15906304000) (15976144000)) (gridInterval (485422086) (560057121)) = gridInterval (49307665) (57138648) := by decide +kernel
  have hX2 : mul (gridInterval (887870310) (1039680067)) (gridInterval (887870310) (1039680067)) = gridInterval (788313687) (1080934642) := by decide +kernel
  have hRAD : stepRad (gridInterval (788313687) (1080934642)) (gridInterval (1863338239) (2020980404)) (gridInterval (49307665) (57138648)) = gridInterval (308109773) (496770411) := by decide +kernel
  have hR : sqRoot (gridInterval (308109773) (496770411)) = gridInterval (555076366) (704819418) := by decide +kernel
  have hFX : stepFx (gridInterval (952000000) (988000000)) (gridInterval (887870310) (1039680067)) (gridInterval (788313687) (1080934642)) (gridInterval (1863338239) (2020980404)) (gridInterval (49307665) (57138648)) (gridInterval (555076366) (704819418)) = gridInterval (-1866982189) (453140536) := by decide +kernel
  have hFP : stepFP (gridInterval (952000000) (988000000)) (gridInterval (887870310) (1039680067)) (gridInterval (788313687) (1080934642)) (gridInterval (1863338239) (2020980404)) (gridInterval (49307665) (57138648)) = gridInterval (5038283812) (6816447345) := by decide +kernel
  have hFZ : stepFz (gridInterval (952000000) (988000000)) (gridInterval (887870310) (1039680067)) (gridInterval (1863338239) (2020980404)) (gridInterval (485422086) (560057121)) (gridInterval (15906304000) (15976144000)) = gridInterval (-1698150249) (-1205542871) := by decide +kernel
  have hE : enclosure 489 8 checkpoint62 rates63 = (gridInterval (308109773) (496770411),gridBox (-1866982189) (453140536) (5038283812) (6816447345) (-1698150249) (-1205542871)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check64 : validStep 497 3 checkpoint63 rates64=true ∧ advance 497 3 checkpoint63 rates64=checkpoint64 := by
  have hU : enlarged checkpoint63 3 rates64 = gridBox (885062381) (1036832630) (1900451374) (2031286194) (482979485) (550884950) := by decide +kernel
  have hP : velocityBox 497 3 = gridInterval (984000000) (1000000000) := by decide +kernel
  have hPD : accelerationBox 497 3 = gridInterval (8000000000) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (984000000) (1000000000)) (gridInterval (8000000000) (8000000000)) = gridInterval (15968256000) (16000000000) := by decide +kernel
  have hd : stepD (gridInterval (15968256000) (16000000000)) (gridInterval (482979485) (550884950)) = gridInterval (50323862) (57513376) := by decide +kernel
  have hX2 : mul (gridInterval (885062381) (1036832630)) (gridInterval (885062381) (1036832630)) = gridInterval (783335418) (1075021903) := by decide +kernel
  have hRAD : stepRad (gridInterval (783335418) (1075021903)) (gridInterval (1900451374) (2031286194)) (gridInterval (50323862) (57513376)) = gridInterval (313638163) (495465920) := by decide +kernel
  have hR : sqRoot (gridInterval (313638163) (495465920)) = gridInterval (560034073) (703893402) := by decide +kernel
  have hFX : stepFx (gridInterval (984000000) (1000000000)) (gridInterval (885062381) (1036832630)) (gridInterval (783335418) (1075021903)) (gridInterval (1900451374) (2031286194)) (gridInterval (50323862) (57513376)) (gridInterval (560034073) (703893402)) = gridInterval (-1863143170) (392115899) := by decide +kernel
  have hFP : stepFP (gridInterval (984000000) (1000000000)) (gridInterval (885062381) (1036832630)) (gridInterval (783335418) (1075021903)) (gridInterval (1900451374) (2031286194)) (gridInterval (50323862) (57513376)) = gridInterval (5193964767) (6861994474) := by decide +kernel
  have hFZ : stepFz (gridInterval (984000000) (1000000000)) (gridInterval (885062381) (1036832630)) (gridInterval (1900451374) (2031286194)) (gridInterval (482979485) (550884950)) (gridInterval (15968256000) (16000000000)) = gridInterval (-1643957663) (-1205906761) := by decide +kernel
  have hE : enclosure 497 3 checkpoint63 rates64 = (gridInterval (313638163) (495465920),gridBox (-1863143170) (392115899) (5193964767) (6861994474) (-1643957663) (-1205906761)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem check65 : validStep 500 1 checkpoint64 rates65=true ∧ advance 500 1 checkpoint64 rates65=checkpoint65 := by
  have hU : enlarged checkpoint64 1 rates65 = gridBox (884027666) (1035660804) (1915122321) (2034699186) (482128548) (547461090) := by decide +kernel
  have hP : velocityBox 500 1 = gridInterval (996000000) (1000000000) := by decide +kernel
  have hPD : accelerationBox 500 1 = gridInterval (0) (8000000000) := by decide +kernel
  have hK : stepK (gridInterval (996000000) (1000000000)) (gridInterval (0) (8000000000)) = gridInterval (-7984000) (16000000000) := by decide +kernel
  have hd : stepD (gridInterval (-7984000) (16000000000)) (gridInterval (482128548) (547461090)) = gridInterval (-28750) (57614880) := by decide +kernel
  have hX2 : mul (gridInterval (884027666) (1035660804)) (gridInterval (884027666) (1035660804)) = gridInterval (781504914) (1072593301) := by decide +kernel
  have hRAD : stepRad (gridInterval (781504914) (1072593301)) (gridInterval (1915122321) (2034699186)) (gridInterval (-28750) (57614880)) = gridInterval (315819538) (545471253) := by decide +kernel
  have hR : sqRoot (gridInterval (315819538) (545471253)) = gridInterval (561978236) (738560257) := by decide +kernel
  have hFX : stepFx (gridInterval (996000000) (1000000000)) (gridInterval (884027666) (1035660804)) (gridInterval (781504914) (1072593301)) (gridInterval (1915122321) (2034699186)) (gridInterval (-28750) (57614880)) (gridInterval (561978236) (738560257)) = gridInterval (-2103065966) (468733908) := by decide +kernel
  have hFP : stepFP (gridInterval (996000000) (1000000000)) (gridInterval (884027666) (1035660804)) (gridInterval (781504914) (1072593301)) (gridInterval (1915122321) (2034699186)) (gridInterval (-28750) (57614880)) = gridInterval (4867531811) (6864555377) := by decide +kernel
  have hFZ : stepFz (gridInterval (996000000) (1000000000)) (gridInterval (884027666) (1035660804)) (gridInterval (1915122321) (2034699186)) (gridInterval (482128548) (547461090)) (gridInterval (-7984000) (16000000000)) = gridInterval (-1731741662) (-1206981715) := by decide +kernel
  have hE : enclosure 500 1 checkpoint64 rates65 = (gridInterval (315819538) (545471253),gridBox (-2103065966) (468733908) (4867531811) (6864555377) (-1731741662) (-1206981715)) := by
    simp only [enclosure,hU,hP,hPD,gridBox,hK,hd,hX2,hRAD,hR,hFX,hFP,hFZ]
  constructor
  · unfold validStep
    rw [hU,hE]
    decide +kernel
  · unfold advance
    rw [hE]
    decide +kernel
theorem checkedBounce : CheckedChain 0 init 501 checkpoint65 := by
  refine CheckedChain.next (j:=0) (n:=1) (B:=init) (B':=checkpoint1) rates1 (by decide) check1.1 check1.2 ?_
  refine CheckedChain.next (j:=1) (n:=8) (B:=checkpoint1) (B':=checkpoint2) rates2 (by decide) check2.1 check2.2 ?_
  refine CheckedChain.next (j:=9) (n:=8) (B:=checkpoint2) (B':=checkpoint3) rates3 (by decide) check3.1 check3.2 ?_
  refine CheckedChain.next (j:=17) (n:=8) (B:=checkpoint3) (B':=checkpoint4) rates4 (by decide) check4.1 check4.2 ?_
  refine CheckedChain.next (j:=25) (n:=8) (B:=checkpoint4) (B':=checkpoint5) rates5 (by decide) check5.1 check5.2 ?_
  refine CheckedChain.next (j:=33) (n:=8) (B:=checkpoint5) (B':=checkpoint6) rates6 (by decide) check6.1 check6.2 ?_
  refine CheckedChain.next (j:=41) (n:=8) (B:=checkpoint6) (B':=checkpoint7) rates7 (by decide) check7.1 check7.2 ?_
  refine CheckedChain.next (j:=49) (n:=8) (B:=checkpoint7) (B':=checkpoint8) rates8 (by decide) check8.1 check8.2 ?_
  refine CheckedChain.next (j:=57) (n:=8) (B:=checkpoint8) (B':=checkpoint9) rates9 (by decide) check9.1 check9.2 ?_
  refine CheckedChain.next (j:=65) (n:=8) (B:=checkpoint9) (B':=checkpoint10) rates10 (by decide) check10.1 check10.2 ?_
  refine CheckedChain.next (j:=73) (n:=8) (B:=checkpoint10) (B':=checkpoint11) rates11 (by decide) check11.1 check11.2 ?_
  refine CheckedChain.next (j:=81) (n:=8) (B:=checkpoint11) (B':=checkpoint12) rates12 (by decide) check12.1 check12.2 ?_
  refine CheckedChain.next (j:=89) (n:=8) (B:=checkpoint12) (B':=checkpoint13) rates13 (by decide) check13.1 check13.2 ?_
  refine CheckedChain.next (j:=97) (n:=8) (B:=checkpoint13) (B':=checkpoint14) rates14 (by decide) check14.1 check14.2 ?_
  refine CheckedChain.next (j:=105) (n:=8) (B:=checkpoint14) (B':=checkpoint15) rates15 (by decide) check15.1 check15.2 ?_
  refine CheckedChain.next (j:=113) (n:=8) (B:=checkpoint15) (B':=checkpoint16) rates16 (by decide) check16.1 check16.2 ?_
  refine CheckedChain.next (j:=121) (n:=8) (B:=checkpoint16) (B':=checkpoint17) rates17 (by decide) check17.1 check17.2 ?_
  refine CheckedChain.next (j:=129) (n:=8) (B:=checkpoint17) (B':=checkpoint18) rates18 (by decide) check18.1 check18.2 ?_
  refine CheckedChain.next (j:=137) (n:=8) (B:=checkpoint18) (B':=checkpoint19) rates19 (by decide) check19.1 check19.2 ?_
  refine CheckedChain.next (j:=145) (n:=8) (B:=checkpoint19) (B':=checkpoint20) rates20 (by decide) check20.1 check20.2 ?_
  refine CheckedChain.next (j:=153) (n:=8) (B:=checkpoint20) (B':=checkpoint21) rates21 (by decide) check21.1 check21.2 ?_
  refine CheckedChain.next (j:=161) (n:=8) (B:=checkpoint21) (B':=checkpoint22) rates22 (by decide) check22.1 check22.2 ?_
  refine CheckedChain.next (j:=169) (n:=8) (B:=checkpoint22) (B':=checkpoint23) rates23 (by decide) check23.1 check23.2 ?_
  refine CheckedChain.next (j:=177) (n:=8) (B:=checkpoint23) (B':=checkpoint24) rates24 (by decide) check24.1 check24.2 ?_
  refine CheckedChain.next (j:=185) (n:=8) (B:=checkpoint24) (B':=checkpoint25) rates25 (by decide) check25.1 check25.2 ?_
  refine CheckedChain.next (j:=193) (n:=8) (B:=checkpoint25) (B':=checkpoint26) rates26 (by decide) check26.1 check26.2 ?_
  refine CheckedChain.next (j:=201) (n:=8) (B:=checkpoint26) (B':=checkpoint27) rates27 (by decide) check27.1 check27.2 ?_
  refine CheckedChain.next (j:=209) (n:=8) (B:=checkpoint27) (B':=checkpoint28) rates28 (by decide) check28.1 check28.2 ?_
  refine CheckedChain.next (j:=217) (n:=8) (B:=checkpoint28) (B':=checkpoint29) rates29 (by decide) check29.1 check29.2 ?_
  refine CheckedChain.next (j:=225) (n:=8) (B:=checkpoint29) (B':=checkpoint30) rates30 (by decide) check30.1 check30.2 ?_
  refine CheckedChain.next (j:=233) (n:=8) (B:=checkpoint30) (B':=checkpoint31) rates31 (by decide) check31.1 check31.2 ?_
  refine CheckedChain.next (j:=241) (n:=8) (B:=checkpoint31) (B':=checkpoint32) rates32 (by decide) check32.1 check32.2 ?_
  refine CheckedChain.next (j:=249) (n:=8) (B:=checkpoint32) (B':=checkpoint33) rates33 (by decide) check33.1 check33.2 ?_
  refine CheckedChain.next (j:=257) (n:=8) (B:=checkpoint33) (B':=checkpoint34) rates34 (by decide) check34.1 check34.2 ?_
  refine CheckedChain.next (j:=265) (n:=8) (B:=checkpoint34) (B':=checkpoint35) rates35 (by decide) check35.1 check35.2 ?_
  refine CheckedChain.next (j:=273) (n:=8) (B:=checkpoint35) (B':=checkpoint36) rates36 (by decide) check36.1 check36.2 ?_
  refine CheckedChain.next (j:=281) (n:=8) (B:=checkpoint36) (B':=checkpoint37) rates37 (by decide) check37.1 check37.2 ?_
  refine CheckedChain.next (j:=289) (n:=8) (B:=checkpoint37) (B':=checkpoint38) rates38 (by decide) check38.1 check38.2 ?_
  refine CheckedChain.next (j:=297) (n:=8) (B:=checkpoint38) (B':=checkpoint39) rates39 (by decide) check39.1 check39.2 ?_
  refine CheckedChain.next (j:=305) (n:=8) (B:=checkpoint39) (B':=checkpoint40) rates40 (by decide) check40.1 check40.2 ?_
  refine CheckedChain.next (j:=313) (n:=8) (B:=checkpoint40) (B':=checkpoint41) rates41 (by decide) check41.1 check41.2 ?_
  refine CheckedChain.next (j:=321) (n:=8) (B:=checkpoint41) (B':=checkpoint42) rates42 (by decide) check42.1 check42.2 ?_
  refine CheckedChain.next (j:=329) (n:=8) (B:=checkpoint42) (B':=checkpoint43) rates43 (by decide) check43.1 check43.2 ?_
  refine CheckedChain.next (j:=337) (n:=8) (B:=checkpoint43) (B':=checkpoint44) rates44 (by decide) check44.1 check44.2 ?_
  refine CheckedChain.next (j:=345) (n:=8) (B:=checkpoint44) (B':=checkpoint45) rates45 (by decide) check45.1 check45.2 ?_
  refine CheckedChain.next (j:=353) (n:=8) (B:=checkpoint45) (B':=checkpoint46) rates46 (by decide) check46.1 check46.2 ?_
  refine CheckedChain.next (j:=361) (n:=8) (B:=checkpoint46) (B':=checkpoint47) rates47 (by decide) check47.1 check47.2 ?_
  refine CheckedChain.next (j:=369) (n:=8) (B:=checkpoint47) (B':=checkpoint48) rates48 (by decide) check48.1 check48.2 ?_
  refine CheckedChain.next (j:=377) (n:=8) (B:=checkpoint48) (B':=checkpoint49) rates49 (by decide) check49.1 check49.2 ?_
  refine CheckedChain.next (j:=385) (n:=8) (B:=checkpoint49) (B':=checkpoint50) rates50 (by decide) check50.1 check50.2 ?_
  refine CheckedChain.next (j:=393) (n:=8) (B:=checkpoint50) (B':=checkpoint51) rates51 (by decide) check51.1 check51.2 ?_
  refine CheckedChain.next (j:=401) (n:=8) (B:=checkpoint51) (B':=checkpoint52) rates52 (by decide) check52.1 check52.2 ?_
  refine CheckedChain.next (j:=409) (n:=8) (B:=checkpoint52) (B':=checkpoint53) rates53 (by decide) check53.1 check53.2 ?_
  refine CheckedChain.next (j:=417) (n:=8) (B:=checkpoint53) (B':=checkpoint54) rates54 (by decide) check54.1 check54.2 ?_
  refine CheckedChain.next (j:=425) (n:=8) (B:=checkpoint54) (B':=checkpoint55) rates55 (by decide) check55.1 check55.2 ?_
  refine CheckedChain.next (j:=433) (n:=8) (B:=checkpoint55) (B':=checkpoint56) rates56 (by decide) check56.1 check56.2 ?_
  refine CheckedChain.next (j:=441) (n:=8) (B:=checkpoint56) (B':=checkpoint57) rates57 (by decide) check57.1 check57.2 ?_
  refine CheckedChain.next (j:=449) (n:=8) (B:=checkpoint57) (B':=checkpoint58) rates58 (by decide) check58.1 check58.2 ?_
  refine CheckedChain.next (j:=457) (n:=8) (B:=checkpoint58) (B':=checkpoint59) rates59 (by decide) check59.1 check59.2 ?_
  refine CheckedChain.next (j:=465) (n:=8) (B:=checkpoint59) (B':=checkpoint60) rates60 (by decide) check60.1 check60.2 ?_
  refine CheckedChain.next (j:=473) (n:=8) (B:=checkpoint60) (B':=checkpoint61) rates61 (by decide) check61.1 check61.2 ?_
  refine CheckedChain.next (j:=481) (n:=8) (B:=checkpoint61) (B':=checkpoint62) rates62 (by decide) check62.1 check62.2 ?_
  refine CheckedChain.next (j:=489) (n:=8) (B:=checkpoint62) (B':=checkpoint63) rates63 (by decide) check63.1 check63.2 ?_
  refine CheckedChain.next (j:=497) (n:=3) (B:=checkpoint63) (B':=checkpoint64) rates64 (by decide) check64.1 check64.2 ?_
  refine CheckedChain.next (j:=500) (n:=1) (B:=checkpoint64) (B':=checkpoint65) rates65 (by decide) check65.1 check65.2 ?_
  exact CheckedChain.done 501 checkpoint65


end BounceInterval

end ExteriorODE
end TruthMines.Results.CompactPastVacuumCauchyHorizon
