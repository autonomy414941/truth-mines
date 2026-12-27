module

public import TruthMines.Results.CompactPastVacuumCauchyHorizon.ODEInterface
public import TruthMines.Core.Verification.IntervalBnB
import TruthMines.VacuumTrappedSurfaces.SeedCert
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Rat.Floor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Controlled polynomial vacuum exterior

Use a rescaled radial variable `τ` with `dξ/dτ = r > 0`, so no division
by the radial velocity is needed at the minimal sphere. The construction
will use the resulting polynomial five-state system up to the outward
region and one fixed areal chart on the asymptotically flat end.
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
  fin_cases i <;> simp [field,radiusRate,velocityRate,amplitudeRate,piRate,torsionRate] <;> ring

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
private structure Ivl where
  l : ℤ
  h : ℤ
  deriving DecidableEq

private def mesh : ℤ := 1000000000
private def D : ℚ := 1000000000
private def Ivl.lo (I : Ivl) : ℚ := (I.l:ℚ)/D
private def Ivl.hi (I : Ivl) : ℚ := (I.h:ℚ)/D
private def Ivl.realInterval (I : Ivl) : Interval := ⟨I.lo,I.hi⟩
private abbrev Ivl.Contains (I : Ivl) (x : ℝ) : Prop := I.realInterval.Contains x

private theorem mesh_pos : (0:ℤ)<mesh := by decide
private theorem D_pos : (0:ℚ)<D := by norm_num [D]
private theorem DR_pos : (0:ℝ)<(D:ℝ) := by exact_mod_cast D_pos
private theorem cast_mesh : (mesh:ℝ)=(D:ℝ) := by norm_num [mesh,D]

private theorem lo_real (I : Ivl) : (I.lo:ℝ)=(I.l:ℝ)/(mesh:ℝ) := by
  unfold Ivl.lo
  push_cast
  rw [cast_mesh]
private theorem hi_real (I : Ivl) : (I.hi:ℝ)=(I.h:ℝ)/(mesh:ℝ) := by
  unfold Ivl.hi
  push_cast
  rw [cast_mesh]

private def point (x : ℚ) : Ivl := ⟨⌊x*D⌋,⌈x*D⌉⟩
private def add (I J : Ivl) : Ivl := ⟨I.l+J.l,I.h+J.h⟩
private def sub (I J : Ivl) : Ivl := ⟨I.l-J.h,I.h-J.l⟩
private def mulLo (I J : Ivl) : ℤ :=
  min (min (I.l*J.l) (I.l*J.h)) (min (I.h*J.l) (I.h*J.h))
private def mulHi (I J : Ivl) : ℤ :=
  max (max (I.l*J.l) (I.l*J.h)) (max (I.h*J.l) (I.h*J.h))
private def mul (I J : Ivl) : Ivl :=
  ⟨edivLo (mulLo I J) mesh,edivHi (mulHi I J) mesh⟩
private def inv (I : Ivl) : Ivl :=
  ⟨edivLo (mesh*mesh) I.h,edivHi (mesh*mesh) I.l⟩
private def div (I J : Ivl) : Ivl := mul I (inv J)
private def sqRoot (I : Ivl) : Ivl :=
  ⟨(Nat.sqrt (Int.toNat (I.l*mesh)):ℤ),((Nat.sqrt (Int.toNat (I.h*mesh))+1:ℕ):ℤ)⟩

private theorem point_contains (x : ℚ) : (point x).Contains (x : ℝ) := by
  have hl : (⌊x*D⌋:ℚ)/D≤x := (div_le_iff₀ D_pos).2 (Int.floor_le _)
  have hu : x≤(⌈x*D⌉:ℚ)/D := (le_div_iff₀ D_pos).2 (Int.le_ceil _)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

private theorem add_contains {I J : Ivl} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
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

private theorem sub_contains {I J : Ivl} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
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

private theorem mul_contains {I J : Ivl} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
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
  refine ⟨hl.trans ?_,(?_).trans hu⟩
  · have h' := h.1
    change ((min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)):ℚ):ℝ)≤x*y at h'
    push_cast at h'
    simp only [lo_real,hi_real] at h'
    have hdiv (u v : ℝ) : u/(mesh:ℝ)*(v/(mesh:ℝ))=u*v/(mesh:ℝ)^2 := by ring
    simp_rw [hdiv] at h'
    unfold mulLo
    push_cast
    simp only [min_div_div_right (show 0≤(mesh:ℝ)^2 by positivity)] at h'
    exact h'
  · have h' := h.2
    change x*y≤((max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi)):ℚ):ℝ) at h'
    push_cast at h'
    rw [lo_real,lo_real,hi_real,hi_real] at h'
    have hdiv (u v : ℝ) : u/(mesh:ℝ)*(v/(mesh:ℝ))=u*v/(mesh:ℝ)^2 := by ring
    simp_rw [hdiv] at h'
    unfold mulHi
    push_cast
    simp only [max_div_div_right (show 0≤(mesh:ℝ)^2 by positivity)] at h'
    exact h'

private theorem inv_contains {I : Ivl} {x : ℝ} (hp : 0<I.lo) (hx : I.Contains x) :
    (inv I).Contains x⁻¹ := by
  have hI : 0<(I.lo:ℝ) := by exact_mod_cast hp
  have hIh : 0<(I.hi:ℝ) := hI.trans_le (hx.1.trans hx.2)
  have hml : 0<I.l := by
    rw [lo_real] at hI
    have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
    exact_mod_cast (pos_of_div_pos_left hI hm.le)
  have hmh : 0<I.h := by
    rw [hi_real] at hIh
    have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
    exact_mod_cast (pos_of_div_pos_left hIh hm.le)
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

private theorem div_contains {I J : Ivl} {x y : ℝ} (hp : 0<J.lo)
    (hx : I.Contains x) (hy : J.Contains y) : (div I J).Contains (x/y) := by
  simpa only [div,div_eq_mul_inv] using mul_contains hx (inv_contains hp hy)

private theorem root_contains {I : Ivl} {x : ℝ} (hlo : 0≤I.lo) (hx : I.Contains x) :
    (sqRoot I).Contains (Real.sqrt x) := by
  have hm : (0:ℝ)<(mesh:ℝ) := by exact_mod_cast mesh_pos
  have hI : 0≤(I.lo:ℝ) := by exact_mod_cast hlo
  have hx0 : 0≤x := hI.trans hx.1
  have hIh : 0≤(I.hi:ℝ) := hx0.trans hx.2
  have hl0 : 0≤I.l := by
    rw [lo_real] at hI
    exact_mod_cast ((div_nonneg_iff_of_pos hm).1 hI)
  have hu0 : 0≤I.h := by
    rw [hi_real] at hIh
    exact_mod_cast ((div_nonneg_iff_of_pos hm).1 hIh)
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
  have hx₁ := hx.1
  have hx₂ := hx.2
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
  simp only [sqRoot,Int.cast_natCast,Nat.cast_add,Nat.cast_one]
  exact ⟨(div_le_iff₀ hm).2 (by nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) hm.le]),
    (le_div_iff₀ hm).2 (by nlinarith [Real.sqrt_nonneg x, mul_nonneg (Real.sqrt_nonneg x) hm.le])⟩

end BounceInterval

namespace BounceInterval

private structure Box3 where
  x : Ivl
  P : Ivl
  z : Ivl
  deriving DecidableEq

private def gridInterval (lo hi : ℤ) : Ivl := ⟨lo,hi⟩

private def gridBox (xl xh Pl Ph zl zh : ℤ) : Box3 :=
  ⟨gridInterval xl xh,gridInterval Pl Ph,gridInterval zl zh⟩

private def init : Box3 := gridBox 1000000000 1000000000 1333333333 1333333334 1000000000 1000000000

private def stepWidth : ℚ := 1/2000

private def widen (I : Ivl) (M : ℤ) : Ivl :=
  ⟨I.l-500000*M,I.h+500000*M⟩

private def enlarged (B : Box3) : Box3 := ⟨widen B.x 4,widen B.P 8,widen B.z 5⟩

private def velocityBox (j : ℕ) : Ivl :=
  gridInterval (max (-1000000000) (-1000000000+4000000*((j:ℤ)-1)))
    (min 1000000000 (-1000000000+4000000*((j:ℤ)+1)))

private def accelerationBox (j : ℕ) : Ivl :=
  if j=0 ∨ j=500 then gridInterval 0 8000000000 else point 8

local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul
local infixl:70 " ⊡ " => div
local notation "q" => point

/-- In the prescribed radial-velocity portion, `p_dot` is known and the
feedback eliminates the radicand from the Hamiltonian equation. -/
private def enclosure (j : ℕ) (B : Box3) : Ivl × Box3 :=
  let U := enlarged B
  let p := velocityBox j
  let pd := accelerationBox j
  let x := U.x
  let P := U.P
  let z := U.z
  let K := q 2 ⊠ pd ⊞ p ⊠ p ⊟ q 1
  let d := K ⊡ (q 576 ⊠ z)
  let rad := x ⊠ x ⊠ (q 1 ⊟ q 1 ⊡ P) ⊟ d
  let R := sqRoot rad
  let X2 := x ⊠ x
  let fx := p ⊠ x ⊠ (q 2 ⊠ X2 ⊡ P ⊞ q 2 ⊠ d ⊟ q (3/2)) ⊞ q 3 ⊠ X2
    ⊟ q 2 ⊠ X2 ⊡ P ⊟ q 2 ⊠ d ⊟ q 4 ⊠ R ⊞ q (1/2)
  let fP := q 2 ⊠ p ⊠ X2 ⊞ q 4 ⊠ p ⊠ d ⊠ P ⊞ x ⊠ (q 3 ⊠ P ⊟ q 2)
  let fz := q 4 ⊠ p ⊠ K ⊡ q 576 ⊟ p ⊠ z ⊟ q 4 ⊠ x ⊠ z ⊡ P
  (rad,⟨fx,fP,fz⟩)

private def boxWithin (I : Ivl) (l h : ℤ) : Bool := decide (l≤I.l ∧ I.h≤h)

private def strictBound (I : Ivl) (M : ℤ) : Bool :=
  decide (-M<I.l ∧ I.h<M)

private def validStep (j : ℕ) (B : Box3) : Bool :=
  let U := enlarged B
  let (rad,F) := enclosure j B
  boxWithin U.x 800000000 1200000000 &&
  boxWithin U.P 1300000000 2100000000 &&
  boxWithin U.z 450000000 1100000000 &&
  decide ((200000000:ℤ)≤rad.l) &&
  strictBound F.x 4000000000 && strictBound F.P 8000000000 && strictBound F.z 5000000000

private def advance (j : ℕ) (B : Box3) : Box3 :=
  let F := (enclosure j B).2
  ⟨B.x ⊞ q stepWidth ⊠ F.x,B.P ⊞ q stepWidth ⊠ F.P,B.z ⊞ q stepWidth ⊠ F.z⟩

private def run : ℕ → ℕ → Box3 → Option Box3
  | 0,_,B => some B
  | n+1,j,B => if validStep j B then run n (j+1) (advance j B) else none

private theorem run_append (n m j : ℕ) (B : Box3) :
    run (n+m) j B = (run n j B).bind (run m (j+n)) := by
  induction n generalizing j B with
  | zero => simp [run]
  | succ n ih =>
    rw [show n+1+m=(n+m)+1 by omega,run,run]
    split
    · rw [ih]
      congr 1
      funext x
      congr 1 <;> omega
    · rfl

private def checkpoint1 : Box3 := gridBox 999829231 1000187742 1332923596 1333163461 994639504 994842904
private def checkpoint2 : Box3 := gridBox 999712403 1000328562 1332611510 1333026847 989258265 989615935
private def checkpoint3 : Box3 := gridBox 999593347 1000477382 1332402302 1332997378 983857810 984373424
private def checkpoint4 : Box3 := gridBox 999471895 1000634322 1332296695 1333075855 978439253 979116562
private def checkpoint5 : Box3 := gridBox 999347853 1000799484 1332295422 1333263091 973003701 973846531
private def checkpoint6 : Box3 := gridBox 999221013 1000972956 1332399229 1333559910 967552252 968564503
private def checkpoint7 : Box3 := gridBox 999091149 1001154810 1332608875 1333967145 962085996 963271646
private def checkpoint8 : Box3 := gridBox 998958014 1001345107 1332925131 1334485644 956606016 957969118
private def checkpoint9 : Box3 := gridBox 998821348 1001543894 1333348779 1335116260 951113388 952658067
private def checkpoint10 : Box3 := gridBox 998680872 1001751202 1333880614 1335859860 945609175 947339631
private def checkpoint11 : Box3 := gridBox 998536289 1001967049 1334521444 1336717322 940094433 942014939
private def checkpoint12 : Box3 := gridBox 998387285 1002191439 1335272090 1337689535 934570211 936685112
private def checkpoint13 : Box3 := gridBox 998233531 1002424363 1336133386 1338777398 929037543 931351255
private def checkpoint14 : Box3 := gridBox 998074680 1002665797 1337106178 1339981820 923497457 926014465
private def checkpoint15 : Box3 := gridBox 997910368 1002915705 1338191327 1341303724 917950967 920675828
private def checkpoint16 : Box3 := gridBox 997740218 1003174036 1339389707 1342744040 912399077 915336416
private def checkpoint17 : Box3 := gridBox 997563837 1003440729 1340702204 1344303709 906842784 909997289
private def checkpoint18 : Box3 := gridBox 997380814 1003715705 1342129722 1345983686 901283070 904659493
private def checkpoint19 : Box3 := gridBox 997190723 1003998876 1343673172 1347784935 895720904 899324063
private def checkpoint20 : Box3 := gridBox 996993125 1004290137 1345333483 1349708428 890157243 893992015
private def checkpoint21 : Box3 := gridBox 996787566 1004589377 1347111599 1351755148 884593036 888664356
private def checkpoint22 : Box3 := gridBox 996573576 1004896465 1349008476 1353926093 879029214 883342079
private def checkpoint23 : Box3 := gridBox 996350670 1005211259 1351025084 1356222264 873466700 878026156
private def checkpoint24 : Box3 := gridBox 996118350 1005533608 1353162405 1358644674 867906401 872717548
private def checkpoint25 : Box3 := gridBox 995876104 1005863345 1355421439 1361194347 862349213 867417201
private def checkpoint26 : Box3 := gridBox 995623406 1006200293 1357803196 1363872316 856796017 862126043
private def checkpoint27 : Box3 := gridBox 995359715 1006544259 1360308703 1366679624 851247681 856844985
private def checkpoint28 : Box3 := gridBox 995084478 1006895061 1362938998 1369617320 845705059 851574924
private def checkpoint29 : Box3 := gridBox 994797126 1007252587 1365695135 1372686464 840168990 846316737
private def checkpoint30 : Box3 := gridBox 994497077 1007616632 1368578180 1375888124 834640298 841071285
private def checkpoint31 : Box3 := gridBox 994183734 1007986961 1371589214 1379223378 829119796 835839412
private def checkpoint32 : Box3 := gridBox 993856487 1008363330 1374729328 1382693310 823608280 830621945
private def checkpoint33 : Box3 := gridBox 993514713 1008745480 1377999631 1386299013 818106531 825419689
private def checkpoint34 : Box3 := gridBox 993157777 1009133143 1381401241 1390041584 812615317 820233436
private def checkpoint35 : Box3 := gridBox 992785031 1009526035 1384935293 1393922132 807135390 815063958
private def checkpoint36 : Box3 := gridBox 992395811 1009923863 1388602933 1397941768 801667487 809912008
private def checkpoint37 : Box3 := gridBox 991989444 1010326321 1392405319 1402101612 796212331 804778318
private def checkpoint38 : Box3 := gridBox 991565242 1010733087 1396343623 1406402790 790770630 799663605
private def checkpoint39 : Box3 := gridBox 991122505 1011143831 1400419027 1410846432 785343076 794568563
private def checkpoint40 : Box3 := gridBox 990660521 1011558208 1404632730 1415433674 779930347 789493870
private def checkpoint41 : Box3 := gridBox 990178563 1011975862 1408985937 1420165655 774533102 784440184
private def checkpoint42 : Box3 := gridBox 989675892 1012396425 1413479868 1425043521 769151991 779408143
private def checkpoint43 : Box3 := gridBox 989151756 1012819514 1418115753 1430068421 763787645 774398365
private def checkpoint44 : Box3 := gridBox 988605393 1013244737 1422894835 1435241506 758440680 769411449
private def checkpoint45 : Box3 := gridBox 988036025 1013671686 1427818365 1440563929 753111698 764447976
private def checkpoint46 : Box3 := gridBox 987442863 1014099942 1432887606 1446036848 747801285 759508503
private def checkpoint47 : Box3 := gridBox 986825103 1014529075 1438103827 1451661423 742510012 754593574
private def checkpoint48 : Box3 := gridBox 986181931 1014958641 1443468311 1457438811 737238434 749703707
private def checkpoint49 : Box3 := gridBox 985512517 1015388186 1448982348 1463370174 731987094 744839405
private def checkpoint50 : Box3 := gridBox 984816023 1015817241 1454647237 1469456675 726756515 740001149
private def checkpoint51 : Box3 := gridBox 984087854 1016246828 1460462456 1475704014 721546652 735189634
private def checkpoint52 : Box3 := gridBox 983324233 1016681215 1466423554 1482116807 716357567 730406041
private def checkpoint53 : Box3 := gridBox 982523710 1017120717 1472530943 1488696830 711189630 725650933
private def checkpoint54 : Box3 := gridBox 981684795 1017565431 1478785306 1495445891 706043195 720924826
private def checkpoint55 : Box3 := gridBox 980805956 1018015471 1485187300 1502365826 700918596 716228216
private def checkpoint56 : Box3 := gridBox 979885615 1018470971 1491737553 1509458504 695816147 711561587
private def checkpoint57 : Box3 := gridBox 978922153 1018932087 1498436662 1516725827 690736145 706925406
private def checkpoint58 : Box3 := gridBox 977913904 1019399001 1505285191 1524169730 685678866 702320129
private def checkpoint59 : Box3 := gridBox 976859156 1019871921 1512283670 1531792182 680644569 697746191
private def checkpoint60 : Box3 := gridBox 975756149 1020351079 1519432588 1539595188 675633494 693204019
private def checkpoint61 : Box3 := gridBox 974603075 1020836733 1526732399 1547580793 670645862 688694022
private def checkpoint62 : Box3 := gridBox 973398078 1021329177 1534183509 1555751078 665681876 684216597
private def checkpoint63 : Box3 := gridBox 972139249 1021828731 1541786285 1564108166 660741722 679772124
private def checkpoint64 : Box3 := gridBox 970824627 1022335751 1549541041 1572654215 655825565 675360974
private def checkpoint65 : Box3 := gridBox 969452200 1022850628 1557448045 1581391434 650933555 670983501
private def checkpoint66 : Box3 := gridBox 968019899 1023373787 1565507509 1590322072 646065820 666640048
private def checkpoint67 : Box3 := gridBox 966525601 1023905697 1573719590 1599448425 641222475 662330943
private def checkpoint68 : Box3 := gridBox 964967126 1024446864 1582084386 1608772838 636403617 658056504
private def checkpoint69 : Box3 := gridBox 963342237 1024997838 1590601930 1618297707 631609323 653817035
private def checkpoint70 : Box3 := gridBox 961648635 1025559215 1599272192 1628025478 626839653 649612828
private def checkpoint71 : Box3 := gridBox 959883964 1026131642 1608095074 1637958655 622094652 645444164
private def checkpoint72 : Box3 := gridBox 958045804 1026715810 1617070401 1648099795 617374348 641311311
private def checkpoint73 : Box3 := gridBox 956131671 1027312466 1626197926 1658451519 612678751 637214525
private def checkpoint74 : Box3 := gridBox 954139016 1027922411 1635477320 1669016509 608007855 633154053
private def checkpoint75 : Box3 := gridBox 952065229 1028546507 1644908175 1679797512 603361637 629130130
private def checkpoint76 : Box3 := gridBox 949907627 1029185672 1654489987 1690797345 598740061 625142983
private def checkpoint77 : Box3 := gridBox 947663460 1029840892 1664222169 1702018897 594143072 621192824
private def checkpoint78 : Box3 := gridBox 945329910 1030513216 1674104036 1713465130 589570600 617279858
private def checkpoint79 : Box3 := gridBox 942904086 1031203765 1684134802 1725139090 585022557 613404281
private def checkpoint80 : Box3 := gridBox 940383024 1031913729 1694313578 1737043903 580498846 609566278
private def checkpoint81 : Box3 := gridBox 937763685 1032644377 1704639367 1749182784 575999349 605766025
private def checkpoint82 : Box3 := gridBox 935042954 1033397055 1715111060 1761559040 571523934 602003689
private def checkpoint83 : Box3 := gridBox 932217643 1034173195 1725727428 1774176074 567072458 598279430
private def checkpoint84 : Box3 := gridBox 929284478 1034974310 1736487125 1787037393 562644757 594593398
private def checkpoint85 : Box3 := gridBox 926240110 1035802007 1747388674 1800146611 558240659 590945737
private def checkpoint86 : Box3 := gridBox 923081109 1036657985 1758430469 1813507454 553859972 587336580
private def checkpoint87 : Box3 := gridBox 919803958 1037544041 1769610769 1827123769 549502495 583766054
private def checkpoint88 : Box3 := gridBox 916405058 1038462073 1780927687 1840999529 545168010 580234282
private def checkpoint89 : Box3 := gridBox 912880722 1039414083 1792379194 1855138839 540856285 576741375
private def checkpoint90 : Box3 := gridBox 909227176 1040402188 1803963110 1869545944 536567076 573287441
private def checkpoint91 : Box3 := gridBox 905440557 1041428613 1815677095 1884225237 532300125 569872579
private def checkpoint92 : Box3 := gridBox 901516911 1042495707 1827518653 1899181268 528055159 566496884
private def checkpoint93 : Box3 := gridBox 897452190 1043605937 1839485115 1914418750 523831893 563160446
private def checkpoint94 : Box3 := gridBox 893242254 1044761902 1851573646 1929942572 519630031 559863345
private def checkpoint95 : Box3 := gridBox 888882868 1045966331 1863781230 1945757803 515449259 556605659
private def checkpoint96 : Box3 := gridBox 884369700 1047222092 1876104671 1961869712 511289253 553387461
private def checkpoint97 : Box3 := gridBox 879698317 1048532198 1888540586 1978283768 507149679 550208817
private def checkpoint98 : Box3 := gridBox 874864190 1049899809 1901085396 1995005657 503030184 547069789
private def checkpoint99 : Box3 := gridBox 869862685 1051328237 1913735331 2012041297 498930408 543970436
private def checkpoint100 : Box3 := gridBox 864689066 1052820955 1926486412 2029396845 494849975 540910812
private def checkpoint101 : Box3 := gridBox 863511185 1053178575 1928852625 2032901420 493981929 540303409
private theorem check0 : run 5 0 init = some checkpoint1 := by decide +kernel
private theorem check1 : run 5 5 checkpoint1 = some checkpoint2 := by decide +kernel
private theorem check2 : run 5 10 checkpoint2 = some checkpoint3 := by decide +kernel
private theorem check3 : run 5 15 checkpoint3 = some checkpoint4 := by decide +kernel
private theorem check4 : run 5 20 checkpoint4 = some checkpoint5 := by decide +kernel
private theorem check5 : run 5 25 checkpoint5 = some checkpoint6 := by decide +kernel
private theorem check6 : run 5 30 checkpoint6 = some checkpoint7 := by decide +kernel
private theorem check7 : run 5 35 checkpoint7 = some checkpoint8 := by decide +kernel
private theorem check8 : run 5 40 checkpoint8 = some checkpoint9 := by decide +kernel
private theorem check9 : run 5 45 checkpoint9 = some checkpoint10 := by decide +kernel
private theorem check10 : run 5 50 checkpoint10 = some checkpoint11 := by decide +kernel
private theorem check11 : run 5 55 checkpoint11 = some checkpoint12 := by decide +kernel
private theorem check12 : run 5 60 checkpoint12 = some checkpoint13 := by decide +kernel
private theorem check13 : run 5 65 checkpoint13 = some checkpoint14 := by decide +kernel
private theorem check14 : run 5 70 checkpoint14 = some checkpoint15 := by decide +kernel
private theorem check15 : run 5 75 checkpoint15 = some checkpoint16 := by decide +kernel
private theorem check16 : run 5 80 checkpoint16 = some checkpoint17 := by decide +kernel
private theorem check17 : run 5 85 checkpoint17 = some checkpoint18 := by decide +kernel
private theorem check18 : run 5 90 checkpoint18 = some checkpoint19 := by decide +kernel
private theorem check19 : run 5 95 checkpoint19 = some checkpoint20 := by decide +kernel
private theorem check20 : run 5 100 checkpoint20 = some checkpoint21 := by decide +kernel
private theorem check21 : run 5 105 checkpoint21 = some checkpoint22 := by decide +kernel
private theorem check22 : run 5 110 checkpoint22 = some checkpoint23 := by decide +kernel
private theorem check23 : run 5 115 checkpoint23 = some checkpoint24 := by decide +kernel
private theorem check24 : run 5 120 checkpoint24 = some checkpoint25 := by decide +kernel
private theorem check25 : run 5 125 checkpoint25 = some checkpoint26 := by decide +kernel
private theorem check26 : run 5 130 checkpoint26 = some checkpoint27 := by decide +kernel
private theorem check27 : run 5 135 checkpoint27 = some checkpoint28 := by decide +kernel
private theorem check28 : run 5 140 checkpoint28 = some checkpoint29 := by decide +kernel
private theorem check29 : run 5 145 checkpoint29 = some checkpoint30 := by decide +kernel
private theorem check30 : run 5 150 checkpoint30 = some checkpoint31 := by decide +kernel
private theorem check31 : run 5 155 checkpoint31 = some checkpoint32 := by decide +kernel
private theorem check32 : run 5 160 checkpoint32 = some checkpoint33 := by decide +kernel
private theorem check33 : run 5 165 checkpoint33 = some checkpoint34 := by decide +kernel
private theorem check34 : run 5 170 checkpoint34 = some checkpoint35 := by decide +kernel
private theorem check35 : run 5 175 checkpoint35 = some checkpoint36 := by decide +kernel
private theorem check36 : run 5 180 checkpoint36 = some checkpoint37 := by decide +kernel
private theorem check37 : run 5 185 checkpoint37 = some checkpoint38 := by decide +kernel
private theorem check38 : run 5 190 checkpoint38 = some checkpoint39 := by decide +kernel
private theorem check39 : run 5 195 checkpoint39 = some checkpoint40 := by decide +kernel
private theorem check40 : run 5 200 checkpoint40 = some checkpoint41 := by decide +kernel
private theorem check41 : run 5 205 checkpoint41 = some checkpoint42 := by decide +kernel
private theorem check42 : run 5 210 checkpoint42 = some checkpoint43 := by decide +kernel
private theorem check43 : run 5 215 checkpoint43 = some checkpoint44 := by decide +kernel
private theorem check44 : run 5 220 checkpoint44 = some checkpoint45 := by decide +kernel
private theorem check45 : run 5 225 checkpoint45 = some checkpoint46 := by decide +kernel
private theorem check46 : run 5 230 checkpoint46 = some checkpoint47 := by decide +kernel
private theorem check47 : run 5 235 checkpoint47 = some checkpoint48 := by decide +kernel
private theorem check48 : run 5 240 checkpoint48 = some checkpoint49 := by decide +kernel
private theorem check49 : run 5 245 checkpoint49 = some checkpoint50 := by decide +kernel
private theorem check50 : run 5 250 checkpoint50 = some checkpoint51 := by decide +kernel
private theorem check51 : run 5 255 checkpoint51 = some checkpoint52 := by decide +kernel
private theorem check52 : run 5 260 checkpoint52 = some checkpoint53 := by decide +kernel
private theorem check53 : run 5 265 checkpoint53 = some checkpoint54 := by decide +kernel
private theorem check54 : run 5 270 checkpoint54 = some checkpoint55 := by decide +kernel
private theorem check55 : run 5 275 checkpoint55 = some checkpoint56 := by decide +kernel
private theorem check56 : run 5 280 checkpoint56 = some checkpoint57 := by decide +kernel
private theorem check57 : run 5 285 checkpoint57 = some checkpoint58 := by decide +kernel
private theorem check58 : run 5 290 checkpoint58 = some checkpoint59 := by decide +kernel
private theorem check59 : run 5 295 checkpoint59 = some checkpoint60 := by decide +kernel
private theorem check60 : run 5 300 checkpoint60 = some checkpoint61 := by decide +kernel
private theorem check61 : run 5 305 checkpoint61 = some checkpoint62 := by decide +kernel
private theorem check62 : run 5 310 checkpoint62 = some checkpoint63 := by decide +kernel
private theorem check63 : run 5 315 checkpoint63 = some checkpoint64 := by decide +kernel
private theorem check64 : run 5 320 checkpoint64 = some checkpoint65 := by decide +kernel
private theorem check65 : run 5 325 checkpoint65 = some checkpoint66 := by decide +kernel
private theorem check66 : run 5 330 checkpoint66 = some checkpoint67 := by decide +kernel
private theorem check67 : run 5 335 checkpoint67 = some checkpoint68 := by decide +kernel
private theorem check68 : run 5 340 checkpoint68 = some checkpoint69 := by decide +kernel
private theorem check69 : run 5 345 checkpoint69 = some checkpoint70 := by decide +kernel
private theorem check70 : run 5 350 checkpoint70 = some checkpoint71 := by decide +kernel
private theorem check71 : run 5 355 checkpoint71 = some checkpoint72 := by decide +kernel
private theorem check72 : run 5 360 checkpoint72 = some checkpoint73 := by decide +kernel
private theorem check73 : run 5 365 checkpoint73 = some checkpoint74 := by decide +kernel
private theorem check74 : run 5 370 checkpoint74 = some checkpoint75 := by decide +kernel
private theorem check75 : run 5 375 checkpoint75 = some checkpoint76 := by decide +kernel
private theorem check76 : run 5 380 checkpoint76 = some checkpoint77 := by decide +kernel
private theorem check77 : run 5 385 checkpoint77 = some checkpoint78 := by decide +kernel
private theorem check78 : run 5 390 checkpoint78 = some checkpoint79 := by decide +kernel
private theorem check79 : run 5 395 checkpoint79 = some checkpoint80 := by decide +kernel
private theorem check80 : run 5 400 checkpoint80 = some checkpoint81 := by decide +kernel
private theorem check81 : run 5 405 checkpoint81 = some checkpoint82 := by decide +kernel
private theorem check82 : run 5 410 checkpoint82 = some checkpoint83 := by decide +kernel
private theorem check83 : run 5 415 checkpoint83 = some checkpoint84 := by decide +kernel
private theorem check84 : run 5 420 checkpoint84 = some checkpoint85 := by decide +kernel
private theorem check85 : run 5 425 checkpoint85 = some checkpoint86 := by decide +kernel
private theorem check86 : run 5 430 checkpoint86 = some checkpoint87 := by decide +kernel
private theorem check87 : run 5 435 checkpoint87 = some checkpoint88 := by decide +kernel
private theorem check88 : run 5 440 checkpoint88 = some checkpoint89 := by decide +kernel
private theorem check89 : run 5 445 checkpoint89 = some checkpoint90 := by decide +kernel
private theorem check90 : run 5 450 checkpoint90 = some checkpoint91 := by decide +kernel
private theorem check91 : run 5 455 checkpoint91 = some checkpoint92 := by decide +kernel
private theorem check92 : run 5 460 checkpoint92 = some checkpoint93 := by decide +kernel
private theorem check93 : run 5 465 checkpoint93 = some checkpoint94 := by decide +kernel
private theorem check94 : run 5 470 checkpoint94 = some checkpoint95 := by decide +kernel
private theorem check95 : run 5 475 checkpoint95 = some checkpoint96 := by decide +kernel
private theorem check96 : run 5 480 checkpoint96 = some checkpoint97 := by decide +kernel
private theorem check97 : run 5 485 checkpoint97 = some checkpoint98 := by decide +kernel
private theorem check98 : run 5 490 checkpoint98 = some checkpoint99 := by decide +kernel
private theorem check99 : run 5 495 checkpoint99 = some checkpoint100 := by decide +kernel
private theorem check100 : run 1 500 checkpoint100 = some checkpoint101 := by decide +kernel
private theorem checkedBounce : run 501 0 init = some checkpoint101 := by
  calc
    run 501 0 init = run 496 5 checkpoint1 := by
      simpa only [check0,Option.bind_some] using run_append 5 496 0 init
    _ = run 491 10 checkpoint2 := by
      simpa only [check1,Option.bind_some] using run_append 5 491 5 checkpoint1
    _ = run 486 15 checkpoint3 := by
      simpa only [check2,Option.bind_some] using run_append 5 486 10 checkpoint2
    _ = run 481 20 checkpoint4 := by
      simpa only [check3,Option.bind_some] using run_append 5 481 15 checkpoint3
    _ = run 476 25 checkpoint5 := by
      simpa only [check4,Option.bind_some] using run_append 5 476 20 checkpoint4
    _ = run 471 30 checkpoint6 := by
      simpa only [check5,Option.bind_some] using run_append 5 471 25 checkpoint5
    _ = run 466 35 checkpoint7 := by
      simpa only [check6,Option.bind_some] using run_append 5 466 30 checkpoint6
    _ = run 461 40 checkpoint8 := by
      simpa only [check7,Option.bind_some] using run_append 5 461 35 checkpoint7
    _ = run 456 45 checkpoint9 := by
      simpa only [check8,Option.bind_some] using run_append 5 456 40 checkpoint8
    _ = run 451 50 checkpoint10 := by
      simpa only [check9,Option.bind_some] using run_append 5 451 45 checkpoint9
    _ = run 446 55 checkpoint11 := by
      simpa only [check10,Option.bind_some] using run_append 5 446 50 checkpoint10
    _ = run 441 60 checkpoint12 := by
      simpa only [check11,Option.bind_some] using run_append 5 441 55 checkpoint11
    _ = run 436 65 checkpoint13 := by
      simpa only [check12,Option.bind_some] using run_append 5 436 60 checkpoint12
    _ = run 431 70 checkpoint14 := by
      simpa only [check13,Option.bind_some] using run_append 5 431 65 checkpoint13
    _ = run 426 75 checkpoint15 := by
      simpa only [check14,Option.bind_some] using run_append 5 426 70 checkpoint14
    _ = run 421 80 checkpoint16 := by
      simpa only [check15,Option.bind_some] using run_append 5 421 75 checkpoint15
    _ = run 416 85 checkpoint17 := by
      simpa only [check16,Option.bind_some] using run_append 5 416 80 checkpoint16
    _ = run 411 90 checkpoint18 := by
      simpa only [check17,Option.bind_some] using run_append 5 411 85 checkpoint17
    _ = run 406 95 checkpoint19 := by
      simpa only [check18,Option.bind_some] using run_append 5 406 90 checkpoint18
    _ = run 401 100 checkpoint20 := by
      simpa only [check19,Option.bind_some] using run_append 5 401 95 checkpoint19
    _ = run 396 105 checkpoint21 := by
      simpa only [check20,Option.bind_some] using run_append 5 396 100 checkpoint20
    _ = run 391 110 checkpoint22 := by
      simpa only [check21,Option.bind_some] using run_append 5 391 105 checkpoint21
    _ = run 386 115 checkpoint23 := by
      simpa only [check22,Option.bind_some] using run_append 5 386 110 checkpoint22
    _ = run 381 120 checkpoint24 := by
      simpa only [check23,Option.bind_some] using run_append 5 381 115 checkpoint23
    _ = run 376 125 checkpoint25 := by
      simpa only [check24,Option.bind_some] using run_append 5 376 120 checkpoint24
    _ = run 371 130 checkpoint26 := by
      simpa only [check25,Option.bind_some] using run_append 5 371 125 checkpoint25
    _ = run 366 135 checkpoint27 := by
      simpa only [check26,Option.bind_some] using run_append 5 366 130 checkpoint26
    _ = run 361 140 checkpoint28 := by
      simpa only [check27,Option.bind_some] using run_append 5 361 135 checkpoint27
    _ = run 356 145 checkpoint29 := by
      simpa only [check28,Option.bind_some] using run_append 5 356 140 checkpoint28
    _ = run 351 150 checkpoint30 := by
      simpa only [check29,Option.bind_some] using run_append 5 351 145 checkpoint29
    _ = run 346 155 checkpoint31 := by
      simpa only [check30,Option.bind_some] using run_append 5 346 150 checkpoint30
    _ = run 341 160 checkpoint32 := by
      simpa only [check31,Option.bind_some] using run_append 5 341 155 checkpoint31
    _ = run 336 165 checkpoint33 := by
      simpa only [check32,Option.bind_some] using run_append 5 336 160 checkpoint32
    _ = run 331 170 checkpoint34 := by
      simpa only [check33,Option.bind_some] using run_append 5 331 165 checkpoint33
    _ = run 326 175 checkpoint35 := by
      simpa only [check34,Option.bind_some] using run_append 5 326 170 checkpoint34
    _ = run 321 180 checkpoint36 := by
      simpa only [check35,Option.bind_some] using run_append 5 321 175 checkpoint35
    _ = run 316 185 checkpoint37 := by
      simpa only [check36,Option.bind_some] using run_append 5 316 180 checkpoint36
    _ = run 311 190 checkpoint38 := by
      simpa only [check37,Option.bind_some] using run_append 5 311 185 checkpoint37
    _ = run 306 195 checkpoint39 := by
      simpa only [check38,Option.bind_some] using run_append 5 306 190 checkpoint38
    _ = run 301 200 checkpoint40 := by
      simpa only [check39,Option.bind_some] using run_append 5 301 195 checkpoint39
    _ = run 296 205 checkpoint41 := by
      simpa only [check40,Option.bind_some] using run_append 5 296 200 checkpoint40
    _ = run 291 210 checkpoint42 := by
      simpa only [check41,Option.bind_some] using run_append 5 291 205 checkpoint41
    _ = run 286 215 checkpoint43 := by
      simpa only [check42,Option.bind_some] using run_append 5 286 210 checkpoint42
    _ = run 281 220 checkpoint44 := by
      simpa only [check43,Option.bind_some] using run_append 5 281 215 checkpoint43
    _ = run 276 225 checkpoint45 := by
      simpa only [check44,Option.bind_some] using run_append 5 276 220 checkpoint44
    _ = run 271 230 checkpoint46 := by
      simpa only [check45,Option.bind_some] using run_append 5 271 225 checkpoint45
    _ = run 266 235 checkpoint47 := by
      simpa only [check46,Option.bind_some] using run_append 5 266 230 checkpoint46
    _ = run 261 240 checkpoint48 := by
      simpa only [check47,Option.bind_some] using run_append 5 261 235 checkpoint47
    _ = run 256 245 checkpoint49 := by
      simpa only [check48,Option.bind_some] using run_append 5 256 240 checkpoint48
    _ = run 251 250 checkpoint50 := by
      simpa only [check49,Option.bind_some] using run_append 5 251 245 checkpoint49
    _ = run 246 255 checkpoint51 := by
      simpa only [check50,Option.bind_some] using run_append 5 246 250 checkpoint50
    _ = run 241 260 checkpoint52 := by
      simpa only [check51,Option.bind_some] using run_append 5 241 255 checkpoint51
    _ = run 236 265 checkpoint53 := by
      simpa only [check52,Option.bind_some] using run_append 5 236 260 checkpoint52
    _ = run 231 270 checkpoint54 := by
      simpa only [check53,Option.bind_some] using run_append 5 231 265 checkpoint53
    _ = run 226 275 checkpoint55 := by
      simpa only [check54,Option.bind_some] using run_append 5 226 270 checkpoint54
    _ = run 221 280 checkpoint56 := by
      simpa only [check55,Option.bind_some] using run_append 5 221 275 checkpoint55
    _ = run 216 285 checkpoint57 := by
      simpa only [check56,Option.bind_some] using run_append 5 216 280 checkpoint56
    _ = run 211 290 checkpoint58 := by
      simpa only [check57,Option.bind_some] using run_append 5 211 285 checkpoint57
    _ = run 206 295 checkpoint59 := by
      simpa only [check58,Option.bind_some] using run_append 5 206 290 checkpoint58
    _ = run 201 300 checkpoint60 := by
      simpa only [check59,Option.bind_some] using run_append 5 201 295 checkpoint59
    _ = run 196 305 checkpoint61 := by
      simpa only [check60,Option.bind_some] using run_append 5 196 300 checkpoint60
    _ = run 191 310 checkpoint62 := by
      simpa only [check61,Option.bind_some] using run_append 5 191 305 checkpoint61
    _ = run 186 315 checkpoint63 := by
      simpa only [check62,Option.bind_some] using run_append 5 186 310 checkpoint62
    _ = run 181 320 checkpoint64 := by
      simpa only [check63,Option.bind_some] using run_append 5 181 315 checkpoint63
    _ = run 176 325 checkpoint65 := by
      simpa only [check64,Option.bind_some] using run_append 5 176 320 checkpoint64
    _ = run 171 330 checkpoint66 := by
      simpa only [check65,Option.bind_some] using run_append 5 171 325 checkpoint65
    _ = run 166 335 checkpoint67 := by
      simpa only [check66,Option.bind_some] using run_append 5 166 330 checkpoint66
    _ = run 161 340 checkpoint68 := by
      simpa only [check67,Option.bind_some] using run_append 5 161 335 checkpoint67
    _ = run 156 345 checkpoint69 := by
      simpa only [check68,Option.bind_some] using run_append 5 156 340 checkpoint68
    _ = run 151 350 checkpoint70 := by
      simpa only [check69,Option.bind_some] using run_append 5 151 345 checkpoint69
    _ = run 146 355 checkpoint71 := by
      simpa only [check70,Option.bind_some] using run_append 5 146 350 checkpoint70
    _ = run 141 360 checkpoint72 := by
      simpa only [check71,Option.bind_some] using run_append 5 141 355 checkpoint71
    _ = run 136 365 checkpoint73 := by
      simpa only [check72,Option.bind_some] using run_append 5 136 360 checkpoint72
    _ = run 131 370 checkpoint74 := by
      simpa only [check73,Option.bind_some] using run_append 5 131 365 checkpoint73
    _ = run 126 375 checkpoint75 := by
      simpa only [check74,Option.bind_some] using run_append 5 126 370 checkpoint74
    _ = run 121 380 checkpoint76 := by
      simpa only [check75,Option.bind_some] using run_append 5 121 375 checkpoint75
    _ = run 116 385 checkpoint77 := by
      simpa only [check76,Option.bind_some] using run_append 5 116 380 checkpoint76
    _ = run 111 390 checkpoint78 := by
      simpa only [check77,Option.bind_some] using run_append 5 111 385 checkpoint77
    _ = run 106 395 checkpoint79 := by
      simpa only [check78,Option.bind_some] using run_append 5 106 390 checkpoint78
    _ = run 101 400 checkpoint80 := by
      simpa only [check79,Option.bind_some] using run_append 5 101 395 checkpoint79
    _ = run 96 405 checkpoint81 := by
      simpa only [check80,Option.bind_some] using run_append 5 96 400 checkpoint80
    _ = run 91 410 checkpoint82 := by
      simpa only [check81,Option.bind_some] using run_append 5 91 405 checkpoint81
    _ = run 86 415 checkpoint83 := by
      simpa only [check82,Option.bind_some] using run_append 5 86 410 checkpoint82
    _ = run 81 420 checkpoint84 := by
      simpa only [check83,Option.bind_some] using run_append 5 81 415 checkpoint83
    _ = run 76 425 checkpoint85 := by
      simpa only [check84,Option.bind_some] using run_append 5 76 420 checkpoint84
    _ = run 71 430 checkpoint86 := by
      simpa only [check85,Option.bind_some] using run_append 5 71 425 checkpoint85
    _ = run 66 435 checkpoint87 := by
      simpa only [check86,Option.bind_some] using run_append 5 66 430 checkpoint86
    _ = run 61 440 checkpoint88 := by
      simpa only [check87,Option.bind_some] using run_append 5 61 435 checkpoint87
    _ = run 56 445 checkpoint89 := by
      simpa only [check88,Option.bind_some] using run_append 5 56 440 checkpoint88
    _ = run 51 450 checkpoint90 := by
      simpa only [check89,Option.bind_some] using run_append 5 51 445 checkpoint89
    _ = run 46 455 checkpoint91 := by
      simpa only [check90,Option.bind_some] using run_append 5 46 450 checkpoint90
    _ = run 41 460 checkpoint92 := by
      simpa only [check91,Option.bind_some] using run_append 5 41 455 checkpoint91
    _ = run 36 465 checkpoint93 := by
      simpa only [check92,Option.bind_some] using run_append 5 36 460 checkpoint92
    _ = run 31 470 checkpoint94 := by
      simpa only [check93,Option.bind_some] using run_append 5 31 465 checkpoint93
    _ = run 26 475 checkpoint95 := by
      simpa only [check94,Option.bind_some] using run_append 5 26 470 checkpoint94
    _ = run 21 480 checkpoint96 := by
      simpa only [check95,Option.bind_some] using run_append 5 21 475 checkpoint95
    _ = run 16 485 checkpoint97 := by
      simpa only [check96,Option.bind_some] using run_append 5 16 480 checkpoint96
    _ = run 11 490 checkpoint98 := by
      simpa only [check97,Option.bind_some] using run_append 5 11 485 checkpoint97
    _ = run 6 495 checkpoint99 := by
      simpa only [check98,Option.bind_some] using run_append 5 6 490 checkpoint98
    _ = run 1 500 checkpoint100 := by
      simpa only [check99,Option.bind_some] using run_append 5 1 495 checkpoint99
    _ = some checkpoint101 := check100

end BounceInterval

namespace BounceInterval

open TruthMines.IntervalBnB
local infixl:65 " ⊞ " => add
local infixl:65 " ⊟ " => sub
local infixl:70 " ⊠ " => mul
local infixl:70 " ⊡ " => div

/-- The real three-state feedback field, evaluated before discretization. -/
private def feedbackRad (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  let d := K/(576*z)
  x*x*(1-1/P)-d

private def feedbackX (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  let d := K/(576*z)
  let R := Real.sqrt (feedbackRad p pd x P z)
  p*x*(2*(x*x)/P+2*d-3/2)+3*(x*x)-2*(x*x)/P-2*d-4*R+1/2

private def feedbackP (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  let d := K/(576*z)
  2*p*(x*x)+4*p*d*P+x*(3*P-2)

private def feedbackZ (p pd x P z : ℝ) : ℝ :=
  let K := 2*pd+p*p-1
  4*p*K/576-p*z-4*x*z/P

private theorem validStep_bounds {j : ℕ} {B : Box3} (h : validStep j B=true) :
    let U := enlarged B
    let R := (enclosure j B).1
    let F := (enclosure j B).2
    (4/5:ℚ)≤U.x.lo ∧ U.x.hi≤6/5 ∧
    (13/10:ℚ)≤U.P.lo ∧ U.P.hi≤21/10 ∧
    (9/20:ℚ)≤U.z.lo ∧ U.z.hi≤11/10 ∧
    (1/5:ℚ)≤R.lo ∧
    -4<F.x.lo ∧ F.x.hi<4 ∧ -8<F.P.lo ∧ F.P.hi<8 ∧ -5<F.z.lo ∧ F.z.hi<5 := by
  have low (I : Ivl) (z : ℤ) (hz : z≤I.l) : (z:ℚ)/D≤I.lo :=
    div_le_div_of_nonneg_right (by exact_mod_cast hz) D_pos.le
  have high (I : Ivl) (z : ℤ) (hz : I.h≤z) : I.hi≤(z:ℚ)/D :=
    div_le_div_of_nonneg_right (by exact_mod_cast hz) D_pos.le
  have low' (I : Ivl) (z : ℤ) (hz : z<I.l) : (z:ℚ)/D<I.lo :=
    div_lt_div_of_pos_right (by exact_mod_cast hz) D_pos
  have high' (I : Ivl) (z : ℤ) (hz : I.h<z) : I.hi<(z:ℚ)/D :=
    div_lt_div_of_pos_right (by exact_mod_cast hz) D_pos
  simp only [validStep,boxWithin,strictBound,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩ := h
  dsimp only
  exact ⟨by convert low _ _ h1 using 1 <;> norm_num [D],
    by convert high _ _ h2 using 1 <;> norm_num [D],
    by convert low _ _ h3 using 1 <;> norm_num [D],
    by convert high _ _ h4 using 1 <;> norm_num [D],
    by convert low _ _ h5 using 1 <;> norm_num [D],
    by convert high _ _ h6 using 1 <;> norm_num [D],
    by convert low _ _ h7 using 1 <;> norm_num [D],
    by convert low' _ _ h8 using 1 <;> norm_num [D],
    by convert high' _ _ h9 using 1 <;> norm_num [D],
    by convert low' _ _ h10 using 1 <;> norm_num [D],
    by convert high' _ _ h11 using 1 <;> norm_num [D],
    by convert low' _ _ h12 using 1 <;> norm_num [D],
    by convert high' _ _ h13 using 1 <;> norm_num [D]⟩

/-- All four real quantities lie in their rational enclosure. This is a
compositional proof, not an assumption on the trajectory. -/
private theorem enclosure_contains {j : ℕ} {B : Box3} (h : validStep j B=true)
    {p pd x P z : ℝ} (hp : (velocityBox j).Contains p) (hpd : (accelerationBox j).Contains pd)
    (hx : (enlarged B).x.Contains x) (hP : (enlarged B).P.Contains P)
    (hz : (enlarged B).z.Contains z) :
    (enclosure j B).1.Contains (feedbackRad p pd x P z) ∧
      (enclosure j B).2.x.Contains (feedbackX p pd x P z) ∧
      (enclosure j B).2.P.Contains (feedbackP p pd x P z) ∧
      (enclosure j B).2.z.Contains (feedbackZ p pd x P z) := by
  let I := velocityBox j
  let J := accelerationBox j
  let U := enlarged B
  let KI := point 2 ⊠ J ⊞ I ⊠ I ⊟ point 1
  let ZI := point 576 ⊠ U.z
  let dI := KI ⊡ ZI
  let RI := U.x ⊠ U.x ⊠ (point 1 ⊟ point 1 ⊡ U.P) ⊟ dI
  obtain ⟨hxl,hxh,hPl,hPh,hzl,hzh,hrad,hfxl,hfxh,hfPl,hfPh,hfzl,hfzh⟩ := validStep_bounds h
  have hpP : 0<U.P.lo := by linarith
  have hpZ : 0<U.z.lo := by linarith
  have hK : KI.Contains (2*pd+p*p-1) := by
    simpa [KI,I,J,Rat.cast_ofNat] using
      sub_contains (add_contains (mul_contains (point_contains 2) hpd) (mul_contains hp hp))
        (point_contains 1)
  have hZI : 0<ZI.lo := by
    have hzorder : U.z.l≤U.z.h := by
      have ho : U.z.lo≤U.z.hi := by exact_mod_cast hz.1.trans hz.2
      unfold Ivl.lo Ivl.hi at ho
      exact_mod_cast (le_of_div_le_div_right D_pos ho)
    have hzl : 0<U.z.l := by
      unfold Ivl.lo at hpZ
      exact_mod_cast (pos_of_div_pos_left hpZ D_pos.le)
    have hpt : point 576 = ⟨576000000000,576000000000⟩ := by decide +kernel
    have he : ZI.lo=(576:ℚ)*U.z.lo := by
      unfold ZI mul Ivl.lo
      rw [hpt]
      change ((edivLo (mulLo ⟨576000000000,576000000000⟩ U.z) mesh:ℤ):ℚ)/D =
        576*((U.z.l:ℚ)/D)
      have hm : mulLo ⟨576000000000,576000000000⟩ U.z = (576*U.z.l)*mesh := by
        unfold mulLo
        simp only [min_eq_left (mul_le_mul_of_nonneg_left hzorder (by decide : (0:ℤ)≤576000000000)),min_self]
        unfold mesh
        ring
      rw [hm,edivLo,Int.mul_ediv_cancel _ mesh_pos.ne']
      push_cast
      ring
    rw [he]
    positivity
  have hden : ZI.Contains (576*z) := by
    simpa [ZI,U,Rat.cast_ofNat] using mul_contains (point_contains 576) hz
  have hd : dI.Contains ((2*pd+p*p-1)/(576*z)) := div_contains hZI hK hden
  have hR : RI.Contains (feedbackRad p pd x P z) := by
    unfold feedbackRad
    exact sub_contains (mul_contains (mul_contains hx hx)
      (sub_contains (point_contains 1) (div_contains hpP (point_contains 1) hP))) hd
  have hsqrt : (sqRoot RI).Contains (Real.sqrt (feedbackRad p pd x P z)) :=
    root_contains (by linarith) hR
  have hx2 := mul_contains hx hx
  refine ⟨hR,?_,?_,?_⟩
  · unfold feedbackX
    exact add_contains (sub_contains (sub_contains (sub_contains
      (add_contains (mul_contains (mul_contains hp hx)
        (sub_contains (add_contains (div_contains hpP (mul_contains (point_contains 2) hx2) hP)
          (mul_contains (point_contains 2) hd)) (point_contains (3/2))))
        (mul_contains (point_contains 3) hx2))
      (div_contains hpP (mul_contains (point_contains 2) hx2) hP))
      (mul_contains (point_contains 2) hd)) (mul_contains (point_contains 4) hsqrt)) (point_contains (1/2))
  · unfold feedbackP
    exact add_contains (add_contains (mul_contains (mul_contains (point_contains 2) hp) hx2)
      (mul_contains (mul_contains (mul_contains (point_contains 4) hp) hd) hP))
      (mul_contains hx (sub_contains (mul_contains (point_contains 3) hP) (point_contains 2)))
  · unfold feedbackZ
    exact sub_contains (sub_contains
      (div_contains (by norm_num [point,Ivl.lo,D])
        (mul_contains (mul_contains (point_contains 4) hp) hK) (point_contains 576))
      (mul_contains hp hz))
      (div_contains hpP (mul_contains (mul_contains (point_contains 4) hx) hz) hP)

end BounceInterval

section SmoothRadialVelocity

open MeasureTheory

private def primitive (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, f u

private theorem primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (primitive f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

private theorem primitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive f) := by
  rw [contDiff_infty]
  intro n
  have hdiff : Differentiable ℝ (primitive f) := fun t => (primitive_deriv hf.continuous t).differentiableAt
  have hd : deriv (primitive f)=f := funext fun t => (primitive_deriv hf.continuous t).deriv
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ n =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    exact ⟨hdiff,by simp,hd ▸ hf.of_le (by simp)⟩

private def smoothH (t : ℝ) : ℝ := Real.smoothTransition (2000*t)

private theorem smoothH_smooth : ContDiff ℝ ∞ smoothH := by
  unfold smoothH
  exact Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem smoothH_zero {t : ℝ} (ht : t≤0) : smoothH t=0 :=
  Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht)

private theorem smoothH_one {t : ℝ} (ht : 1/2000≤t) : smoothH t=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem smoothH_mono : Monotone smoothH := fun _ _ h =>
  Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left h (by norm_num))

private def prescribedP (t : ℝ) : ℝ :=
  -1+8*(primitive smoothH t-primitive smoothH (t-1/4))

private theorem prescribedP_smooth : ContDiff ℝ ∞ prescribedP := by
  unfold prescribedP
  exact contDiff_const.add (contDiff_const.mul
    ((primitive_smooth smoothH_smooth).sub ((primitive_smooth smoothH_smooth).comp
      (contDiff_id.sub contDiff_const))))

private def prescribedPD (t : ℝ) : ℝ := 8*(smoothH t-smoothH (t-1/4))

private theorem prescribedP_deriv (t : ℝ) : HasDerivAt prescribedP (prescribedPD t) t := by
  have h := primitive_deriv smoothH_smooth.continuous t
  have g := (primitive_deriv smoothH_smooth.continuous (t-1/4)).comp t
    ((hasDerivAt_id t).sub_const (1/4))
  convert ((h.sub g).const_mul 8).const_add (-1) using 1 <;>
    simp [prescribedP,prescribedPD,Function.comp_apply] <;> ring

private theorem prescribedP_integral (t : ℝ) :
    prescribedP t = -1+8*(∫ u in (t-1/4)..t,smoothH u) := by
  unfold prescribedP primitive
  have h := intervalIntegral.integral_add_adjacent_intervals
    (smoothH_smooth.continuous.intervalIntegrable (0:ℝ) (t-1/4))
    (smoothH_smooth.continuous.intervalIntegrable (t-1/4) t)
  rw [← h]
  ring

private theorem prescribedP_left {t : ℝ} (ht : t≤0) : prescribedP t = -1 := by
  rw [prescribedP_integral]
  have h : (∫ u in (t-1/4)..t,smoothH u)=∫ u in (t-1/4)..t,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : t-1/4≤t)]
    intro u hu
    exact smoothH_zero (hu.2.trans ht)
  rw [h]
  simp

private theorem prescribedP_right {t : ℝ} (ht : 501/2000≤t) : prescribedP t = 1 := by
  rw [prescribedP_integral]
  have h : (∫ u in (t-1/4)..t,smoothH u)=∫ u in (t-1/4)..t,(1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by linarith : t-1/4≤t)]
    intro u hu
    exact smoothH_one (by linarith [hu.1])
  rw [h,intervalIntegral.integral_const]
  simp only [smul_eq_mul,mul_one]
  ring

private theorem prescribedP_bounds (t : ℝ) : -1≤prescribedP t ∧ prescribedP t≤1 := by
  rw [prescribedP_integral]
  have ht : t-1/4≤t := by linarith
  have hc := smoothH_smooth.continuous.intervalIntegrable (t-1/4) t
  have h₁ := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := (0:ℝ))) hc
    (fun u _ => Real.smoothTransition.nonneg (2000*u))
  have h₂ := intervalIntegral.integral_mono_on ht hc (intervalIntegrable_const (c := (1:ℝ)))
    (fun u _ => Real.smoothTransition.le_one (2000*u))
  simp [intervalIntegral.integral_const,smul_eq_mul] at h₁ h₂
  constructor <;> linarith

private theorem prescribedPD_bounds (t : ℝ) : 0≤prescribedPD t ∧ prescribedPD t≤8 := by
  unfold prescribedPD
  have hh := smoothH_mono (show t-1/4≤t by linarith)
  have hu := Real.smoothTransition.le_one (2000*t)
  have hl := Real.smoothTransition.nonneg (2000*(t-1/4))
  change smoothH t≤1 at hu
  change 0≤smoothH (t-1/4) at hl
  constructor <;> linarith

private theorem prescribedPD_middle {t : ℝ} (ht₀ : 1/2000≤t) (ht₁ : t≤1/4) :
    prescribedPD t = 8 := by
  unfold prescribedPD
  rw [smoothH_one ht₀,smoothH_zero (by linarith)]
  ring

private theorem prescribedP_mono : Monotone prescribedP := by
  apply monotone_of_deriv_nonneg (fun x => (prescribedP_deriv x).differentiableAt)
  intro x
  rw [(prescribedP_deriv x).deriv]
  exact (prescribedPD_bounds x).1

private theorem prescribedP_upper_linear {t : ℝ} (ht : 0≤t) :
    prescribedP t≤ -1+8*t := by
  let F := fun u : ℝ => 8*u-prescribedP u
  have hF (u : ℝ) : HasDerivAt F (8-prescribedPD u) u := by
    simpa [F] using (((hasDerivAt_id u).const_mul 8).sub (prescribedP_deriv u))
  have hm : Monotone F := monotone_of_deriv_nonneg (fun u => (hF u).differentiableAt)
    (fun u => by rw [(hF u).deriv]; linarith [(prescribedPD_bounds u).2])
  have hh := hm ht
  dsimp [F] at hh
  rw [prescribedP_left le_rfl] at hh
  linarith

private theorem prescribedP_lower_linear {t : ℝ} (ht₀ : 1/2000≤t) (ht₁ : t≤1/4) :
    -1+8*(t-1/2000)≤prescribedP t := by
  have hi : (∫ u in (1/2000:ℝ)..t,prescribedPD u) =
      prescribedP t-prescribedP (1/2000) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => prescribedP_deriv u)
      ((smoothH_smooth.continuous.sub (smoothH_smooth.continuous.comp
        (continuous_id.sub continuous_const))).const_mul 8 |>.intervalIntegrable _ _)
  have he : (∫ u in (1/2000:ℝ)..t,prescribedPD u) =
      ∫ u in (1/2000:ℝ)..t,(8:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht₀]
    intro u hu
    exact prescribedPD_middle hu.1 (hu.2.trans ht₁)
  rw [he,intervalIntegral.integral_const,smul_eq_mul] at hi
  linarith [(prescribedP_bounds (1/2000)).1]

end SmoothRadialVelocity

/-! ### Smooth solutions of bounded-support radial vector fields

The local solutions from Picard–Lindelöf agree on overlapping time
slabs by uniqueness. The bound and Lipschitz constant on any finite
slab come from compact support in the spatial state. This is needed
for the controlled bounce, not an assumption that the uncontrolled
polynomial field has global solutions.
-/

section SmoothODE

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [CompleteSpace V]

private theorem finite_slab_bounds
    (F : ℝ → V → V)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (R : ℝ)
    (hR : 0<R)
    (hzero : ∀ t y, R≤‖y‖ → F t y=0) (N : ℕ) :
    ∃ L K : ℝ≥0,
      (∀ t ∈ Icc (-(N:ℝ)) (N:ℝ), ∀ y : V, ‖F t y‖≤(L:ℝ)) ∧
      (∀ t ∈ Icc (-(N:ℝ)) (N:ℝ), LipschitzWith K (F t)) := by
  let B : Set (ℝ × V) := Icc (-(N:ℝ)) (N:ℝ) ×ˢ Metric.closedBall (0:V) (R+1)
  have hc : IsCompact B := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by simp)
  obtain ⟨L₀,hL₀⟩ := hc.exists_bound_of_continuousOn hF.continuous.continuousOn
  let L : ℝ≥0 := ⟨max L₀ 0,le_max_right _ _⟩
  have hL : ∀ t ∈ Icc (-(N:ℝ)) (N:ℝ), ∀ y : V, ‖F t y‖≤(L:ℝ) := by
    intro t ht y
    by_cases hy : ‖y‖≤R+1
    · exact (hL₀ (t,y) ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩).trans
        (le_max_left _ _)
    · rw [hzero t y (by linarith),norm_zero]
      exact le_max_right _ _
  have hfd : Continuous (fun z : ℝ×V => fderiv ℝ (Function.uncurry F) z) :=
    hc1.continuous_fderiv one_ne_zero
  obtain ⟨K₀,hK₀⟩ := hc.exists_bound_of_continuousOn hfd.continuousOn
  let K : ℝ≥0 := ⟨max K₀ 0,le_max_right _ _⟩
  refine ⟨L,K,hL,?_⟩
  intro t ht
  rw [← lipschitzOnWith_univ]
  apply convex_univ.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
  · intro y _
    exact (hc1.differentiable one_ne_zero (t,y)).comp y
      ((differentiableAt_const t).prodMk differentiableAt_id)
  · intro y _
    rw [← NNReal.coe_le_coe,coe_nnnorm]
    by_cases hy : ‖y‖≤R+1
    · have hinr : HasFDerivAt (fun z : V => (t,z)) (ContinuousLinearMap.inr ℝ ℝ V) y :=
        (hasFDerivAt_const t y).prodMk (hasFDerivAt_id y)
      have hc2 := (hc1.differentiable one_ne_zero (t,y)).hasFDerivAt.comp y hinr
      rw [show fderiv ℝ (F t) y =
        (fderiv ℝ (Function.uncurry F) (t,y)).comp (ContinuousLinearMap.inr ℝ ℝ V) from hc2.fderiv]
      calc
        _ ≤ ‖fderiv ℝ (Function.uncurry F) (t,y)‖ * ‖ContinuousLinearMap.inr ℝ ℝ V‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ (Function.uncurry F) (t,y)‖ * 1 := by
          gcongr
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v=>by simp [Prod.norm_def])
        _ = _ := mul_one _
        _ ≤ K₀ := hK₀ (t,y) ⟨ht,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩
        _ ≤ (K:ℝ) := le_max_left _ _
    · have ho : IsOpen {z : V | R<‖z‖} := isOpen_lt continuous_const continuous_norm
      have hm : y ∈ {z : V | R<‖z‖} := by change R<‖y‖; linarith
      have he : F t =ᶠ[𝓝 y] (fun _=>(0:V)) :=
        eventually_of_mem (ho.mem_nhds hm) (fun z hz => hzero _ _ (le_of_lt hz))
      rw [((hasFDerivAt_const (0:V) y).congr_of_eventuallyEq he).fderiv,norm_zero]
      exact le_max_right _ _

private theorem exists_smooth_boundedSupport_solution
    (F : ℝ → V → V)
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) (R : ℝ) (hR : 0<R)
    (hzero : ∀ t y, R≤‖y‖ → F t y=0) (y₀ : V) :
    ∃ y : ℝ → V, y 0=y₀ ∧ ContDiff ℝ ∞ y ∧ ∀ t, HasDerivAt y (F t (y t)) t := by
  have hslab (n : ℕ) : ∃ Y : ℝ→V, Y 0=y₀ ∧
      ∀ t ∈ Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ),
        HasDerivWithinAt Y (F t (Y t)) (Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) t := by
    set N := n+1
    obtain ⟨L,K,hL,hK⟩ := finite_slab_bounds F hF R hR hzero N
    have hp : (0:ℝ)∈Icc (-(N:ℝ)) (N:ℝ) := by
      constructor <;> positivity
    let a : ℝ≥0 := L*(N:ℝ≥0)+1
    have hpl : IsPicardLindelof F ⟨0,hp⟩ y₀ a 0 L K :=
      { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
        continuousOn := fun x _ => (hF.continuous.comp
          (continuous_id.prodMk (continuous_const (y:=x)))).continuousOn
        norm_le := fun t ht x _ => hL t ht x
        mul_max_le := by
          rw [tsub_zero]
          dsimp [a]
          push_cast
          simp only [sub_zero,zero_sub,neg_neg,max_self]
          linarith }
    exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose Y hY0 hYd using hslab
  have hYat (n : ℕ) {t : ℝ}
      (ht : t∈Ioo (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) :
      HasDerivAt (Y n) (F t (Y n t)) t :=
    (hYd n t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hYe {m n : ℕ} (hmn : m≤n) :
      EqOn (Y m) (Y n) (Icc (-((m+1:ℕ):ℝ)) ((m+1:ℕ):ℝ)) := by
    obtain ⟨_,K,_,hK⟩ := finite_slab_bounds F hF R hR hzero (n+1)
    have hmn' : ((m+1:ℕ):ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hsub : Icc (-((m+1:ℕ):ℝ)) ((m+1:ℕ):ℝ) ⊆
        Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ) :=
      fun t ht=>⟨by linarith [ht.1],by linarith [ht.2]⟩
    apply ODE_solution_unique_of_mem_Icc (v:=F) (s:=fun _=>univ) (K:=K) (t₀:=0)
    · intro t ht
      exact (hK t (hsub ⟨ht.1.le,ht.2.le⟩)).lipschitzOnWith
    · constructor <;> positivity
    · exact fun t ht => (hYd m t ht).continuousWithinAt
    · exact fun _ ht => hYat m ht
    · intro _ _; trivial
    · exact (show ContinuousOn (Y n) _ from fun t ht => (hYd n t ht).continuousWithinAt).mono hsub
    · intro t ht
      exact hYat n ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · intro _ _; trivial
    · rw [hY0,hY0]
  let y : ℝ→V := fun t=>Y (Nat.ceil |t|+1) t
  have hy_eq {n : ℕ} {t : ℝ} (ht : t∈Icc (-((n+1:ℕ):ℝ)) ((n+1:ℕ):ℝ)) :
      y t=Y n t := by
    dsimp [y]
    set m := Nat.ceil |t|+1
    rcases le_total m n with hm | hm
    · have ht' : |t|≤((m+1:ℕ):ℝ) := by
        have hc := Nat.le_ceil |t|
        dsimp [m]; push_cast; linarith
      exact hYe hm (abs_le.mp ht')
    · exact (hYe hm ht).symm
  have hd (t : ℝ) : HasDerivAt y (F t (y t)) t := by
    let n := Nat.ceil |t|+1
    have ht : |t|<((n+1:ℕ):ℝ) := by
      have hc := Nat.le_ceil |t|
      dsimp [n]; push_cast; linarith
    have he : y=ᶠ[𝓝 t] Y n :=
      eventually_of_mem (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)
        (fun _ hu=>hy_eq ⟨hu.1.le,hu.2.le⟩)
    rw [he.self_of_nhds]
    exact (hYat n (abs_lt.mp ht)).congr_of_eventuallyEq he
  have hs : ContDiff ℝ ∞ y := by
    rw [contDiff_infty]
    intro n
    have hyD : Differentiable ℝ y := fun t=>(hd t).differentiableAt
    have hde : deriv y = fun t=>Function.uncurry F (t,y t) := funext fun t=>(hd t).deriv
    induction n with
    | zero => exact contDiff_zero.mpr hyD.continuous
    | succ n ih =>
      have h : ContDiff ℝ ((n:ℕ)+1:ℕ∞ω) y := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨hyD,by simp,?_⟩
        rw [hde]
        exact (hF.of_le (by simp)).comp (contDiff_id.prodMk ih)
      exact_mod_cast h
  exact ⟨y,by dsimp [y]; exact hY0 _,hs,hd⟩

end SmoothODE

namespace BounceInterval

open TruthMines.IntervalBnB

private theorem velocityBox_contains (j : ℕ) (hj : j<501) {t : ℝ}
    (ht : (j:ℝ)/2000≤t ∧ t≤((j:ℝ)+1)/2000) :
    (velocityBox j).Contains (prescribedP t) := by
  have ht0 : 0≤t := (by positivity : (0:ℝ)≤(j:ℝ)/2000).trans ht.1
  have hupper := prescribedP_upper_linear ht0
  have hbase := prescribedP_bounds t
  have hlower : -1+8*((j:ℝ)-1)/2000≤prescribedP t := by
    by_cases h : j=0
    · subst j; simp only [Nat.cast_zero]
      linarith [hbase.1]
    · have hj1 : (1:ℝ)≤(j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have hj5 : (j:ℝ)≤500 := by exact_mod_cast Nat.le_of_lt_succ hj
      have hd := prescribedP_lower_linear (t:=(j:ℝ)/2000) (by linarith) (by linarith)
      have hh := prescribedP_mono ht.1
      linarith
  change ((gridInterval _ _).lo:ℝ)≤prescribedP t ∧ prescribedP t≤((gridInterval _ _).hi:ℝ)
  unfold Ivl.lo Ivl.hi gridInterval velocityBox D at *
  push_cast
  constructor
  · apply (div_le_iff₀ (by norm_num : (0:ℝ)<1000000000)).2
    rw [Int.cast_max]
    exact max_le (by linarith [hbase.1]) (by linarith)
  · apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000000000)).2
    rw [Int.cast_min]
    exact le_min (by linarith [hbase.2]) (by linarith)

private theorem accelerationBox_contains (j : ℕ) (hj : j<501) {t : ℝ}
    (ht : (j:ℝ)/2000≤t ∧ t≤((j:ℝ)+1)/2000) :
    (accelerationBox j).Contains (prescribedPD t) := by
  unfold accelerationBox
  split
  · simpa [Interval.Contains,Ivl.realInterval,Ivl.lo,Ivl.hi,gridInterval,D] using prescribedPD_bounds t
  · rename_i h
    have hj1 : (1:ℝ)≤(j:ℝ) := by
      exact_mod_cast (show 1≤j by omega)
    have hj4 : (j:ℝ)≤499 := by exact_mod_cast (show j≤499 by omega)
    rw [prescribedPD_middle (by linarith [ht.1]) (by linarith [ht.2])]
    exact point_contains 8

private def contains (B : Box3) (y : Vec3) : Prop :=
  B.x.Contains (y 0) ∧ B.P.Contains (y 1) ∧ B.z.Contains (y 2)

private def openContains (B : Box3) (y : Vec3) : Prop :=
  ((B.x.lo:ℝ)<y 0 ∧ y 0<(B.x.hi:ℝ)) ∧
    ((B.P.lo:ℝ)<y 1 ∧ y 1<(B.P.hi:ℝ)) ∧
    ((B.z.lo:ℝ)<y 2 ∧ y 2<(B.z.hi:ℝ))

private theorem openContains_open (B : Box3) (y : ℝ→Vec3) (hy : Continuous y) :
    IsOpen {t : ℝ | openContains B (y t)} := by
  unfold openContains
  have cont (i : Fin 3) : Continuous fun t => y t i :=
    (EuclideanSpace.proj i).continuous.comp hy
  exact ((isOpen_lt continuous_const (cont 0)).inter (isOpen_lt (cont 0) continuous_const)).inter
    (((isOpen_lt continuous_const (cont 1)).inter (isOpen_lt (cont 1) continuous_const)).inter
      ((isOpen_lt continuous_const (cont 2)).inter (isOpen_lt (cont 2) continuous_const)))

private theorem openContains_contains {B : Box3} {y : Vec3}
    (h : openContains B y) : contains B y :=
  ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.1.le,h.2.1.2.le⟩,⟨h.2.2.1.le,h.2.2.2.le⟩⟩

private theorem openContains_enlarged {B : Box3} {y : Vec3}
    (hy : contains B y) : openContains (enlarged B) y := by
  rcases hy with ⟨h₀,h₁,h₂⟩
  change ((B.x.lo:ℝ)≤y 0 ∧ y 0≤(B.x.hi:ℝ)) at h₀
  change ((B.P.lo:ℝ)≤y 1 ∧ y 1≤(B.P.hi:ℝ)) at h₁
  change ((B.z.lo:ℝ)≤y 2 ∧ y 2≤(B.z.hi:ℝ)) at h₂
  unfold Ivl.lo Ivl.hi at h₀ h₁ h₂
  unfold openContains enlarged widen Ivl.lo Ivl.hi D at *
  push_cast
  norm_num
  exact ⟨⟨by linarith [h₀.1],by linarith [h₀.2]⟩,
    ⟨by linarith [h₁.1],by linarith [h₁.2]⟩,
    ⟨by linarith [h₂.1],by linarith [h₂.2]⟩⟩

/-- A continuous path cannot leave an open invariant region through a
first exit when the estimates on the preceding interval imply that
the exit point is itself still in the region. -/
private theorem no_first_exit {a b : ℝ} {P : ℝ→Prop} (hopen : IsOpen {t | P t})
    (ha : P a) (hstep : ∀ c∈Ioc a b,(∀ t∈Ico a c,P t)→P c) :
    ∀ t∈Icc a b,P t := by
  intro t ht
  by_contra hnot
  let Bad : Set ℝ := Icc a t ∩ ({s : ℝ | P s})ᶜ
  have hc : IsClosed Bad := isClosed_Icc.inter hopen.isClosed_compl
  have hn : Bad.Nonempty := ⟨t,⟨ht.1,le_rfl⟩,hnot⟩
  have hb : BddBelow Bad := ⟨a,fun _ h=>h.1.1⟩
  obtain ⟨hmin,hleast⟩ := hc.isLeast_csInf hn hb
  let c := sInf Bad
  have hnP : ¬ P c := hmin.2
  have hac : a<c := lt_of_le_of_ne hmin.1.1 (fun h=>hnP (h ▸ ha))
  apply hnP
  apply hstep c ⟨hac,hmin.1.2.trans ht.2⟩
  intro z hz
  by_contra hbad
  exact (not_le_of_gt hz.2) (hleast ⟨⟨hz.1,hz.2.le.trans hmin.1.2⟩,hbad⟩)

end BounceInterval

namespace BounceInterval

open TruthMines.IntervalBnB

private def atCoord (B : Box3) (i : Fin 3) : Ivl :=
  ![B.x,B.P,B.z] i

private def maxRate (i : Fin 3) : ℝ := ![4,8,5] i

private theorem contains_iff_coord (B : Box3) (y : Vec3) :
    contains B y ↔ ∀ i : Fin 3,(atCoord B i).Contains (y i) := by
  constructor
  · intro h i
    fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

private theorem openContains_iff_coord (B : Box3) (y : Vec3) :
    openContains B y ↔ ∀ i : Fin 3,
      ((atCoord B i).lo:ℝ)<y i ∧ y i<((atCoord B i).hi:ℝ) := by
  constructor
  · intro h i
    fin_cases i <;> first | exact h.1 | exact h.2.1 | exact h.2.2
  · intro h
    exact ⟨h 0,h 1,h 2⟩

private theorem maxRate_pos (i : Fin 3) : 0<maxRate i := by fin_cases i <;> norm_num [maxRate]

private theorem enlarged_low (B : Box3) (i : Fin 3) :
    ((atCoord (enlarged B) i).lo:ℝ)=((atCoord B i).lo:ℝ)-1/2000*maxRate i := by
  fin_cases i <;> simp [atCoord,enlarged,widen,Ivl.lo,Ivl.hi,D,maxRate] <;> ring

private theorem enlarged_high (B : Box3) (i : Fin 3) :
    ((atCoord (enlarged B) i).hi:ℝ)=((atCoord B i).hi:ℝ)+1/2000*maxRate i := by
  fin_cases i <;> simp [atCoord,enlarged,widen,Ivl.lo,Ivl.hi,D,maxRate] <;> ring

/-- Soundness of a single step: a solution that starts in the small
box remains in its enlarged box by the strict derivative bound. The
mean value theorem in each coordinate yields the next small box. -/
private theorem step_sound {j : ℕ} {B : Box3} (hvalid : validStep j B=true)
    (y dy : ℝ→Vec3) (hd : ∀ t,HasDerivAt y (dy t) t)
    (hinit : contains B (y ((j:ℝ)/2000)))
    (hfield : ∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+1)/2000),
      contains (enlarged B) (y t) → contains (enclosure j B).2 (dy t)) :
    (∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+1)/2000),openContains (enlarged B) (y t)) ∧
      contains (advance j B) (y (((j:ℝ)+1)/2000)) := by
  let a := (j:ℝ)/2000
  let b := ((j:ℝ)+1)/2000
  let F := (enclosure j B).2
  have hab : a<b := by dsimp [a,b]; linarith
  have hbnd (i : Fin 3) :
      -(maxRate i)<((atCoord F i).lo:ℝ) ∧ ((atCoord F i).hi:ℝ)<maxRate i := by
    obtain ⟨_,_,_,_,_,_,_,hx₁,hx₂,hP₁,hP₂,hz₁,hz₂⟩ := validStep_bounds hvalid
    fin_cases i
    · exact ⟨by exact_mod_cast hx₁,by exact_mod_cast hx₂⟩
    · exact ⟨by exact_mod_cast hP₁,by exact_mod_cast hP₂⟩
    · exact ⟨by exact_mod_cast hz₁,by exact_mod_cast hz₂⟩
  let M (i : Fin 3) : ℝ := max (-(atCoord F i).lo : ℝ) ((atCoord F i).hi:ℝ)
  have hMlt (i : Fin 3) : M i<maxRate i :=
    max_lt (neg_lt.mp (hbnd i).1) (hbnd i).2
  have hcd (t : ℝ) (i : Fin 3) : HasDerivAt (fun s=>y s i) (dy t i) t :=
    (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hall : ∀ t∈Icc a b,openContains (enlarged B) (y t) := by
    apply no_first_exit
      (openContains_open (enlarged B) y (fun t=>(hd t).continuousAt))
      (openContains_enlarged hinit)
    intro c hc hbefore
    rw [openContains_iff_coord]
    intro i
    have hbound (t : ℝ) (ht : t∈Ico a c) : ‖dy t i‖≤M i := by
      have hF := (contains_iff_coord F (dy t)).1
        (hfield t ⟨ht.1,ht.2.le.trans hc.2⟩ (openContains_contains (hbefore t ht))) i
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      exact ⟨by linarith [le_max_left (-(atCoord F i).lo:ℝ) ((atCoord F i).hi:ℝ),hF.1],
        hF.2.trans (le_max_right _ _)⟩
    have hdist : |y c i-y a i|≤M i*(c-a) := by
      simpa only [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t _=>(hcd t i).hasDerivWithinAt) hbound c ⟨hc.1.le,le_rfl⟩
    have hlt : |y c i-y a i| < 1/2000*maxRate i := by
      calc
        _ ≤ M i*(c-a) := hdist
        _ < maxRate i*(c-a) := mul_lt_mul_of_pos_right (hMlt i) (sub_pos.mpr hc.1)
        _ ≤ 1/2000*maxRate i := by
          rw [mul_comm]
          apply mul_le_mul_of_nonneg_right _ (maxRate_pos i).le
          dsimp [a,b] at hc ⊢
          linarith [hc.2]
    have hb := (contains_iff_coord B (y a)).1 hinit i
    rw [enlarged_low,enlarged_high]
    exact ⟨by linarith [(abs_lt.mp hlt).1,hb.1],by linarith [(abs_lt.mp hlt).2,hb.2]⟩
  refine ⟨hall,?_⟩
  rw [contains_iff_coord]
  intro i
  obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope (fun t=>y t i) (fun t=>dy t i)
    hab (fun t _=>(hcd t i).continuousAt.continuousWithinAt) (fun t _=>hcd t i)
  have hF := (contains_iff_coord F (dy c)).1
    (hfield c (Ioo_subset_Icc_self hc) (openContains_contains (hall c (Ioo_subset_Icc_self hc)))) i
  have hi := (contains_iff_coord B (y a)).1 hinit i
  have hstep : y b i = y a i + (1/2000:ℝ)*dy c i := by
    have hmul := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hslope
    have hba : b-a=(1/2000:ℝ) := by dsimp [a,b]; ring
    rw [hba] at hmul
    nlinarith
  rw [hstep]
  have hsum := add_contains hi (mul_contains (point_contains stepWidth) hF)
  fin_cases i <;> simpa [advance,F,atCoord,stepWidth] using hsum

private theorem run_sound_bounded {n j : ℕ} {B C : Box3} (h : run n j B=some C) (hjn : j+n≤501)
    (y dy : ℝ→Vec3) (hd : ∀ t,HasDerivAt y (dy t) t)
    (hinit : contains B (y ((j:ℝ)/2000)))
    (hfield : ∀ j B, j<501 → validStep j B=true →
      ∀ t∈Icc ((j:ℝ)/2000) (((j:ℝ)+1)/2000),
        contains (enlarged B) (y t) → contains (enclosure j B).2 (dy t)) :
    contains C (y (((j+n:ℕ):ℝ)/2000)) := by
  induction n generalizing j B with
  | zero =>
    simp [run] at h
    subst C
    simpa using hinit
  | succ n ih =>
    rw [run] at h
    split at h
    · rename_i hv
      have step := (step_sound hv y dy hd hinit (hfield j B (by omega) hv)).2
      have he : ((j:ℝ)+1)/2000=((j+1:ℕ):ℝ)/2000 := by push_cast; ring
      rw [he] at step
      have HH := ih h (by omega) step
      simpa [Nat.add_assoc,Nat.add_comm 1 n] using HH
    · contradiction

end BounceInterval

section BounceSolution

/-- A smooth positive regularizer equal to the identity above (2c)
and equal to (2c) below (c). It is used only away from the
verified region to obtain a smooth global auxiliary field. -/
private def regularize (c x : ℝ) : ℝ :=
  x+Real.smoothTransition ((2*c-x)/c)*(2*c-x)

private theorem regularize_smooth (c : ℝ) : ContDiff ℝ ∞ (regularize c) := by
  unfold regularize
  fun_prop

private theorem regularize_eq {c x : ℝ} (hc : 0<c) (hx : 2*c≤x) :
    regularize c x=x := by
  unfold regularize
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)]
  ring

private theorem regularize_ge {c : ℝ} (hc : 0<c) (x : ℝ) : c≤regularize c x := by
  rcases le_or_gt x c with h | h
  · unfold regularize
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hc).2 (by linarith))]
    linarith
  · rcases le_or_gt (2*c) x with hh | hh
    · rw [regularize_eq hc hh]; linarith
    · unfold regularize
      have g := mul_nonneg (Real.smoothTransition.nonneg ((2*c-x)/c)) (by linarith : 0≤2*c-x)
      linarith

namespace BounceInterval

private def cut (Y : Vec3) : ℝ := Real.smoothTransition (16-‖Y‖^2)

private theorem cut_smooth : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private theorem cut_eq_one {Y : Vec3} (hY : ‖Y‖^2 ≤ 15) : cut Y=1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem cut_eq_zero {Y : Vec3} (hY : 4≤‖Y‖) : cut Y=0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg Y])

private def safeP (Y : Vec3) : ℝ := regularize (1/2) (Y 1)
private def safeZ (Y : Vec3) : ℝ := regularize (1/5) (Y 2)

private def safeD (t : ℝ) (Y : Vec3) : ℝ :=
  (2*prescribedPD t+(prescribedP t)^2-1)/(576*safeZ Y)

private def safeRho (t : ℝ) (Y : Vec3) : ℝ :=
  Real.sqrt (regularize (1/10) ((Y 0)^2*(1-1/safeP Y)-safeD t Y))

private theorem safeP_pos (Y : Vec3) : 0<safeP Y :=
  lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) (Y 1))

private theorem safeZ_pos (Y : Vec3) : 0<safeZ Y :=
  lt_of_lt_of_le (by norm_num) (regularize_ge (by norm_num) (Y 2))

private theorem safeP_smooth : ContDiff ℝ ∞ safeP :=
  (regularize_smooth _).comp (EuclideanSpace.proj 1).contDiff

private theorem safeZ_smooth : ContDiff ℝ ∞ safeZ :=
  (regularize_smooth _).comp (EuclideanSpace.proj 2).contDiff

private theorem prescribedPD_smooth : ContDiff ℝ ∞ prescribedPD := by
  unfold prescribedPD
  exact contDiff_const.mul (smoothH_smooth.sub
    (smoothH_smooth.comp (contDiff_id.sub contDiff_const)))

private theorem safeD_smooth : ContDiff ℝ ∞ (Function.uncurry safeD) := by
  unfold Function.uncurry safeD
  exact (((contDiff_const.mul (prescribedPD_smooth.comp contDiff_fst)).add
    ((prescribedP_smooth.comp contDiff_fst).pow 2)).sub contDiff_const).div
    (contDiff_const.mul (safeZ_smooth.comp contDiff_snd))
    (fun z=>mul_ne_zero (by norm_num) (safeZ_pos z.2).ne')

private theorem safeRho_smooth : ContDiff ℝ ∞ (Function.uncurry safeRho) := by
  unfold Function.uncurry safeRho
  have hx : ContDiff ℝ ∞ (fun z : ℝ×Vec3 => z.2 0) :=
    (EuclideanSpace.proj 0).contDiff.comp contDiff_snd
  have hP : ContDiff ℝ ∞ (fun z : ℝ×Vec3 => 1/safeP z.2) :=
    contDiff_const.div (safeP_smooth.comp contDiff_snd) (fun z=>(safeP_pos z.2).ne')
  have H := ((hx.pow 2).mul (contDiff_const.sub hP)).sub safeD_smooth
  exact ((regularize_smooth (1/10)).comp H).sqrt
    (fun z => (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/10) (regularize_ge
      (by norm_num : (0:ℝ)<1/10) ((z.2 0)^2*(1-1/safeP z.2)-safeD z.1 z.2))).ne')

/-- Smooth compactly supported auxiliary vector field. It agrees with
the true feedback on each enlarged interval checked above. -/
private def clampedFeedback (t : ℝ) (Y : Vec3) : Vec3 :=
  let p := prescribedP t
  let pd := prescribedPD t
  let x := Y 0
  let P := safeP Y
  let z := safeZ Y
  let d := safeD t Y
  let ρ := safeRho t Y
  cut Y • mkVec3
    (p*x*(2*x^2/P+2*d-3/2)+3*x^2-2*x^2/P-2*d-4*ρ+1/2)
    (2*p*x^2+4*p*d*P+x*(3*P-2))
    (4*p*(2*pd+p^2-1)/576-p*z-4*x*z/P)

private theorem clampedFeedback_smooth : ContDiff ℝ ∞ (Function.uncurry clampedFeedback) := by
  let p := fun z : ℝ×Vec3 => prescribedP z.1
  let pd := fun z : ℝ×Vec3 => prescribedPD z.1
  let x := fun z : ℝ×Vec3 => z.2 0
  let P := fun z : ℝ×Vec3 => safeP z.2
  let Z := fun z : ℝ×Vec3 => safeZ z.2
  let d := Function.uncurry safeD
  let ρ := Function.uncurry safeRho
  have hp : ContDiff ℝ ∞ p := prescribedP_smooth.comp contDiff_fst
  have hpd : ContDiff ℝ ∞ pd := prescribedPD_smooth.comp contDiff_fst
  have hx : ContDiff ℝ ∞ x := (EuclideanSpace.proj 0).contDiff.comp contDiff_snd
  have hP : ContDiff ℝ ∞ P := safeP_smooth.comp contDiff_snd
  have hZ : ContDiff ℝ ∞ Z := safeZ_smooth.comp contDiff_snd
  have hd : ContDiff ℝ ∞ d := safeD_smooth
  have hr : ContDiff ℝ ∞ ρ := safeRho_smooth
  have hPn (q : ℝ×Vec3) : P q≠0 := (safeP_pos q.2).ne'
  have hF₁ : ContDiff ℝ ∞ (fun q=>p q*x q*(2*(x q)^2/P q+2*d q-3/2)+3*(x q)^2-
      2*(x q)^2/P q-2*d q-4*ρ q+1/2) := by fun_prop (disch:=assumption)
  have hF₂ : ContDiff ℝ ∞ (fun q=>2*p q*(x q)^2+4*p q*d q*P q+x q*(3*P q-2)) := by fun_prop
  have hF₃ : ContDiff ℝ ∞ (fun q=>4*p q*(2*pd q+(p q)^2-1)/576-p q*Z q-4*x q*Z q/P q) := by
    fun_prop (disch:=assumption)
  exact (cut_smooth.comp contDiff_snd).smul (contDiff_mkVec3 hF₁ hF₂ hF₃)

private theorem clampedFeedback_zero (t : ℝ) (Y : Vec3) (hY : 4≤‖Y‖) :
    clampedFeedback t Y=0 := by simp [clampedFeedback,cut_eq_zero hY]

private theorem clampedFeedback_enclosed {j : ℕ} (hj : j<501) {B : Box3} (hB : validStep j B=true)
    {t : ℝ} (ht : t∈Icc ((j:ℝ)/2000) (((j:ℝ)+1)/2000)) (Y : Vec3)
    (hY : contains (enlarged B) Y) :
    contains (enclosure j B).2 (clampedFeedback t Y) := by
  obtain ⟨hxl,hxh,hPl,hPh,hzl,hzh,hrad,_,_,_,_,_,_⟩ := validStep_bounds hB
  rcases hY with ⟨hx,hP,hz⟩
  obtain ⟨hR,hF₁,hF₂,hF₃⟩ := enclosure_contains hB
    (velocityBox_contains j hj ht) (accelerationBox_contains j hj ht) hx hP hz
  have hP' : (13/10:ℝ)≤Y 1 := (by exact_mod_cast hPl : (13/10:ℝ)≤((enlarged B).P.lo:ℝ)).trans hP.1
  have hz' : (9/20:ℝ)≤Y 2 := (by exact_mod_cast hzl : (9/20:ℝ)≤((enlarged B).z.lo:ℝ)).trans hz.1
  have hP0 : safeP Y=Y 1 := regularize_eq (by norm_num) (by linarith)
  have hz0 : safeZ Y=Y 2 := regularize_eq (by norm_num) (by linarith)
  have hr0 : (1/5:ℝ)≤feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2) :=
    (by exact_mod_cast hrad : (1/5:ℝ)≤((enclosure j B).1.lo:ℝ)).trans hR.1
  have hρ : safeRho t Y=Real.sqrt (feedbackRad (prescribedP t) (prescribedPD t) (Y 0) (Y 1) (Y 2)) := by
    unfold safeRho safeD feedbackRad
    rw [hP0,hz0]
    simp only [pow_two]
    congr 1
    apply regularize_eq (by norm_num)
    simpa [pow_two] using hr0
  have hx' : (4/5:ℝ)≤Y 0 ∧ Y 0≤6/5 :=
    ⟨(by exact_mod_cast hxl : (4/5:ℝ)≤((enlarged B).x.lo:ℝ)).trans hx.1,
     hx.2.trans (by exact_mod_cast hxh)⟩
  have hP'' : Y 1≤(21/10:ℝ) := hP.2.trans (by exact_mod_cast hPh)
  have hz'' : Y 2≤(11/10:ℝ) := hz.2.trans (by exact_mod_cast hzh)
  have hnorm : ‖Y‖^2≤15 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) (by linarith [hx'.1] : 0≤Y 0+6/5),
      mul_nonneg (sub_nonneg.mpr hP'') (by linarith : 0≤Y 1+21/10),
      mul_nonneg (sub_nonneg.mpr hz'') (by linarith : 0≤Y 2+11/10)]
  have hcut := cut_eq_one hnorm
  unfold contains
  simp only [clampedFeedback,hcut,one_smul,mkVec3_zero,mkVec3_one,mkVec3_two,hP0,hz0,hρ]
  exact ⟨by simpa [feedbackX,safeD,hz0,pow_two] using hF₁,
    by simpa [feedbackP,safeD,hz0,pow_two] using hF₂,
    by simpa [feedbackZ,pow_two] using hF₃⟩

/-- The finite entrance stage has a genuine smooth solution and a
certified enclosure at the end of the prescribed bounce. -/
private theorem exists_bounce :
    ∃ y : ℝ→Vec3, y 0=mkVec3 1 (4/3) 1 ∧ ContDiff ℝ ∞ y ∧
      (∀ t, HasDerivAt y (clampedFeedback t (y t)) t) ∧
      contains checkpoint101 (y (501/2000)) := by
  obtain ⟨y,hy0,hys,hyd⟩ := exists_smooth_boundedSupport_solution clampedFeedback
    clampedFeedback_smooth 4 (by norm_num) clampedFeedback_zero (mkVec3 1 (4/3) 1)
  have hi : contains init (y ((0:ℕ):ℝ)/2000) := by
    rw [Nat.cast_zero,zero_div,hy0]
    norm_num [contains,init,gridBox,gridInterval,D,Interval.Contains,Ivl.realInterval,Ivl.lo,Ivl.hi]
  -- The finite checked run has no step index above 500.
  refine ⟨y,hy0,hys,hyd,?_⟩
  -- The induction needs only steps in this run; use the bounded-index version.
  exact run_sound_bounded checkedBounce (by decide) y (fun t=>clampedFeedback t (y t)) hyd hi
    (fun j B hj hv t ht hY=>clampedFeedback_enclosed j hj B hv ht (y t) hY)

end BounceInterval
end BounceSolution


section TargetEquilibria

/-- The asymptotic control is positive and strictly decreases along the
parameter interval; the stable root below is selected in a fixed box. -/
def targetRho (α : Set.Icc (0 : ℝ) 1) : ℝ := 13/200-(α:ℝ)/100

private theorem targetRho_bounds (α : Set.Icc (0 : ℝ) 1) :
    (11/200:ℝ)≤targetRho α ∧ targetRho α≤13/200 := by
  unfold targetRho
  have h := α.property
  exact ⟨by linarith [h.2],by linarith [h.1]⟩

def equilibriumPoly (ρ x : ℝ) : ℝ :=
  2*x^3+x^2-(2*ρ^2+3/2)*x+2*ρ^2-4*ρ+1/2

private theorem equilibriumPoly_strictAnti (ρ : ℝ) :
    StrictAntiOn (equilibriumPoly ρ) (Icc (9/50:ℝ) (3/10)) := by
  intro x hx y hy hxy
  have hsum : x^2+x*y+y^2≤27/100 := by
    have hx0 : 0≤x := by linarith [hx.1]
    have hy0 : 0≤y := by linarith [hy.1]
    have h1 : x^2≤9/100 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith : 0≤x+3/10)]
    have h2 : y^2≤9/100 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) (by linarith : 0≤y+3/10)]
    have h3 : x*y≤9/100 := by
      calc
        x*y≤(3/10)*y := mul_le_mul_of_nonneg_right hx.2 hy0
        _≤9/100 := by nlinarith [hy.2]
    linarith
  have hc : 2*(x^2+x*y+y^2)+(x+y)-(2*ρ^2+3/2)<0 := by
    nlinarith [hx.2,hy.2,sq_nonneg ρ]
  have h := mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hc
  unfold equilibriumPoly
  nlinarith only [h]

private theorem equilibriumPoly_strictAntiControl {x a b : ℝ}
    (hx : x∈Icc (9/50:ℝ) (3/10))
    (ha : a∈Icc (11/200:ℝ) (13/200))
    (hb : b∈Icc (11/200:ℝ) (13/200)) (hab : a<b) :
    equilibriumPoly b x<equilibriumPoly a x := by
  have h₀ : 0≤a+b := by linarith [ha.1,hb.1]
  have h₁ : 1-x≤1 := by linarith [hx.1]
  have h₂ : (a+b)*(1-x)≤13/100 := by
    calc
      _≤(a+b)*1 := mul_le_mul_of_nonneg_left h₁ h₀
      _≤_ := by linarith [ha.2,hb.2]
  have hs : 2*(a+b)*(1-x)-4<0 := by linarith
  have hm := mul_neg_of_pos_of_neg (sub_pos.mpr hab) hs
  unfold equilibriumPoly
  nlinarith only [hm]

private theorem equilibriumPoly_sign {ρ : ℝ}
    (hρ : ρ∈Icc (11/200:ℝ) (13/200)) :
    0<equilibriumPoly ρ (9/50) ∧ equilibriumPoly ρ (3/10)<0 := by
  have h₁ : equilibriumPoly (13/200) (9/50)≤equilibriumPoly ρ (9/50) := by
    rcases lt_or_eq_of_le hρ.2 with h|h
    · exact (equilibriumPoly_strictAntiControl (by norm_num) hρ (by norm_num) h).le
    · rw [h]
  have h₂ : equilibriumPoly ρ (3/10)≤equilibriumPoly (11/200) (3/10) := by
    rcases lt_or_eq_of_le hρ.1 with h|h
    · exact (equilibriumPoly_strictAntiControl (by norm_num) (by norm_num) hρ h).le
    · rw [← h]
  constructor
  · apply lt_of_lt_of_le _ h₁
    norm_num [equilibriumPoly]
  · apply lt_of_le_of_lt h₂
    norm_num [equilibriumPoly]

private theorem equilibrium_root_exists {ρ : ℝ}
    (hρ : ρ∈Icc (11/200:ℝ) (13/200)) :
    ∃ x∈Ioo (9/50:ℝ) (3/10),equilibriumPoly ρ x=0 := by
  obtain ⟨h₁,h₂⟩ := equilibriumPoly_sign hρ
  have hc : Continuous (equilibriumPoly ρ) := by
    unfold equilibriumPoly
    fun_prop
  have hmid := intermediate_value_Icc' (show (9/50:ℝ)≤3/10 by norm_num) hc.continuousOn
  obtain ⟨x,hx,hzero⟩ := hmid (show (0:ℝ)∈Icc (equilibriumPoly ρ (3/10))
    (equilibriumPoly ρ (9/50)) from ⟨h₂.le,h₁.le⟩)
  refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,hzero⟩
  · intro h
    rw [←h] at hzero
    linarith
  · intro h
    rw [h] at hzero
    linarith

def targetX (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  Classical.choose (equilibrium_root_exists (targetRho_bounds α))

theorem targetX_spec (α : Set.Icc (0 : ℝ) 1) :
    targetX α∈Ioo (9/50:ℝ) (3/10) ∧ equilibriumPoly (targetRho α) (targetX α)=0 :=
  Classical.choose_spec (equilibrium_root_exists (targetRho_bounds α))

theorem targetX_strictMono : StrictMono targetX := by
  intro α β hαβ
  have hr : targetRho β<targetRho α := by
    unfold targetRho
    exact sub_lt_sub_left (div_lt_div_of_pos_right hαβ (by norm_num)) _
  obtain ⟨ha,ha0⟩ := targetX_spec α
  obtain ⟨hb,hb0⟩ := targetX_spec β
  have hneg := equilibriumPoly_strictAntiControl
    (x:=targetX α) (Ioo_subset_Icc_self ha) (targetRho_bounds β) (targetRho_bounds α) hr
  rw [ha0] at hneg
  by_contra! h
  have hq := (equilibriumPoly_strictAnti (targetRho β)).antitoneOn
    (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) h
  linarith

private def equilibriumDen (ρ x : ℝ) : ℝ := 4*x^2-4*ρ^2+3*x

def targetPi (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  (2*(targetX α)^2+2*targetX α)/equilibriumDen (targetRho α) (targetX α)

private theorem equilibriumDen_pos {ρ x : ℝ}
    (hρ : ρ∈Icc (11/200:ℝ) (13/200))
    (hx : x∈Icc (9/50:ℝ) (3/10)) : 0<equilibriumDen ρ x := by
  have hρ2 : ρ^2≤(13/200:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ.2) (by linarith [hρ.1] : 0≤13/200+ρ)]
  unfold equilibriumDen
  nlinarith [sq_nonneg x,hx.1]

theorem targetPi_bounds (α : Set.Icc (0 : ℝ) 1) :
    (31/50:ℝ)≤targetPi α ∧ targetPi α≤7/10 := by
  let ρ := targetRho α
  let x := targetX α
  have hr : ρ∈Icc (11/200:ℝ) (13/200) := targetRho_bounds α
  have hx : x∈Icc (9/50:ℝ) (3/10) := Ioo_subset_Icc_self (targetX_spec α).1
  have hd := equilibriumDen_pos hr hx
  change (31/50:ℝ)≤(2*x^2+2*x)/equilibriumDen ρ x ∧
    (2*x^2+2*x)/equilibriumDen ρ x≤7/10
  constructor
  · apply (le_div_iff₀ hd).2
    unfold equilibriumDen
    have h := mul_nonneg (sub_nonneg.mpr hx.2) (show 0≤x by linarith [hx.1])
    have hρ := mul_nonneg (sub_nonneg.mpr hr.1) (show 0≤ρ+11/200 by linarith [hr.1])
    nlinarith [hx.2]
  · apply (div_le_iff₀ hd).2
    unfold equilibriumDen
    have hρ := mul_nonneg (sub_nonneg.mpr hr.2) (show 0≤ρ+13/200 by linarith [hr.1])
    nlinarith [hx.1,sq_nonneg x]

/-- The target decay exponent is the exact logarithmic damping
rate of the second form at the equilibrium. -/
def targetSigma (α : Set.Icc (0 : ℝ) 1) : ℝ :=
  3/2+2*(targetX α)^2-2*(targetRho α)^2+3*targetX α

theorem targetSigma_gt_two (α : Set.Icc (0 : ℝ) 1) : 2<targetSigma α := by
  have hx := (targetX_spec α).1
  have hr := targetRho_bounds α
  have hρ := mul_nonneg (sub_nonneg.mpr hr.2)
    (show 0≤targetRho α+13/200 by linarith [hr.1])
  unfold targetSigma
  nlinarith [hx.1,sq_nonneg (targetX α)]

theorem targetSigma_strictMono : StrictMono targetSigma := by
  intro α β h
  have hx := targetX_strictMono h
  have hr : targetRho β<targetRho α := by
    unfold targetRho
    exact sub_lt_sub_left (div_lt_div_of_pos_right h (by norm_num)) _
  have hx₀ := (targetX_spec α).1.1
  have hρ₀ := (targetRho_bounds β).1
  have hxx := mul_pos (sub_pos.mpr hx) (show 0<targetX β+targetX α by linarith)
  have hρρ := mul_pos (sub_pos.mpr hr) (show 0<targetRho α+targetRho β by linarith)
  unfold targetSigma
  nlinarith

/-- At the equilibrium, the scalar curvature coefficient of v² is
strictly positive; it is not just a small absolute error. -/
theorem targetScalarCoefficient_pos (α : Set.Icc (0 : ℝ) 1) :
    0<(targetX α)^2-targetPi α*((targetX α)^2-(targetRho α)^2) := by
  let x:=targetX α
  let ρ:=targetRho α
  have hx : x∈Icc (9/50:ℝ) (3/10) := Ioo_subset_Icc_self (targetX_spec α).1
  have hr : ρ∈Icc (11/200:ℝ) (13/200) := targetRho_bounds α
  have hd := equilibriumDen_pos hr hx
  change 0<x^2-(2*x^2+2*x)/equilibriumDen ρ x*(x^2-ρ^2)
  apply (div_pos_iff_of_pos_right hd).mp ?_
  have he : (x^2-(2*x^2+2*x)/equilibriumDen ρ x*(x^2-ρ^2)) /
      equilibriumDen ρ x = (x*(2*x^3+x^2+2*ρ^2*(1-x))) /
        (equilibriumDen ρ x)^2 := by
    field_simp [hd.ne']
    unfold equilibriumDen
    ring
  rw [he]
  have hx0 : 0<x := by linarith [hx.1]
  have hx1 : 0≤1-x := by linarith [hx.2]
  positivity

end TargetEquilibria

end ExteriorODE

end TruthMines.Results.CompactPastVacuumCauchyHorizon
