/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus

/-!
# Smooth Local Killing-Collar Rigidity for Subsonic Extremal 5D Vacuum Horizons on Embedded Sections

Formal specification on `ℝ⁵` (`E := Fin 5 → ℝ`) of smooth (`C^∞`, non-analytic) five-dimensional
pure-vacuum (`Ric(g) = 0`) local Killing-collar Hawking rigidity on an **arbitrary** smooth compact
connected embedded 3-dimensional horizon cross-section `Σ³ ⊂ ℝ⁴` (including `S³`, `S¹ × S²`, and
off-family non-Myers–Perry horizons) carrying a smooth effective `2π`-periodic `U(1)` action
`rotFlow` (**allowing actions with smooth codimension-2 rotation axes `{Z = 0}`** as well as free
actions) under pointwise zero surface gravity, `AdS₂`-calibrated near-horizon data `(Γ, k)`, and
the scale-invariant perpendicular-twist subsonicity inequality
`sup_{Z ≠ 0} (|k_⊥|_γ² / Γ) ≤ 1 - δ < 1`.
The quantification is over the embedded eikonal-shell model `HorizonShell4`,
not all abstract compact three-manifolds; the intrinsic calibration discussion
below is background rather than an additional formal claim.

**Model Fidelity of Single-`U(1)` Near-Horizon `AdS₂` Calibration:**
By the intrinsic degenerate-horizon rigidity theorem of M. Dunajski and J. Lucietti (*J. Diff.
Geom.* **132** (2026), 179–201, `arXiv:2306.17512`, Thms. 1.1 & 1.3 and Prop. 2.1; cf.
H. K. Kunduri and J. Lucietti, `arXiv:0806.2051`) combined with `Ric_{vA}|_H = (D_A κ₁ - ∂_v h_A)/2 = 0`
and periodic `v`-averaging of `Ric_{AB}|_H = 0`, **every** smooth compact connected non-static
(`h ≠ 0`, automatic on `S³`, `L(p, q)`, and `S¹ × S²` in the intrinsic theorem; nontrivial
lens spaces cannot occur in `HorizonShell4` by the embedded-section obstruction) 5D pure-vacuum
horizon with `∂_v γ|_H = 0`,
`∂_v h|_H = 0`, a single `2π`-periodic `U(1)` symmetry (`Ω ≠ 0`), and zero-mean surface gravity
`∫_Σ κ₁ dμ_γ = 0` automatically satisfies `κ₁ ≡ 0` pointwise and admits a unique unit-`AdS₂`
normalized **intrinsic** calibration `(Γ > 0, k)` on the cross-section (via the positive principal eigenfunction `D_A(D^A Γ + Γ h^A) = 0`
and the exact divergence identity `|S|_γ² = D_A(k_B S^{AB} - k^A Δ_γ Γ / 2)` on closed `Σ³`,
requiring neither a second `U(1)` symmetry nor real analyticity). The smooth ambient extensions
of these intrinsic fields are chosen in the formal model, not unique. Passing `(Γ, k)` and their
required calibration identities explicitly in `SubsonicExtremalCollarVacuum` cleanly decouples the off-horizon singular Carleman continuation
proof from elliptic eigenfunction existence on `Σ³`, while `Claim.smoothCollarRigidity` directly
asserts both `rotFlow5`-invariance (`Z` Killing) and `HorizonShell4.vTranslationFlow`-invariance
(`e 0 = ∂_v` Killing generator) on `S.collar ε`.

This unified headline specification also packages:
1. The **all-spin positive-spin (`a > 0, b > 0`) extremal 5D `S³` Myers–Perry collar specialization**
   (`referenceMP a b`, `ExtremalMPHorizonCollarVacuum`, and `Claim.extremalMyersPerryCollarRigidity`,
   assuming only 0th-order section-metric and 1st-order twist matching on `{v = 0} × S³` with **no**
   entry assumption on `∂_r² g_{00}|_H`, covering rational `1 : 1` Hopf resonance `Ω₁ = Ω₂` and the
   case of arbitrarily unequal positive spins); and
2. The **pole-free 5D Cartesian `S¹ × S²` twisted `NHEK × S¹` pure-vacuum reference family**
   (`referenceTwistedNHEKRing b_tw ell`), smooth across the `S²` poles `{x₁ = x₂ = 0}`, which
   furnishes concrete non-spherical pure-vacuum witnesses both **with** codimension-2 rotation axes
   (`b_tw = 0`, azimuthal `Z`, `|k_⊥|_γ² / Γ ≡ 0 < 1`) and **without** fixed points (`b_tw = 2`,
   `ell = 1`, ring `Z`, `sup (|k_⊥|_γ² / Γ) = 4 / 9 < 1`).
-/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Real

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

abbrev I4 := Fin 4
abbrev E4 := I4 → ℝ

def e (i : I) : E := Pi.single i 1

def e4 (a : I4) : E4 := Pi.single a 1

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

def D4 (a : I4) (f : E4 → ℝ) (X : E4) : ℝ := Coordinate.partialAlong e4 a f X

def proj4 (x : E) : E4 := fun a => x a.succ

def embed4 (v : ℝ) (X : E4) : E := Fin.cases v X

def dot4 (u w : E4) : ℝ := ∑ a : I4, u a * w a

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

/-- Induced covariant `(0, 2)` form on `ℝ⁴` evaluated on `{v = 0}`. -/
def sectionForm (g : MetricField) (X u w : E4) : ℝ :=
  form (g (embed4 0 X)) (embed4 0 u) (embed4 0 w)

/-- Smooth `U(1)`-equivariant eikonal tubular shell in `ℝ⁴` around an arbitrary compact connected
embedded 3-dimensional horizon cross-section `Σ³ = {q ∈ U_shell | r_fn q = 0}` (`S³`, `S¹ × S²`,
etc.), allowing both free `2π`-periodic `U(1)` actions and actions with smooth rotation axes. -/
structure HorizonShell4 where
  U_shell : Set E4
  r₀ : ℝ
  r_fn : E4 → ℝ
  rotFlow : ℝ → E4 → E4
  isOpen_shell : IsOpen U_shell
  rad_pos : 0 < r₀
  smooth_r : ContDiffOn ℝ ∞ r_fn U_shell
  r_bounds : ∀ X ∈ U_shell, |r_fn X| < r₀
  eikonal : ∀ X ∈ U_shell, dot4 (fun a => D4 a r_fn X) (fun a => D4 a r_fn X) = 1
  ray_mem : ∀ q ∈ U_shell, r_fn q = 0 → ∀ r : ℝ, |r| < r₀ →
    (q + r • fun a => D4 a r_fn q) ∈ U_shell
  ray_r_fn : ∀ q ∈ U_shell, r_fn q = 0 → ∀ r : ℝ, |r| < r₀ →
    r_fn (q + r • fun a => D4 a r_fn q) = r
  retract_eq : ∀ X ∈ U_shell,
    let q := X - (r_fn X) • fun a => D4 a r_fn X
    q ∈ U_shell ∧ r_fn q = 0 ∧ q + (r_fn X) • (fun a => D4 a r_fn q) = X
  compact_section : IsCompact {q ∈ U_shell | r_fn q = 0}
  connected_section : IsConnected {q ∈ U_shell | r_fn q = 0}
  smooth_rot : ContDiffOn ℝ ∞ (fun p : ℝ × E4 => rotFlow p.1 p.2) (univ ×ˢ U_shell)
  rot_mapsTo : ∀ θ, MapsTo (rotFlow θ) U_shell U_shell
  rot_zero : ∀ X ∈ U_shell, rotFlow 0 X = X
  rot_add : ∀ θ₁ θ₂, ∀ X ∈ U_shell, rotFlow (θ₁ + θ₂) X = rotFlow θ₁ (rotFlow θ₂ X)
  rot_period : ∀ X ∈ U_shell, rotFlow (2 * Real.pi) X = X
  rot_effective : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), ∃ q ∈ U_shell, r_fn q = 0 ∧ rotFlow θ q ≠ q
  rot_preserves_r : ∀ θ, ∀ X ∈ U_shell, r_fn (rotFlow θ X) = r_fn X

namespace HorizonShell4

def crossSection (S : HorizonShell4) : Set E4 :=
  {q ∈ S.U_shell | S.r_fn q = 0}

def collar (S : HorizonShell4) (ε : ℝ) : Set E :=
  {x | proj4 x ∈ S.U_shell ∧ |S.r_fn (proj4 x)| < ε}

def horizon (S : HorizonShell4) : Set E :=
  {x | proj4 x ∈ S.U_shell ∧ S.r_fn (proj4 x) = 0}

def gradR (S : HorizonShell4) (X : E4) : E4 :=
  fun a => D4 a S.r_fn X

def radialDir (S : HorizonShell4) (x : E) : E :=
  embed4 0 (S.gradR (proj4 x))

def radialDeriv (S : HorizonShell4) (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : I, S.radialDir x i * D i f x

def rotGen (S : HorizonShell4) (X : E4) : E4 :=
  fun a => deriv (fun θ => S.rotFlow θ X a) 0

def rotFlow5 (S : HorizonShell4) (θ : ℝ) (x : E) : E :=
  embed4 (x 0) (S.rotFlow θ (proj4 x))

def stationaryFlow (S : HorizonShell4) (Ω s : ℝ) (x : E) : E :=
  embed4 (x 0 + s) (S.rotFlow (s * Ω) (proj4 x))

/-- Null horizon-generator translation flow `(v, X) ↦ (v + s, X)` along `e 0 = ∂_v`. -/
def vTranslationFlow (s : ℝ) (x : E) : E :=
  embed4 (x 0 + s) (proj4 x)

end HorizonShell4

/-- Off-family smooth 5D pure-vacuum (`Ric(g) = 0`) traveling-wave degenerate Gaussian-null collar
on `S.collar S.r₀` with pointwise zero surface gravity, calibrated on `{v = 0} × S.crossSection`
by Kunduri–Lucietti `AdS₂`-enhanced near-horizon data `(Γ > 0, k)` satisfying the scale-invariant
perpendicular-twist subsonicity bound `|k_⊥|_γ² / Γ ≤ 1 - δ < 1` wherever `Z ≠ 0` (with no
restriction to Myers–Perry metrics, no assumption that `Z` is free of rotation axes, and no higher
transverse `r`-jet vanishing assumed at entry). -/
structure SubsonicExtremalCollarVacuum
    (S : HorizonShell4) (Ω : ℝ) (g : MetricField)
    (Γ : E4 → ℝ) (k : E4 → E4) (δ : ℝ) : Prop where
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (S.collar S.r₀)
  symmetric : ∀ x ∈ S.collar S.r₀, (g x).IsSymm
  section_spacelike : ∀ x ∈ S.collar S.r₀, ∀ w : E4,
    dot4 (S.gradR (proj4 x)) w = 0 → w ≠ 0 → 0 < form (g x) (embed4 0 w) (embed4 0 w)
  stationary_isometry : ∀ s, ∀ x ∈ S.collar S.r₀, ∀ u v,
    form (g (S.stationaryFlow Ω s x))
      (fderiv ℝ (S.stationaryFlow Ω s) x u) (fderiv ℝ (S.stationaryFlow Ω s) x v) = form (g x) u v
  vacuum : ∀ x ∈ S.collar S.r₀, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  gaussian_null : ∀ x ∈ S.collar S.r₀, ∀ u, form (g x) (S.radialDir x) u = u 0
  horizon_null : ∀ x ∈ S.horizon, g x 0 0 = 0
  horizon_orthog : ∀ x ∈ S.horizon, ∀ w : E4,
    dot4 (S.gradR (proj4 x)) w = 0 → form (g x) (e 0) (embed4 0 w) = 0
  zero_surface_gravity : ∀ x ∈ S.horizon, S.radialDeriv (fun y => g y 0 0) x = 0
  smooth_Γ : ContDiffOn ℝ ∞ Γ S.U_shell
  smooth_k : ∀ a, ContDiffOn ℝ ∞ (fun X => k X a) S.U_shell
  pos_Γ : ∀ q ∈ S.crossSection, 0 < Γ q
  tangent_k : ∀ X ∈ S.U_shell, dot4 (S.gradR X) (k X) = 0
  rot_invariant_Γ : ∀ θ, ∀ q ∈ S.crossSection, Γ (S.rotFlow θ q) = Γ q
  rot_equivariant_k : ∀ θ, ∀ q ∈ S.crossSection,
    fderiv ℝ (S.rotFlow θ) q (k q) = k (S.rotFlow θ q)
  k_preserves_Γ : ∀ q ∈ S.crossSection, ∑ a : I4, k q a * D4 a Γ q = 0
  k_killing_section : ∀ q ∈ S.crossSection, ∀ u w : E4,
    dot4 (S.gradR q) u = 0 → dot4 (S.gradR q) w = 0 →
      (∑ a : I4, k q a * D4 a (fun y => sectionForm g y u w) q) +
        sectionForm g q (fderiv ℝ k q u) w +
        sectionForm g q u (fderiv ℝ k q w) = 0
  twist_calibration : ∀ q ∈ S.crossSection, ∀ w : E4,
    dot4 (S.gradR q) w = 0 →
      S.radialDeriv (fun y => form (g y) (e 0) (embed4 0 w)) (embed4 0 q) =
        (sectionForm g q (k q) w - ∑ a : I4, w a * D4 a Γ q) / Γ q
  lapse_calibration : ∀ q ∈ S.crossSection,
    (1 / 2 : ℝ) * S.radialDeriv (S.radialDeriv (fun y => g y 0 0)) (embed4 0 q) =
      (sectionForm g q (k q) (k q) - Γ q) / (Γ q ^ 2)
  margin_pos : 0 < δ
  subsonic_perp_twist : ∀ q ∈ S.crossSection, S.rotGen q ≠ 0 → ∀ w : E4,
    dot4 (S.gradR q) w = 0 →
    sectionForm g q (S.rotGen q) w = 0 →
      (sectionForm g q (k q) w) ^ 2 ≤ (1 - δ) * Γ q * sectionForm g q w w

/-- **Headline Theorem**: On **every** smooth compact connected embedded 3-dimensional horizon
cross-section `S : HorizonShell4` (including `S³`, `S¹ × S²`, and circle actions with smooth
codimension-2 rotation axes `{Z = 0}`), every smooth 5D pure-vacuum traveling-wave degenerate
Gaussian-null collar satisfying `SubsonicExtremalCollarVacuum S Ω g Γ k δ` (`Ω ≠ 0`) is invariant
under the effective `2π`-periodic `U(1)` rotation flow `S.rotFlow5` on a two-sided open subcollar
`S.collar ε` (`0 < ε ≤ S.r₀`), making `e 0 = ∂_v` a Killing generator of the degenerate horizon. -/
def Claim.smoothCollarRigidity : Prop :=
  ∀ (S : HorizonShell4) (Ω δ : ℝ) (g : MetricField) (Γ : E4 → ℝ) (k : E4 → E4),
    Ω ≠ 0 →
      SubsonicExtremalCollarVacuum S Ω g Γ k δ →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ S.r₀ ∧
          (∀ θ : ℝ, ∀ x ∈ S.collar ε, ∀ u v,
            form (g (S.rotFlow5 θ x))
              (fderiv ℝ (S.rotFlow5 θ) x u) (fderiv ℝ (S.rotFlow5 θ) x v) = form (g x) u v) ∧
          (∀ s : ℝ, ∀ x ∈ S.collar ε, ∀ u v,
            form (g (HorizonShell4.vTranslationFlow s x))
              (fderiv ℝ (HorizonShell4.vTranslationFlow s) x u)
              (fderiv ℝ (HorizonShell4.vTranslationFlow s) x v) = form (g x) u v)

/-!
## Integrated All-Spin Extremal `S³` Myers–Perry Specialization and `S¹ × S²` Witnesses
-/

def rho4 (x : E) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)

def mpSignedRad (x : E) : ℝ := rho4 x - 1

def mpCollar (r₀ : ℝ) : Set E := {x | 1 - r₀ < rho4 x ∧ rho4 x < 1 + r₀}

def mpHorizon : Set E := {x | rho4 x = 1}

def mpRadialDir (x : E) : E := fun i =>
  if i = 0 then 0 else x i / rho4 x

def mpRadialDeriv (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : I, mpRadialDir x i * D i f x

def hopfFlow (θ : ℝ) (x : E) : E :=
  ![x 0,
    Real.cos θ * x 1 - Real.sin θ * x 2,
    Real.sin θ * x 1 + Real.cos θ * x 2,
    Real.cos θ * x 3 - Real.sin θ * x 4,
    Real.sin θ * x 3 + Real.cos θ * x 4]

def mpStationaryFlow (Ω s : ℝ) (x : E) : E :=
  ![x 0 + s,
    Real.cos (s * Ω) * x 1 - Real.sin (s * Ω) * x 2,
    Real.sin (s * Ω) * x 1 + Real.cos (s * Ω) * x 2,
    Real.cos (s * Ω) * x 3 - Real.sin (s * Ω) * x 4,
    Real.sin (s * Ω) * x 3 + Real.cos (s * Ω) * x 4]

/-- Global pole-free Cartesian 5D extremal `S³` Myers–Perry near-horizon pure-vacuum metric
`g₀(a, b)` on `{x ∈ ℝ⁵ | 0 < rho4 x}` in eikonal Gaussian-null gauge `r = rho4 x - 1`. -/
def referenceMP (a b : ℝ) : MetricField := fun x i j =>
  let r := mpSignedRad x
  let n : I → ℝ := fun k => if k = 0 then 0 else x k / rho4 x
  let dv : I → ℝ := e 0
  let dr : I → ℝ := mpRadialDir x
  let dn : I → I → ℝ := fun k l =>
    if k = 0 then 0 else ((if l = k then (1 : ℝ) else 0) - n k * dr l) / rho4 x
  let w1 : I → ℝ := fun l => n 1 * dn 2 l - n 2 * dn 1 l
  let w2 : I → ℝ := fun l => n 3 * dn 4 l - n 4 * dn 3 l
  let l0 := a + b
  let y12 := n 1 ^ 2 + n 2 ^ 2
  let y34 := n 3 ^ 2 + n 4 ^ 2
  let u := a * y34 + b * y12
  let gam := l0 * u / 4
  let dgam : I → ℝ := fun l =>
    (l0 / 2) * (a * (n 3 * dn 3 l + n 4 * dn 4 l) + b * (n 1 * dn 1 l + n 2 * dn 2 l))
  let kap1 : I → ℝ := fun l =>
    (l0 * Real.sqrt (a * b) / (2 * u)) * ((u + a) * w1 l + (u + b) * w2 l)
  let h : I → ℝ := fun l => (kap1 l - dgam l) / gam
  let gkk := (l0 / (4 * u)) * ((u + a) * b * y12 + (u + b) * a * y34)
  let f0 := (gkk - gam) / (gam ^ 2)
  let awbw : I → ℝ := fun l => a * w1 l + b * w2 l
  dv i * dr j + dr i * dv j +
    r ^ 2 * f0 * dv i * dv j +
    r * (dv i * h j + h i * dv j) +
    l0 * a * (dn 1 i * dn 1 j + dn 2 i * dn 2 j) +
    l0 * b * (dn 3 i * dn 3 j + dn 4 i * dn 4 j) +
    (l0 / u) * awbw i * awbw j

/-- Smooth 5D pure-vacuum (`Ric(g) = 0`) stationary degenerate Gaussian-null collar on `mpCollar r₀`
whose intrinsic cross-section metric and radial twist 1-form on the initial slice
`{x ∈ mpHorizon | x 0 = 0}` match `referenceMP a b`, with **no** assumption on `∂_r² g_{00}|_H`
(`lapse_calibration` is derived automatically from `Ric_{AB}|_H = 0` and `Ric_{01}|_H = 0`). -/
structure ExtremalMPHorizonCollarVacuum (a b Ω r₀ : ℝ) (g : MetricField) : Prop where
  rad_pos : 0 < r₀
  rad_lt_one : r₀ < 1
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (mpCollar r₀)
  symmetric : ∀ x ∈ mpCollar r₀, (g x).IsSymm
  section_spacelike : ∀ x ∈ mpCollar r₀, ∀ w : E, w 0 = 0 →
    (∑ k : Fin 4, mpRadialDir x k.succ * w k.succ = 0) → w ≠ 0 → 0 < form (g x) w w
  stationary_isometry : ∀ s, ∀ x ∈ mpCollar r₀, ∀ u v,
    form (g (mpStationaryFlow Ω s x))
      (fderiv ℝ (mpStationaryFlow Ω s) x u) (fderiv ℝ (mpStationaryFlow Ω s) x v) = form (g x) u v
  vacuum : ∀ x ∈ mpCollar r₀, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  gaussian_null : ∀ x ∈ mpCollar r₀, ∀ u, form (g x) (mpRadialDir x) u = u 0
  horizon_null : ∀ x ∈ mpHorizon, g x 0 0 = 0
  horizon_orthog : ∀ x ∈ mpHorizon, ∀ w : E, w 0 = 0 →
    (∑ k : Fin 4, mpRadialDir x k.succ * w k.succ = 0) → form (g x) (e 0) w = 0
  zero_surface_gravity : ∀ x ∈ mpHorizon, mpRadialDeriv (fun y => g y 0 0) x = 0
  section_metric_match : ∀ x ∈ mpHorizon, x 0 = 0 → ∀ u w : E, u 0 = 0 → w 0 = 0 →
    (∑ k : Fin 4, mpRadialDir x k.succ * u k.succ = 0) →
    (∑ k : Fin 4, mpRadialDir x k.succ * w k.succ = 0) →
      form (g x) u w = form (referenceMP a b x) u w
  twist_match : ∀ x ∈ mpHorizon, x 0 = 0 → ∀ w : E, w 0 = 0 →
    (∑ k : Fin 4, mpRadialDir x k.succ * w k.succ = 0) →
      mpRadialDeriv (fun y => form (g y) (e 0) w) x =
        mpRadialDeriv (fun y => form (referenceMP a b y) (e 0) w) x

/-- **All-Spin Extremal `S³` Myers–Perry Corollary**: For every positive spin pair `a > 0, b > 0`
(including arbitrarily unequal positive spins) and every `Ω ≠ 0`, every smooth 5D pure-vacuum collar satisfying
`ExtremalMPHorizonCollarVacuum a b Ω r₀ g` is invariant under `hopfFlow` on `mpCollar ε`. -/
def Claim.extremalMyersPerryCollarRigidity : Prop :=
  ∀ (a b Ω r₀ : ℝ) (g : MetricField),
    0 < a → 0 < b → Ω ≠ 0 →
      ExtremalMPHorizonCollarVacuum a b Ω r₀ g →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₀ ∧
          ∀ θ : ℝ, ∀ x ∈ mpCollar ε, ∀ u v,
            form (g (hopfFlow θ x))
              (fderiv ℝ (hopfFlow θ) x u) (fderiv ℝ (hopfFlow θ) x v) = form (g x) u v

/-- For `ell ≠ 0`, the global pole-free Cartesian 5D pure-vacuum (`Ric ≡ 0`)
twisted `NHEK × S¹` metric around the
embedded `S¹ × S²` cross-section `{x₁² + x₂² + (√(x₃² + x₄²) - 2)² = 1} ⊂ ℝ⁴` (`1/2 < ρ_{S²} < 3/2`),
smooth across the `S²` axis circles `{x₁ = x₂ = 0}`, furnishing both axis-bearing (`b_tw = 0`,
`S²`-azimuthal rotation, `|k_⊥|_γ² / Γ ≡ 0 < 1`) and free-ring (`b_tw = 2, ell = 1`, `S¹`-ring
rotation, `sup (|k_⊥|_γ² / Γ) = 4 / 9 < 1`) non-spherical witnesses for `Claim.smoothCollarRigidity`. -/
def referenceTwistedNHEKRing (b_tw ell : ℝ) : MetricField := fun x i j =>
  let r34_sq := x 3 ^ 2 + x 4 ^ 2
  let r34 := Real.sqrt r34_sq
  let z3 := r34 - 2
  let rs2 := Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + z3 ^ 2)
  let r := rs2 - 1
  let n1 := x 1 / rs2
  let n2 := x 2 / rs2
  let n3 := z3 / rs2
  let dr34 : I → ℝ := fun l => if l = 3 then x 3 / r34 else if l = 4 then x 4 / r34 else 0
  let dr : I → ℝ := fun l =>
    if l = 1 then x 1 / rs2
    else if l = 2 then x 2 / rs2
    else if l = 3 ∨ l = 4 then z3 * dr34 l / rs2
    else 0
  let dn1 : I → ℝ := fun l => ((if l = 1 then (1 : ℝ) else 0) - n1 * dr l) / rs2
  let dn2 : I → ℝ := fun l => ((if l = 2 then (1 : ℝ) else 0) - n2 * dr l) / rs2
  let dn3 : I → ℝ := fun l => (dr34 l - n3 * dr l) / rs2
  let dv : I → ℝ := e 0
  let w12_s2 : I → ℝ := fun l => n1 * dn2 l - n2 * dn1 l
  let dpsi : I → ℝ := fun l =>
    if l = 3 then -x 4 / r34_sq else if l = 4 then x 3 / r34_sq else 0
  let one_p_n3sq := 1 + n3 ^ 2
  let gam := one_p_n3sq / 2
  let dgam : I → ℝ := fun l => n3 * dn3 l
  let sin2 := n1 ^ 2 + n2 ^ 2
  let k_flat : I → ℝ := fun l => (2 / one_p_n3sq) * (w12_s2 l + b_tw * sin2 * dpsi l)
  let h : I → ℝ := fun l => (k_flat l - dgam l) / gam
  let gkk := 2 * sin2 / one_p_n3sq
  let f0 := (gkk - gam) / (gam ^ 2)
  let c_w2 := (3 + n3 ^ 2) / (2 * one_p_n3sq)
  let c_wpsi := (4 * b_tw) / one_p_n3sq
  let c_psi2 := (2 * b_tw ^ 2 * sin2) / one_p_n3sq + ell ^ 2
  dv i * dr j + dr i * dv j +
    r ^ 2 * f0 * dv i * dv j +
    r * (dv i * h j + h i * dv j) +
    gam * (dn1 i * dn1 j + dn2 i * dn2 j + dn3 i * dn3 j) +
    c_w2 * w12_s2 i * w12_s2 j +
    (c_wpsi / 2) * (w12_s2 i * dpsi j + dpsi i * w12_s2 j) +
    c_psi2 * dpsi i * dpsi j

/-- `2π`-periodic `S²`-azimuthal rotation on `ℝ⁵` with smooth codimension-2 axis `{x₁ = x₂ = 0}`
(isometry of `referenceTwistedNHEKRing 0 ell` with `|k_⊥|_γ² / Γ ≡ 0 < 1`). -/
def ringAzimuthFlow (θ : ℝ) (x : E) : E :=
  ![x 0,
    Real.cos θ * x 1 - Real.sin θ * x 2,
    Real.sin θ * x 1 + Real.cos θ * x 2,
    x 3,
    x 4]

/-- Free `2π`-periodic `S¹`-ring rotation on `{x₃² + x₄² > 0}`
(isometry of `referenceTwistedNHEKRing 2 1` with `sup (|k_⊥|_γ² / Γ) = 4 / 9 < 1`). -/
def ringCircleFlow (θ : ℝ) (x : E) : E :=
  ![x 0,
    x 1,
    x 2,
    Real.cos θ * x 3 - Real.sin θ * x 4,
    Real.sin θ * x 3 + Real.cos θ * x 4]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
