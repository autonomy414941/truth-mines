module

public import TruthMines.Results.VacuumBlackLensNonexistence.Statement
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.ExteriorBridge
public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.HorizonEquivariant
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.TorusQuotient
public import TruthMines.Results.VacuumBlackLensNonexistence.DegenerateHorizonLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wave C1 Seam Contracts for the Manifold-to-Weyl Reduction

Defines the four modular, non-circular seam contracts connecting an arbitrary
`S : SmoothVacuumBlackHoleExterior` to `WeylBlackLens.VacuumExterior` and `WeylReductionData`
via the verified Wave B2/B3/B4 analytic and topological engines:

1. `OrbitManifoldData S` (Seam C1):
   Intrinsic 5D vacuum circularity (`S.vacuum` → local connected orthogonal block-diagonal
   circular charts and an asymptotically circularized end diffeomorphism), smooth `U(1)²`
   orbit-space interior `B_reg` (excluding finite exceptional stabilizers via
   `S.exterior_simplyConnected` and `OrbitSpace/TorusQuotient`), circularized Bochner slice
   charts at open axis rods and axis-axis corners (`S.axis_corners_finite`), smooth proper
   meridian & pole-reflection structure on `S.H` (consistent with `S¹ × S²`, `S³`, and `L(p, q)`),
   shared circular 5D Gaussian-null collar data `DegenerateCollarData` when `S.κ = 0`, and a
   `U(1)²`-equivariant homeomorphism `S.H ≃ₜ TorusGluedSpace vL_hor vR_hor` via
   `Bridges/HorizonEquivariant`.
2. `GlobalWeylMapData S c1` (Seam C2):
   Global `q`-harmonic doubled area `y = 2 √(-det G)` on `c1.B_reg`, global smooth harmonic
   conjugate `x` (`Bridges/PoincareHarmonic`) with chart-consistent Hodge sign on every connected
   `LocalCircularChart`, absence of interior critical points and properness giving a global
   Hadamard diffeomorphism `B_reg ≃ₘ^∞ ℍ₊` (`Bridges/HadamardCovering`), continuous extension
   `orbitMap : S.M → Plane` on `S.exterior`, open-rod `RodFactorization` and `w.Chart e.endpoints`
   (`WeylMap/OpenRods`), canonical Weyl orientation (`WeylMap.orientation_dichotomy` +
   `Bridges.torusGluedSpace_reflect_weyl`), nondegenerate horizon-pole Gram pullback
   (`gram_pullback_horizon_poles`), signed axis-germ correspondence (`horizon_pole_sides`), and
   the interior, pullback, Gram, generator, and equivariant horizon fields of `WeylReductionData`
   and `B1WeylChartData`.
3. `InfinityAndCornersData S c1 c2` (Seam C3):
   Differentiated 5D asymptotic flatness (`w.Asymptotic`, `lapseFar`) via
   `Asymptotics/AsymptoticClosure`, axis-axis corner regularity and smooth period ratios
   (`Corner`, `period`, `first`, `next`) via `CornerSlope.GeodesicCornerData`, local lapse
   boundedness (`lapseBounded`), unconditional away-from-horizon current bounds
   (`away_currentBound`, shared into Seam C4), and the nondegenerate horizon package (`0 < S.κ`).
4. `DegenerateHorizonData S c1 c2 c3` (Seam C4):
   When `S.κ = 0` (`e.h = 0`), consumes `c1.degCollar`, `c2.horizon_pole_sides`, and
   `c3.away_currentBound` to prove `CollarHarmonicData` and `CollarPoleRegularity` feeding
   `CollarInversion.end_to_end_B2_polarBounds_and_puncture`, together with near-puncture lapse
   control (`lapseSq ≤ 1/2`), discharging `HorizonPackage.degenerate`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction

open Filter Matrix Set Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## Shared Geometric Helpers -/

/-- Regular interior exterior points where the two axial Killing vector fields `Φ₁, Φ₂` are
linearly independent. -/
def regularExterior (S : SmoothVacuumBlackHoleExterior) : Set S.M :=
  {p ∈ S.exterior | ∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0}

/-- Axis-axis corner points (torus fixed points `Φ₁ = Φ₂ = 0`) on the slice `Σ`. -/
def axisCorners (S : SmoothVacuumBlackHoleExterior) : Set S.M :=
  {p ∈ S.slice | S.Φ₁ p = 0 ∧ S.Φ₂ p = 0}

/-- Five-dimensional circular coordinate map built from a local horizontal section
`σ : Plane → S.M` and the commuting `ℝ_t × U(1)²` symmetry flows. -/
def circularChartMap (S : SmoothVacuumBlackHoleExterior) (σ : Plane → S.M)
    (v : Slot → ℝ) : S.M :=
  S.stationFlow (v (.inr 0))
    (S.axialFlow (v (.inr 1)) (v (.inr 2)) (σ (v (.inl 0), v (.inl 1))))

/-- Five-dimensional Gaussian-null coordinate map built from a 2D transverse collar section
`collarSec : ℝ → ℝ → S.M` and the commuting corotating horizon flow `K_H = T + Ω₁ Φ₁ + Ω₂ Φ₂`
and `U(1)²` axial flows, with coordinates `x = ![v, l, s, φ₁, φ₂]`. -/
def gaussianNullMap (S : SmoothVacuumBlackHoleExterior) (collarSec : ℝ → ℝ → S.M)
    (x : Coord5) : S.M :=
  S.stationFlow (x 0)
    (S.axialFlow (S.Ω₁ * x 0 + x 3) (S.Ω₂ * x 0 + x 4) (collarSec (x 1) (x 2)))

/-- Canonical linear equivalence identifying `Slot → ℝ` with `Coord5 = Fin 5 → ℝ`. -/
def slotToCoord5 : (Slot → ℝ) ≃L[ℝ] Coord5 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ![v (.inl 0), v (.inl 1), v (.inr 0), v (.inr 1), v (.inr 2)]
      invFun := fun x s => match s with
        | .inl 0 => x 0
        | .inl 1 => x 1
        | .inr 0 => x 2
        | .inr 1 => x 3
        | .inr 2 => x 4
      left_inv := fun v => by
        funext s; rcases s with a | b
        · fin_cases a <;> rfl
        · fin_cases b <;> rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

/-- Canonical `U(1)²`-equivariant homeomorphism identifying `Bridges.TorusGluedSpace v_L v_R`
with the statement-level `TorusGluedSpace v_L v_R`. -/
def bridgesTorusGluedEquiv (v_L v_R : ℤ × ℤ) :
    Bridges.TorusGluedSpace v_L v_R ≃ₜ TorusGluedSpace v_L v_R where
  toFun := Quotient.map' id fun x y ⟨hs, h⟩ => ⟨hs, by
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, hL⟩
    · exact Or.inr (Or.inl ⟨h1, hR⟩)
    · exact Or.inr (Or.inr heq)⟩
  invFun := Quotient.map' id fun x y ⟨hs, h⟩ => ⟨hs, by
    rcases h with ⟨h0, hL⟩ | ⟨h1, hR⟩ | heq
    · exact Or.inl ⟨h0, hL⟩
    · exact Or.inr (Or.inl ⟨h1, hR⟩)
    · exact Or.inr (Or.inr heq)⟩
  left_inv q := by induction q using Quotient.ind with | _ p => rfl
  right_inv q := by induction q using Quotient.ind with | _ p => rfl
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk
  continuous_invFun := continuous_quot_lift _ continuous_quot_mk

theorem bridgesTorusGluedEquiv_act (v_L v_R : ℤ × ℤ) (θ₁ θ₂ : ℝ)
    (x : Bridges.TorusGluedSpace v_L v_R) :
    bridgesTorusGluedEquiv v_L v_R
      (Bridges.torusGluedAction (((θ₁ : S1), (θ₂ : S1)) : Bridges.Torus2) x) =
    torusGluedAct v_L v_R θ₁ θ₂ (bridgesTorusGluedEquiv v_L v_R x) := by
  induction x using Quotient.ind with
  | _ p =>
    rcases p with ⟨s, φ⟩
    change Quotient.mk (torusGluedSetoid v_L v_R) (s, ((θ₁ : S1) + φ.1, (θ₂ : S1) + φ.2)) =
      Quotient.mk (torusGluedSetoid v_L v_R) (s, (φ.1 + (θ₁ : S1), φ.2 + (θ₂ : S1)))
    exact congrArg (Quotient.mk (torusGluedSetoid v_L v_R))
      (Prod.ext rfl (Prod.ext (add_comm _ _) (add_comm _ _)))

/-! ## Supporting Geometric Chart Structures for Seam C1 -/

/-- A smooth local 5D circular block-diagonal chart over a connected orbit-space chart on `B_reg`:
`circularChartMap S sec` is a local diffeomorphism pulling back `S.g` to
`WeylMap.blockMetric q (S.killingGram ∘ sec)`. -/
structure LocalCircularChart (S : SmoothVacuumBlackHoleExterior)
    (B_reg : Type) [TopologicalSpace B_reg] [ChartedSpace Plane B_reg]
    [IsManifold 𝓘(ℝ, Plane) ∞ B_reg] (proj : S.M → B_reg) where
  chart : OpenPartialHomeomorph B_reg Plane
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Plane) ∞ B_reg
  chart_connected : IsConnected chart.target
  sec : Plane → S.M
  sec_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Coord5) ∞ sec chart.target
  sec_mem : ∀ z ∈ chart.target, sec z ∈ regularExterior S
  proj_sec : ∀ z ∈ chart.target, proj (sec z) = chart.symm z
  q : Plane → WeylMap.BaseMat
  q_smooth : ∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) chart.target
  q_pos : ∀ z ∈ chart.target, WeylMap.IsPosDef2 (q z)
  metric_pullback : ∀ z ∈ chart.target, ∀ (t θ₁ θ₂ : ℝ) (i j : Slot),
    let v : Slot → ℝ := fun s => match s with
      | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
    S.g.form (circularChartMap S sec v)
      (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v (Pi.single j 1)) =
    WeylMap.blockMetric q (fun w => S.killingGram (sec w)) z i j
  local_diffeo : ∀ z ∈ chart.target, ∀ (t θ₁ θ₂ : ℝ),
    let v : Slot → ℝ := fun s => match s with
      | .inl 0 => z.1 | .inl 1 => z.2 | .inr 0 => t | .inr 1 => θ₁ | .inr 2 => θ₂
    Function.Bijective (mfderiv 𝓘(ℝ, Slot → ℝ) 𝓘(ℝ, Coord5) (circularChartMap S sec) v)

/-- Asymptotically circularized end diffeomorphism obtained by integrating the closed circularity
shift 1-forms `G⁻¹ g_{sym, base}` on `S.endRegion`: preserves `ℝ_t × U(1)²` equivariance,
`O_∞(r^{-α})` decay (`α > 0`), and `Ric = 0`, while vanishing identically on the six mixed
`(sym, base)` components along the `(x₁, x₃)` quadrant slice `![0, p, 0, q₀, 0]`. -/
structure CircularEndChart (S : SmoothVacuumBlackHoleExterior) where
  R_circ : ℝ
  R_circ_ge : S.R_end ≤ R_circ
  R_circ_pos : 0 < R_circ
  α_circ : ℝ
  α_circ_pos : 0 < α_circ
  endMap : Coord5 → S.M
  endMap_smooth : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) ∞ endMap (endDomain R_circ)
  endMap_mem_exterior : ∀ x ∈ endDomain R_circ, endMap x ∈ S.exterior
  endMap_station : ∀ s x, R_circ < spatialRadius x →
    endMap (timeShift5 s x) = S.stationFlow s (endMap x)
  endMap_axial : ∀ θ₁ θ₂ x, R_circ < spatialRadius x →
    endMap (axialRot5 θ₁ θ₂ x) = S.axialFlow θ₁ θ₂ (endMap x)
  endMap_same_orbit : ∀ x ∈ endDomain R_circ,
    ∃ s θ₁ θ₂, endMap x = S.stationFlow s (S.axialFlow θ₁ θ₂ (S.endChart x))
  endMap_diffeo : ∀ x ∈ endDomain R_circ,
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x)
  endMap_decay : ∀ i j : Fin 5,
    SmoothAsymptoticDecay α_circ R_circ fun x =>
      S.g.form (endMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single j 1))
      - minkowski5 i j
  endMap_circular : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → R_circ < Real.sqrt (p ^ 2 + q₀ ^ 2) →
    ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
      let x : Coord5 := ![0, p, 0, q₀, 0]
      S.g.form (endMap x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) endMap x (Pi.single j 1)) = 0

/-- Smooth `U(1)²`-equivariant Bochner tubular chart around an open axis point
`p₀ ∈ S.slice ∩ S.exterior` whose stabilizer is the primitive circle subgroup `S¹_v`. -/
structure OpenAxisBochnerChart (S : SmoothVacuumBlackHoleExterior) (p₀ : S.M) (v : ℤ × ℤ) where
  v_prim : PrimitiveLatticeVec v
  u : ℤ × ℤ
  unimodular : (v.1 * u.2 - v.2 * u.1).natAbs = 1
  δ : ℝ
  δ_pos : 0 < δ
  /-- Smooth 3D transverse slice `(u₁, u₂, z) ↦ φ(u₁, u₂, z)` orthogonal to `(T, u · Φ)` with
  `S¹_v` rotating the `(u₁, u₂)` plane by standard `2π`-periodic `SO(2)` rotations. -/
  map : (ℝ × ℝ × ℝ) → S.M
  map_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, Coord5) ∞ map
    {w : ℝ × ℝ × ℝ | w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 ∧ |w.2.2| < δ}
  map_zero : map (0, 0, 0) = p₀
  map_mem_exterior : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    map w ∈ S.exterior
  map_regular_iff : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    (map w ∈ regularExterior S ↔ w.1 ≠ 0 ∨ w.2.1 ≠ 0)
  map_equivariant : ∀ (θ : ℝ) (w : ℝ × ℝ × ℝ), w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    S.axialFlow ((v.1 : ℝ) * θ) ((v.2 : ℝ) * θ) (map w) =
      map (Real.cos θ * w.1 - Real.sin θ * w.2.1, Real.sin θ * w.1 + Real.cos θ * w.2.1, w.2.2)
  map_diffeo : ∀ w : ℝ × ℝ × ℝ, w.1 ^ 2 + w.2.1 ^ 2 < δ ^ 2 → |w.2.2| < δ →
    let F5 : Coord5 → S.M := fun x =>
      S.stationFlow (x 0) (S.axialFlow ((u.1 : ℝ) * x 1) ((u.2 : ℝ) * x 1) (map (x 2, x 3, x 4)))
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 ![0, 0, w.1, w.2.1, w.2.2])

/-- Smooth circularized `U(1)²`-equivariant 4D Bochner normal chart around an axis-axis corner
`p₀ ∈ axisCorners S` (`Φ₁ = Φ₂ = 0`), with adjacent unimodular primitive rod directions
`(vL, vR)` acting as standard `2π`-periodic rotations of the `(0, 1)` and `(2, 3)` planes and
all six mixed `(sym, base)` components vanishing along the `(p, q₀)` quadrant slice
`w = ![p, 0, q₀, 0]` (mirroring `CircularEndChart.endMap_circular`). -/
structure AxisCornerBochnerChart (S : SmoothVacuumBlackHoleExterior)
    (p₀ : S.M) (vL vR : ℤ × ℤ) where
  vL_prim : PrimitiveLatticeVec vL
  vR_prim : PrimitiveLatticeVec vR
  unimodular : (vL.1 * vR.2 - vL.2 * vR.1).natAbs = 1
  δ : ℝ
  δ_pos : 0 < δ
  map : Coord4 → S.M
  map_smooth : ContMDiffOn 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) ∞ map {w : Coord4 | ‖w‖ < δ}
  map_zero : map 0 = p₀
  map_mem_exterior : ∀ w : Coord4, ‖w‖ < δ → map w ∈ S.exterior
  map_regular_iff : ∀ w : Coord4, ‖w‖ < δ →
    (map w ∈ regularExterior S ↔ (w 0 ≠ 0 ∨ w 1 ≠ 0) ∧ (w 2 ≠ 0 ∨ w 3 ≠ 0))
  map_equivariant : ∀ (θL θR : ℝ) (w : Coord4), ‖w‖ < δ →
    S.axialFlow ((vL.1 : ℝ) * θL + (vR.1 : ℝ) * θR)
      ((vL.2 : ℝ) * θL + (vR.2 : ℝ) * θR) (map w) =
    map ![Real.cos θL * w 0 - Real.sin θL * w 1,
          Real.sin θL * w 0 + Real.cos θL * w 1,
          Real.cos θR * w 2 - Real.sin θR * w 3,
          Real.sin θR * w 2 + Real.cos θR * w 3]
  orthonormal_at_zero : ∀ i j : Fin 4,
    S.g.form p₀
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) map 0 (Pi.single i 1))
      (mfderiv 𝓘(ℝ, Coord4) 𝓘(ℝ, Coord5) map 0 (Pi.single j 1)) =
    if i = j then 1 else 0
  map_diffeo : ∀ w : Coord4, ‖w‖ < δ →
    let F5 : Coord5 → S.M := fun x => S.stationFlow (x 0) (map ![x 1, x 2, x 3, x 4])
    Function.Bijective (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 ![0, w 0, w 1, w 2, w 3])
  map_circular : ∀ p q₀ : ℝ, 0 ≤ p → 0 ≤ q₀ → ‖(![p, 0, q₀, 0] : Coord4)‖ < δ →
    ∀ i ∈ ({0, 2, 4} : Finset (Fin 5)), ∀ j ∈ ({1, 3} : Finset (Fin 5)),
      let F5 : Coord5 → S.M := fun x => S.stationFlow (x 0) (map ![x 1, x 2, x 3, x 4])
      let x : Coord5 := ![0, p, 0, q₀, 0]
      S.g.form (F5 x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) F5 x (Pi.single j 1)) = 0

/-- Smooth `U(1)²`-invariant proper meridian arclength `s : S.H → [0, L_H]` and smooth pole-even
geodesic meridian section `γ_H : (-ε, L_H + ε) → S.H` on the compact 3D horizon cross-section
`S.H`, providing canonical `s²`-even (at `0`) and `(L_H - s)²`-even (at `L_H`) regularity via
`π`-rotation reflection in `S¹_{vL}` and `S¹_{vR}`. Uses one-way pole-vanishing implications
together with `s_open_regular`, remaining consistent for `S¹ × S²` (`vL = vR`), `S³`, and
`L(p, q)`. -/
structure HorizonMeridianData (S : SmoothVacuumBlackHoleExterior) (vL vR : ℤ × ℤ) where
  L_H : ℝ
  L_H_pos : 0 < L_H
  ε : ℝ
  ε_pos : 0 < ε
  s : S.H → ℝ
  s_cont : Continuous s
  s_mem : ∀ q : S.H, s q ∈ Set.Icc 0 L_H
  s_smooth_open : ContMDiffOn 𝓘(ℝ, Vec3) 𝓘(ℝ, ℝ) ∞ s {q : S.H | s q ∈ Set.Ioo 0 L_H}
  s_axial : ∀ (θ₁ θ₂ : ℝ) (q q' : S.H),
    S.axialFlow θ₁ θ₂ (S.horizonEmb q) = S.horizonEmb q' → s q' = s q
  s_pole_left : ∀ q : S.H,
    s q = 0 → (vL.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (vL.2 : ℝ) • S.Φ₂ (S.horizonEmb q) = 0
  s_pole_right : ∀ q : S.H,
    s q = L_H → (vR.1 : ℝ) • S.Φ₁ (S.horizonEmb q) + (vR.2 : ℝ) • S.Φ₂ (S.horizonEmb q) = 0
  s_open_regular : ∀ q : S.H, s q ∈ Set.Ioo 0 L_H →
    ∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ (S.horizonEmb q) + c 1 • S.Φ₂ (S.horizonEmb q) = 0 → c = 0
  /-- Smooth extended meridian curve across both poles `s = 0` and `s = L_H`. -/
  γ : ℝ → S.H
  γ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec3) ∞ γ (Set.Ioo (-ε) (L_H + ε))
  s_γ : ∀ t ∈ Set.Icc 0 L_H, s (γ t) = t
  /-- Every `q : S.H` lies in the `U(1)²`-orbit of `γ (s q)`. -/
  orbit_surj : ∀ q : S.H, ∃ θ₁ θ₂ : ℝ, S.axialFlow θ₁ θ₂ (S.horizonEmb (γ (s q))) = S.horizonEmb q
  /-- Orthogonality of `γ'` to `(Φ₁, Φ₂)` and unit speed along `(0, L_H)`. -/
  γ_orth₁ : ∀ t ∈ Set.Ioo (-ε) (L_H + ε),
    S.g.form (S.horizonEmb (γ t))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) t (1 : ℝ))
      (S.Φ₁ (S.horizonEmb (γ t))) = 0
  γ_orth₂ : ∀ t ∈ Set.Ioo (-ε) (L_H + ε),
    S.g.form (S.horizonEmb (γ t))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) t (1 : ℝ))
      (S.Φ₂ (S.horizonEmb (γ t))) = 0
  γ_unit_speed : ∀ t ∈ Set.Ioo (-ε) (L_H + ε),
    S.g.form (S.horizonEmb (γ t))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) t (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Coord5) (S.horizonEmb ∘ γ) t (1 : ℝ)) = 1
  /-- Pole `π`-rotation reflections (implying `C^∞` evenness in `s²` and `(L_H - s)²`). -/
  γ_reflect_left : ∀ t, |t| < ε →
    S.axialFlow ((vL.1 : ℝ) * Real.pi) ((vL.2 : ℝ) * Real.pi) (S.horizonEmb (γ t)) =
      S.horizonEmb (γ (-t))
  γ_reflect_right : ∀ t, |t| < ε →
    S.axialFlow ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi) (S.horizonEmb (γ (L_H + t))) =
      S.horizonEmb (γ (L_H - t))

/-- Smooth circular 5D Gaussian-null collar around a degenerate (`S.κ = 0`) horizon cross-section
`S.H`, extending `hm : HorizonMeridianData S vL vR` transversely into `S.exterior` along
past-directed null geodesics. Exposes `gn : SmoothGaussianNullCollar` (`gn.L = hm.L_H`) with
`C^∞` smoothness and pole `π`-rotation parity across both poles `s = 0, hm.L_H`, together with
the 5D equivariant coordinate map `gaussianNullMap S collarSec` pulling back `S.g` to
`gn.metricGN` and `S.killingGram` to `corotatingGram`, exterior neighborhood coverage around
every horizon point, and pole-axis compatibility with `S.sliceCollar`. Consumed by Seam C2
(`S.κ = 0 → e.h = 0` and `horizon_limit`) and Seam C4 (`CollarHarmonicData`,
`CollarPoleRegularity`, and `PolarBounds`). -/
structure DegenerateCollarData (S : SmoothVacuumBlackHoleExterior) (vL vR : ℤ × ℤ)
    (hm : HorizonMeridianData S vL vR) where
  gn : SmoothGaussianNullCollar
  gn_L : gn.L = hm.L_H
  ε_l : ℝ
  ε_l_pos : 0 < ε_l
  /-- Smooth `C^∞` extension of the six Gaussian-null metric coefficients on an open rectangle
  `(-ε_l, gn.l₀ + ε_l) × (-hm.ε, hm.L_H + hm.ε)` enclosing `[0, gn.l₀] × [0, hm.L_H]`. -/
  F_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.F p.1 p.2)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  hs_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.hs p.1 p.2)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  a_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.a p.1 p.2 i)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  β_smooth : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.β p.1 p.2)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  C_smooth : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.C p.1 p.2 i)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  f_smooth : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => gn.f p.1 p.2 i j)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  /-- Exact pole even/odd parity induced by `π`-rotation reflections in `S¹_{vL}` and `S¹_{vR}`. -/
  gn_parity_left : ∀ l ∈ Set.Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < hm.ε →
    gn.F l (-t) = gn.F l t ∧
    gn.hs l (-t) = -gn.hs l t ∧
    gn.a l (-t) = gn.a l t ∧
    gn.β l (-t) = gn.β l t ∧
    gn.C l (-t) = -gn.C l t ∧
    gn.f l (-t) = gn.f l t
  gn_parity_right : ∀ l ∈ Set.Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < hm.ε →
    gn.F l (hm.L_H + t) = gn.F l (hm.L_H - t) ∧
    gn.hs l (hm.L_H + t) = -gn.hs l (hm.L_H - t) ∧
    gn.a l (hm.L_H + t) = gn.a l (hm.L_H - t) ∧
    gn.β l (hm.L_H + t) = gn.β l (hm.L_H - t) ∧
    gn.C l (hm.L_H + t) = -gn.C l (hm.L_H - t) ∧
    gn.f l (hm.L_H + t) = gn.f l (hm.L_H - t)
  f_kernel_left : ∀ l ∈ Set.Icc 0 gn.l₀, gn.f l 0 *ᵥ ![(vL.1 : ℝ), (vL.2 : ℝ)] = 0
  f_kernel_right : ∀ l ∈ Set.Icc 0 gn.l₀, gn.f l hm.L_H *ᵥ ![(vR.1 : ℝ), (vR.2 : ℝ)] = 0
  /-- Smooth 2D Gaussian-null collar section `(l, s) ↦ collarSec l s` extending `hm.γ`
  transversely into `S.exterior` for `l > 0`. -/
  collarSec : ℝ → ℝ → S.M
  collarSec_smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Coord5) ∞
    (fun p : ℝ × ℝ => collarSec p.1 p.2)
    (Set.Ioo (-ε_l) (gn.l₀ + ε_l) ×ˢ Set.Ioo (-hm.ε) (hm.L_H + hm.ε))
  collarSec_horizon : ∀ s ∈ Set.Ioo (-hm.ε) (hm.L_H + hm.ε),
    collarSec 0 s = S.horizonEmb (hm.γ s)
  collarSec_mem_exterior : ∀ l ∈ Set.Ioc 0 gn.l₀, ∀ s ∈ Set.Icc 0 hm.L_H,
    collarSec l s ∈ S.exterior
  collarSec_regular_iff : ∀ l ∈ Set.Ioc 0 gn.l₀, ∀ s ∈ Set.Icc 0 hm.L_H,
    collarSec l s ∈ regularExterior S ↔ s ∈ Set.Ioo 0 hm.L_H
  collarSec_reflect_left : ∀ l ∈ Set.Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < hm.ε →
    S.axialFlow ((vL.1 : ℝ) * Real.pi) ((vL.2 : ℝ) * Real.pi) (collarSec l t) =
      collarSec l (-t)
  collarSec_reflect_right : ∀ l ∈ Set.Ioo (-ε_l) (gn.l₀ + ε_l), ∀ t, |t| < hm.ε →
    S.axialFlow ((vR.1 : ℝ) * Real.pi) ((vR.2 : ℝ) * Real.pi) (collarSec l (hm.L_H + t)) =
      collarSec l (hm.L_H - t)
  collar_metric : ∀ l ∈ Set.Ioo (-ε_l) (gn.l₀ + ε_l), ∀ s ∈ Set.Ioo (-hm.ε) (hm.L_H + hm.ε),
    ∀ (v φ₁ φ₂ : ℝ) (i j : Slot5),
      let x : Coord5 := ![v, l, s, φ₁, φ₂]
      S.g.form (gaussianNullMap S collarSec x)
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S collarSec) x (Pi.single i 1))
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S collarSec) x (Pi.single j 1)) =
      gn.metricGN (l, s) i j
  collar_diffeo : ∀ l ∈ Set.Ioo (-ε_l) (gn.l₀ + ε_l), ∀ s ∈ Set.Ioo 0 hm.L_H,
    ∀ (v φ₁ φ₂ : ℝ),
      Function.Bijective
        (mfderiv 𝓘(ℝ, Coord5) 𝓘(ℝ, Coord5) (gaussianNullMap S collarSec) ![v, l, s, φ₁, φ₂])
  collar_gram : ∀ l ∈ Set.Icc 0 gn.l₀, ∀ s ∈ Set.Icc 0 hm.L_H,
    let BΩ : Mat := !![1, 0, 0; S.Ω₁, 1, 0; S.Ω₂, 0, 1]
    BΩᵀ * S.killingGram (collarSec l s) * BΩ =
      corotatingGram (fun i => l * gn.a l s i) (l ^ 2 * gn.D l s) (gn.f l s)
  /-- Exterior neighborhood coverage around every horizon point `S.horizonEmb q` with radial
  and meridian coordinate localization `(l, s) → (0⁺, hm.s q)`. -/
  collar_nhds : ∀ q : S.H, ∀ δ_l : ℝ, 0 < δ_l → ∀ δ_s : ℝ, 0 < δ_s →
    ∃ U : Set S.M, IsOpen U ∧ S.horizonEmb q ∈ U ∧
      ∀ p ∈ U ∩ S.exterior,
        ∃ l ∈ Set.Ioo 0 (min δ_l gn.l₀), ∃ s ∈ Set.Icc 0 hm.L_H,
          |s - hm.s q| < δ_s ∧
          ∃ t θ₁ θ₂ : ℝ, S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec l s)) = p
  /-- Pole-axis orbit compatibility tying `S.sliceCollar` at `hm.γ 0` and `hm.γ hm.L_H` to the
  Gaussian-null collar axes `{s = 0}` and `{s = hm.L_H}` as `ρ → 0⁺`. -/
  sliceCollar_pole_left : ∀ δ_l : ℝ, 0 < δ_l →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Set.Ioo 0 ρ₀,
      ∃ l ∈ Set.Ioo 0 (min δ_l gn.l₀), ∃ t θ₁ θ₂ : ℝ,
        S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec l 0)) =
          S.sliceCollar.map (ρ, hm.γ 0)
  sliceCollar_pole_right : ∀ δ_l : ℝ, 0 < δ_l →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Set.Ioo 0 ρ₀,
      ∃ l ∈ Set.Ioo 0 (min δ_l gn.l₀), ∃ t θ₁ θ₂ : ℝ,
        S.stationFlow t (S.axialFlow θ₁ θ₂ (collarSec l hm.L_H)) =
          S.sliceCollar.map (ρ, hm.γ hm.L_H)

/-! ## Seam C1: Intrinsic Circularity, Smooth Orbit Space, Bochner Charts & Horizon Topology -/

/-- **Seam C1 (`OrbitManifoldData S`)**:
Intrinsic 5D vacuum circularity, smooth simply connected 2D orbit-space interior `B_reg`,
asymptotically circularized end chart, circularized Bochner slice charts at all open axis rods
and axis-axis corners, finite rod chain combinatorics in `S`'s native `(Φ₁, Φ₂)` basis, smooth
horizon meridian/pole data, shared degenerate Gaussian-null collar data when `S.κ = 0`, and a
`U(1)²`-equivariant homeomorphism `S.H ≃ₜ TorusGluedSpace vL_hor vR_hor`. -/
structure OrbitManifoldData (S : SmoothVacuumBlackHoleExterior) where
  B_reg : Type
  [topB : TopologicalSpace B_reg]
  [t2B : T2Space B_reg]
  [secondCountB : SecondCountableTopology B_reg]
  [chartB : ChartedSpace Plane B_reg]
  [manB : IsManifold 𝓘(ℝ, Plane) ∞ B_reg]
  [connB : ConnectedSpace B_reg]
  [scB : SimplyConnectedSpace B_reg]
  proj : S.M → B_reg
  proj_smooth : ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ proj (regularExterior S)
  proj_surj : ∀ b : B_reg, ∃ p ∈ regularExterior S, proj p = b
  proj_station : ∀ s, ∀ p ∈ regularExterior S, proj (S.stationFlow s p) = proj p
  proj_axial : ∀ θ₁ θ₂, ∀ p ∈ regularExterior S, proj (S.axialFlow θ₁ θ₂ p) = proj p
  proj_fiber_eq : ∀ p ∈ regularExterior S, ∀ p' ∈ regularExterior S,
    proj p = proj p' ↔ ∃ s θ₁ θ₂ : ℝ, S.stationFlow s (S.axialFlow θ₁ θ₂ p) = p'
  gramOnB : B_reg → Mat
  gramOnB_eq : ∀ p ∈ regularExterior S, gramOnB (proj p) = S.killingGram p
  atlas : ∀ b : B_reg, ∃ c : LocalCircularChart S B_reg proj, b ∈ c.chart.source
  endCirc : CircularEndChart S
  vL_hor : ℤ × ℤ
  vR_hor : ℤ × ℤ
  vL_hor_prim : PrimitiveLatticeVec vL_hor
  vR_hor_prim : PrimitiveLatticeVec vR_hor
  horizonHomeoRaw : S.H ≃ₜ TorusGluedSpace vL_hor vR_hor
  horizonHomeoRaw_equiv : ∀ (θ₁ θ₂ : ℝ) (q : S.H),
    S.horizonEmb (horizonHomeoRaw.symm
      (torusGluedAct vL_hor vR_hor θ₁ θ₂ (horizonHomeoRaw q))) =
    S.axialFlow θ₁ θ₂ (S.horizonEmb q)
  horizonMeridian : HorizonMeridianData S vL_hor vR_hor
  degCollar : S.κ = 0 → Nonempty (DegenerateCollarData S vL_hor vR_hor horizonMeridian)
  nLeft : ℕ
  nRight : ℕ
  rodLeft : Fin (nLeft + 1) → ℤ × ℤ
  rodRight : Fin (nRight + 1) → ℤ × ℤ
  rodLeft_zero : rodLeft 0 = vL_hor
  rodRight_zero : rodRight 0 = vR_hor
  rodLeft_outer : rodLeft (Fin.last nLeft) = (0, 1)
  rodRight_outer : rodRight (Fin.last nRight) = (1, 0)
  rodLeft_prim : ∀ i, PrimitiveLatticeVec (rodLeft i)
  rodRight_prim : ∀ j, PrimitiveLatticeVec (rodRight j)
  rodLeft_unimod : ∀ i : Fin nLeft, index (rodLeft i.castSucc) (rodLeft i.succ) = 1
  rodRight_unimod : ∀ j : Fin nRight, index (rodRight j.castSucc) (rodRight j.succ) = 1
  cornerLeft : Fin nLeft → S.M
  cornerRight : Fin nRight → S.M
  cornerLeft_mem : ∀ i, cornerLeft i ∈ axisCorners S
  cornerRight_mem : ∀ j, cornerRight j ∈ axisCorners S
  cornerLeft_inj : Function.Injective cornerLeft
  cornerRight_inj : Function.Injective cornerRight
  corners_disjoint : ∀ i j, cornerLeft i ≠ cornerRight j
  corners_cover : ∀ p ∈ axisCorners S,
    (∃ i : Fin nLeft, cornerLeft i = p) ∨ (∃ j : Fin nRight, cornerRight j = p)
  cornerLeftChart : ∀ i : Fin nLeft,
    AxisCornerBochnerChart S (cornerLeft i) (rodLeft i.castSucc) (rodLeft i.succ)
  cornerRightChart : ∀ j : Fin nRight,
    AxisCornerBochnerChart S (cornerRight j) (rodRight j.castSucc) (rodRight j.succ)
  openAxisCharts : ∀ p ∈ S.slice ∩ S.exterior, p ∉ regularExterior S → p ∉ axisCorners S →
    ∃ v : ℤ × ℤ, Nonempty (OpenAxisBochnerChart S p v)

attribute [instance]
  OrbitManifoldData.topB
  OrbitManifoldData.t2B
  OrbitManifoldData.secondCountB
  OrbitManifoldData.chartB
  OrbitManifoldData.manB
  OrbitManifoldData.connB
  OrbitManifoldData.scB

/-! ## Seam C2: Global Weyl Map, Harmonic Conjugate, Chart Regularity & Canonical Orientation -/

/-- **Seam C2 (`GlobalWeylMapData S c1`)**:
Constructs the global Weyl diffeomorphism `weylOnB : c1.B_reg ≃ₘ^∞ ℍ₊`, its continuous
extension `orbitMap : S.M → Plane` on `S.exterior`, the canonical Weyl field triple `w` and
orientation-normalized rod pattern `e`, unimodular angular basis `basis ∈ {I₂, swap}` (with
`timeScale = 1` matching `S.endChart_decay`), open-rod `RodFactorization` and `w.Chart e.endpoints`,
5D vacuum pullback, equivariant horizon homeomorphism, nondegenerate horizon-pole Gram pullback,
and signed boundary correspondences for Seams C3/C4. -/
structure GlobalWeylMapData (S : SmoothVacuumBlackHoleExterior) (c1 : OrbitManifoldData S) where
  w : Weyl
  e : Pattern
  degenerate_iff : e.h = 0 ↔ S.κ = 0
  length : 0 ≤ e.h
  time : e.generator 0 = 1
  angles_smooth : ∀ d : End, e.angles d = Angles.smooth
  basis : Matrix (Fin 2) (Fin 2) ℤ
  basis_std_or_swap : basis = 1 ∨ basis = Bridges.angularSwapMat
  orbitMap : S.M → Plane
  orbitMap_continuous : ContinuousOn orbitMap S.exterior
  orbitMap_smooth_regular :
    ContMDiffOn 𝓘(ℝ, Coord5) 𝓘(ℝ, Plane) ∞ orbitMap {p ∈ S.exterior | 0 < (orbitMap p).1}
  orbitMap_station : ∀ s, ∀ p ∈ S.exterior, orbitMap (S.stationFlow s p) = orbitMap p
  orbitMap_axial : ∀ θ₁ θ₂, ∀ p ∈ S.exterior, orbitMap (S.axialFlow θ₁ θ₂ p) = orbitMap p
  orbitMap_nonneg : ∀ p ∈ S.exterior, 0 ≤ (orbitMap p).1
  orbitMap_pos_iff : ∀ p ∈ S.exterior,
    0 < (orbitMap p).1 ↔ (∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0)
  orbitMap_surj_open : ∀ q : Plane, 0 < q.1 → ∃ p ∈ S.exterior, orbitMap p = q
  gram_pullback : ∀ p ∈ S.exterior,
    w.g (orbitMap p) =
      (killingBasisMatrix 1 basis)ᵀ * S.killingGram p * killingBasisMatrix 1 basis
  gram_pullback_horizon_poles : 0 < S.κ → ∀ q : S.H, ∀ x_H : ℝ,
    (c1.horizonMeridian.s q = 0 ∨ c1.horizonMeridian.s q = c1.horizonMeridian.L_H) →
    Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, x_H)) →
    w.g (0, x_H) =
      (killingBasisMatrix 1 basis)ᵀ * S.killingGram (S.horizonEmb q) * killingBasisMatrix 1 basis
  generator_eq :
    killingBasisMatrix 1 basis *ᵥ e.generator = ![1, S.Ω₁, S.Ω₂]
  /-- Global `C^∞` Weyl diffeomorphism on the regular orbit space `c1.B_reg ≃ₘ^∞ ℍ₊`. -/
  weylOnB : c1.B_reg → Plane
  weylOnB_eq : ∀ p ∈ regularExterior S, orbitMap p = weylOnB (c1.proj p)
  weylInv : Plane → c1.B_reg
  weylOnB_left_inv : ∀ b : c1.B_reg, weylInv (weylOnB b) = b
  weylOnB_right_inv : ∀ q : Plane, 0 < q.1 → weylOnB (weylInv q) = q
  weylInv_smooth : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ weylInv {q : Plane | 0 < q.1}
  A : Plane → ℝ
  A_smooth : ContDiffOn ℝ ∞ A {q : Plane | 0 < q.1}
  A_pos : ∀ q : Plane, 0 < q.1 → 0 < A q
  /-- Local conformal pullback and chart-consistent Hodge-star relation on every connected
  circular chart of `c1.B_reg`. -/
  hodge_on_chart : ∀ (c : LocalCircularChart S c1.B_reg c1.proj),
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ z ∈ c.chart.target,
      let y : Plane → ℝ := fun u => (weylOnB (c.chart.symm u)).1
      let x : Plane → ℝ := fun u => (weylOnB (c.chart.symm u)).2
      y z = WeylMap.doubledArea (fun u => S.killingGram (c.sec u)) z ∧
      (∀ a : Fin 2, WeylMap.partialP a x z = σ * WeylMap.hodgeStar c.q y z a) ∧
      (WeylMap.weylJacobian y x z)ᵀ * (A (y z, x z) • (1 : WeylMap.BaseMat)) *
        WeylMap.weylJacobian y x z = c.q z
  /-- Full `w.Chart e.endpoints` (interior and open boundary rods) and 5D vacuum pullback. -/
  chart : w.Chart e.endpoints
  pullback : ∃ (U : Set Plane) (q : Plane → WeylMap.BaseMat) (G : Plane → Mat)
      (F : Plane → Plane) (A_pb : Plane → ℝ),
      IsOpen U ∧
      ContDiffOn ℝ ∞ F U ∧
      MapsTo F U {p : Plane | 0 < p.1} ∧
      {p : Plane | 0 < p.1} ⊆ F '' U ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun z => q z a b) U) ∧
      (∀ z ∈ U, WeylMap.IsPosDef2 (q z)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun z => G z i j) U) ∧
      (∀ z ∈ U, (G z).det < 0) ∧
      ContDiffOn ℝ ∞ A_pb {p : Plane | 0 < p.1} ∧
      (∀ p : Plane, 0 < p.1 → 0 < A_pb p) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun p => w.g p i j) {p : Plane | 0 < p.1}) ∧
      (∀ z ∈ U,
        (WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z)ᵀ *
          (A_pb (F z) • (1 : WeylMap.BaseMat)) *
          WeylMap.weylJacobian (fun u => (F u).1) (fun u => (F u).2) z = q z) ∧
      (∀ z ∈ U, w.g (F z) = G z) ∧
      (∀ z ∈ U, ∀ i j : Slot,
        Coordinate.ricci (Coordinate.riemann rate (Coordinate.christoffel rate (WeylMap.blockMetric q G)))
          z i j = 0)
  openRods : ∀ x : ℝ, x ∉ e.endpoints → WeylMap.RodFactorization w.g (e.n x) x
  angularPos : ∀ p : Plane, 0 < p.1 → 0 < w.g p 1 1 ∧ 0 < WeylMap.angularDet (w.g p)
  /-- `U(1)²`-equivariant horizon homeomorphism in the orientation-normalized `basis`. -/
  horizonHomeo : S.H ≃ₜ TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h)
  horizon_equivariant : ∀ (ψ₁ ψ₂ : ℝ) (q : S.H),
    S.horizonEmb (horizonHomeo.symm
      (torusGluedAct (e.left.rod e.h) (e.right.rod e.h) ψ₁ ψ₂ (horizonHomeo q))) =
    S.axialFlow ((basis 0 0 : ℝ) * ψ₁ + (basis 0 1 : ℝ) * ψ₂)
      ((basis 1 0 : ℝ) * ψ₁ + (basis 1 1 : ℝ) * ψ₂) (S.horizonEmb q)
  /-- Combinatorial lattice properties of the ordered rod chains and canonical orientation. -/
  ends_start : ∀ d : End, e.h ∈ (e.chain d).sites
  ends_last : ∀ d : End, (e.chain d).tip ∈ (e.chain d).sites
  ends_bounds : ∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip
  ends_far : ∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard
  ends_primitive : ∀ d : End, ∀ i ∈ (e.chain d).sites,
    let u := (e.chain d).rod i
    Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2)
  ends_basis : ∀ d : End, ∀ i ∈ (e.chain d).sites, ∀ j ∈ (e.chain d).sites,
    adjacent (e.chain d).sites i j → index ((e.chain d).rod i) ((e.chain d).rod j) = 1
  orientation : e.h < e.right.tip → e.h < e.left.tip ∧
    lapse w e.right.tip ≤ lapse w (e.h - e.left.tip)
  /-- Boundary correspondences linking Weyl sites to `axisCorners S` and `S.horizonEmb`. -/
  corners_correspondence : ∀ d : End, ∀ i ∈ (e.chain d).sites.erase e.h,
    ∃ p₀ ∈ axisCorners S, orbitMap p₀ = (0, d.height e.h i)
  /-- Injectivity of `orbitMap` on `(ℝ × U(1)²)`-orbits across all of `S.exterior` (both interior
  and axis boundary `y = 0`), enabling local chart lifting around every corner and open axis rod. -/
  orbitMap_fiber_eq : ∀ p ∈ S.exterior, ∀ p' ∈ S.exterior,
    orbitMap p = orbitMap p' ↔
    ∃ s θ₁ θ₂ : ℝ, S.stationFlow s (S.axialFlow θ₁ θ₂ p) = p'
  /-- Properness at infinity: along `S.endChart`, `rad 0 (orbitMap (S.endChart x)) → ∞` as
  `spatialRadius x → ∞`, keeping preimages of Weyl-bounded sets inside a compact region of `S.slice`. -/
  orbitMap_proper_end : ∀ R_W : ℝ, ∃ R_e : ℝ, S.R_end ≤ R_e ∧
    ∀ x : Coord5, R_e < spatialRadius x → R_W < rad 0 (orbitMap (S.endChart x))
  horizon_limit : ∀ q : S.H, ∃ x_H ∈ Set.Icc 0 e.h,
    Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, x_H))
  /-- Horizon pole correspondence matching `c1.horizonMeridian.s = 0, L_H` to the Weyl horizon
  endpoints `(0, 0)` and `(0, e.h)` (swapped when `basis = Bridges.angularSwapMat`). -/
  horizon_limit_poles :
    (basis = 1 ∧
      (∀ q : S.H, c1.horizonMeridian.s q = 0 →
        Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, 0))) ∧
      (∀ q : S.H, c1.horizonMeridian.s q = c1.horizonMeridian.L_H →
        Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, e.h)))) ∨
    (basis = Bridges.angularSwapMat ∧
      (∀ q : S.H, c1.horizonMeridian.s q = 0 →
        Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, e.h))) ∧
      (∀ q : S.H, c1.horizonMeridian.s q = c1.horizonMeridian.L_H →
        Tendsto orbitMap (nhdsWithin (S.horizonEmb q) S.exterior) (nhds (0, 0))))
  /-- Signed axis-germ correspondence along `S.sliceCollar` at the two horizon poles
  `s = 0` (`hm.γ 0`) and `s = L_H` (`hm.γ L_H`), identifying which open Weyl axis ray
  (`End.left.germ 0 = 𝓝[<] 0` vs `End.right.germ e.h = 𝓝[>] e.h`) each pole ray approaches as
  `ρ → 0⁺`, uniquely fixing the signed axis orientation even when `e.h = 0`. -/
  horizon_pole_sides :
    (basis = 1 ∧
      Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
        (𝓝[>] 0) (End.left.germ 0) ∧
      Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
        (𝓝[>] 0) (End.right.germ e.h)) ∨
    (basis = Bridges.angularSwapMat ∧
      Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ 0))).2)
        (𝓝[>] 0) (End.right.germ e.h) ∧
      Tendsto (fun ρ => (orbitMap (S.sliceCollar.map (ρ, c1.horizonMeridian.γ c1.horizonMeridian.L_H))).2)
        (𝓝[>] 0) (End.left.germ 0))

/-! ## Seam C3: Asymptotics at Infinity, Smooth Corners, Local Lapse & Nondegenerate Horizon -/

/-- **Seam C3 (`InfinityAndCornersData S c1 c2`)**:
Discharges differentiated asymptotic flatness (`w.Asymptotic`, `lapseFar`) via
`Asymptotics/AsymptoticClosure`, axis-axis corner regularity and smooth opening-angle period
ratios (`fixed`, `outer`, `first`, `next`) via `CornerSlope.GeodesicCornerData`, local lapse
boundedness (`lapseBounded`), unconditional away-from-horizon current bounds
(`away_currentBound`, shared into Seam C4), and the nondegenerate horizon package (`0 < S.κ`). -/
structure InfinityAndCornersData (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1) : Prop where
  flat : c2.w.Asymptotic
  fixed : ∀ d : End, ∀ i ∈ (c2.e.chain d).sites.erase c2.e.h,
    Corner c2.w (d.height c2.e.h i) (lapse c2.w (d.height c2.e.h i))
  outer : ∀ d : End, c2.e.h < (c2.e.chain d).tip →
    period c2.w c2.e d (d.height c2.e.h (c2.e.chain d).tip) 1 (c2.e.angles d).first
  first : c2.e.h < c2.e.left.tip →
    period c2.w c2.e .right (c2.e.h - c2.e.left.tip) (c2.e.angles .left).first 1
  next : ∀ t ∈ c2.e.left.sites, c2.e.h < t → adjacent c2.e.left.sites t c2.e.left.tip →
    period c2.w c2.e .left (c2.e.h - t) (c2.e.angles .left).first (c2.e.angles .left).next
  lapseBounded : ∀ R : ℝ, 0 < R → ∃ B : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
    p.1 ≤ R → c2.w.lapseSq (Weyl.meridian c2.e.h p) ≤ B
  lapseFar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
    R ≤ p.1 → c2.w.lapseSq (Weyl.meridian c2.e.h p) ≤ 1 + ε
  away_currentBound : ∀ r_ext : ℝ, 0 < r_ext → ∀ C : ℝ, ∃ M : ℝ,
    ∀ p : Plane, 0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C →
      (∀ x_H ∈ Set.Icc 0 c2.e.h, r_ext < rad x_H p) →
      ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M
  nondeg_segment : 0 < S.κ → ∀ d : End,
    ContinuousAt (fun z => c2.w.g (0, z)) (d.height c2.e.h c2.e.h)
  nondeg_midCont : 0 < S.κ → ContinuousAt c2.w.g (0, c2.e.h / 2)
  nondeg_midAngPos : 0 < S.κ → 0 < WeylMap.angularDet (c2.w.g (0, c2.e.h / 2))
  nondeg_currentBound : 0 < S.κ → ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane,
    0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C → ‖c2.w.U p‖ ≤ M ∧ ‖c2.w.V p‖ ≤ M

/-! ## Seam C4: Degenerate Horizon (`κ = 0`) Gaussian-Null Collar & Polar Bounds -/

/-- **Seam C4 (`DegenerateHorizonData S c1 c2 c3`)**:
In the degenerate surface-gravity regime (`S.κ = 0`, hence `c2.e.h = 0` via `c2.degenerate_iff`),
consumes `c1.degCollar`, `c2.horizon_pole_sides`, and `c3.away_currentBound` to build
`CollarHarmonicData` and `CollarPoleRegularity` feeding
`CollarInversion.end_to_end_B2_polarBounds_and_puncture`, together with near-puncture lapse
control (`lapseSq ≤ 1/2`), discharging `HorizonPackage.degenerate`. -/
structure DegenerateHorizonData (S : SmoothVacuumBlackHoleExterior)
    (c1 : OrbitManifoldData S) (c2 : GlobalWeylMapData S c1)
    (c3 : InfinityAndCornersData S c1 c2) : Prop where
  puncture : ∀ d : End, ∃ G, Tendsto (fun z => c2.w.g (0, z)) (d.germ 0) (𝓝 G)
  polar : ∃ K, c2.w.PolarBounds c2.e.generator K
  horizonLapse : ∃ R : ℝ, 0 < R ∧ ∀ p : Plane, 0 < p.1 → p.2 ∈ Ioo (-1 : ℝ) 1 →
    p.1 < R → c2.w.lapseSq (Weyl.meridian 0 p) ≤ 1 / 2

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction
