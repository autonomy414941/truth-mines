/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# Result Statement: Determinant-Free Weak-Coupling Closure and All-Even-Torus Holonomy-Uniform Polymer Decay for the Four-Dimensional `SU(2)` One-Path Pinned Block-Spin Renormalization Step

Formalizes the weak-coupling conditional block-spin fiber Gibbs closure theorems for the
four-dimensional `SU(2)` (`SUN 2`) deterministic one-path / `√2 × √2` pair renormalization step
with normalized five-link von Mises–Fisher transverse pinning (`η = 8`) on periodic four-tori
`(ℤ / L₀ ℤ) × (ℤ / L₁ ℤ) × (ℤ / L₂ ℤ) × (ℤ / L₃ ℤ)`:

1. **Large-Torus Determinant-Free Conditional Block-Spin Closure at Explicit Threshold `b ≥ 376`
   (`Claim.largeTorusDeterminantFreePinnedBlockSpinClosureSU2`)**:
   For every even periodic 4-torus `L` with `∀ μ, 10000 ≤ L μ ∧ Even (L μ)`, anisotropic pair-step
   weights `(c_in, c_tr) ∈ {(1, 1), (2, 1/2)}`, inverse coupling `b ≥ 376`, and small-curvature
   coarse configuration `V` (`∀ p', coarsePlaquetteDefect V p' ≤ 10 ^ (-200 : ℤ)`):
   - *(Simultaneous Determinant-Free Three-Species Polymer Tail & Kotecký–Preiss Convergence)*:
     Relative to the geodesic/chord product cap `𝒟_{0.142}(V)` of radius `r₀ = 142 / 1000` around
     a local coarse reference center `U_bar`, every bad hidden-link subset `X = X_G ⊔ X_B ⊔ X_A`
     satisfies
     `Z_fiber(A_X; V) / Z_fiber(𝒟_{0.142}(V); V) ≤ ε_G(b)^|X_G| * ε_B(b)^|X_B| * ε_A(b)^|X_A|`,
     with explicit closed-form activities satisfying `31 * e * max(ε_G, ε_B, ε_A) < 1` for all
     `b ≥ 376` (`0.994642 < 1` at `b = 376`).
   - *(Exponential Conditional Fiber Covariance Decay)*:
     Connected covariances under the capped conditional fiber probability measure `ν_{𝒟,V}` decay
     exponentially in lattice link-support distance with rate `0.017` and prefactor `(0.003 b)⁻¹`.

2. **All-Even-Torus (`L μ ≥ 2`) Holonomy-Uniform Conditional Block-Spin Closure at `b ≥ 4300`
   (`Claim.allEvenTorusHolonomyUniformPinnedBlockSpinClosureSU2`)**:
   - *(Nontrivial Flat Commuting Holonomy Moduli Witness)*: On every even periodic 4-torus
     `∀ μ, 2 ≤ L μ ∧ Even (L μ)`, every pairwise-commuting tuple `Q : Fin 4 → SUN 2` induces a
     valid coarse configuration with identically zero coarse plaquette curvature (`δ_V = 0`),
     including nontrivial torus holonomies where global `SU(2)` conjugation breaks to `U(1)` and
     single-link axial expectations need not vanish on short periods `2 ≤ L μ < 10000`.
   - *(Uniform All-Even-`L` Polymer Tail & Covariance Decay)*: Uniformly across **all** even
     periodic 4-tori `∀ μ, 2 ≤ L μ ∧ Even (L μ)` (down to `L μ = 2`), both pair-step weight tuples
     `(c_in, c_tr) ∈ {(1, 1), (2, 1/2)}`, all `b ≥ 4300`, and **all** coarse configurations `V`
     with `coarsePlaquetteDefect V p' ≤ 10 ^ (-200 : ℤ)` (including every nontrivial commuting flat
     holonomy), the three-species tail bound holds at cap radius `r₀ = 110 / 1000` with
     `62 * e * max(ε_G, ε_B, ε_A) < 82 / 100 < 1` together with uniform exponential capped
     covariance decay at log-concavity floor `(3 / 4) * b`.

## Scope Disclosure and Literature Context
- These claims establish **explicit-constant, determinant-free conditional one-step block-spin
  fiber Gibbs stability and exponential covariance decay** on the small-coarse-curvature domain
  `max_{□'} s(V_{□'}) ≤ δ_V` (the explicit-threshold, determinant-free counterpart of the small-field
  conditional effective-action step in **T. Balaban**, *Commun. Math. Phys.* **95**, 17–79 (1984)
  and **109**, 249–301 (1987)). They do **not** by themselves assert unconditioned infinite-volume
  mass gap or multi-step large-field closure down to `O(1)` strong coupling.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.YangMills4DDeterminantFreeBlockSpinRG

open _root_.MeasureTheory Set Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

/-! ## Section 1: Even Periodic 4-Torus Parity, `√2 × √2` Coarse Shifts, and Coarse Curvature -/

/-- Backward unit lattice shift `x - e_μ` on `Site4D L`. -/
def shiftSiteBack {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : Site4D L :=
  fun ν => if ν = μ then x ν - 1 else x ν

/-- Even periodic 4-torus predicate (`∀ μ, 2 ≤ L μ ∧ Even (L μ)`). -/
def IsEvenPeriodicTorus4D (L : Fin 4 → ℕ) : Prop :=
  ∀ μ : Fin 4, 2 ≤ L μ ∧ Even (L μ)

/-- Large even periodic 4-torus predicate (`∀ μ, 10000 ≤ L μ ∧ Even (L μ)`). -/
def IsLargeEvenPeriodicTorus4D (L : Fin 4 → ℕ) : Prop :=
  ∀ μ : Fin 4, 10000 ≤ L μ ∧ Even (L μ)

/-- Planar `(0, 1)` checkerboard parity indicator on `Site4D L`. -/
def isEvenPlanarSite {L : Fin 4 → ℕ} (x : Site4D L) : Bool :=
  ((x 0).val + (x 1).val) % 2 == 0

/-- Retained even-parity sites `{x ∈ Site4D L | (x₀ + x₁) mod 2 = 0}` (`|Λ| / 2` sites). -/
abbrev EvenPlanarSite4D (L : Fin 4 → ℕ) :=
  { x : Site4D L // isEvenPlanarSite x = true }

/-- Decimated odd-parity sites `{y ∈ Site4D L | (y₀ + y₁) mod 2 = 1}` (`|Λ| / 2` sites). -/
abbrev OddPlanarSite4D (L : Fin 4 → ℕ) :=
  { y : Site4D L // isEvenPlanarSite y = false }

/-- The four coarse basis shifts on `Site4D L` for a `(0, 1)`-plane `√2 × √2` pair step:
`d₀ = +e₀ + e₁`, `d₁ = -e₀ + e₁`, `d₂ = +e₂`, `d₃ = +e₃` (each preserving `isEvenPlanarSite`). -/
def coarseShiftSite {L : Fin 4 → ℕ} (x : Site4D L) (α : Fin 4) : Site4D L :=
  match α.val with
  | 0 => shiftSite (shiftSite x 0) 1
  | 1 => shiftSite (shiftSiteBack x 0) 1
  | 2 => shiftSite x 2
  | _ => shiftSite x 3

/-- Coarse `SU(2)` link field indexed on `Site4D L × Fin 4` (supported on `EvenPlanarSite4D L`). -/
abbrev CoarseConfig4D (L : Fin 4 → ℕ) := Site4D L → Fin 4 → SUN 2

/-- Support convention restricting a coarse configuration to the retained sublattice
`EvenPlanarSite4D L` (`V z α = 1` outside even planar sites). -/
def IsEvenSublatticeCoarseConfig (L : Fin 4 → ℕ) (V : CoarseConfig4D L) : Prop :=
  ∀ (z : Site4D L) (α : Fin 4), isEvenPlanarSite z = false → V z α = 1

/-- Coarse elementary plaquettes `(x, α, β)` anchored at `x : EvenPlanarSite4D L` with `α < β`. -/
abbrev CoarsePlaquette4D (L : Fin 4 → ℕ) :=
  { p : EvenPlanarSite4D L × Fin 4 × Fin 4 // p.2.1 < p.2.2 }

/-- Oriented coarse plaquette holonomy
`V_{x, αβ} = V(x, α) * V(x + d_α, β) * V(x + d_β, α)⁻¹ * V(x, β)⁻¹ ∈ SUN 2`. -/
def coarsePlaquetteHolonomy {L : Fin 4 → ℕ}
    (V : CoarseConfig4D L) (p : CoarsePlaquette4D L) : SUN 2 :=
  let x := p.1.1.1
  let α := p.1.2.1
  let β := p.1.2.2
  V x α * V (coarseShiftSite x α) β * (V (coarseShiftSite x β) α)⁻¹ * (V x β)⁻¹

/-- Normalized `SU(2)` half-trace chord defect `s(W) = 1 - (1 / 2) Re Tr(W) ∈ [0, 2]`. -/
def su2ChordDefect (W : SUN 2) : ℝ :=
  1 - W.1.trace.re / 2

/-- Coarse plaquette chord defect `s(V_{□'}) = 1 - (1 / 2) Re Tr(V_{□'})`. -/
def coarsePlaquetteDefect {L : Fin 4 → ℕ}
    (V : CoarseConfig4D L) (p : CoarsePlaquette4D L) : ℝ :=
  su2ChordDefect (coarsePlaquetteHolonomy V p)

/-- Constant commuting flat-holonomy coarse configuration induced by pairwise-commuting
`Q : Fin 4 → SUN 2` on `EvenPlanarSite4D L`. -/
def flatHolonomyCoarseConfig (L : Fin 4 → ℕ) (Q : Fin 4 → SUN 2) : CoarseConfig4D L :=
  fun z α => if isEvenPlanarSite z then Q α else 1

/-- Coarse gauge equivalence on `EvenPlanarSite4D L`: `V` is coarse pure-gauge if there exists
`g : Site4D L → SUN 2` such that `V(x, α) = g(x) * g(x + d_α)⁻¹` on all retained sites. -/
def IsCoarsePureGauge {L : Fin 4 → ℕ} (V : CoarseConfig4D L) : Prop :=
  ∃ g : Site4D L → SUN 2,
    ∀ (x : EvenPlanarSite4D L) (α : Fin 4),
      V x.1 α = g x.1 * (g (coarseShiftSite x.1 α))⁻¹

/-! ## Section 2: Three-Species Hidden Fiber `(G, B, A)`, Exact Fine Reconstruction, and
    Normalized `η = 8` Five-Link Pinned Boltzmann Density -/

/-- Disjoint three-species index type of the `(5 / 2) |Λ|` hidden `SU(2)` fiber variables:
- `inPlaneG x`: even-start planar `1`-link `U(x, 1)` (`1` per even site),
- `oddTransverseB y j`: odd-site transverse link `U(y, j + 2)` (`2` per odd site),
- `evenTransverseA x j`: even-site transverse link `U(x, j + 2)` (`2` per even site). -/
inductive HiddenLink4D (L : Fin 4 → ℕ) where
  | inPlaneG : EvenPlanarSite4D L → HiddenLink4D L
  | oddTransverseB : OddPlanarSite4D L → Fin 2 → HiddenLink4D L
  | evenTransverseA : EvenPlanarSite4D L → Fin 2 → HiddenLink4D L
  deriving DecidableEq

instance instFintypeHiddenLink4D (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype (HiddenLink4D L) :=
  Fintype.ofEquiv
    (EvenPlanarSite4D L ⊕ (OddPlanarSite4D L × Fin 2) ⊕ (EvenPlanarSite4D L × Fin 2))
    { toFun := fun s =>
        match s with
        | Sum.inl x => HiddenLink4D.inPlaneG x
        | Sum.inr (Sum.inl (y, j)) => HiddenLink4D.oddTransverseB y j
        | Sum.inr (Sum.inr (x, j)) => HiddenLink4D.evenTransverseA x j
      invFun := fun h =>
        match h with
        | HiddenLink4D.inPlaneG x => Sum.inl x
        | HiddenLink4D.oddTransverseB y j => Sum.inr (Sum.inl (y, j))
        | HiddenLink4D.evenTransverseA x j => Sum.inr (Sum.inr (x, j))
      left_inv := fun s => by rcases s with x | ⟨y, j⟩ | ⟨x, j⟩ <;> rfl
      right_inv := fun h => by cases h <;> rfl }

/-- Hidden fiber configuration assigning an `SU(2)` matrix to each `(G, B, A)` hidden link. -/
abbrev HiddenFiberConfig (L : Fin 4 → ℕ) := HiddenLink4D L → SUN 2

/-- Product Haar probability measure on the hidden fiber `(SUN 2)^(HiddenLink4D L)`. -/
def hiddenFiberHaar (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Measure (HiddenFiberConfig L) :=
  Measure.pi (fun _ : HiddenLink4D L => sunHaar 2)

/-- Underlying fine lattice base site of a hidden fiber link `e : HiddenLink4D L`. -/
def hiddenLinkSite {L : Fin 4 → ℕ} (e : HiddenLink4D L) : Site4D L :=
  match e with
  | HiddenLink4D.inPlaneG x => x.1
  | HiddenLink4D.oddTransverseB y _ => y.1
  | HiddenLink4D.evenTransverseA x _ => x.1

/-- Transverse direction index `2` or `3` in `Fin 4` corresponding to `j : Fin 2`. -/
def transverseDir (j : Fin 2) : Fin 4 :=
  if j.val = 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩

/-- Underlying directed fine lattice edge `(z, μ) : Site4D L × Fin 4` of a hidden fiber link. -/
def hiddenLinkToFineEdge {L : Fin 4 → ℕ} (e : HiddenLink4D L) : Site4D L × Fin 4 :=
  match e with
  | HiddenLink4D.inPlaneG x => (x.1, ⟨1, by decide⟩)
  | HiddenLink4D.oddTransverseB y j => (y.1, transverseDir j)
  | HiddenLink4D.evenTransverseA x j => (x.1, transverseDir j)

/-- The four fine edges bounding a fine plaquette `p : Plaquette4D L`. -/
def plaquetteFineEdges {L : Fin 4 → ℕ} (p : Plaquette4D L) : Finset (Site4D L × Fin 4) :=
  let z := p.1.1
  let μ := p.1.2.1
  let ν := p.1.2.2
  {(z, μ), (shiftSite z μ, ν), (shiftSite z ν, μ), (z, ν)}

/-- The fine edges entering the five-link transverse pin `M_j(U, x)` at site `x` and `j : Fin 2`
(accounting automatically for periodic wrap identifications such as `x + e₀ = x - e₀` at `L₀ = 2`). -/
def pinFineEdges {L : Fin 4 → ℕ} (x : Site4D L) (j : Fin 2) : Finset (Site4D L × Fin 4) :=
  let μj := transverseDir j
  let d0 : Fin 4 := ⟨0, by decide⟩
  let d1 : Fin 4 := ⟨1, by decide⟩
  let xm0 := shiftSiteBack x d0
  let xm1 := shiftSiteBack x d1
  {(x, μj),
   (x, d0), (shiftSite x d0, μj), (shiftSite x μj, d0),
   (xm0, d0), (xm0, μj), (shiftSite xm0 μj, d0),
   (x, d1), (shiftSite x d1, μj), (shiftSite x μj, d1),
   (xm1, d1), (xm1, μj), (shiftSite xm1 μj, d1)}

/-- Exact hidden-fiber interaction conflict graph: two distinct hidden links `e₁ ≠ e₂` are
conflict-adjacent iff their fine edges co-occur in a fine plaquette or a five-link transverse pin. -/
def AreConflictAdjacentHiddenLinks {L : Fin 4 → ℕ}
    (e₁ e₂ : HiddenLink4D L) : Prop :=
  e₁ ≠ e₂ ∧
    ((∃ p : Plaquette4D L,
        hiddenLinkToFineEdge e₁ ∈ plaquetteFineEdges p ∧
          hiddenLinkToFineEdge e₂ ∈ plaquetteFineEdges p) ∨
      (∃ (x : EvenPlanarSite4D L) (j : Fin 2),
        hiddenLinkToFineEdge e₁ ∈ pinFineEdges x.1 j ∧
          hiddenLinkToFineEdge e₂ ∈ pinFineEdges x.1 j))

/-- Exact fine `SU(2)` lattice configuration `U : GaugeConfig 2 L` reconstructed from coarse `V`
and hidden fiber `ξ` on the odd-start axial gauge slice `U(y, 1) = 1`:
- `U(x, 0) = V(x, 0)` on even `x`, and `U(y, 0) = V(y + e₀, 1)⁻¹` on odd `y`
  (satisfying `V(x, 0) = U(x, 0) U(x + e₀, 1)` and `V(x, 1) = U(x - e₀, 0)⁻¹ U(x - e₀, 1)`),
- `U(x, 1) = ξ(inPlaneG x)` on even `x`, and `U(y, 1) = 1` on odd `y`,
- `U(z, j + 2) = ξ(evenTransverseA z j)` on even `z`, and `ξ(oddTransverseB z j)` on odd `z`. -/
def reconstructFineConfig {L : Fin 4 → ℕ}
    (V : CoarseConfig4D L) (ξ : HiddenFiberConfig L) : GaugeConfig 2 L :=
  fun ⟨z, μ⟩ =>
    if h0 : μ = ⟨0, by decide⟩ then
      if he : isEvenPlanarSite z = true then V z ⟨0, by decide⟩
      else (V (shiftSite z ⟨0, by decide⟩) ⟨1, by decide⟩)⁻¹
    else if h1 : μ = ⟨1, by decide⟩ then
      if he : isEvenPlanarSite z = true then ξ (HiddenLink4D.inPlaneG ⟨z, he⟩)
      else 1
    else
      let j : Fin 2 := if μ = ⟨2, by decide⟩ then ⟨0, by decide⟩ else ⟨1, by decide⟩
      if he : isEvenPlanarSite z = true then ξ (HiddenLink4D.evenTransverseA ⟨z, he⟩ j)
      else
        have ho : isEvenPlanarSite z = false := Bool.eq_false_iff.mpr he
        ξ (HiddenLink4D.oddTransverseB ⟨z, ho⟩ j)

/-- Anisotropic plaquette weight `(c_in, 1, c_tr)` for plane `(0, 1)`, mixed planes, and `(2, 3)`. -/
def pairStepPlaquetteWeight {L : Fin 4 → ℕ} (c_in c_tr : ℝ) (p : Plaquette4D L) : ℝ :=
  if p.1.2.1 = ⟨0, by decide⟩ ∧ p.1.2.2 = ⟨1, by decide⟩ then c_in
  else if p.1.2.1 = ⟨2, by decide⟩ ∧ p.1.2.2 = ⟨3, by decide⟩ then c_tr
  else 1

/-- Anisotropic 4D `SU(2)` Wilson action `b ∑_p w(p) (1 - (1/2) Re Tr(U_p))`. -/
def anisotropicWilsonAction {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b c_in c_tr : ℝ) (U : GaugeConfig 2 L) : ℝ :=
  b * ∑ p : Plaquette4D L,
    pairStepPlaquetteWeight c_in c_tr p * su2ChordDefect (plaquetteHolonomy U p)

/-- The four planar-transported transverse staples `H₁, H₂, H₃, H₄ ∈ SUN 2` around `(x, j+2)` in
the `(0, 1)` blocking plane (`±e₀`, `±e₁`), together with central link `A = U(x, j+2)`, forming
the normalized mean `2 × 2` complex matrix `M_j(U, x) = (4 A + H₁ + H₂ + H₃ + H₄) / 8` of Eq. (2.1). -/
def fiveLinkTransverseMeanMatrix {L : Fin 4 → ℕ}
    (U : GaugeConfig 2 L) (x : Site4D L) (j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let μj := transverseDir j
  let d0 : Fin 4 := ⟨0, by decide⟩
  let d1 : Fin 4 := ⟨1, by decide⟩
  let A : SUN 2 := U (x, μj)
  let H1 : SUN 2 := U (x, d0) * U (shiftSite x d0, μj) * (U (shiftSite x μj, d0))⁻¹
  let xm0 := shiftSiteBack x d0
  let H2 : SUN 2 := (U (xm0, d0))⁻¹ * U (xm0, μj) * U (shiftSite xm0 μj, d0)
  let H3 : SUN 2 := U (x, d1) * U (shiftSite x d1, μj) * (U (shiftSite x μj, d1))⁻¹
  let xm1 := shiftSiteBack x d1
  let H4 : SUN 2 := (U (xm1, d1))⁻¹ * U (xm1, μj) * U (shiftSite xm1 μj, d1)
  ((1 / 8 : ℂ) • ((4 : ℂ) • A.1 + H1.1 + H2.1 + H3.1 + H4.1))

/-- Normalized `η = 8` von Mises–Fisher transverse pin probability density
`p_pin(V_j(x) | U) = exp(8 b · ½ Re Tr(V_j(x)† M_j)) / ∫_{SUN 2} exp(8 b · ½ Re Tr(W† M_j)) dW`,
which integrates to `1` over `V_j(x) ∼ sunHaar 2` for every fine configuration `U`. -/
def normalizedTransversePinDensity (b : ℝ) (V_link : SUN 2)
    (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  let num := Real.exp (8 * b * ((V_link.1.conjTranspose * M).trace.re / 2))
  let den := ∫ W : SUN 2,
    Real.exp (8 * b * ((W.1.conjTranspose * M).trace.re / 2)) ∂(sunHaar 2)
  num / den

/-- Full conditional fiber Boltzmann weight `ρ_fiber(ξ; V)` combining `exp(-S_W(U))` and the
product over all retained sites `x : EvenPlanarSite4D L` and `j : Fin 2` of the normalized
`η = 8` transverse pin densities. -/
def pinnedFiberBoltzmannWeight {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b c_in c_tr : ℝ) (V : CoarseConfig4D L) (ξ : HiddenFiberConfig L) : ℝ :=
  let U := reconstructFineConfig V ξ
  Real.exp (-anisotropicWilsonAction b c_in c_tr U) *
    ∏ x : EvenPlanarSite4D L, ∏ j : Fin 2,
      normalizedTransversePinDensity b (V x.1 (transverseDir j))
        (fiveLinkTransverseMeanMatrix U x.1 j)

/-- Conditional fiber partition integral `Z_fiber(E; V) = ∫_{ξ ∈ E} ρ_fiber(ξ; V) dμ_Haar(ξ)` over
any measurable subset `E ⊆ HiddenFiberConfig L`. -/
def pinnedFiberSubsetPartition {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b c_in c_tr : ℝ) (V : CoarseConfig4D L) (E : Set (HiddenFiberConfig L)) : ℝ :=
  ∫ ξ in E, pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)

/-! ## Section 3: Geodesic Cap Domains, Multi-Species Polymer Events, and closed-form Activities -/

/-- Geodesic angle constraint `|φ_e| ≤ r₀` on `SU(2)` relative to a reference center `U_bar(e)`:
for `0 < r₀ < π`, `|φ_e| ≤ r₀` is equivalent to `1 - ½ Re Tr(U_bar(e)⁻¹ ξ(e)) ≤ 1 - cos r₀`. -/
def hiddenFiberCapDomain {L : Fin 4 → ℕ}
    (U_bar : HiddenFiberConfig L) (r₀ : ℝ) : Set (HiddenFiberConfig L) :=
  { ξ : HiddenFiberConfig L |
    ∀ e : HiddenLink4D L, su2ChordDefect ((U_bar e)⁻¹ * ξ e) ≤ 1 - Real.cos r₀ }

/-- Exact specified exit-pattern event `E_X(U_bar, r₀)`: every hidden link in `X_G`, `X_B`, and
`X_A` lies strictly outside geodesic angle `r₀` from `U_bar`, while every unmarked hidden link
outside `(X_G, X_B, X_A)` remains inside the cap `≤ 1 - cos r₀` (so `E_∅ = hiddenFiberCapDomain`
and `⨆_X E_X = Set.univ`). -/
def exactHiddenFiberExitPattern {L : Fin 4 → ℕ}
    (U_bar : HiddenFiberConfig L) (r₀ : ℝ)
    (X_G : Finset (EvenPlanarSite4D L))
    (X_B : Finset (OddPlanarSite4D L × Fin 2))
    (X_A : Finset (EvenPlanarSite4D L × Fin 2)) : Set (HiddenFiberConfig L) :=
  { ξ : HiddenFiberConfig L |
    (∀ x : EvenPlanarSite4D L,
      if x ∈ X_G then
        1 - Real.cos r₀ < su2ChordDefect ((U_bar (HiddenLink4D.inPlaneG x))⁻¹ *
          ξ (HiddenLink4D.inPlaneG x))
      else
        su2ChordDefect ((U_bar (HiddenLink4D.inPlaneG x))⁻¹ *
          ξ (HiddenLink4D.inPlaneG x)) ≤ 1 - Real.cos r₀) ∧
    (∀ yj : OddPlanarSite4D L × Fin 2,
      if yj ∈ X_B then
        1 - Real.cos r₀ < su2ChordDefect ((U_bar (HiddenLink4D.oddTransverseB yj.1 yj.2))⁻¹ *
          ξ (HiddenLink4D.oddTransverseB yj.1 yj.2))
      else
        su2ChordDefect ((U_bar (HiddenLink4D.oddTransverseB yj.1 yj.2))⁻¹ *
          ξ (HiddenLink4D.oddTransverseB yj.1 yj.2)) ≤ 1 - Real.cos r₀) ∧
    (∀ xj : EvenPlanarSite4D L × Fin 2,
      if xj ∈ X_A then
        1 - Real.cos r₀ < su2ChordDefect ((U_bar (HiddenLink4D.evenTransverseA xj.1 xj.2))⁻¹ *
          ξ (HiddenLink4D.evenTransverseA xj.1 xj.2))
      else
        su2ChordDefect ((U_bar (HiddenLink4D.evenTransverseA xj.1 xj.2))⁻¹ *
          ξ (HiddenLink4D.evenTransverseA xj.1 xj.2)) ≤ 1 - Real.cos r₀) }

/-- Simultaneous marginal multi-tile exit event `A_X(U_bar, r₀)`: every hidden link in `X_G`,
`X_B`, and `X_A` lies strictly outside geodesic angle `r₀` from `U_bar` (while links outside `X`
are unrestricted across all of `SU(2)`, normalized against `Z_fiber(Set.univ; V)`). -/
def hiddenFiberExitEvent {L : Fin 4 → ℕ}
    (U_bar : HiddenFiberConfig L) (r₀ : ℝ)
    (X_G : Finset (EvenPlanarSite4D L))
    (X_B : Finset (OddPlanarSite4D L × Fin 2))
    (X_A : Finset (EvenPlanarSite4D L × Fin 2)) : Set (HiddenFiberConfig L) :=
  { ξ : HiddenFiberConfig L |
    (∀ x ∈ X_G, 1 - Real.cos r₀ < su2ChordDefect ((U_bar (HiddenLink4D.inPlaneG x))⁻¹ *
      ξ (HiddenLink4D.inPlaneG x))) ∧
    (∀ yj ∈ X_B, 1 - Real.cos r₀ < su2ChordDefect ((U_bar (HiddenLink4D.oddTransverseB yj.1 yj.2))⁻¹ *
      ξ (HiddenLink4D.oddTransverseB yj.1 yj.2))) ∧
    (∀ xj ∈ X_A, 1 - Real.cos r₀ < su2ChordDefect ((U_bar (HiddenLink4D.evenTransverseA xj.1 xj.2))⁻¹ *
      ξ (HiddenLink4D.evenTransverseA xj.1 xj.2))) }

/-- Closed-form 3D `SU(2)` Haar radial tail envelope
`Q(t) = (2 / √π) √t (1 + 1 / (2 t)) exp(-t)`. -/
def su2RadialTailQ (t : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * Real.sqrt t * (1 + 1 / (2 * t)) * Real.exp (-t)

/-- Closed-form determinant-free species tail factor
`𝒯_r(b; m, H) = (1000 / 999) (H / m)^(3/2) Q(b m (1 - cos r))`. -/
def speciesTailFactor (b r₀ m H : ℝ) : ℝ :=
  (1000 / 999 : ℝ) * ((H / m) ^ (3 / 2 : ℝ)) * su2RadialTailQ (b * m * (1 - Real.cos r₀))

/-- Explicit Theorem-A (`L ≥ 10000`, `r₀ = 0.142`, `b ≥ 376`) species polymer activities
`(ε_G, ε_B, ε_A)`. -/
def activityG_largeL (b : ℝ) : ℝ := speciesTailFactor b (142 / 1000) (197 / 100) (665 / 100)
def activityB_largeL (b : ℝ) : ℝ := speciesTailFactor b (142 / 1000) (222 / 100) (665 / 100)
def activityA_largeL (b : ℝ) : ℝ :=
  Real.exp (33 / 1000 + (125 / 10000) * b) *
    speciesTailFactor b (142 / 1000) (355 / 100) (825 / 100)

/-- Explicit Theorem-B (`all even L ≥ 2`, `r₀ = 0.110`, `b ≥ 4300`) holonomy-uniform species
polymer activities `(ε_G, ε_B, ε_A)`. -/
def activityG_allEvenL (b : ℝ) : ℝ :=
  Real.exp ((994 / 100000) * b) * speciesTailFactor b (110 / 1000) 2 (665 / 100)
def activityB_allEvenL (b : ℝ) : ℝ :=
  Real.exp ((102 / 10000) * b) * speciesTailFactor b (110 / 1000) 3 (730 / 100)
def activityA_allEvenL (b : ℝ) : ℝ :=
  Real.exp ((38 / 10000) * b) * speciesTailFactor b (110 / 1000) 4 (825 / 100)

/-! ## Section 4: Torus Link-Support Distance, Coordinatewise Lipschitz Seminorms, and
    Capped Conditional Fiber Covariance -/

/-- Periodic 1D Lee distance `min(|a - b|, L - |a - b|)` on `ZMod L`. -/
def zmodLeeDist {n : ℕ} (a b : ZMod n) : ℕ :=
  let diff := if a.val ≤ b.val then b.val - a.val else a.val - b.val
  min diff (n - diff)

/-- Periodic `ℓ¹` lattice site distance on `Site4D L`. -/
def torusSiteDist {L : Fin 4 → ℕ} (x y : Site4D L) : ℕ :=
  ∑ μ : Fin 4, zmodLeeDist (x μ) (y μ)

/-- Set-to-set periodic `ℓ¹` distance between nonempty hidden-link supports `S, T`. -/
def hiddenSupportDist {L : Fin 4 → ℕ}
    (S T : Finset (HiddenLink4D L)) (hS : S.Nonempty) (hT : T.Nonempty) : ℝ :=
  (((S ×ˢ T).image (fun p => torusSiteDist (hiddenLinkSite p.1) (hiddenLinkSite p.2))).min'
    ((hS.product hT).image _) : ℝ)

/-- Observable `f : HiddenFiberConfig L → ℝ` depends only on hidden links in `S` and is
`ℓ²`-Lipschitz with constant `K ≥ 0` in the `SU(2)` chord metric `√(2 s(ξ(e)⁻¹ ξ'(e)))`. -/
def IsSupportedChordLipschitz {L : Fin 4 → ℕ}
    (S : Finset (HiddenLink4D L)) (K : ℝ) (f : HiddenFiberConfig L → ℝ) : Prop :=
  0 ≤ K ∧
    Continuous f ∧
    (∀ ξ ξ' : HiddenFiberConfig L, (∀ e ∈ S, ξ e = ξ' e) → f ξ = f ξ') ∧
    (∀ ξ ξ' : HiddenFiberConfig L,
      |f ξ - f ξ'| ≤ K * Real.sqrt (∑ e ∈ S, 2 * su2ChordDefect ((ξ e)⁻¹ * ξ' e)))

/-- Connected covariance `Cov_{𝒟}(f, g)` under the normalized capped conditional fiber probability
measure `ρ_fiber(ξ; V) 1_{𝒟(U_bar, r₀)}(ξ) dμ_Haar(ξ) / Z_fiber(𝒟(U_bar, r₀); V)`. -/
def cappedFiberCovariance {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b c_in c_tr : ℝ) (V : CoarseConfig4D L) (U_bar : HiddenFiberConfig L) (r₀ : ℝ)
    (f g : HiddenFiberConfig L → ℝ) : ℝ :=
  let D := hiddenFiberCapDomain U_bar r₀
  let Z_D := pinnedFiberSubsetPartition b c_in c_tr V D
  let Ef := (∫ ξ in D, f ξ * pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)) / Z_D
  let Eg := (∫ ξ in D, g ξ * pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)) / Z_D
  let Efg :=
    (∫ ξ in D, (f ξ * g ξ) * pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)) / Z_D
  Efg - Ef * Eg

/-- Connected covariance `Cov_{P_{b,V}}(f, g)` under the **full uncapped** conditional hidden-fiber
Gibbs probability measure `ρ_fiber(ξ; V) dμ_Haar(ξ) / Z_fiber(Set.univ; V)`. -/
def uncappedFiberCovariance {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b c_in c_tr : ℝ) (V : CoarseConfig4D L)
    (f g : HiddenFiberConfig L → ℝ) : ℝ :=
  let Z := pinnedFiberSubsetPartition b c_in c_tr V Set.univ
  let Ef := (∫ ξ, f ξ * pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)) / Z
  let Eg := (∫ ξ, g ξ * pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)) / Z
  let Efg :=
    (∫ ξ, (f ξ * g ξ) * pinnedFiberBoltzmannWeight b c_in c_tr V ξ ∂(hiddenFiberHaar L)) / Z
  Efg - Ef * Eg

/-- Admissible anisotropic pair-step weight pair `(c_in, c_tr) ∈ {(1, 1), (2, 1/2)}`. -/
def IsPairStepWeightPair (c_in c_tr : ℝ) : Prop :=
  (c_in = 1 ∧ c_tr = 1) ∨ (c_in = 2 ∧ c_tr = 1 / 2)

/-! ## Section 5: Formal Claim Specifications (`Theorem A` and `Theorem B`) -/

/-- **Claim 1 (`Theorem A` — Large-Torus Determinant-Free 4D `SU(2)` Block-Spin Conditional Fiber
Closure & Uncapped Covariance Decay at `b ≥ 376`, `r₀ = 0.142`, `L μ ≥ 10000`)**:
For every large even periodic 4-torus `L` (`∀ μ, 10000 ≤ L μ ∧ Even (L μ)`), pair-step weight pair
`(c_in, c_tr) ∈ {(1, 1), (2, 1/2)}`, inverse coupling `b ≥ 376`, and small-curvature coarse
configuration `V` (`coarsePlaquetteDefect V p' ≤ 1 / 10 ^ 8` around stationary mode `U_bar`),
every hidden link has conflict-graph degree at most `24 < 31`, there exists a coarse stationary
reference center `U_bar : HiddenFiberConfig L` such that both `Z_fiber(𝒟_{0.142}(U_bar); V) > 0`
and `Z_fiber(Set.univ; V) > 0`, every multi-species bad set `(X_G, X_B, X_A)` obeys both the exact
specified-exit polymer pattern bound relative to `Z_fiber(𝒟)` and the marginal exit probability
bound relative to `Z_fiber(Set.univ)` with `31 * e * max(ε_G(b), ε_B(b), ε_A(b)) ≤ 994643 / 1000000`,
and **both** capped (`Cov_𝒟`) and **uncapped full-fiber (`Cov_{P_{b,V}}`)** connected covariances
decay exponentially in `hiddenSupportDist S T` uniformly in torus volume. -/
def Claim.largeTorusDeterminantFreePinnedBlockSpinClosureSU2 : Prop :=
  ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    IsLargeEvenPeriodicTorus4D L →
    (∀ e₁ : HiddenLink4D L,
      (Finset.univ.filter (fun e₂ => Classical.propDecidable (AreConflictAdjacentHiddenLinks e₁ e₂) |>.decide)).card ≤ 24) ∧
    ∀ (c_in c_tr b : ℝ),
      IsPairStepWeightPair c_in c_tr →
      (376 : ℝ) ≤ b →
      31 * Real.exp 1 *
          max (activityG_largeL b) (max (activityB_largeL b) (activityA_largeL b)) ≤
        (994643 / 1000000 : ℝ) ∧
      ∀ (V : CoarseConfig4D L),
        IsEvenSublatticeCoarseConfig L V →
        (∀ p' : CoarsePlaquette4D L, coarsePlaquetteDefect V p' ≤ (1 / 10 ^ 8 : ℝ)) →
        ∃ U_bar : HiddenFiberConfig L,
          0 < pinnedFiberSubsetPartition b c_in c_tr V
                (hiddenFiberCapDomain U_bar (142 / 1000)) ∧
          0 < pinnedFiberSubsetPartition b c_in c_tr V Set.univ ∧
          (∀ (X_G : Finset (EvenPlanarSite4D L))
             (X_B : Finset (OddPlanarSite4D L × Fin 2))
             (X_A : Finset (EvenPlanarSite4D L × Fin 2)),
            pinnedFiberSubsetPartition b c_in c_tr V
                (exactHiddenFiberExitPattern U_bar (142 / 1000) X_G X_B X_A) /
              pinnedFiberSubsetPartition b c_in c_tr V
                (hiddenFiberCapDomain U_bar (142 / 1000)) ≤
              (activityG_largeL b) ^ X_G.card *
                (activityB_largeL b) ^ X_B.card *
                (activityA_largeL b) ^ X_A.card ∧
            pinnedFiberSubsetPartition b c_in c_tr V
                (hiddenFiberExitEvent U_bar (142 / 1000) X_G X_B X_A) /
              pinnedFiberSubsetPartition b c_in c_tr V Set.univ ≤
              (activityG_largeL b) ^ X_G.card *
                (activityB_largeL b) ^ X_B.card *
                (activityA_largeL b) ^ X_A.card) ∧
          (∀ (S T : Finset (HiddenLink4D L)) (hS : S.Nonempty) (hT : T.Nonempty)
             (Kf Kg : ℝ) (f g : HiddenFiberConfig L → ℝ),
            IsSupportedChordLipschitz S Kf f →
            IsSupportedChordLipschitz T Kg g →
            |cappedFiberCovariance b c_in c_tr V U_bar (142 / 1000) f g| ≤
              (Real.exp (-(17 / 1000 : ℝ) * hiddenSupportDist S T hS hT) /
                ((3 / 1000 : ℝ) * b)) * Kf * Kg ∧
            |uncappedFiberCovariance b c_in c_tr V f g| ≤
              32 * Kf * Kg * (S.card : ℝ) * (T.card : ℝ) *
                Real.exp (-(1 / 1000 : ℝ) * hiddenSupportDist S T hS hT))

/-- **Claim 2 (`Theorem B` — All-Even-Torus `L μ ≥ 2` Holonomy-Uniform 4D `SU(2)` Block-Spin
Conditional Fiber Closure & Uncapped Covariance Decay at `b ≥ 4300`, `r₀ = 0.110`)**:
1. *(Nontrivial Flat Commuting Holonomy Satisfiability & Conflict-Degree Bound on All Even `L μ ≥ 2`)*:
   On every even periodic 4-torus `L` (`∀ μ, 2 ≤ L μ ∧ Even (L μ)`), every hidden link has at most
   `24 < 31` distinct conflict-adjacent neighbors (accounting for `L = 2` wrap identifications), and
   there exist coarse configurations `V = flatHolonomyCoarseConfig L Q` built from pairwise-commuting
   `Q : Fin 4 → SUN 2` that have identically zero coarse plaquette curvature (`∀ p', coarsePlaquetteDefect V p' = 0`)
   and are **not** coarse pure-gauge (`¬ IsCoarsePureGauge V`).
2. *(Uniform All-Even-`L` Multi-Species Polymer Tail & Uncapped Exponential Covariance Decay)*:
   Uniformly across **all** even periodic 4-tori `∀ μ, 2 ≤ L μ ∧ Even (L μ)`, both weight pairs
   `(c_in, c_tr) ∈ {(1, 1), (2, 1/2)}`, all `b ≥ 4300`, and **all** coarse configurations `V` with
   `coarsePlaquetteDefect V p' ≤ 1 / 10000` (`10⁻⁴`, covering the entire commuting flat-holonomy
   moduli space and stationary-mode small-curvature neighborhood), both the exact specified-exit
   polymer pattern bound and the full-measure marginal exit bound hold at cap radius `r₀ = 110 / 1000`
   with Kotecký–Preiss margin `62 * e * max(ε_G, ε_B, ε_A) < 82 / 100 < 1`, together with uniform
   exponential decay for **both** capped (`Cov_𝒟`) and **uncapped full-fiber (`Cov_{P_{b,V}}`)**
   connected covariances. -/
def Claim.allEvenTorusHolonomyUniformPinnedBlockSpinClosureSU2 : Prop :=
  (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    IsEvenPeriodicTorus4D L →
    (∀ e₁ : HiddenLink4D L,
      (Finset.univ.filter (fun e₂ => Classical.propDecidable (AreConflictAdjacentHiddenLinks e₁ e₂) |>.decide)).card ≤ 24) ∧
    ∃ Q : Fin 4 → SUN 2,
      (∀ α β : Fin 4, Q α * Q β = Q β * Q α) ∧
      IsEvenSublatticeCoarseConfig L (flatHolonomyCoarseConfig L Q) ∧
      (∀ p' : CoarsePlaquette4D L,
        coarsePlaquetteDefect (flatHolonomyCoarseConfig L Q) p' = 0) ∧
      ¬ IsCoarsePureGauge (flatHolonomyCoarseConfig L Q)) ∧
  (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)],
    IsEvenPeriodicTorus4D L →
    ∀ (c_in c_tr b : ℝ),
      IsPairStepWeightPair c_in c_tr →
      (4300 : ℝ) ≤ b →
      62 * Real.exp 1 *
          max (activityG_allEvenL b) (max (activityB_allEvenL b) (activityA_allEvenL b)) <
        (82 / 100 : ℝ) ∧
      ∀ (V : CoarseConfig4D L),
        IsEvenSublatticeCoarseConfig L V →
        (∀ p' : CoarsePlaquette4D L, coarsePlaquetteDefect V p' ≤ (1 / 10000 : ℝ)) →
        ∃ U_bar : HiddenFiberConfig L,
          0 < pinnedFiberSubsetPartition b c_in c_tr V
                (hiddenFiberCapDomain U_bar (110 / 1000)) ∧
          0 < pinnedFiberSubsetPartition b c_in c_tr V Set.univ ∧
          (∀ (X_G : Finset (EvenPlanarSite4D L))
             (X_B : Finset (OddPlanarSite4D L × Fin 2))
             (X_A : Finset (EvenPlanarSite4D L × Fin 2)),
            pinnedFiberSubsetPartition b c_in c_tr V
                (exactHiddenFiberExitPattern U_bar (110 / 1000) X_G X_B X_A) /
              pinnedFiberSubsetPartition b c_in c_tr V
                (hiddenFiberCapDomain U_bar (110 / 1000)) ≤
              (activityG_allEvenL b) ^ X_G.card *
                (activityB_allEvenL b) ^ X_B.card *
                (activityA_allEvenL b) ^ X_A.card ∧
            pinnedFiberSubsetPartition b c_in c_tr V
                (hiddenFiberExitEvent U_bar (110 / 1000) X_G X_B X_A) /
              pinnedFiberSubsetPartition b c_in c_tr V Set.univ ≤
              (activityG_allEvenL b) ^ X_G.card *
                (activityB_allEvenL b) ^ X_B.card *
                (activityA_allEvenL b) ^ X_A.card) ∧
          (∀ (S T : Finset (HiddenLink4D L)) (hS : S.Nonempty) (hT : T.Nonempty)
             (Kf Kg : ℝ) (f g : HiddenFiberConfig L → ℝ),
            IsSupportedChordLipschitz S Kf f →
            IsSupportedChordLipschitz T Kg g →
            |cappedFiberCovariance b c_in c_tr V U_bar (110 / 1000) f g| ≤
              (Real.exp (-(17 / 1000 : ℝ) * hiddenSupportDist S T hS hT) /
                ((3 / 4 : ℝ) * b)) * Kf * Kg ∧
            |uncappedFiberCovariance b c_in c_tr V f g| ≤
              16 * Kf * Kg * (S.card : ℝ) * (T.card : ℝ) *
                Real.exp (-(8 / 1000 : ℝ) * hiddenSupportDist S T hS hT)))

end TruthMines.Results.YangMills4DDeterminantFreeBlockSpinRG
