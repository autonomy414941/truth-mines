/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateLieVariation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Transverse geodesic transport of the metric and connection Lie variations

The two established Killing-transport equations for the deformation tensor
and the connection Lie variation contracted with an affine geodesic vector.
As in the existing 4D and 5D proofs, the transverse metric gauge is an
explicit zero contraction. All derivatives and curvature are the actual
coordinate expressions, not transport-model hypotheses. The component
identities hold for any family of constant directions; their geometric
interpretation uses an actual coordinate frame, as in both consumers.
Neither identity requires the transverse vector to be null.
-/

@[expose] public noncomputable section

open Filter Finset Matrix Set
open scoped BigOperators ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

namespace TruthMines.Core.Geometry.Lorentzian.Coordinate

section

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ι] [DecidableEq ι] (e : ι → E)

local notation "D" => partialAlong e
local notation "Γ" => christoffel D
local notation "L" => lieMetric e
local notation "C" => lieConnection e
local notation "R" => lieCurvature e
local notation "P" => coordinateCovariantTwo e
local notation "V" => (fun (g : E → Matrix ι ι ℝ) (Y : E → ι → ℝ) =>
  covariant D (Γ g) Y)
local notation "M" => (fun (g : E → Matrix ι ι ℝ) (T : E → ι → ι → ℝ)
  (x : E) (α σ ν : ι) =>
  coordinateCovariant e g (fun z a (i : Fin 1 → ι) => T z a (i 0)) x α σ ![ν])
local notation "N" => (fun (g : E → Matrix ι ι ℝ) (T : E → ι → ι → ι → ℝ)
  (x : E) (α σ ν ρ : ι) =>
  coordinateCovariant e g (fun z a (i : Fin 2 → ι) => T z a (i 0) (i 1)) x α σ ![ν, ρ])

/-- The contracted genuine connection variation governing geodesic transport. -/
def transverseLieConnection (Z L₀ : E → ι → ℝ) (g : E → Matrix ι ι ℝ)
    (x : E) (σ ν : ι) : ℝ :=
  ∑ ρ, L₀ x ρ * C Z g x σ ν ρ

local notation "B" => transverseLieConnection e

private lemma smooth_diffAt {U : Set E} (ho : IsOpen U) {x : E} (hx : x ∈ U)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

omit [Fintype ι] [DecidableEq ι] in
private lemma smooth_partial {U : Set E} (ho : IsOpen U) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : ι) : ContDiffOn ℝ ∞ (D i f) U :=
  (hf.fderiv_of_isOpen ho (by simp)).clm_apply contDiffOn_const

private lemma raise_lower {A : Matrix ι ι ℝ} (h : A.det ≠ 0)
    (v : ι → ℝ) (i : ι) : v i = ∑ j, A⁻¹ i j * ∑ k, A j k * v k := by
  change v i = ((A⁻¹).mulVec (A.mulVec v)) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

/-- Rank-(1,1) unpacking of the existing native coordinate mixed derivative. -/
theorem coordinateCovariant11_components (g : E → Matrix ι ι ℝ)
    (T : E → ι → ι → ℝ) (x : E) (α σ ν : ι) :
    M g T x α σ ν =
      D α (fun z => T z σ ν) x +
      (∑ l, Γ g x σ α l * T x l ν) -
      (∑ l, Γ g x l α ν * T x σ l) := by
  unfold coordinateCovariant covariantSlot
  simp [Function.update]

/-- The actual Lie variation of a torsion-free connection is symmetric in
its two lower slots. -/
theorem lieConnection_symm {U : Set E} (ho : IsOpen U) {g : E → Matrix ι ι ℝ}
    {Z : E → ι → ℝ} (hZ : ∀ i, ContDiffOn ℝ ∞ (fun z => Z z i) U)
    (hs : ∀ z ∈ U, (g z).IsSymm) {x : E} (hx : x ∈ U) (σ μ ν : ι) :
    C Z g x σ μ ν = C Z g x σ ν μ := by
  unfold lieConnection
  have hΓ : ∀ a, (fun z => Γ g z a μ ν) =ᶠ[nhds x] fun z => Γ g z a ν μ := by
    intro a
    filter_upwards [ho.mem_nhds hx] with z hz
    exact christoffel_symm e ho hs hz a μ ν
  simp_rw [partialAlong_congr_nhds e (hΓ σ), christoffel_symm e ho hs hx _ μ ν,
    christoffel_symm e ho hs hx σ _ ν, christoffel_symm e ho hs hx σ μ _,
    partial_comm e ho (hZ σ) hx μ ν]
  ring

private lemma lieCurvature_component_variation {U : Set E} (hOpen : IsOpen U)
    {g : E → Matrix ι ι ℝ} {Z : E → ι → ℝ}
    (hg : ∀ μ ν, ContDiffOn ℝ ∞ (fun z => g z μ ν) U)
    (hZ : ∀ i, ContDiffOn ℝ ∞ (fun z => Z z i) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm) (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : E} (hx : x ∈ U) (σ ρ μ ν : ι) :
    R Z g x σ ρ μ ν = N g (C Z g) x μ σ ν ρ - N g (C Z g) x ν σ μ ρ :=
  lieCurvature_eq_covariant_lieConnection e hOpen hg hZ hSymm hdet hx σ ρ μ ν

/-- The complete metric-deformation transport identity and the resulting
zero contraction of the connection variation. -/
theorem transverseGeodesic_lieMetric_transport
    {U : Set E} (hOpen : IsOpen U) {g : E → Matrix ι ι ℝ} {Z L₀ : E → ι → ℝ}
    (hg : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ∀ i, ContDiffOn ℝ ∞ (fun z => Z z i) U)
    (hL₀ : ∀ i, ContDiffOn ℝ ∞ (fun z => L₀ z i) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, ∀ ρ, ∑ μ, L₀ z μ * V g L₀ z μ ρ = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : ι, ∑ μ : ι, L₀ z μ * L Z g z μ β = 0) :
    (∀ x ∈ U, ∀ ν τ : ι,
      ∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ =
        (∑ μ : ι, V g L₀ x ν μ * L Z g x μ τ) -
        (∑ μ : ι, V g L₀ x τ μ * L Z g x μ ν) +
        2 * ∑ σ : ι, g x τ σ * B Z L₀ g x σ ν) ∧
    (∀ x ∈ U, ∀ σ : ι,
      ∑ μ : ι, L₀ x μ * B Z L₀ g x σ μ = 0) := by
  have hpi_sm : ∀ a b : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => L Z g z a b) U := by
    intro a b
    unfold lieMetric
    exact ((ContDiffOn.sum fun σ _ => (hZ σ).mul (smooth_partial e hOpen (hg a b) σ)).add
      (ContDiffOn.sum fun σ _ => (hg σ b).mul (smooth_partial e hOpen (hZ σ) a))).add
      (ContDiffOn.sum fun σ _ => (hg a σ).mul (smooth_partial e hOpen (hZ σ) b))
  have hgauge_cov : ∀ x ∈ U, ∀ α β : ι,
      ∑ μ : ι, L₀ x μ * P g (L Z g) x α μ β =
        - ∑ μ : ι, V g L₀ x α μ * L Z g x μ β := by
    intro x hx α β
    have hL₀d (μ : ι) := smooth_diffAt hOpen hx (hL₀ μ)
    have hpid (μ : ι) := smooth_diffAt hOpen hx (hpi_sm μ β)
    have hev : (fun z => ∑ μ : ι, L₀ z μ * L Z g z μ β) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hL₀_gauge z hz β
    have hd0 : D α (fun z => ∑ μ : ι, L₀ z μ * L Z g z μ β) x = 0 := by
      rw [partialAlong_congr_nhds e hev α]; exact partialAlong_const e _ _ _
    rw [partialAlong_sum e univ (f := fun μ z => L₀ z μ * L Z g z μ β)
      (fun μ _ => (hL₀d μ).fun_mul (hpid μ)) α] at hd0
    have hprod : (∑ μ : ι, D α (fun z => L₀ z μ * L Z g z μ β) x) =
        (∑ μ : ι, D α (fun z => L₀ z μ) x * L Z g x μ β) +
        (∑ μ : ι, L₀ x μ * D α (fun z => L Z g z μ β) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => partialAlong_mul e (hL₀d μ) (hpid μ) α
    rw [hprod] at hd0
    have hlast_zero :
        ∑ μ : ι, L₀ x μ *
          (∑ lam : ι, Γ g x lam α β * L Z g x μ lam) = 0 := by
      have hswap :
          ∑ μ : ι, L₀ x μ *
            (∑ lam : ι, Γ g x lam α β * L Z g x μ lam) =
          ∑ lam : ι, Γ g x lam α β *
            (∑ μ : ι, L₀ x μ * L Z g x μ lam) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_comm]
      rw [hswap]
      refine Finset.sum_eq_zero fun lam _ => by rw [hL₀_gauge x hx lam, mul_zero]
    unfold coordinateCovariantTwo covariant
    have hreindex :
        ∑ μ : ι, (D α (fun z => L₀ z μ) x +
          ∑ lam : ι, Γ g x μ α lam * L₀ x lam) * L Z g x μ β +
        ∑ μ : ι, L₀ x μ * (D α (fun z => L Z g z μ β) x -
          (∑ lam : ι, Γ g x lam α μ * L Z g x lam β) -
          (∑ lam : ι, Γ g x lam α β * L Z g x μ lam)) =
        ((∑ μ : ι, D α (fun z => L₀ z μ) x * L Z g x μ β) +
         (∑ μ : ι, L₀ x μ * D α (fun z => L Z g z μ β) x)) -
        ∑ μ : ι, L₀ x μ *
          (∑ lam : ι, Γ g x lam α β * L Z g x μ lam) := by
      simp only [add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun μ lam => L₀ x μ * (Γ g x lam α μ * L Z g x lam β))]
      simp only [mul_left_comm, mul_comm]
      ring
    linarith [hd0, hlast_zero, hreindex]
  have hode : ∀ x ∈ U, ∀ ν τ : ι,
      ∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ =
        (∑ μ : ι, V g L₀ x ν μ * L Z g x μ τ) -
        (∑ μ : ι, V g L₀ x τ μ * L Z g x μ ν) +
        2 * ∑ σ : ι, g x τ σ * B Z L₀ g x σ ν := by
    intro x hx ν τ
    have hpal_low : ∀ μ : ι,
        2 * ∑ σ : ι, g x τ σ * C Z g x σ μ ν =
          P g (L Z g) x μ ν τ +
          P g (L Z g) x ν μ τ -
          P g (L Z g) x τ μ ν := by
      intro μ
      simp_rw [lieConnection_eq_palatini e hOpen hg hZ hSymm hdet hx _ μ ν]
      rw [Coordinate.contract_half_inverse (g x) (hdet x hx) (fun ρ =>
        P g (L Z g) x μ ν ρ +
        P g (L Z g) x ν μ ρ -
        P g (L Z g) x ρ μ ν) τ]
      ring
    have hsum_pal :
        2 * ∑ σ : ι, g x τ σ * B Z L₀ g x σ ν =
          (∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ) +
          (∑ μ : ι, L₀ x μ * P g (L Z g) x ν μ τ) -
          (∑ μ : ι, L₀ x μ * P g (L Z g) x τ μ ν) := by
      unfold transverseLieConnection
      have hsymB : ∀ σ μ : ι,
          C Z g x σ ν μ = C Z g x σ μ ν :=
        fun σ μ => lieConnection_symm e hOpen hZ hSymm hx σ ν μ
      simp_rw [hsymB]
      have hexch :
          2 * ∑ σ : ι, g x τ σ * (∑ μ : ι, L₀ x μ * C Z g x σ μ ν) =
          ∑ μ : ι, L₀ x μ * (2 * ∑ σ : ι, g x τ σ * C Z g x σ μ ν) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      rw [hexch]
      simp_rw [hpal_low]
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hgauge_cov x hx ν τ, hgauge_cov x hx τ ν] at hsum_pal
    linarith [hsum_pal]
  refine ⟨hode, ?_⟩
  intro x hx σ
  have hlow_zero : ∀ τ : ι,
      ∑ ρ : ι, g x τ ρ * (∑ μ : ι, L₀ x μ * B Z L₀ g x ρ μ) = 0 := by
    intro τ
    have hmul2 :
        2 * ∑ ρ : ι, g x τ ρ * (∑ μ : ι, L₀ x μ * B Z L₀ g x ρ μ) =
        ∑ ν : ι, L₀ x ν * (2 * ∑ ρ : ι, g x τ ρ * B Z L₀ g x ρ ν) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_left_comm]
    have hode' : ∀ ν : ι,
        2 * ∑ ρ : ι, g x τ ρ * B Z L₀ g x ρ ν =
          (∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ) -
          (∑ μ : ι, V g L₀ x ν μ * L Z g x μ τ) +
          (∑ μ : ι, V g L₀ x τ μ * L Z g x μ ν) :=
      fun ν => by linarith [hode x hx ν τ]
    have h2 : ∑ ν : ι, L₀ x ν * (2 * ∑ ρ : ι, g x τ ρ * B Z L₀ g x ρ ν) =
        (∑ ν : ι, L₀ x ν * (∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ)) -
        (∑ ν : ι, L₀ x ν * (∑ μ : ι, V g L₀ x ν μ * L Z g x μ τ)) +
        (∑ ν : ι, L₀ x ν * (∑ μ : ι, V g L₀ x τ μ * L Z g x μ ν)) := by
      simp_rw [hode']
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, mul_comm]
    have ht1 : ∑ ν : ι, L₀ x ν * (∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ) = 0 := by
      have hex : ∑ ν : ι, L₀ x ν * (∑ μ : ι, L₀ x μ * P g (L Z g) x μ ν τ) =
          ∑ μ : ι, L₀ x μ * (∑ ν : ι, L₀ x ν * P g (L Z g) x μ ν τ) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      rw [hex]
      simp_rw [hgauge_cov x hx _ τ]
      have hex2 : ∑ μ : ι, L₀ x μ * (- ∑ ν : ι, V g L₀ x μ ν * L Z g x ν τ) =
          - ∑ ν : ι, (∑ μ : ι, L₀ x μ * V g L₀ x μ ν) * L Z g x ν τ := by
        simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_comm]
      rw [hex2]
      simp_rw [hL₀_geod x hx]
      simp
    have ht2 : ∑ ν : ι, L₀ x ν * (∑ μ : ι, V g L₀ x ν μ * L Z g x μ τ) = 0 := by
      have hex : ∑ ν : ι, L₀ x ν * (∑ μ : ι, V g L₀ x ν μ * L Z g x μ τ) =
          ∑ μ : ι, (∑ ν : ι, L₀ x ν * V g L₀ x ν μ) * L Z g x μ τ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_comm]
      rw [hex]
      simp_rw [hL₀_geod x hx]
      simp
    have ht3 : ∑ ν : ι, L₀ x ν * (∑ μ : ι, V g L₀ x τ μ * L Z g x μ ν) = 0 := by
      have hex : ∑ ν : ι, L₀ x ν * (∑ μ : ι, V g L₀ x τ μ * L Z g x μ ν) =
          ∑ μ : ι, V g L₀ x τ μ * (∑ ν : ι, L₀ x ν * L Z g x μ ν) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_comm]
      rw [hex]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hsym_pi : ∑ ν : ι, L₀ x ν * L Z g x μ ν =
          ∑ ν : ι, L₀ x ν * L Z g x ν μ := by
        refine Finset.sum_congr rfl fun ν _ => by rw [lieMetric_symm e hOpen hSymm hx μ ν]
      rw [hsym_pi, hL₀_gauge x hx μ, mul_zero]
    linarith [hmul2, h2, ht1, ht2, ht3]
  exact (raise_lower (hdet x hx)
    (fun ρ => ∑ μ : ι, L₀ x μ * B Z L₀ g x ρ μ) σ).trans
    (Finset.sum_eq_zero fun τ _ => by rw [hlow_zero τ, mul_zero])

/-- **Transverse Geodesic Transport ODE for `b^σ_ν = L₀^ρ (ℒ_Z Γ)^σ_{νρ}`**:
Whenever `∇_{L₀} L₀ = 0` and `L₀^μ b^σ_μ = 0` on `U` (the latter follows from the explicit transverse metric gauge
and the affine-geodesic equation by `transverseGeodesic_lieMetric_transport`), `b^σ_ν` obeys the first-order covariant
transport ODE along `L₀` driven by `ℒ_Z Riem`:
`∇_{L₀} b^σ_ν + 2 (∇_ν L₀^μ) b^σ_μ = L₀^μ L₀^ρ (ℒ_Z Riem)^σ_{ρμν}`. -/
theorem transverseGeodesic_lieConnection_transport
    {U : Set E} (hOpen : IsOpen U) {g : E → Matrix ι ι ℝ} {Z L₀ : E → ι → ℝ}
    (hg : ∀ μ ν : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ∀ i, ContDiffOn ℝ ∞ (fun z => Z z i) U)
    (hL₀ : ∀ i, ContDiffOn ℝ ∞ (fun z => L₀ z i) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, ∀ ρ, ∑ μ, L₀ z μ * V g L₀ z μ ρ = 0)
    (hL₀_b_zero : ∀ z ∈ U, ∀ σ : ι,
      ∑ μ : ι, L₀ z μ * B Z L₀ g z σ μ = 0) :
    ∀ x ∈ U, ∀ σ ν : ι,
      (∑ μ : ι, L₀ x μ * M g (B Z L₀ g) x μ σ ν) +
      2 * (∑ μ : ι, V g L₀ x ν μ * B Z L₀ g x σ μ) =
      ∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ * R Z g x σ ρ μ ν := by
  have hΓ_sm := smooth_christoffel e hOpen hg hdet
  have hB_sm : ∀ s a b : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => C Z g z s a b) U := by
    intro s a b
    unfold lieConnection
    exact ((((ContDiffOn.sum fun α _ => (hZ α).mul (smooth_partial e hOpen (hΓ_sm s a b) α)).sub
      (ContDiffOn.sum fun α _ => (hΓ_sm α a b).mul (smooth_partial e hOpen (hZ s) α))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s α b).mul (smooth_partial e hOpen (hZ α) a))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s a α).mul (smooth_partial e hOpen (hZ α) b))).add
      (smooth_partial e hOpen (smooth_partial e hOpen (hZ s) b) a)
  have hb_sm : ∀ s a : ι, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B Z L₀ g z s a) U :=
    fun s a => ContDiffOn.sum fun ρ _ => (hL₀ ρ).mul (hB_sm s a ρ)
  intro x hx σ ν
  have hL₀d (ρ : ι) := smooth_diffAt hOpen hx (hL₀ ρ)
  have hBd (s a b : ι) := smooth_diffAt hOpen hx (hB_sm s a b)
  have hbd (s a : ι) := smooth_diffAt hOpen hx (hb_sm s a)
  have hleib : ∀ α β : ι,
      M g (B Z L₀ g) x α σ β =
        (∑ ρ : ι, V g L₀ x α ρ * C Z g x σ β ρ) +
        (∑ ρ : ι, L₀ x ρ * N g (C Z g) x α σ β ρ) := by
    intro α β
    simp_rw [coordinateCovariant11_components, coordinateCovariant12_components]
    unfold covariant
    have hp_b : D α (fun z => B Z L₀ g z σ β) x =
        ∑ ρ : ι, (D α (fun z => L₀ z ρ) x * C Z g x σ β ρ +
          L₀ x ρ * D α (fun z => C Z g z σ β ρ) x) := by
      unfold transverseLieConnection
      rw [partialAlong_sum e univ (f := fun ρ z => L₀ z ρ * C Z g z σ β ρ)
        (fun ρ _ => (hL₀d ρ).fun_mul (hBd σ β ρ)) α]
      refine Finset.sum_congr rfl fun ρ _ => partialAlong_mul e (hL₀d ρ) (hBd σ β ρ) α
    rw [hp_b]
    unfold transverseLieConnection
    simp only [mul_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun lam ρ => Γ g x σ α lam * (L₀ x ρ * C Z g x lam β ρ)),
        Finset.sum_comm (f := fun lam ρ => Γ g x lam α β * (L₀ x ρ * C Z g x σ lam ρ)),
        Finset.sum_comm (f := fun ρ lam => Γ g x ρ α lam * L₀ x lam * C Z g x σ β ρ)]
    simp only [mul_assoc, mul_left_comm, mul_comm]
    ring
  have hb_orth_cov :
      ∑ μ : ι, L₀ x μ * M g (B Z L₀ g) x ν σ μ =
        - ∑ μ : ι, V g L₀ x ν μ * B Z L₀ g x σ μ := by
    have hev : (fun z => ∑ μ : ι, L₀ z μ * B Z L₀ g z σ μ) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hL₀_b_zero z hz σ
    have hd0 : D ν (fun z => ∑ μ : ι, L₀ z μ * B Z L₀ g z σ μ) x = 0 := by
      rw [partialAlong_congr_nhds e hev ν]; exact partialAlong_const e _ _ _
    rw [partialAlong_sum e univ (f := fun μ z => L₀ z μ * B Z L₀ g z σ μ)
      (fun μ _ => (hL₀d μ).fun_mul (hbd σ μ)) ν] at hd0
    have hprod : (∑ μ : ι, D ν (fun z => L₀ z μ * B Z L₀ g z σ μ) x) =
        (∑ μ : ι, D ν (fun z => L₀ z μ) x * B Z L₀ g x σ μ) +
        (∑ μ : ι, L₀ x μ * D ν (fun z => B Z L₀ g z σ μ) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => partialAlong_mul e (hL₀d μ) (hbd σ μ) ν
    rw [hprod] at hd0
    have hup_zero :
        ∑ μ : ι, L₀ x μ *
          (∑ lam : ι, Γ g x σ ν lam * B Z L₀ g x lam μ) = 0 := by
      have hex : ∑ μ : ι, L₀ x μ *
            (∑ lam : ι, Γ g x σ ν lam * B Z L₀ g x lam μ) =
          ∑ lam : ι, Γ g x σ ν lam *
            (∑ μ : ι, L₀ x μ * B Z L₀ g x lam μ) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [mul_left_comm]
      rw [hex]
      refine Finset.sum_eq_zero fun lam _ => by rw [hL₀_b_zero x hx lam, mul_zero]
    simp_rw [coordinateCovariant11_components]
    unfold covariant
    have hreindex :
        ∑ μ : ι, (D ν (fun z => L₀ z μ) x +
          ∑ lam : ι, Γ g x μ ν lam * L₀ x lam) * B Z L₀ g x σ μ +
        ∑ μ : ι, L₀ x μ * (D ν (fun z => B Z L₀ g z σ μ) x +
          (∑ lam : ι, Γ g x σ ν lam * B Z L₀ g x lam μ) -
          (∑ lam : ι, Γ g x lam ν μ * B Z L₀ g x σ lam)) =
        ((∑ μ : ι, D ν (fun z => L₀ z μ) x * B Z L₀ g x σ μ) +
         (∑ μ : ι, L₀ x μ * D ν (fun z => B Z L₀ g z σ μ) x)) +
        ∑ μ : ι, L₀ x μ *
          (∑ lam : ι, Γ g x σ ν lam * B Z L₀ g x lam μ) := by
      simp only [mul_add, add_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun μ lam => L₀ x μ * (Γ g x lam ν μ * B Z L₀ g x σ lam))]
      simp only [mul_assoc, mul_comm]
      ring
    linarith [hd0, hup_zero, hreindex]
  have hL₀_db :
      ∑ μ : ι, L₀ x μ * M g (B Z L₀ g) x μ σ ν =
        ∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ * N g (C Z g) x μ σ ν ρ := by
    simp_rw [hleib _ ν]
    have hgeod_term :
        ∑ μ : ι, L₀ x μ *
          (∑ ρ : ι, V g L₀ x μ ρ * C Z g x σ ν ρ) = 0 := by
      have hex : ∑ μ : ι, L₀ x μ *
            (∑ ρ : ι, V g L₀ x μ ρ * C Z g x σ ν ρ) =
          ∑ ρ : ι, (∑ μ : ι, L₀ x μ * V g L₀ x μ ρ) *
            C Z g x σ ν ρ := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_left_comm, mul_comm]
      rw [hex]
      simp_rw [hL₀_geod x hx]
      simp
    have hsplit :
        ∑ μ : ι, L₀ x μ *
          ((∑ ρ : ι, V g L₀ x μ ρ * C Z g x σ ν ρ) +
           (∑ ρ : ι, L₀ x ρ * N g (C Z g) x μ σ ν ρ)) =
        (∑ μ : ι, L₀ x μ *
          (∑ ρ : ι, V g L₀ x μ ρ * C Z g x σ ν ρ)) +
        (∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ *
          N g (C Z g) x μ σ ν ρ) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm]
    linarith [hsplit, hgeod_term]
  have hν_dB :
      ∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ *
        N g (C Z g) x ν σ μ ρ =
        -2 * ∑ μ : ι, V g L₀ x ν μ * B Z L₀ g x σ μ := by
    have h1 := hb_orth_cov
    simp_rw [hleib ν _] at h1
    have hfirst :
        ∑ μ : ι, L₀ x μ *
          (∑ ρ : ι, V g L₀ x ν ρ * C Z g x σ μ ρ) =
        ∑ ρ : ι, V g L₀ x ν ρ * B Z L₀ g x σ ρ := by
      have hsymB : ∀ μ ρ : ι,
          C Z g x σ μ ρ = C Z g x σ ρ μ :=
        fun μ ρ => lieConnection_symm e hOpen hZ hSymm hx σ μ ρ
      unfold transverseLieConnection
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
      rw [hsymB μ ρ]
      ring
    have hsplit :
        ∑ μ : ι, L₀ x μ *
          ((∑ ρ : ι, V g L₀ x ν ρ * C Z g x σ μ ρ) +
           (∑ ρ : ι, L₀ x ρ * N g (C Z g) x ν σ μ ρ)) =
        (∑ μ : ι, L₀ x μ *
          (∑ ρ : ι, V g L₀ x ν ρ * C Z g x σ μ ρ)) +
        (∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ *
          N g (C Z g) x ν σ μ ρ) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, mul_comm]
    linarith [h1, hfirst, hsplit]
  have hYano :
      ∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ *
        N g (C Z g) x μ σ ν ρ =
      (∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ *
        N g (C Z g) x ν σ μ ρ) +
      (∑ μ : ι, ∑ ρ : ι, L₀ x μ * L₀ x ρ * R Z g x σ ρ μ ν) := by
    have hpt : ∀ μ ρ : ι,
        N g (C Z g) x μ σ ν ρ =
          N g (C Z g) x ν σ μ ρ +
          R Z g x σ ρ μ ν := by
      intro μ ρ
      linarith [lieCurvature_component_variation e
        hOpen hg hZ hSymm hdet hx σ ρ μ ν]
    simp_rw [hpt]
    simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
  linarith [hL₀_db, hν_dB, hYano]

end

end TruthMines.Core.Geometry.Lorentzian.Coordinate
