/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5
import TruthMines.Core.Geometry.Lorentzian.CoordinateLieVariation
import TruthMines.Core.Geometry.Lorentzian.CoordinateLieTransport

/-!
Coordinate proof specialized to five spacetime dimensions, adapting the
corresponding dimension-four argument in the repository's
RotatingDegenerateHawkingRigidity package (MIT). The identities are
applied to the actual five-dimensional coordinate curvature and
connection, not an imported four-dimensional rigidity theorem.
-/

@[expose] public noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive

lemma smoothComponent5 {U : Set Vec5} {X : VecField5} (h : ContDiffOn ℝ (⊤ : ℕ∞) X U)
    (i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => X z i) U :=
  (contDiffOn_const (c := EuclideanSpace.proj (𝕜 := ℝ) i)).clm_apply h

lemma differentiableComponent5 {U : Set Vec5} (ho : IsOpen U) {x : Vec5} (hx : x ∈ U)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)

lemma differentiablePartial5 {U : Set Vec5} (ho : IsOpen U) {x : Vec5} (hx : x ∈ U)
    {f : Vec5 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (i : Fin 5) :
    DifferentiableAt ℝ (pderiv5 i f) x :=
  differentiableComponent5 ho hx (contDiffOn_pderiv5_of_isOpen ho hf i)
/-- Covariant derivative `(∇_α P)_{μν}(x)` of a `(0, 2)` tensor field `P` with respect to `g`. -/
def covDerivSym2_5 (g : Sym2Field5) (P : Sym2Field5) (x : Vec5) (α μ ν : Fin 5) : ℝ :=
  pderiv5 α (fun z => P z μ ν) x -
  (∑ lam : Fin 5, christoffel5 g x lam α μ * P x lam ν) -
  (∑ lam : Fin 5, christoffel5 g x lam α ν * P x μ lam)

/-- `(1, 2)` tensor Lie derivative `(ℒ_Z Γ)^σ_{μν}(x)` of the Levi-Civita connection `christoffel5 g`
along a vector field `Z` (Yano 1957, Ch. I, §4). -/
def lieDerivChristoffel5 (Z : VecField5) (g : Sym2Field5) (x : Vec5) (σ μ ν : Fin 5) : ℝ :=
  (∑ α : Fin 5, Z x α * pderiv5 α (fun z => christoffel5 g z σ μ ν) x) -
  (∑ α : Fin 5, christoffel5 g x α μ ν * pderiv5 α (fun z => Z z σ) x) +
  (∑ α : Fin 5, christoffel5 g x σ α ν * pderiv5 μ (fun z => Z z α) x) +
  (∑ α : Fin 5, christoffel5 g x σ μ α * pderiv5 ν (fun z => Z z α) x) +
  pderiv5 μ (pderiv5 ν (fun z => Z z σ)) x

/-- Covariant derivative `(∇_α B)^σ_{νρ}(x)` of a `(1, 2)` tensor field `B` with respect to `g`. -/
def covDeriv12_5 (g : Sym2Field5) (B : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (α σ ν ρ : Fin 5) : ℝ :=
  pderiv5 α (fun z => B z σ ν ρ) x +
  (∑ lam : Fin 5, christoffel5 g x σ α lam * B x lam ν ρ) -
  (∑ lam : Fin 5, christoffel5 g x lam α ν * B x σ lam ρ) -
  (∑ lam : Fin 5, christoffel5 g x lam α ρ * B x σ ν lam)

/-- `(1, 3)` tensor Lie derivative `(ℒ_Z Riem)^σ_{ρμν}(x)` of the Riemann curvature tensor
`riemann5 g` along a vector field `Z`. -/
def lieDerivRiemann5 (Z : VecField5) (g : Sym2Field5) (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  (∑ α : Fin 5, Z x α * pderiv5 α (fun z => riemann5 g z σ ρ μ ν) x) -
  (∑ α : Fin 5, riemann5 g x α ρ μ ν * pderiv5 α (fun z => Z z σ) x) +
  (∑ α : Fin 5, riemann5 g x σ α μ ν * pderiv5 ρ (fun z => Z z α) x) +
  (∑ α : Fin 5, riemann5 g x σ ρ α ν * pderiv5 μ (fun z => Z z α) x) +
  (∑ α : Fin 5, riemann5 g x σ ρ μ α * pderiv5 ν (fun z => Z z α) x)

/-- Raise a covector with the inverse metric, retaining all five components. -/
lemma raise_lower {A : Matrix (Fin 5) (Fin 5) ℝ} (h : A.det ≠ 0)
    (v : Fin 5 → ℝ) (i : Fin 5) :
    v i = ∑ j, A⁻¹ i j * ∑ k, A j k * v k := by
  change v i = ((A⁻¹).mulVec (A.mulVec v)) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr h), Matrix.one_mulVec]

lemma contDiffOn_matrix5_inv {U : Set Vec5} {M : Vec5 → Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x μ ν) U)
    (hdet : ∀ x ∈ U, (M x).det ≠ 0) (σ ρ : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x)⁻¹ σ ρ) U := by
  exact Coordinate.smooth_inv hM hdet σ ρ

lemma contDiffOn_christoffel5 {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) U)
    (hdet : ∀ x ∈ U, (g x).det ≠ 0) (σ μ ν : Fin 5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel5 g x σ μ ν) U := by
  exact Coordinate.smooth_christoffel basisVec5 hOpen hg hdet σ μ ν

lemma pderiv5_metric_symm {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : Vec5} (hx : x ∈ U) (α μ ν : Fin 5) :
    pderiv5 α (fun z => g z μ ν) x = pderiv5 α (fun z => g z ν μ) x := by
  exact Coordinate.partial_symm basisVec5 hOpen hSymm hx α μ ν

lemma christoffel5_symm {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : Vec5} (hx : x ∈ U) (σ μ ν : Fin 5) :
    christoffel5 g x σ μ ν = christoffel5 g x σ ν μ := by
  exact Coordinate.christoffel_symm basisVec5 hOpen hSymm hx σ μ ν

lemma lieDerivMetric5_symm {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    (hSymm : ∀ z ∈ U, (g z).IsSymm) {x : Vec5} (hx : x ∈ U) (μ ν : Fin 5) :
    lieDerivMetric5 Z g x μ ν = lieDerivMetric5 Z g x ν μ := by
  exact Coordinate.lieMetric_symm basisVec5 (Z := fun z i => Z z i) hOpen hSymm hx μ ν


lemma sum_metric_mul_christoffel5 {U : Set Vec5} {g : Sym2Field5}
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) {x : Vec5} (hx : x ∈ U) (τ μ ν : Fin 5) :
    ∑ σ : Fin 5, g x τ σ * christoffel5 g x σ μ ν =
      (1 / 2 : ℝ) * (pderiv5 μ (fun z => g z ν τ) x +
        pderiv5 ν (fun z => g z μ τ) x - pderiv5 τ (fun z => g z μ ν) x) := by
  exact Coordinate.lower_christoffel pderiv5 (g := g) (x := x) (hdet x hx) τ μ ν

/-- **Exact 5D Yano–Palatini Christoffel Lie-Derivative Identity**
(Ionescu–Klainerman, `arXiv:1108.3575v1`, Lemma 2.2):
For any smooth symmetric nonsingular 5D metric `g` and smooth vector field `Z` on an open set `U`,
`(ℒ_Z Γ)^σ_{μν} = (1/2) g^{στ} (∇_μ (ℒ_Z g)_{ντ} + ∇_ν (ℒ_Z g)_{μτ} - ∇_τ (ℒ_Z g)_{μν})`. -/
theorem lieDerivChristoffel5_eq_palatini
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (σ μ ν : Fin 5) :
    lieDerivChristoffel5 Z g x σ μ ν =
      (1 / 2 : ℝ) * ∑ τ : Fin 5, (g x)⁻¹ σ τ *
        (covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ +
         covDerivSym2_5 g (lieDerivMetric5 Z g) x ν μ τ -
         covDerivSym2_5 g (lieDerivMetric5 Z g) x τ μ ν) := by
  exact Coordinate.lieConnection_eq_palatini basisVec5 (Z := fun z i => Z z i)
    hOpen hg (smoothComponent5 hZ) hSymm hdet hx σ μ ν


/-- **Exact 5D Yano Curvature Lie-Derivative Identity**
(Yano 1957, Ch. I, §4, equations (4.12)–(4.14), with zero torsion):
For any smooth symmetric nonsingular 5D metric `g` and smooth vector field `Z` on an open set `U`,
`(ℒ_Z Riem)^σ_{ρμν} = ∇_μ (ℒ_Z Γ)^σ_{νρ} - ∇_ν (ℒ_Z Γ)^σ_{μρ}`. -/
theorem lieDerivRiemann5_eq_covDeriv_lieDerivChristoffel5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (σ ρ μ ν : Fin 5) :
    lieDerivRiemann5 Z g x σ ρ μ ν =
      covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ -
      covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ := by
  have h := Coordinate.lieCurvature_eq_covariant_lieConnection basisVec5
    (Z := fun z i => Z z i) hOpen hg (smoothComponent5 hZ) hSymm hdet hx σ ρ μ ν
  rw [Coordinate.coordinateCovariant12_components, Coordinate.coordinateCovariant12_components] at h
  exact h


/-! ### 8. Exact 5D Differential Second Bianchi Identity and Transverse Null-Geodesic Transport ODE System -/

/-- Covariant derivative `(∇_α b)^σ_ν(x)` of a `(1, 1)` tensor field `b` with respect to `g`. -/
def covDeriv11_5 (g : Sym2Field5) (b : Vec5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (α σ ν : Fin 5) : ℝ :=
  pderiv5 α (fun z => b z σ ν) x +
  (∑ lam : Fin 5, christoffel5 g x σ α lam * b x lam ν) -
  (∑ lam : Fin 5, christoffel5 g x lam α ν * b x σ lam)

/-- Covariant derivative `(∇_α R)^σ_{ρμν}(x)` of a `(1, 3)` curvature tensor `R` with respect to `g`. -/
def covDeriv13_5 (g : Sym2Field5) (R : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (α σ ρ μ ν : Fin 5) : ℝ :=
  pderiv5 α (fun z => R z σ ρ μ ν) x +
  (∑ lam : Fin 5, christoffel5 g x σ α lam * R x lam ρ μ ν) -
  (∑ lam : Fin 5, christoffel5 g x lam α ρ * R x σ lam μ ν) -
  (∑ lam : Fin 5, christoffel5 g x lam α μ * R x σ ρ lam ν) -
  (∑ lam : Fin 5, christoffel5 g x lam α ν * R x σ ρ μ lam)

/-- Transverse null-geodesic contraction `b^σ_ν(x) = ∑_ρ L₀^ρ(x) (ℒ_Z Γ)^σ_{νρ}(x)` governing the
coupled radial transport hierarchy for `(π, b)` along `L₀`. -/
def transverseChristoffelDef5 (Z L₀ : VecField5) (g : Sym2Field5)
    (x : Vec5) (σ ν : Fin 5) : ℝ :=
  ∑ ρ : Fin 5, L₀ x ρ * lieDerivChristoffel5 Z g x σ ν ρ

lemma covDerivVec5_zero_iff_covDerivVec10_5
    {g : Sym2Field5} {L₀ : VecField5} {x : Vec5}
    (hgeod : covDerivVec5 g L₀ L₀ x = 0) (ρ : Fin 5) :
    ∑ μ : Fin 5, L₀ x μ * covDerivVec10_5 g L₀ x μ ρ = 0 := by
  have h := congr_arg (fun v : Vec5 => v ρ) hgeod
  simpa [covDerivVec5, covDerivAlongVec5, covDerivVec10_5] using h

/-- Symmetry `(ℒ_Z Γ)^σ_{μν} = (ℒ_Z Γ)^σ_{νμ}` of the Christoffel Lie derivative. -/
theorem lieDerivChristoffel5_symm
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (σ μ ν : Fin 5) :
    lieDerivChristoffel5 Z g x σ μ ν = lieDerivChristoffel5 Z g x σ ν μ := by
  let _ := And.intro hg hdet
  exact Coordinate.lieConnection_symm basisVec5 (Z := fun z i => Z z i)
    hOpen (smoothComponent5 hZ) hSymm hx σ μ ν


/-- **Exact 5D Differential Second Bianchi Identity**:
For any smooth symmetric nonsingular 5D metric `g` on an open set `U ⊆ ℝ⁵`,
`∇_α R^σ_{ρμν} + ∇_μ R^σ_{ρνα} + ∇_ν R^σ_{ραμ} = 0`. -/
theorem riemann5_second_bianchi
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (σ ρ α μ ν : Fin 5) :
    covDeriv13_5 g (riemann5 g) x α σ ρ μ ν +
    covDeriv13_5 g (riemann5 g) x μ σ ρ ν α +
    covDeriv13_5 g (riemann5 g) x ν σ ρ α μ = 0 := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hΓd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a b)
  have hpΓd : ∀ c s a b : Fin 5, DifferentiableAt ℝ (pderiv5 c (fun z => christoffel5 g z s a b)) x :=
    fun c s a b =>
      ((contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s a b) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_riem : ∀ c m n : Fin 5,
      pderiv5 c (fun z => riemann5 g z σ ρ m n) x =
        pderiv5 c (pderiv5 m (fun z => christoffel5 g z σ n ρ)) x -
        pderiv5 c (pderiv5 n (fun z => christoffel5 g z σ m ρ)) x +
        ∑ lam : Fin 5,
          ((pderiv5 c (fun z => christoffel5 g z σ m lam) x * christoffel5 g x lam n ρ +
            christoffel5 g x σ m lam * pderiv5 c (fun z => christoffel5 g z lam n ρ) x) -
           (pderiv5 c (fun z => christoffel5 g z σ n lam) x * christoffel5 g x lam m ρ +
            christoffel5 g x σ n lam * pderiv5 c (fun z => christoffel5 g z lam m ρ) x)) := by
    intro c m n
    unfold riemann5 Coordinate.riemann
    have hq : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5,
        (christoffel5 g z σ m lam * christoffel5 g z lam n ρ -
         christoffel5 g z σ n lam * christoffel5 g z lam m ρ)) x :=
      DifferentiableAt.fun_sum fun lam _ =>
        ((hΓd σ m lam).fun_mul (hΓd lam n ρ)).fun_sub ((hΓd σ n lam).fun_mul (hΓd lam m ρ))
    rw [pderiv5_add ((hpΓd m σ n ρ).fun_sub (hpΓd n σ m ρ)) hq c,
        pderiv5_sub (hpΓd m σ n ρ) (hpΓd n σ m ρ) c,
        pderiv5_sum univ (f := fun lam z =>
          christoffel5 g z σ m lam * christoffel5 g z lam n ρ -
          christoffel5 g z σ n lam * christoffel5 g z lam m ρ)
          (fun lam _ => ((hΓd σ m lam).fun_mul (hΓd lam n ρ)).fun_sub
            ((hΓd σ n lam).fun_mul (hΓd lam m ρ))) c]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pderiv5_sub ((hΓd σ m lam).fun_mul (hΓd lam n ρ)) ((hΓd σ n lam).fun_mul (hΓd lam m ρ)) c,
        pderiv5_mul (hΓd σ m lam) (hΓd lam n ρ) c,
        pderiv5_mul (hΓd σ n lam) (hΓd lam m ρ) c]
  unfold covDeriv13_5
  rw [hd_riem α μ ν, hd_riem μ ν α, hd_riem ν α μ]
  have hskew : ∀ s r a b : Fin 5, riemann5 g x s r b a = -riemann5 g x s r a b := by
    intro s r a b
    unfold riemann5 Coordinate.riemann
    simp only [Fin.sum_univ_five]
    ring
  have htor1 :
      (∑ lam : Fin 5, christoffel5 g x lam α μ * riemann5 g x σ ρ lam ν) +
      (∑ lam : Fin 5, christoffel5 g x lam μ α * riemann5 g x σ ρ ν lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_const_zero with lam _
    rw [christoffel5_symm hOpen hSymm hx lam μ α, hskew σ ρ lam ν]
    ring
  have htor2 :
      (∑ lam : Fin 5, christoffel5 g x lam μ ν * riemann5 g x σ ρ lam α) +
      (∑ lam : Fin 5, christoffel5 g x lam ν μ * riemann5 g x σ ρ α lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_const_zero with lam _
    rw [christoffel5_symm hOpen hSymm hx lam ν μ, hskew σ ρ lam α]
    ring
  have htor3 :
      (∑ lam : Fin 5, christoffel5 g x lam ν α * riemann5 g x σ ρ lam μ) +
      (∑ lam : Fin 5, christoffel5 g x lam α ν * riemann5 g x σ ρ μ lam) = 0 := by
    rw [← Finset.sum_add_distrib]
    convert Finset.sum_const_zero with lam _
    rw [christoffel5_symm hOpen hSymm hx lam α ν, hskew σ ρ lam μ]
    ring
  have hc1 : pderiv5 μ (pderiv5 α (fun z => christoffel5 g z σ ν ρ)) x =
      pderiv5 α (pderiv5 μ (fun z => christoffel5 g z σ ν ρ)) x :=
    pderiv5_comm hOpen (hΓ_sm σ ν ρ) hx μ α
  have hc2 : pderiv5 ν (pderiv5 α (fun z => christoffel5 g z σ μ ρ)) x =
      pderiv5 α (pderiv5 ν (fun z => christoffel5 g z σ μ ρ)) x :=
    pderiv5_comm hOpen (hΓ_sm σ μ ρ) hx ν α
  have hc3 : pderiv5 ν (pderiv5 μ (fun z => christoffel5 g z σ α ρ)) x =
      pderiv5 μ (pderiv5 ν (fun z => christoffel5 g z σ α ρ)) x :=
    pderiv5_comm hOpen (hΓ_sm σ α ρ) hx ν μ
  rw [hc1, hc2, hc3]
  have hrem :
      ((∑ lam : Fin 5,
          ((pderiv5 α (fun z => christoffel5 g z σ μ lam) x * christoffel5 g x lam ν ρ +
            christoffel5 g x σ μ lam * pderiv5 α (fun z => christoffel5 g z lam ν ρ) x) -
           (pderiv5 α (fun z => christoffel5 g z σ ν lam) x * christoffel5 g x lam μ ρ +
            christoffel5 g x σ ν lam * pderiv5 α (fun z => christoffel5 g z lam μ ρ) x))) +
       (∑ lam : Fin 5, christoffel5 g x σ α lam * riemann5 g x lam ρ μ ν) -
       (∑ lam : Fin 5, christoffel5 g x lam α ρ * riemann5 g x σ lam μ ν)) +
      ((∑ lam : Fin 5,
          ((pderiv5 μ (fun z => christoffel5 g z σ ν lam) x * christoffel5 g x lam α ρ +
            christoffel5 g x σ ν lam * pderiv5 μ (fun z => christoffel5 g z lam α ρ) x) -
           (pderiv5 μ (fun z => christoffel5 g z σ α lam) x * christoffel5 g x lam ν ρ +
            christoffel5 g x σ α lam * pderiv5 μ (fun z => christoffel5 g z lam ν ρ) x))) +
       (∑ lam : Fin 5, christoffel5 g x σ μ lam * riemann5 g x lam ρ ν α) -
       (∑ lam : Fin 5, christoffel5 g x lam μ ρ * riemann5 g x σ lam ν α)) +
      ((∑ lam : Fin 5,
          ((pderiv5 ν (fun z => christoffel5 g z σ α lam) x * christoffel5 g x lam μ ρ +
            christoffel5 g x σ α lam * pderiv5 ν (fun z => christoffel5 g z lam μ ρ) x) -
           (pderiv5 ν (fun z => christoffel5 g z σ μ lam) x * christoffel5 g x lam α ρ +
            christoffel5 g x σ μ lam * pderiv5 ν (fun z => christoffel5 g z lam α ρ) x))) +
       (∑ lam : Fin 5, christoffel5 g x σ ν lam * riemann5 g x lam ρ α μ) -
       (∑ lam : Fin 5, christoffel5 g x lam ν ρ * riemann5 g x σ lam α μ)) = 0 := by
    unfold riemann5 Coordinate.riemann
    simp only [Fin.sum_univ_five]
    ring
  linarith [htor1, htor2, htor3, hrem]

/-- **Exact 5D Transverse Null-Geodesic Transport ODE for `π = ℒ_Z g`**:
On any open collar `U ⊆ ℝ⁵` where `L₀` is an affinely parameterized geodesic vector field
(`∇_{L₀} L₀ = 0`) and `π = lieDerivMetric5 Z g` satisfies the transverse null-geodesic gauge
`L₀^μ π_{μβ} = 0`:
1. `∇_{L₀} π_{ντ} = (∇_ν L₀^μ) π_{μτ} - (∇_τ L₀^μ) π_{μν} + 2 g_{τσ} b^σ_ν` where
   `b^σ_ν = L₀^ρ (ℒ_Z Γ)^σ_{νρ}`, and
2. `L₀^μ b^σ_μ = L₀^μ L₀^ρ (ℒ_Z Γ)^σ_{μρ} = 0` everywhere on `U`. -/
theorem transverse_geodesic_transport_lieDerivMetric5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L₀ : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec5 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 5, ∑ μ : Fin 5, L₀ z μ * lieDerivMetric5 Z g z μ β = 0) :
    (∀ x ∈ U, ∀ ν τ : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ =
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivMetric5 Z g x μ τ) -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * lieDerivMetric5 Z g x μ ν) +
        2 * ∑ σ : Fin 5, g x τ σ * transverseChristoffelDef5 Z L₀ g x σ ν) ∧
    (∀ x ∈ U, ∀ σ : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * transverseChristoffelDef5 Z L₀ g x σ μ = 0) := by
  exact Coordinate.transverseGeodesic_lieMetric_transport basisVec5
    (Z := fun z i => Z z i) (L₀ := fun z i => L₀ z i)
    hOpen hg (smoothComponent5 hZ) (smoothComponent5 hL₀) hSymm hdet
    (fun z hz ρ => covDerivVec5_zero_iff_covDerivVec10_5 (hL₀_geod z hz) ρ)
    hL₀_gauge


/-- **Exact 5D Transverse Null-Geodesic Transport ODE for `b^σ_ν = L₀^ρ (ℒ_Z Γ)^σ_{νρ}`**:
Whenever `∇_{L₀} L₀ = 0` and `L₀^μ b^σ_μ = 0` on `U` (which holds automatically in null-geodesic
gauge by `transverse_geodesic_transport_lieDerivMetric5`), `b^σ_ν` obeys the first-order covariant
transport ODE along `L₀` driven by `ℒ_Z Riem`:
`∇_{L₀} b^σ_ν + 2 (∇_ν L₀^μ) b^σ_μ = L₀^μ L₀^ρ (ℒ_Z Riem)^σ_{ρμν}`. -/
theorem transverse_geodesic_transport_lieDerivChristoffel5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L₀ : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec5 g L₀ L₀ z = 0)
    (hL₀_b_zero : ∀ z ∈ U, ∀ σ : Fin 5,
      ∑ μ : Fin 5, L₀ z μ * transverseChristoffelDef5 Z L₀ g z σ μ = 0) :
    ∀ x ∈ U, ∀ σ ν : Fin 5,
      (∑ μ : Fin 5, L₀ x μ * covDeriv11_5 g (transverseChristoffelDef5 Z L₀ g) x μ σ ν) +
      2 * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * transverseChristoffelDef5 Z L₀ g x σ μ) =
      ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ * lieDerivRiemann5 Z g x σ ρ μ ν := by
  have h := Coordinate.transverseGeodesic_lieConnection_transport basisVec5
    (Z := fun z i => Z z i) (L₀ := fun z i => L₀ z i)
    hOpen hg (smoothComponent5 hZ) (smoothComponent5 hL₀) hSymm hdet
    (fun z hz ρ => covDerivVec5_zero_iff_covDerivVec10_5 (hL₀_geod z hz) ρ)
    hL₀_b_zero
  simp_rw [Coordinate.coordinateCovariant11_components] at h
  exact h


end TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
