/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKVacuumCurvatureWave5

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


/-- General `(1, 3)` tensor Lie derivative `(ℒ_Z T)^σ_{ρμν}(x)`. Note that
`lieDeriv13_5 Z (riemann5 g) = lieDerivRiemann5 Z g` definitionally. -/
def lieDeriv13_5 (Z : VecField5)
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  (∑ c : Fin 5, Z x c * pderiv5 c (fun z => T z σ ρ μ ν) x) -
  (∑ c : Fin 5, T x c ρ μ ν * pderiv5 c (fun z => Z z σ) x) +
  (∑ c : Fin 5, T x σ c μ ν * pderiv5 ρ (fun z => Z z c) x) +
  (∑ c : Fin 5, T x σ ρ c ν * pderiv5 μ (fun z => Z z c) x) +
  (∑ c : Fin 5, T x σ ρ μ c * pderiv5 ν (fun z => Z z c) x)

/-- General `(1, 4)` tensor Lie derivative `(ℒ_Z S)_{α, σ, ρ, μ, ν}(x)` (`σ` contravariant,
`α, ρ, μ, ν` covariant, matching `covDeriv13_5`). -/
def lieDeriv14_5 (Z : VecField5)
    (S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (α σ ρ μ ν : Fin 5) : ℝ :=
  (∑ c : Fin 5, Z x c * pderiv5 c (fun z => S z α σ ρ μ ν) x) -
  (∑ c : Fin 5, S x α c ρ μ ν * pderiv5 c (fun z => Z z σ) x) +
  (∑ c : Fin 5, S x c σ ρ μ ν * pderiv5 α (fun z => Z z c) x) +
  (∑ c : Fin 5, S x α σ c μ ν * pderiv5 ρ (fun z => Z z c) x) +
  (∑ c : Fin 5, S x α σ ρ c ν * pderiv5 μ (fun z => Z z c) x) +
  (∑ c : Fin 5, S x α σ ρ μ c * pderiv5 ν (fun z => Z z c) x)

/-- General `(1, 5)` tensor Lie derivative `(ℒ_Z Q)_{β, α, σ, ρ, μ, ν}(x)` (`σ` contravariant,
`β, α, ρ, μ, ν` covariant, matching `covDeriv14_5`). -/
def lieDeriv15_5 (Z : VecField5)
    (Q : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (β α σ ρ μ ν : Fin 5) : ℝ :=
  (∑ c : Fin 5, Z x c * pderiv5 c (fun z => Q z β α σ ρ μ ν) x) -
  (∑ c : Fin 5, Q x β α c ρ μ ν * pderiv5 c (fun z => Z z σ) x) +
  (∑ c : Fin 5, Q x c α σ ρ μ ν * pderiv5 β (fun z => Z z c) x) +
  (∑ c : Fin 5, Q x β c σ ρ μ ν * pderiv5 α (fun z => Z z c) x) +
  (∑ c : Fin 5, Q x β α σ c μ ν * pderiv5 ρ (fun z => Z z c) x) +
  (∑ c : Fin 5, Q x β α σ ρ c ν * pderiv5 μ (fun z => Z z c) x) +
  (∑ c : Fin 5, Q x β α σ ρ μ c * pderiv5 ν (fun z => Z z c) x)

/-- Contravariant `(2, 0)` Lie derivative `(ℒ_Z G)^{βα}(x)`. -/
def lieDeriv20_5 (Z : VecField5)
    (G : Vec5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (β α : Fin 5) : ℝ :=
  (∑ c : Fin 5, Z x c * pderiv5 c (fun z => G z β α) x) -
  (∑ c : Fin 5, G x c α * pderiv5 c (fun z => Z z β) x) -
  (∑ c : Fin 5, G x β c * pderiv5 c (fun z => Z z α) x)

/-- Tensorial action `(B_α ⊙ T)^σ_{ρμν}` of a `(1, 2)` connection-deformation tensor `B` on a
`(1, 3)` tensor `T` (Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2). -/
def christoffelAct13_5
    (B : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (α σ ρ μ ν : Fin 5) : ℝ :=
  (∑ lam : Fin 5, B x σ α lam * T x lam ρ μ ν) -
  (∑ lam : Fin 5, B x lam α ρ * T x σ lam μ ν) -
  (∑ lam : Fin 5, B x lam α μ * T x σ ρ lam ν) -
  (∑ lam : Fin 5, B x lam α ν * T x σ ρ μ lam)

/-- Tensorial action `(B_β ⊙ S)_{α, σ, ρ, μ, ν}` of a `(1, 2)` connection-deformation tensor `B`
on a `(1, 4)` tensor `S` (Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2). -/
def christoffelAct14_5
    (B : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (β α σ ρ μ ν : Fin 5) : ℝ :=
  (∑ lam : Fin 5, B x σ β lam * S x α lam ρ μ ν) -
  (∑ lam : Fin 5, B x lam β α * S x lam σ ρ μ ν) -
  (∑ lam : Fin 5, B x lam β ρ * S x α σ lam μ ν) -
  (∑ lam : Fin 5, B x lam β μ * S x α σ ρ lam ν) -
  (∑ lam : Fin 5, B x lam β ν * S x α σ ρ μ lam)

/-- Bilinear Penrose `(1, 5)` curvature tensor `Q(R₁, R₂)_{β, α, σ, ρ, μ, ν}` governing the
algebraic right-hand side of `penrose_einstein_vacuum_riemann_wave_equation`. -/
def penroseQuadForm5
    (R₁ R₂ : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (β α σ ρ μ ν : Fin 5) : ℝ :=
  ((∑ lam : Fin 5, R₁ x σ lam β μ * R₂ x lam ρ ν α) -
   (∑ lam : Fin 5, R₁ x lam ρ β μ * R₂ x σ lam ν α) -
   (∑ lam : Fin 5, R₁ x lam ν β μ * R₂ x σ ρ lam α) -
   (∑ lam : Fin 5, R₁ x lam α β μ * R₂ x σ ρ ν lam)) +
  ((∑ lam : Fin 5, R₁ x σ lam β ν * R₂ x lam ρ α μ) -
   (∑ lam : Fin 5, R₁ x lam ρ β ν * R₂ x σ lam α μ) -
   (∑ lam : Fin 5, R₁ x lam α β ν * R₂ x σ ρ lam μ) -
   (∑ lam : Fin 5, R₁ x lam μ β ν * R₂ x σ ρ α lam))

/-- **Contravariant Inverse-Metric Lie-Derivative Identity**:
`(ℒ_Z g⁻¹)^{βα} = - ∑_{p, q} g^{β p} (ℒ_Z g)_{p q} g^{q α}`. -/
theorem lieDeriv20_inv_metric5_eq
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (β α : Fin 5) :
    lieDeriv20_5 Z (fun z b a => (g z)⁻¹ b a) x β α =
      - ∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ β p * lieDerivMetric5 Z g x p q * (g x)⁻¹ q α := by
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hdg_eq : ∀ c p q : Fin 5,
      pderiv5 c (fun z => g z p q) x =
        (∑ lam : Fin 5, christoffel5 g x lam c p * g x lam q) +
        (∑ lam : Fin 5, christoffel5 g x lam c q * g x p lam) := by
    intro c p q
    have h0 := covDerivSym2_5_metric_eq_zero hOpen hSymm hdet hx c p q
    unfold covDerivSym2_5 at h0
    linarith
  have hp_inv : ∀ c b a : Fin 5,
      pderiv5 c (fun z => (g z)⁻¹ b a) x =
        -(∑ lam : Fin 5, christoffel5 g x b c lam * (g x)⁻¹ lam a) -
         (∑ lam : Fin 5, christoffel5 g x a c lam * (g x)⁻¹ b lam) :=
    fun c b a => pderiv5_inv_metric5_eq hOpen hg hSymm hdet hx c b a
  unfold lieDeriv20_5 lieDerivMetric5
  simp_rw [hp_inv, hdg_eq]
  have hsplit :
      - ∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ β p *
          ((∑ c : Fin 5, Z x c *
            ((∑ lam : Fin 5, christoffel5 g x lam c p * g x lam q) +
             (∑ lam : Fin 5, christoffel5 g x lam c q * g x p lam))) +
           (∑ c : Fin 5, g x c q * pderiv5 p (fun z => Z z c) x) +
           (∑ c : Fin 5, g x p c * pderiv5 q (fun z => Z z c) x)) * (g x)⁻¹ q α =
      -(∑ c : Fin 5, ∑ p : Fin 5, ∑ lam : Fin 5,
          Z x c * (g x)⁻¹ β p * christoffel5 g x lam c p * ((g x * (g x)⁻¹) lam α)) -
       (∑ c : Fin 5, ∑ q : Fin 5, ∑ lam : Fin 5,
          Z x c * (((g x)⁻¹ * g x) β lam) * christoffel5 g x lam c q * (g x)⁻¹ q α) -
       (∑ p : Fin 5, ∑ c : Fin 5,
          (g x)⁻¹ β p * pderiv5 p (fun z => Z z c) x * ((g x * (g x)⁻¹) c α)) -
       (∑ q : Fin 5, ∑ c : Fin 5,
          (((g x)⁻¹ * g x) β c) * pderiv5 q (fun z => Z z c) x * (g x)⁻¹ q α) := by
    simp only [Matrix.mul_apply,sub_eq_add_neg,mul_add,add_mul,
      Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul]
    simp only [mul_assoc,mul_left_comm,mul_comm]
    abel_nf
    have hp1 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, ∑ x_4 : Fin 5, g x x_3 x_4 * ((g x)⁻¹ β x_2 * ((g x)⁻¹ x_4 α * (christoffel5 g x x_3 x_1 x_2 * (Z x).ofLp x_1)))) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, ∑ x_4 : Fin 5, g x x_4 x_2 * ((g x)⁻¹ β x_1 * ((g x)⁻¹ x_2 α * (christoffel5 g x x_4 x_3 x_1 * (Z x).ofLp x_3)))) := by
      conv_lhs =>
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        intro x_2
        arg 2
        intro x_1
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        intro x_2
        rw [Finset.sum_comm]
    have hp2 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, ∑ x_4 : Fin 5, g x x_4 x_3 * ((g x)⁻¹ β x_4 * ((g x)⁻¹ x_2 α * (christoffel5 g x x_3 x_1 x_2 * (Z x).ofLp x_1)))) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, ∑ x_4 : Fin 5, g x x_1 x_4 * ((g x)⁻¹ β x_1 * ((g x)⁻¹ x_2 α * (christoffel5 g x x_4 x_3 x_2 * (Z x).ofLp x_3)))) := by
      conv_lhs =>
        arg 2
        intro x_1
        arg 2
        intro x_2
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        intro x_1
        rw [Finset.sum_comm]
      conv_lhs =>
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2
        intro x_4
        rw [Finset.sum_comm]
    have hp3 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, g x x_2 x_3 * ((g x)⁻¹ β x_1 * ((g x)⁻¹ x_3 α * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x))) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, g x x_3 x_2 * ((g x)⁻¹ β x_1 * ((g x)⁻¹ x_2 α * pderiv5 x_1 (fun z => (Z z).ofLp x_3) x))) := by
      conv_lhs =>
        arg 2
        intro x_1
        rw [Finset.sum_comm]
    have hp4 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, g x x_3 x_2 * ((g x)⁻¹ β x_3 * ((g x)⁻¹ x_1 α * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x))) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, g x x_1 x_3 * ((g x)⁻¹ β x_1 * ((g x)⁻¹ x_2 α * pderiv5 x_2 (fun z => (Z z).ofLp x_3) x))) := by
      conv_lhs =>
        arg 2
        intro x_1
        rw [Finset.sum_comm]
      conv_lhs =>
        rw [Finset.sum_comm]
    simp only [hp1, hp2, hp3, hp4]
  rw [hsplit, hinv_r, hinv_l]
  have hs1 : (∑ c : Fin 5, ∑ p : Fin 5, ∑ lam : Fin 5,
      Z x c * (g x)⁻¹ β p * christoffel5 g x lam c p * (1 : Matrix (Fin 5) (Fin 5) ℝ) lam α) =
      ∑ c : Fin 5, ∑ p : Fin 5, Z x c * (g x)⁻¹ β p * christoffel5 g x α c p := by
    simp [Matrix.one_apply]
  have hs2 : (∑ c : Fin 5, ∑ q : Fin 5, ∑ lam : Fin 5,
      Z x c * (1 : Matrix (Fin 5) (Fin 5) ℝ) β lam * christoffel5 g x lam c q * (g x)⁻¹ q α) =
      ∑ c : Fin 5, ∑ q : Fin 5, Z x c * christoffel5 g x β c q * (g x)⁻¹ q α := by
    simp [Matrix.one_apply]
  have hs3 : (∑ p : Fin 5, ∑ c : Fin 5,
      (g x)⁻¹ β p * pderiv5 p (fun z => Z z c) x * (1 : Matrix (Fin 5) (Fin 5) ℝ) c α) =
      ∑ p : Fin 5, (g x)⁻¹ β p * pderiv5 p (fun z => Z z α) x := by
    simp [Matrix.one_apply]
  have hs5 : (∑ q : Fin 5, ∑ c : Fin 5,
      (1 : Matrix (Fin 5) (Fin 5) ℝ) β c * pderiv5 q (fun z => Z z c) x * (g x)⁻¹ q α) =
      ∑ q : Fin 5, pderiv5 q (fun z => Z z β) x * (g x)⁻¹ q α := by
    simp [Matrix.one_apply]
  rw [hs1, hs2, hs3, hs5]
  simp only [Fin.sum_univ_five]
  ring

/-- **Exact 5D Yano `(1, 3)` Lie–Covariant Derivative Commutator**
(Yano 1957, Ch. III; Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2):
`ℒ_Z (∇ T) - ∇ (ℒ_Z T) = (ℒ_Z Γ) ⊙ T`. -/
theorem lieDeriv14_covDeriv13_comm
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    {T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hT : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (α σ ρ μ ν : Fin 5) :
    lieDeriv14_5 Z (covDeriv13_5 g T) x α σ ρ μ ν -
      covDeriv13_5 g (lieDeriv13_5 Z T) x α σ ρ μ ν =
    christoffelAct13_5 (lieDerivChristoffel5 Z g) T x α σ ρ μ ν := by
  have hZ_coord := smoothComponent5 hZ
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hZd (a : Fin 5) := differentiableComponent5 hOpen hx (hZ_coord a)
  have hpZd (c a : Fin 5) := differentiablePartial5 hOpen hx (hZ_coord a) c
  have hTd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hT s r m n)
  have hpTd (c s r m n : Fin 5) := differentiablePartial5 hOpen hx (hT s r m n) c
  have hΓd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a b)
  have hd_covT : ∀ c : Fin 5,
      pderiv5 c (fun z => covDeriv13_5 g T z α σ ρ μ ν) x =
        pderiv5 c (pderiv5 α (fun z => T z σ ρ μ ν)) x +
        (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z σ α lam) x * T x lam ρ μ ν +
          christoffel5 g x σ α lam * pderiv5 c (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam α ρ) x * T x σ lam μ ν +
          christoffel5 g x lam α ρ * pderiv5 c (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam α μ) x * T x σ ρ lam ν +
          christoffel5 g x lam α μ * pderiv5 c (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam α ν) x * T x σ ρ μ lam +
          christoffel5 g x lam α ν * pderiv5 c (fun z => T z σ ρ μ lam) x)) := by
    intro c
    unfold covDeriv13_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z σ α lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd σ α lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam α ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam α μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam α ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv5_sub ((((hpTd α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 c,
        pderiv5_sub (((hpTd α σ ρ μ ν).fun_add hs1).fun_sub hs2) hs3 c,
        pderiv5_sub ((hpTd α σ ρ μ ν).fun_add hs1) hs2 c,
        pderiv5_add (hpTd α σ ρ μ ν) hs1 c,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z σ α lam * T z lam ρ μ ν)
          (fun lam _ => (hΓd σ α lam).fun_mul (hTd lam ρ μ ν)) c,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam α ρ * T z σ lam μ ν)
          (fun lam _ => (hΓd lam α ρ).fun_mul (hTd σ lam μ ν)) c,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam α μ * T z σ ρ lam ν)
          (fun lam _ => (hΓd lam α μ).fun_mul (hTd σ ρ lam ν)) c,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam α ν * T z σ ρ μ lam)
          (fun lam _ => (hΓd lam α ν).fun_mul (hTd σ ρ μ lam)) c]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd σ α lam) (hTd lam ρ μ ν) c
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam α ρ) (hTd σ lam μ ν) c
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam α μ) (hTd σ ρ lam ν) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam α ν) (hTd σ ρ μ lam) c
  have hd_lieT :
      pderiv5 α (fun z => lieDeriv13_5 Z T z σ ρ μ ν) x =
        (∑ c : Fin 5, (pderiv5 α (fun z => Z z c) x * pderiv5 c (fun z => T z σ ρ μ ν) x +
          Z x c * pderiv5 α (pderiv5 c (fun z => T z σ ρ μ ν)) x)) -
        (∑ c : Fin 5, (pderiv5 α (fun z => T z c ρ μ ν) x * pderiv5 c (fun z => Z z σ) x +
          T x c ρ μ ν * pderiv5 α (pderiv5 c (fun z => Z z σ)) x)) +
        (∑ c : Fin 5, (pderiv5 α (fun z => T z σ c μ ν) x * pderiv5 ρ (fun z => Z z c) x +
          T x σ c μ ν * pderiv5 α (pderiv5 ρ (fun z => Z z c)) x)) +
        (∑ c : Fin 5, (pderiv5 α (fun z => T z σ ρ c ν) x * pderiv5 μ (fun z => Z z c) x +
          T x σ ρ c ν * pderiv5 α (pderiv5 μ (fun z => Z z c)) x)) +
        (∑ c : Fin 5, (pderiv5 α (fun z => T z σ ρ μ c) x * pderiv5 ν (fun z => Z z c) x +
          T x σ ρ μ c * pderiv5 α (pderiv5 ν (fun z => Z z c)) x)) := by
    unfold lieDeriv13_5
    have ht1 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, Z z c * pderiv5 c (fun w => T w σ ρ μ ν) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hZd c).fun_mul (hpTd c σ ρ μ ν)
    have ht2 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, T z c ρ μ ν * pderiv5 c (fun w => Z w σ) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd c ρ μ ν).fun_mul (hpZd c σ)
    have ht3 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, T z σ c μ ν * pderiv5 ρ (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ c μ ν).fun_mul (hpZd ρ c)
    have ht4 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, T z σ ρ c ν * pderiv5 μ (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ ρ c ν).fun_mul (hpZd μ c)
    have ht5 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, T z σ ρ μ c * pderiv5 ν (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ ρ μ c).fun_mul (hpZd ν c)
    rw [pderiv5_add (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) ht5 α,
        pderiv5_add ((ht1.fun_sub ht2).fun_add ht3) ht4 α,
        pderiv5_add (ht1.fun_sub ht2) ht3 α,
        pderiv5_sub ht1 ht2 α,
        pderiv5_sum univ (f := fun c z => Z z c * pderiv5 c (fun w => T w σ ρ μ ν) z)
          (fun c _ => (hZd c).fun_mul (hpTd c σ ρ μ ν)) α,
        pderiv5_sum univ (f := fun c z => T z c ρ μ ν * pderiv5 c (fun w => Z w σ) z)
          (fun c _ => (hTd c ρ μ ν).fun_mul (hpZd c σ)) α,
        pderiv5_sum univ (f := fun c z => T z σ c μ ν * pderiv5 ρ (fun w => Z w c) z)
          (fun c _ => (hTd σ c μ ν).fun_mul (hpZd ρ c)) α,
        pderiv5_sum univ (f := fun c z => T z σ ρ c ν * pderiv5 μ (fun w => Z w c) z)
          (fun c _ => (hTd σ ρ c ν).fun_mul (hpZd μ c)) α,
        pderiv5_sum univ (f := fun c z => T z σ ρ μ c * pderiv5 ν (fun w => Z w c) z)
          (fun c _ => (hTd σ ρ μ c).fun_mul (hpZd ν c)) α]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hZd c) (hpTd c σ ρ μ ν) α
          · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hTd c ρ μ ν) (hpZd c σ) α
        · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hTd σ c μ ν) (hpZd ρ c) α
      · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hTd σ ρ c ν) (hpZd μ c) α
    · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hTd σ ρ μ c) (hpZd ν c) α
  unfold lieDeriv14_5
  simp_rw [hd_covT]
  unfold covDeriv13_5
  rw [hd_lieT]
  unfold lieDeriv13_5 christoffelAct13_5 lieDerivChristoffel5
  have hT_comm : ∀ c : Fin 5,
      pderiv5 c (pderiv5 α (fun z => T z σ ρ μ ν)) x =
      pderiv5 α (pderiv5 c (fun z => T z σ ρ μ ν)) x :=
    fun c => pderiv5_comm hOpen (hT σ ρ μ ν) hx c α
  simp_rw [hT_comm]
  simp only [sub_eq_add_neg,mul_add,add_mul,mul_neg,neg_mul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  abel_nf
  have hp1 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ μ ν * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => christoffel5 g z σ α x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ μ ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => christoffel5 g z σ α x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp2 : (∑ x_1 : Fin 5, ∑ i : Fin 5, christoffel5 g x σ α x_1 * ((Z x).ofLp i * pderiv5 i (fun z => T z x_1 ρ μ ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, christoffel5 g x σ α x_2 * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => T z x_2 ρ μ ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp3 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 μ ν * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => christoffel5 g z x_1 α ρ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 μ ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => christoffel5 g z x_2 α ρ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp4 : (∑ x_1 : Fin 5, ∑ i : Fin 5, christoffel5 g x x_1 α ρ * ((Z x).ofLp i * pderiv5 i (fun z => T z σ x_1 μ ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, christoffel5 g x x_2 α ρ * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => T z σ x_2 μ ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp5 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_1 ν * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => christoffel5 g z x_1 α μ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_2 ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => christoffel5 g z x_2 α μ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp6 : (∑ x_1 : Fin 5, ∑ i : Fin 5, christoffel5 g x x_1 α μ * ((Z x).ofLp i * pderiv5 i (fun z => T z σ ρ x_1 ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, christoffel5 g x x_2 α μ * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => T z σ ρ x_2 ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp7 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_1 * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => christoffel5 g z x_1 α ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_2 * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => christoffel5 g z x_2 α ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp8 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, christoffel5 g x x_1 α ν * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => T z σ ρ μ x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, christoffel5 g x x_2 α ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => T z σ ρ μ x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp9 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ μ ν * (christoffel5 g x x_2 α x_1 * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ μ ν * (christoffel5 g x x_1 α x_2 * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp10 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 x_1 μ ν * (christoffel5 g x x_1 α ρ * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 x_2 μ ν * (christoffel5 g x x_2 α ρ * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp11 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ x_1 ν * (christoffel5 g x x_1 α μ * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ x_2 ν * (christoffel5 g x x_2 α μ * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp12 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ μ x_1 * (christoffel5 g x x_1 α ν * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ μ x_2 * (christoffel5 g x x_2 α ν * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp13 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ μ ν * (christoffel5 g x σ x_2 x_1 * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ μ ν * (christoffel5 g x σ x_1 x_2 * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp14 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 μ ν * (christoffel5 g x x_1 x_2 ρ * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 μ ν * (christoffel5 g x x_2 x_1 ρ * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp15 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_1 ν * (christoffel5 g x x_1 x_2 μ * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_2 ν * (christoffel5 g x x_2 x_1 μ * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp16 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_1 * (christoffel5 g x x_1 x_2 ν * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_2 * (christoffel5 g x x_2 x_1 ν * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp17 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 x_2 μ ν * (christoffel5 g x σ α x_1 * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 x_1 μ ν * (christoffel5 g x σ α x_2 * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp18 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 μ ν * (christoffel5 g x x_1 α x_2 * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 μ ν * (christoffel5 g x x_2 α x_1 * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp19 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 x_1 ν * (christoffel5 g x x_1 α μ * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 x_2 ν * (christoffel5 g x x_2 α μ * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp20 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 μ x_1 * (christoffel5 g x x_1 α ν * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 μ x_2 * (christoffel5 g x x_2 α ν * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp21 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ x_2 ν * (christoffel5 g x σ α x_1 * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ x_1 ν * (christoffel5 g x σ α x_2 * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp22 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 x_2 ν * (christoffel5 g x x_1 α ρ * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 x_1 ν * (christoffel5 g x x_2 α ρ * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp23 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_1 ν * (christoffel5 g x x_1 α x_2 * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_2 ν * (christoffel5 g x x_2 α x_1 * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp24 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_2 x_1 * (christoffel5 g x x_1 α ν * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_1 x_2 * (christoffel5 g x x_2 α ν * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp25 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ μ x_2 * (christoffel5 g x σ α x_1 * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ μ x_1 * (christoffel5 g x σ α x_2 * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp26 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 μ x_2 * (christoffel5 g x x_1 α ρ * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 μ x_1 * (christoffel5 g x x_2 α ρ * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp27 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_1 x_2 * (christoffel5 g x x_1 α μ * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_2 x_1 * (christoffel5 g x x_2 α μ * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp28 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_1 * (christoffel5 g x x_1 α x_2 * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_2 * (christoffel5 g x x_2 α x_1 * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp29 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_1 ρ μ ν * (christoffel5 g x σ α x_2 * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x x_2 ρ μ ν * (christoffel5 g x σ α x_1 * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp30 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_1 μ ν * (christoffel5 g x x_2 α ρ * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ x_2 μ ν * (christoffel5 g x x_1 α ρ * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp31 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_2 ν * (christoffel5 g x x_1 α μ * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ x_1 ν * (christoffel5 g x x_2 α μ * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp32 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_2 * (christoffel5 g x x_1 α ν * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, T x σ ρ μ x_1 * (christoffel5 g x x_2 α ν * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  simp only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hp20, hp21, hp22, hp23, hp24, hp25, hp26, hp27, hp28, hp29, hp30, hp31, hp32]
  abel

private lemma pderiv5_covDeriv14_eq
    {g : Sym2Field5} {S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ} {x : Vec5}
    (hSd : ∀ a s r m n : Fin 5, DifferentiableAt ℝ (fun z => S z a s r m n) x)
    (hpSd : ∀ c a s r m n : Fin 5, DifferentiableAt ℝ (pderiv5 c (fun z => S z a s r m n)) x)
    (hΓd : ∀ s a b : Fin 5, DifferentiableAt ℝ (fun z => christoffel5 g z s a b) x)
    (c β α σ ρ μ ν : Fin 5) :
    pderiv5 c (fun z => covDeriv14_5 g S z β α σ ρ μ ν) x =
      pderiv5 c (pderiv5 β (fun z => S z α σ ρ μ ν)) x +
      (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z σ β lam) x * S x α lam ρ μ ν +
        christoffel5 g x σ β lam * pderiv5 c (fun z => S z α lam ρ μ ν) x)) -
      (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam β α) x * S x lam σ ρ μ ν +
        christoffel5 g x lam β α * pderiv5 c (fun z => S z lam σ ρ μ ν) x)) -
      (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam β ρ) x * S x α σ lam μ ν +
        christoffel5 g x lam β ρ * pderiv5 c (fun z => S z α σ lam μ ν) x)) -
      (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam β μ) x * S x α σ ρ lam ν +
        christoffel5 g x lam β μ * pderiv5 c (fun z => S z α σ ρ lam ν) x)) -
      (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam β ν) x * S x α σ ρ μ lam +
        christoffel5 g x lam β ν * pderiv5 c (fun z => S z α σ ρ μ lam) x)) := by
  unfold covDeriv14_5
  have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z σ β lam * S z α lam ρ μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd σ β lam).fun_mul (hSd α lam ρ μ ν)
  have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam β α * S z lam σ ρ μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β α).fun_mul (hSd lam σ ρ μ ν)
  have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam β ρ * S z α σ lam μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β ρ).fun_mul (hSd α σ lam μ ν)
  have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam β μ * S z α σ ρ lam ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β μ).fun_mul (hSd α σ ρ lam ν)
  have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam β ν * S z α σ ρ μ lam) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β ν).fun_mul (hSd α σ ρ μ lam)
  rw [pderiv5_sub (((((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3).fun_sub hs4) hs5 c,
      pderiv5_sub ((((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 c,
      pderiv5_sub (((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2) hs3 c,
      pderiv5_sub ((hpSd β α σ ρ μ ν).fun_add hs1) hs2 c,
      pderiv5_add (hpSd β α σ ρ μ ν) hs1 c,
      pderiv5_sum univ (f := fun lam z => christoffel5 g z σ β lam * S z α lam ρ μ ν)
        (fun lam _ => (hΓd σ β lam).fun_mul (hSd α lam ρ μ ν)) c,
      pderiv5_sum univ (f := fun lam z => christoffel5 g z lam β α * S z lam σ ρ μ ν)
        (fun lam _ => (hΓd lam β α).fun_mul (hSd lam σ ρ μ ν)) c,
      pderiv5_sum univ (f := fun lam z => christoffel5 g z lam β ρ * S z α σ lam μ ν)
        (fun lam _ => (hΓd lam β ρ).fun_mul (hSd α σ lam μ ν)) c,
      pderiv5_sum univ (f := fun lam z => christoffel5 g z lam β μ * S z α σ ρ lam ν)
        (fun lam _ => (hΓd lam β μ).fun_mul (hSd α σ ρ lam ν)) c,
      pderiv5_sum univ (f := fun lam z => christoffel5 g z lam β ν * S z α σ ρ μ lam)
        (fun lam _ => (hΓd lam β ν).fun_mul (hSd α σ ρ μ lam)) c]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd σ β lam) (hSd α lam ρ μ ν) c
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam β α) (hSd lam σ ρ μ ν) c
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam β ρ) (hSd α σ lam μ ν) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam β μ) (hSd α σ ρ lam ν) c
  · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam β ν) (hSd α σ ρ μ lam) c

private lemma pderiv5_lieDeriv14_eq
    {Z : VecField5} {S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ} {x : Vec5}
    (hZd : ∀ a : Fin 5, DifferentiableAt ℝ (fun z => Z z a) x)
    (hpZd : ∀ c a : Fin 5, DifferentiableAt ℝ (pderiv5 c (fun z => Z z a)) x)
    (hSd : ∀ a s r m n : Fin 5, DifferentiableAt ℝ (fun z => S z a s r m n) x)
    (hpSd : ∀ c a s r m n : Fin 5, DifferentiableAt ℝ (pderiv5 c (fun z => S z a s r m n)) x)
    (β α σ ρ μ ν : Fin 5) :
    pderiv5 β (fun z => lieDeriv14_5 Z S z α σ ρ μ ν) x =
      (∑ c : Fin 5, (pderiv5 β (fun z => Z z c) x * pderiv5 c (fun z => S z α σ ρ μ ν) x +
        Z x c * pderiv5 β (pderiv5 c (fun z => S z α σ ρ μ ν)) x)) -
      (∑ c : Fin 5, (pderiv5 β (fun z => S z α c ρ μ ν) x * pderiv5 c (fun z => Z z σ) x +
        S x α c ρ μ ν * pderiv5 β (pderiv5 c (fun z => Z z σ)) x)) +
      (∑ c : Fin 5, (pderiv5 β (fun z => S z c σ ρ μ ν) x * pderiv5 α (fun z => Z z c) x +
        S x c σ ρ μ ν * pderiv5 β (pderiv5 α (fun z => Z z c)) x)) +
      (∑ c : Fin 5, (pderiv5 β (fun z => S z α σ c μ ν) x * pderiv5 ρ (fun z => Z z c) x +
        S x α σ c μ ν * pderiv5 β (pderiv5 ρ (fun z => Z z c)) x)) +
      (∑ c : Fin 5, (pderiv5 β (fun z => S z α σ ρ c ν) x * pderiv5 μ (fun z => Z z c) x +
        S x α σ ρ c ν * pderiv5 β (pderiv5 μ (fun z => Z z c)) x)) +
      (∑ c : Fin 5, (pderiv5 β (fun z => S z α σ ρ μ c) x * pderiv5 ν (fun z => Z z c) x +
        S x α σ ρ μ c * pderiv5 β (pderiv5 ν (fun z => Z z c)) x)) := by
  unfold lieDeriv14_5
  have ht1 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, Z z c * pderiv5 c (fun w => S w α σ ρ μ ν) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hZd c).fun_mul (hpSd c α σ ρ μ ν)
  have ht2 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, S z α c ρ μ ν * pderiv5 c (fun w => Z w σ) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α c ρ μ ν).fun_mul (hpZd c σ)
  have ht3 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, S z c σ ρ μ ν * pderiv5 α (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd c σ ρ μ ν).fun_mul (hpZd α c)
  have ht4 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, S z α σ c μ ν * pderiv5 ρ (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ c μ ν).fun_mul (hpZd ρ c)
  have ht5 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, S z α σ ρ c ν * pderiv5 μ (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ ρ c ν).fun_mul (hpZd μ c)
  have ht6 : DifferentiableAt ℝ (fun z => ∑ c : Fin 5, S z α σ ρ μ c * pderiv5 ν (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ ρ μ c).fun_mul (hpZd ν c)
  rw [pderiv5_add ((((ht1.fun_sub ht2).fun_add ht3).fun_add ht4).fun_add ht5) ht6 β,
      pderiv5_add (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) ht5 β,
      pderiv5_add ((ht1.fun_sub ht2).fun_add ht3) ht4 β,
      pderiv5_add (ht1.fun_sub ht2) ht3 β,
      pderiv5_sub ht1 ht2 β,
      pderiv5_sum univ (f := fun c z => Z z c * pderiv5 c (fun w => S w α σ ρ μ ν) z)
        (fun c _ => (hZd c).fun_mul (hpSd c α σ ρ μ ν)) β,
      pderiv5_sum univ (f := fun c z => S z α c ρ μ ν * pderiv5 c (fun w => Z w σ) z)
        (fun c _ => (hSd α c ρ μ ν).fun_mul (hpZd c σ)) β,
      pderiv5_sum univ (f := fun c z => S z c σ ρ μ ν * pderiv5 α (fun w => Z w c) z)
        (fun c _ => (hSd c σ ρ μ ν).fun_mul (hpZd α c)) β,
      pderiv5_sum univ (f := fun c z => S z α σ c μ ν * pderiv5 ρ (fun w => Z w c) z)
        (fun c _ => (hSd α σ c μ ν).fun_mul (hpZd ρ c)) β,
      pderiv5_sum univ (f := fun c z => S z α σ ρ c ν * pderiv5 μ (fun w => Z w c) z)
        (fun c _ => (hSd α σ ρ c ν).fun_mul (hpZd μ c)) β,
      pderiv5_sum univ (f := fun c z => S z α σ ρ μ c * pderiv5 ν (fun w => Z w c) z)
        (fun c _ => (hSd α σ ρ μ c).fun_mul (hpZd ν c)) β]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hZd c) (hpSd c α σ ρ μ ν) β
          · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hSd α c ρ μ ν) (hpZd c σ) β
        · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hSd c σ ρ μ ν) (hpZd α c) β
      · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hSd α σ c μ ν) (hpZd ρ c) β
    · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hSd α σ ρ c ν) (hpZd μ c) β
  · refine Finset.sum_congr rfl fun c _ => pderiv5_mul (hSd α σ ρ μ c) (hpZd ν c) β

private lemma lieDeriv15_covDeriv14_part1
    (Z : VecField5) (S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (Γ : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (x : Vec5) (β α σ ρ μ ν : Fin 5) :
    (∑ c : Fin 5, Z x c * (pderiv5 β (pderiv5 c (fun z => S z α σ ρ μ ν)) x +
      (∑ lam : Fin 5, (pderiv5 c (fun z => Γ z σ β lam) x * S x α lam ρ μ ν +
        Γ x σ β lam * pderiv5 c (fun z => S z α lam ρ μ ν) x)) -
      (∑ lam : Fin 5, (pderiv5 c (fun z => Γ z lam β α) x * S x lam σ ρ μ ν +
        Γ x lam β α * pderiv5 c (fun z => S z lam σ ρ μ ν) x)))) -
    (∑ c : Fin 5, (pderiv5 β (fun z => S z α c ρ μ ν) x +
      (∑ lam : Fin 5, Γ x c β lam * S x α lam ρ μ ν) -
      (∑ lam : Fin 5, Γ x lam β α * S x lam c ρ μ ν)) * pderiv5 c (fun z => Z z σ) x) +
    (∑ c : Fin 5, (pderiv5 c (fun z => S z α σ ρ μ ν) x +
      (∑ lam : Fin 5, Γ x σ c lam * S x α lam ρ μ ν) -
      (∑ lam : Fin 5, Γ x lam c α * S x lam σ ρ μ ν)) * pderiv5 β (fun z => Z z c) x) +
    (∑ c : Fin 5, (pderiv5 β (fun z => S z c σ ρ μ ν) x +
      (∑ lam : Fin 5, Γ x σ β lam * S x c lam ρ μ ν) -
      (∑ lam : Fin 5, Γ x lam β c * S x lam σ ρ μ ν)) * pderiv5 α (fun z => Z z c) x) +
    (∑ c : Fin 5, (pderiv5 β (fun z => S z α σ c μ ν) x +
      (∑ lam : Fin 5, Γ x σ β lam * S x α lam c μ ν) -
      (∑ lam : Fin 5, Γ x lam β α * S x lam σ c μ ν)) * pderiv5 ρ (fun z => Z z c) x) +
    (∑ c : Fin 5, (pderiv5 β (fun z => S z α σ ρ c ν) x +
      (∑ lam : Fin 5, Γ x σ β lam * S x α lam ρ c ν) -
      (∑ lam : Fin 5, Γ x lam β α * S x lam σ ρ c ν)) * pderiv5 μ (fun z => Z z c) x) +
    (∑ c : Fin 5, (pderiv5 β (fun z => S z α σ ρ μ c) x +
      (∑ lam : Fin 5, Γ x σ β lam * S x α lam ρ μ c) -
      (∑ lam : Fin 5, Γ x lam β α * S x lam σ ρ μ c)) * pderiv5 ν (fun z => Z z c) x) -
    (((∑ c : Fin 5, (pderiv5 β (fun z => Z z c) x * pderiv5 c (fun z => S z α σ ρ μ ν) x +
        Z x c * pderiv5 β (pderiv5 c (fun z => S z α σ ρ μ ν)) x)) -
      (∑ c : Fin 5, (pderiv5 β (fun z => S z α c ρ μ ν) x * pderiv5 c (fun z => Z z σ) x +
        S x α c ρ μ ν * pderiv5 β (pderiv5 c (fun z => Z z σ)) x)) +
      (∑ c : Fin 5, (pderiv5 β (fun z => S z c σ ρ μ ν) x * pderiv5 α (fun z => Z z c) x +
        S x c σ ρ μ ν * pderiv5 β (pderiv5 α (fun z => Z z c)) x)) +
      (∑ c : Fin 5, pderiv5 β (fun z => S z α σ c μ ν) x * pderiv5 ρ (fun z => Z z c) x) +
      (∑ c : Fin 5, pderiv5 β (fun z => S z α σ ρ c ν) x * pderiv5 μ (fun z => Z z c) x) +
      (∑ c : Fin 5, pderiv5 β (fun z => S z α σ ρ μ c) x * pderiv5 ν (fun z => Z z c) x)) +
     (∑ lam : Fin 5, Γ x σ β lam *
       ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => S z α lam ρ μ ν) x) -
        (∑ c : Fin 5, S x α c ρ μ ν * pderiv5 c (fun z => Z z lam) x) +
        (∑ c : Fin 5, S x c lam ρ μ ν * pderiv5 α (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α lam c μ ν * pderiv5 ρ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α lam ρ c ν * pderiv5 μ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α lam ρ μ c * pderiv5 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 5, Γ x lam β α *
       ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => S z lam σ ρ μ ν) x) -
        (∑ c : Fin 5, S x lam c ρ μ ν * pderiv5 c (fun z => Z z σ) x) +
        (∑ c : Fin 5, S x c σ ρ μ ν * pderiv5 lam (fun z => Z z c) x) +
        (∑ c : Fin 5, S x lam σ c μ ν * pderiv5 ρ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x lam σ ρ c ν * pderiv5 μ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x lam σ ρ μ c * pderiv5 ν (fun z => Z z c) x)))) =
    (∑ lam : Fin 5,
      ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => Γ z σ β lam) x) -
       (∑ c : Fin 5, Γ x c β lam * pderiv5 c (fun z => Z z σ) x) +
       (∑ c : Fin 5, Γ x σ c lam * pderiv5 β (fun z => Z z c) x) +
       (∑ c : Fin 5, Γ x σ β c * pderiv5 lam (fun z => Z z c) x) +
       pderiv5 β (pderiv5 lam (fun z => Z z σ)) x) * S x α lam ρ μ ν) -
    (∑ lam : Fin 5,
      ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => Γ z lam β α) x) -
       (∑ c : Fin 5, Γ x c β α * pderiv5 c (fun z => Z z lam) x) +
       (∑ c : Fin 5, Γ x lam c α * pderiv5 β (fun z => Z z c) x) +
       (∑ c : Fin 5, Γ x lam β c * pderiv5 α (fun z => Z z c) x) +
       pderiv5 β (pderiv5 α (fun z => Z z lam)) x) * S x lam σ ρ μ ν) := by
  simp only [Fin.sum_univ_five]; ring

private lemma lieDeriv15_covDeriv14_part2
    (Z : VecField5) (S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (Γ : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ) (x : Vec5) (β α σ ρ μ ν : Fin 5) :
    (∑ c : Fin 5, Z x c * (
      -(∑ lam : Fin 5, (pderiv5 c (fun z => Γ z lam β ρ) x * S x α σ lam μ ν +
         Γ x lam β ρ * pderiv5 c (fun z => S z α σ lam μ ν) x)) -
       (∑ lam : Fin 5, (pderiv5 c (fun z => Γ z lam β μ) x * S x α σ ρ lam ν +
         Γ x lam β μ * pderiv5 c (fun z => S z α σ ρ lam ν) x)) -
       (∑ lam : Fin 5, (pderiv5 c (fun z => Γ z lam β ν) x * S x α σ ρ μ lam +
         Γ x lam β ν * pderiv5 c (fun z => S z α σ ρ μ lam) x)))) -
    (∑ c : Fin 5, (
      -(∑ lam : Fin 5, Γ x lam β ρ * S x α c lam μ ν) -
       (∑ lam : Fin 5, Γ x lam β μ * S x α c ρ lam ν) -
       (∑ lam : Fin 5, Γ x lam β ν * S x α c ρ μ lam)) * pderiv5 c (fun z => Z z σ) x) +
    (∑ c : Fin 5, (
      -(∑ lam : Fin 5, Γ x lam c ρ * S x α σ lam μ ν) -
       (∑ lam : Fin 5, Γ x lam c μ * S x α σ ρ lam ν) -
       (∑ lam : Fin 5, Γ x lam c ν * S x α σ ρ μ lam)) * pderiv5 β (fun z => Z z c) x) +
    (∑ c : Fin 5, (
      -(∑ lam : Fin 5, Γ x lam β ρ * S x c σ lam μ ν) -
       (∑ lam : Fin 5, Γ x lam β μ * S x c σ ρ lam ν) -
       (∑ lam : Fin 5, Γ x lam β ν * S x c σ ρ μ lam)) * pderiv5 α (fun z => Z z c) x) +
    (∑ c : Fin 5, (
      -(∑ lam : Fin 5, Γ x lam β c * S x α σ lam μ ν) -
       (∑ lam : Fin 5, Γ x lam β μ * S x α σ c lam ν) -
       (∑ lam : Fin 5, Γ x lam β ν * S x α σ c μ lam)) * pderiv5 ρ (fun z => Z z c) x) +
    (∑ c : Fin 5, (
      -(∑ lam : Fin 5, Γ x lam β ρ * S x α σ lam c ν) -
       (∑ lam : Fin 5, Γ x lam β c * S x α σ ρ lam ν) -
       (∑ lam : Fin 5, Γ x lam β ν * S x α σ ρ c lam)) * pderiv5 μ (fun z => Z z c) x) +
    (∑ c : Fin 5, (
      -(∑ lam : Fin 5, Γ x lam β ρ * S x α σ lam μ c) -
       (∑ lam : Fin 5, Γ x lam β μ * S x α σ ρ lam c) -
       (∑ lam : Fin 5, Γ x lam β c * S x α σ ρ μ lam)) * pderiv5 ν (fun z => Z z c) x) -
    ((∑ c : Fin 5, S x α σ c μ ν * pderiv5 β (pderiv5 ρ (fun z => Z z c)) x) +
     (∑ c : Fin 5, S x α σ ρ c ν * pderiv5 β (pderiv5 μ (fun z => Z z c)) x) +
     (∑ c : Fin 5, S x α σ ρ μ c * pderiv5 β (pderiv5 ν (fun z => Z z c)) x) -
     (∑ lam : Fin 5, Γ x lam β ρ *
       ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => S z α σ lam μ ν) x) -
        (∑ c : Fin 5, S x α c lam μ ν * pderiv5 c (fun z => Z z σ) x) +
        (∑ c : Fin 5, S x c σ lam μ ν * pderiv5 α (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ c μ ν * pderiv5 lam (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ lam c ν * pderiv5 μ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ lam μ c * pderiv5 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 5, Γ x lam β μ *
       ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => S z α σ ρ lam ν) x) -
        (∑ c : Fin 5, S x α c ρ lam ν * pderiv5 c (fun z => Z z σ) x) +
        (∑ c : Fin 5, S x c σ ρ lam ν * pderiv5 α (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ c lam ν * pderiv5 ρ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ ρ c ν * pderiv5 lam (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ ρ lam c * pderiv5 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 5, Γ x lam β ν *
       ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => S z α σ ρ μ lam) x) -
        (∑ c : Fin 5, S x α c ρ μ lam * pderiv5 c (fun z => Z z σ) x) +
        (∑ c : Fin 5, S x c σ ρ μ lam * pderiv5 α (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ c μ lam * pderiv5 ρ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ ρ c lam * pderiv5 μ (fun z => Z z c) x) +
        (∑ c : Fin 5, S x α σ ρ μ c * pderiv5 lam (fun z => Z z c) x)))) =
    -(∑ lam : Fin 5,
      ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => Γ z lam β ρ) x) -
       (∑ c : Fin 5, Γ x c β ρ * pderiv5 c (fun z => Z z lam) x) +
       (∑ c : Fin 5, Γ x lam c ρ * pderiv5 β (fun z => Z z c) x) +
       (∑ c : Fin 5, Γ x lam β c * pderiv5 ρ (fun z => Z z c) x) +
       pderiv5 β (pderiv5 ρ (fun z => Z z lam)) x) * S x α σ lam μ ν) -
     (∑ lam : Fin 5,
      ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => Γ z lam β μ) x) -
       (∑ c : Fin 5, Γ x c β μ * pderiv5 c (fun z => Z z lam) x) +
       (∑ c : Fin 5, Γ x lam c μ * pderiv5 β (fun z => Z z c) x) +
       (∑ c : Fin 5, Γ x lam β c * pderiv5 μ (fun z => Z z c) x) +
       pderiv5 β (pderiv5 μ (fun z => Z z lam)) x) * S x α σ ρ lam ν) -
     (∑ lam : Fin 5,
      ((∑ c : Fin 5, Z x c * pderiv5 c (fun z => Γ z lam β ν) x) -
       (∑ c : Fin 5, Γ x c β ν * pderiv5 c (fun z => Z z lam) x) +
       (∑ c : Fin 5, Γ x lam c ν * pderiv5 β (fun z => Z z c) x) +
       (∑ c : Fin 5, Γ x lam β c * pderiv5 ν (fun z => Z z c) x) +
       pderiv5 β (pderiv5 ν (fun z => Z z lam)) x) * S x α σ ρ μ lam) := by
  simp only [sub_eq_add_neg,mul_add,add_mul,mul_neg,neg_mul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  abel_nf
  have hp1 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 μ ν * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => Γ z x_1 β ρ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 μ ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => Γ z x_2 β ρ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp2 : (∑ x_1 : Fin 5, ∑ i : Fin 5, Γ x x_1 β ρ * ((Z x).ofLp i * pderiv5 i (fun z => S z α σ x_1 μ ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, Γ x x_2 β ρ * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => S z α σ x_2 μ ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp3 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_1 ν * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => Γ z x_1 β μ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_2 ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => Γ z x_2 β μ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp4 : (∑ x_1 : Fin 5, ∑ i : Fin 5, Γ x x_1 β μ * ((Z x).ofLp i * pderiv5 i (fun z => S z α σ ρ x_1 ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, Γ x x_2 β μ * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => S z α σ ρ x_2 ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp5 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_1 * ((Z x).ofLp x_2 * pderiv5 x_2 (fun z => Γ z x_1 β ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_2 * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => Γ z x_2 β ν) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp6 : (∑ x_1 : Fin 5, ∑ i : Fin 5, Γ x x_1 β ν * ((Z x).ofLp i * pderiv5 i (fun z => S z α σ ρ μ x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, Γ x x_2 β ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => S z α σ ρ μ x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp7 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α x_2 x_1 μ ν * (Γ x x_1 β ρ * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α x_1 x_2 μ ν * (Γ x x_2 β ρ * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp8 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α x_2 ρ x_1 ν * (Γ x x_1 β μ * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α x_1 ρ x_2 ν * (Γ x x_2 β μ * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp9 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α x_2 ρ μ x_1 * (Γ x x_1 β ν * pderiv5 x_2 (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α x_1 ρ μ x_2 * (Γ x x_2 β ν * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp10 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 μ ν * (Γ x x_1 x_2 ρ * pderiv5 β (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 μ ν * (Γ x x_2 x_1 ρ * pderiv5 β (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp11 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_1 ν * (Γ x x_1 x_2 μ * pderiv5 β (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_2 ν * (Γ x x_2 x_1 μ * pderiv5 β (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp12 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_1 * (Γ x x_1 x_2 ν * pderiv5 β (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_2 * (Γ x x_2 x_1 ν * pderiv5 β (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp13 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x x_2 σ x_1 μ ν * (Γ x x_1 β ρ * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x x_1 σ x_2 μ ν * (Γ x x_2 β ρ * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp14 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x x_2 σ ρ x_1 ν * (Γ x x_1 β μ * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x x_1 σ ρ x_2 ν * (Γ x x_2 β μ * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp15 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x x_2 σ ρ μ x_1 * (Γ x x_1 β ν * pderiv5 α (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x x_1 σ ρ μ x_2 * (Γ x x_2 β ν * pderiv5 α (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp16 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 μ ν * (Γ x x_1 β x_2 * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 μ ν * (Γ x x_2 β x_1 * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp17 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 x_1 ν * (Γ x x_1 β μ * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 x_2 ν * (Γ x x_2 β μ * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp18 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 μ x_1 * (Γ x x_1 β ν * pderiv5 ρ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 μ x_2 * (Γ x x_2 β ν * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp19 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 x_2 ν * (Γ x x_1 β ρ * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 x_1 ν * (Γ x x_2 β ρ * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp20 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_1 ν * (Γ x x_1 β x_2 * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_2 ν * (Γ x x_2 β x_1 * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp21 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_2 x_1 * (Γ x x_1 β ν * pderiv5 μ (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_1 x_2 * (Γ x x_2 β ν * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp22 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 μ x_2 * (Γ x x_1 β ρ * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 μ x_1 * (Γ x x_2 β ρ * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp23 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_1 x_2 * (Γ x x_1 β μ * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_2 x_1 * (Γ x x_2 β μ * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp24 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_1 * (Γ x x_1 β x_2 * pderiv5 ν (fun z => (Z z).ofLp x_2) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_2 * (Γ x x_2 β x_1 * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp25 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_1 μ ν * (Γ x x_2 β ρ * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ x_2 μ ν * (Γ x x_1 β ρ * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp26 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_1 ν * (Γ x x_2 β μ * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ x_2 ν * (Γ x x_1 β μ * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp27 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_1 * (Γ x x_2 β ν * pderiv5 x_2 (fun z => (Z z).ofLp x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, S x α σ ρ μ x_2 * (Γ x x_1 β ν * pderiv5 x_1 (fun z => (Z z).ofLp x_2) x)) := by
    conv_lhs =>
      rw [Finset.sum_comm]
  simp only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11, hp12, hp13, hp14, hp15, hp16, hp17, hp18, hp19, hp20, hp21, hp22, hp23, hp24, hp25, hp26, hp27]
  abel

/-- **Exact 5D Yano `(1, 4)` Lie–Covariant Derivative Commutator**
(Yano 1957, Ch. III; Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2):
`ℒ_Z (∇ S) - ∇ (ℒ_Z S) = (ℒ_Z Γ) ⊙ S`. -/
theorem lieDeriv15_covDeriv14_comm
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5}
    {S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hS : ∀ a s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (β α σ ρ μ ν : Fin 5) :
    lieDeriv15_5 Z (covDeriv14_5 g S) x β α σ ρ μ ν -
      covDeriv14_5 g (lieDeriv14_5 Z S) x β α σ ρ μ ν =
    christoffelAct14_5 (lieDerivChristoffel5 Z g) S x β α σ ρ μ ν := by
  have hZ_coord := smoothComponent5 hZ
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hZd (a : Fin 5) := differentiableComponent5 hOpen hx (hZ_coord a)
  have hpZd (c a : Fin 5) := differentiablePartial5 hOpen hx (hZ_coord a) c
  have hSd (a s r m n : Fin 5) := differentiableComponent5 hOpen hx (hS a s r m n)
  have hpSd (c a s r m n : Fin 5) := differentiablePartial5 hOpen hx (hS a s r m n) c
  have hΓd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a b)
  have hS_comm : ∀ c : Fin 5,
      pderiv5 c (pderiv5 β (fun z => S z α σ ρ μ ν)) x =
      pderiv5 β (pderiv5 c (fun z => S z α σ ρ μ ν)) x :=
    fun c => pderiv5_comm hOpen (hS α σ ρ μ ν) hx c β
  unfold lieDeriv15_5
  simp_rw [pderiv5_covDeriv14_eq hSd hpSd hΓd _ β α σ ρ μ ν, hS_comm]
  unfold covDeriv14_5
  rw [pderiv5_lieDeriv14_eq hZd hpZd hSd hpSd β α σ ρ μ ν]
  unfold lieDeriv14_5 christoffelAct14_5 lieDerivChristoffel5
  generalize christoffel5 g = Γ
  have hadd_parts := congrArg₂ (· + ·)
    (lieDeriv15_covDeriv14_part1 Z S Γ x β α σ ρ μ ν)
    (lieDeriv15_covDeriv14_part2 Z S Γ x β α σ ρ μ ν)
  convert hadd_parts using 1
  · simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, neg_add_rev, neg_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  · abel

/-- **Covariant Leibniz Rule for `christoffelAct13_5`**:
`∇_β (B_α ⊙ T) = (∇_β B)_α ⊙ T + B_α ⊙ (∇_β T)`. -/
theorem covDeriv14_christoffelAct13_eq
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {B : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    {T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hB : ∀ s a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B z s a b) U)
    (hT : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    {x : Vec5} (hx : x ∈ U) (β α σ ρ μ ν : Fin 5) :
    covDeriv14_5 g (christoffelAct13_5 B T) x β α σ ρ μ ν =
      christoffelAct13_5 (fun z s a l => covDeriv12_5 g B z β s a l) T x α σ ρ μ ν +
      christoffelAct13_5 B (fun z s r m n => covDeriv13_5 g T z β s r m n) x α σ ρ μ ν := by
  have hBd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hB s a b)
  have hTd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hT s r m n)
  have hp_act :
      pderiv5 β (fun z => christoffelAct13_5 B T z α σ ρ μ ν) x =
        (∑ lam : Fin 5, (pderiv5 β (fun z => B z σ α lam) x * T x lam ρ μ ν +
          B x σ α lam * pderiv5 β (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 β (fun z => B z lam α ρ) x * T x σ lam μ ν +
          B x lam α ρ * pderiv5 β (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 β (fun z => B z lam α μ) x * T x σ ρ lam ν +
          B x lam α μ * pderiv5 β (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 5, (pderiv5 β (fun z => B z lam α ν) x * T x σ ρ μ lam +
          B x lam α ν * pderiv5 β (fun z => T z σ ρ μ lam) x)) := by
    unfold christoffelAct13_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, B z σ α lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd σ α lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, B z lam α ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, B z lam α μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α μ).fun_mul (hTd σ ρ lam ν)
    have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, B z lam α ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv5_sub ((hs1.fun_sub hs2).fun_sub hs3) hs5 β,
        pderiv5_sub (hs1.fun_sub hs2) hs3 β,
        pderiv5_sub hs1 hs2 β,
        pderiv5_sum univ (f := fun lam z => B z σ α lam * T z lam ρ μ ν)
          (fun lam _ => (hBd σ α lam).fun_mul (hTd lam ρ μ ν)) β,
        pderiv5_sum univ (f := fun lam z => B z lam α ρ * T z σ lam μ ν)
          (fun lam _ => (hBd lam α ρ).fun_mul (hTd σ lam μ ν)) β,
        pderiv5_sum univ (f := fun lam z => B z lam α μ * T z σ ρ lam ν)
          (fun lam _ => (hBd lam α μ).fun_mul (hTd σ ρ lam ν)) β,
        pderiv5_sum univ (f := fun lam z => B z lam α ν * T z σ ρ μ lam)
          (fun lam _ => (hBd lam α ν).fun_mul (hTd σ ρ μ lam)) β]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hBd σ α lam) (hTd lam ρ μ ν) β
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hBd lam α ρ) (hTd σ lam μ ν) β
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hBd lam α μ) (hTd σ ρ lam ν) β
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hBd lam α ν) (hTd σ ρ μ lam) β
  unfold covDeriv14_5
  rw [hp_act]
  unfold christoffelAct13_5 covDeriv12_5 covDeriv13_5
  simp only [Fin.sum_univ_five]
  ring

/-- **Exact 5D Full 64-Component Transverse Transport Identity for `ℒ_Z Γ`**:
Contracting Yano's curvature Lie-derivative identity with `L₀^μ` yields the radial covariant
derivative of all components `(ℒ_Z Γ)^σ_{νρ}` along `L₀`:
`∇_{L₀} (ℒ_Z Γ)^σ_{νρ} = L₀^μ (ℒ_Z Riem)^σ_{ρμν} + (∇_ν b)^σ_ρ - (∇_ν L₀)^μ (ℒ_Z Γ)^σ_{μρ}`. -/
theorem transverse_geodesic_transport_full_lieDerivChristoffel5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L₀ : VecField5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (σ ν ρ : Fin 5) :
    ∑ μ : Fin 5, L₀ x μ * covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ =
      (∑ μ : Fin 5, L₀ x μ * lieDerivRiemann5 Z g x σ ρ μ ν) +
      covDeriv11_5 g (transverseChristoffelDef5 Z L₀ g) x ν σ ρ -
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivChristoffel5 Z g x σ μ ρ) := by
  have hZ_coord := smoothComponent5 hZ
  have hL₀_coord := smoothComponent5 hL₀
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hB_sm : ∀ s a b : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel5 Z g z s a b) U := by
    intro s a b; unfold lieDerivChristoffel5
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s a b) c)).sub
      (ContDiffOn.sum fun c _ => (hΓ_sm c a b).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s c b).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord c) a))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s a c).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord c) b))).add
      (contDiffOn_pderiv5_of_isOpen hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) b) a)
  have hL₀d (μ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord μ)
  have hBd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hB_sm s a b)
  have hyano : ∀ μ : Fin 5,
      lieDerivRiemann5 Z g x σ ρ μ ν =
        covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ -
        covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ :=
    fun μ => lieDerivRiemann5_eq_covDeriv_lieDerivChristoffel5 hOpen hg hZ hSymm hdet hx σ ρ μ ν
  have hsymB : ∀ s a b : Fin 5,
      lieDerivChristoffel5 Z g x s a b = lieDerivChristoffel5 Z g x s b a :=
    fun s a b => lieDerivChristoffel5_symm hOpen hg hZ hSymm hdet hx s a b
  have hp_b :
      pderiv5 ν (fun z => transverseChristoffelDef5 Z L₀ g z σ ρ) x =
        ∑ μ : Fin 5, (pderiv5 ν (fun z => L₀ z μ) x * lieDerivChristoffel5 Z g x σ μ ρ +
          L₀ x μ * pderiv5 ν (fun z => lieDerivChristoffel5 Z g z σ μ ρ) x) := by
    have hev : (fun z => transverseChristoffelDef5 Z L₀ g z σ ρ) =ᶠ[nhds x]
        fun z => ∑ μ : Fin 5, L₀ z μ * lieDerivChristoffel5 Z g z σ μ ρ := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      unfold transverseChristoffelDef5
      refine Finset.sum_congr rfl fun μ _ => by
        rw [lieDerivChristoffel5_symm hOpen hg hZ hSymm hdet hz σ ρ μ]
    rw [pderiv5_congr_nhds hev ν,
        pderiv5_sum univ (f := fun μ z => L₀ z μ * lieDerivChristoffel5 Z g z σ μ ρ)
          (fun μ _ => (hL₀d μ).fun_mul (hBd σ μ ρ)) ν]
    refine Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hBd σ μ ρ) ν
  have hb_sym : ∀ s a : Fin 5,
      transverseChristoffelDef5 Z L₀ g x s a =
        ∑ μ : Fin 5, L₀ x μ * lieDerivChristoffel5 Z g x s μ a := by
    intro s a
    unfold transverseChristoffelDef5
    refine Finset.sum_congr rfl fun μ _ => by rw [hsymB s a μ]
  simp_rw [hyano]
  unfold covDeriv11_5
  rw [hp_b]
  simp_rw [hb_sym]
  unfold covDeriv12_5 covDerivVec10_5 Coordinate.covariant
  simp only [Fin.sum_univ_five]
  ring

private lemma lieDeriv13_sum_contr15
    {Z : VecField5} {G : Vec5 → Fin 5 → Fin 5 → ℝ}
    {Q : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ} {x : Vec5}
    (hGd : ∀ b a : Fin 5, DifferentiableAt ℝ (fun z => G z b a) x)
    (hQd : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => Q z b a s r m n) x)
    (σ ρ μ ν : Fin 5) :
    lieDeriv13_5 Z (fun z s r m n => ∑ α : Fin 5, ∑ β : Fin 5, G z β α * Q z β α s r m n)
      x σ ρ μ ν =
    (∑ α : Fin 5, ∑ β : Fin 5, lieDeriv20_5 Z G x β α * Q x β α σ ρ μ ν) +
    (∑ α : Fin 5, ∑ β : Fin 5, G x β α * lieDeriv15_5 Z Q x β α σ ρ μ ν) := by
  have hp_sum : ∀ c : Fin 5,
      pderiv5 c (fun z => ∑ α : Fin 5, ∑ β : Fin 5, G z β α * Q z β α σ ρ μ ν) x =
        ∑ α : Fin 5, ∑ β : Fin 5,
          (pderiv5 c (fun z => G z β α) x * Q x β α σ ρ μ ν +
           G x β α * pderiv5 c (fun z => Q z β α σ ρ μ ν) x) := by
    intro c
    rw [pderiv5_sum univ (f := fun α z => ∑ β : Fin 5, G z β α * Q z β α σ ρ μ ν)
      (fun α _ => DifferentiableAt.fun_sum fun β _ => (hGd β α).fun_mul (hQd β α σ ρ μ ν)) c]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv5_sum univ (f := fun β z => G z β α * Q z β α σ ρ μ ν)
      (fun β _ => (hGd β α).fun_mul (hQd β α σ ρ μ ν)) c]
    refine Finset.sum_congr rfl fun β _ => pderiv5_mul (hGd β α) (hQd β α σ ρ μ ν) c
  unfold lieDeriv13_5
  simp_rw [hp_sum]
  unfold lieDeriv20_5 lieDeriv15_5
  simp only [sub_eq_add_neg,mul_add,add_mul,mul_neg,neg_mul,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.mul_sum,Finset.sum_mul]
  simp only [mul_assoc,mul_left_comm,mul_comm]
  abel_nf
  have hp1 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, Q x x_2 x_1 σ ρ μ ν * ((Z x).ofLp x_3 * pderiv5 x_3 (fun z => G z x_2 x_1) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, Q x x_3 x_2 σ ρ μ ν * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => G z x_3 x_2) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp2 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * ((Z x).ofLp i * pderiv5 i (fun z => Q z x_2 x_1 σ ρ μ ν) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_3 x_2 * ((Z x).ofLp x_1 * pderiv5 x_1 (fun z => Q z x_3 x_2 σ ρ μ ν) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp3 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * (Q x x_2 x_1 i ρ μ ν * pderiv5 i (fun z => (Z z).ofLp σ) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_3 x_2 * (Q x x_3 x_2 x_1 ρ μ ν * pderiv5 x_1 (fun z => (Z z).ofLp σ) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp4 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * (Q x x_2 x_1 σ i μ ν * pderiv5 ρ (fun z => (Z z).ofLp i) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_3 x_2 * (Q x x_3 x_2 σ x_1 μ ν * pderiv5 ρ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp5 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * (Q x x_2 x_1 σ ρ i ν * pderiv5 μ (fun z => (Z z).ofLp i) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_3 x_2 * (Q x x_3 x_2 σ ρ x_1 ν * pderiv5 μ (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp6 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * (Q x x_2 x_1 σ ρ μ i * pderiv5 ν (fun z => (Z z).ofLp i) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_3 x_2 * (Q x x_3 x_2 σ ρ μ x_1 * pderiv5 ν (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
  have hp7 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * (Q x i x_1 σ ρ μ ν * pderiv5 x_2 (fun z => (Z z).ofLp i) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_3 x_1 * (Q x x_2 x_1 σ ρ μ ν * pderiv5 x_3 (fun z => (Z z).ofLp x_2) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
  have hp8 : (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ i : Fin 5, G x x_2 x_1 * (Q x x_2 i σ ρ μ ν * pderiv5 x_1 (fun z => (Z z).ofLp i) x)) = (∑ x_1 : Fin 5, ∑ x_2 : Fin 5, ∑ x_3 : Fin 5, G x x_2 x_3 * (Q x x_2 x_1 σ ρ μ ν * pderiv5 x_3 (fun z => (Z z).ofLp x_1) x)) := by
    conv_lhs =>
      arg 2
      intro x_1
      rw [Finset.sum_comm]
    conv_lhs =>
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      intro i
      rw [Finset.sum_comm]
  simp only [hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8]
  abel

private lemma lieDeriv15_add
    {Z : VecField5} {Q₁ Q₂ : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ} {x : Vec5}
    {β α σ ρ μ ν : Fin 5}
    (hQ₁ : DifferentiableAt ℝ (fun z => Q₁ z β α σ ρ μ ν) x)
    (hQ₂ : DifferentiableAt ℝ (fun z => Q₂ z β α σ ρ μ ν) x) :
    lieDeriv15_5 Z (fun z b a s r m n => Q₁ z b a s r m n + Q₂ z b a s r m n) x β α σ ρ μ ν =
      lieDeriv15_5 Z Q₁ x β α σ ρ μ ν + lieDeriv15_5 Z Q₂ x β α σ ρ μ ν := by
  unfold lieDeriv15_5
  have hp : ∀ c : Fin 5,
      pderiv5 c (fun z => Q₁ z β α σ ρ μ ν + Q₂ z β α σ ρ μ ν) x =
        pderiv5 c (fun z => Q₁ z β α σ ρ μ ν) x + pderiv5 c (fun z => Q₂ z β α σ ρ μ ν) x :=
    fun c => pderiv5_add hQ₁ hQ₂ c
  simp_rw [hp]
  simp only [Fin.sum_univ_five]; ring

private lemma lieDeriv15_sub
    {Z : VecField5} {Q₁ Q₂ : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ} {x : Vec5}
    {β α σ ρ μ ν : Fin 5}
    (hQ₁ : DifferentiableAt ℝ (fun z => Q₁ z β α σ ρ μ ν) x)
    (hQ₂ : DifferentiableAt ℝ (fun z => Q₂ z β α σ ρ μ ν) x) :
    lieDeriv15_5 Z (fun z b a s r m n => Q₁ z b a s r m n - Q₂ z b a s r m n) x β α σ ρ μ ν =
      lieDeriv15_5 Z Q₁ x β α σ ρ μ ν - lieDeriv15_5 Z Q₂ x β α σ ρ μ ν := by
  unfold lieDeriv15_5
  have hp : ∀ c : Fin 5,
      pderiv5 c (fun z => Q₁ z β α σ ρ μ ν - Q₂ z β α σ ρ μ ν) x =
        pderiv5 c (fun z => Q₁ z β α σ ρ μ ν) x - pderiv5 c (fun z => Q₂ z β α σ ρ μ ν) x :=
    fun c => pderiv5_sub hQ₁ hQ₂ c
  simp_rw [hp]
  simp only [Fin.sum_univ_five]; ring

private lemma lieDeriv15_penroseQuadForm5
    {Z : VecField5} {T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ} {x : Vec5}
    (hTd : ∀ s r m n : Fin 5, DifferentiableAt ℝ (fun z => T z s r m n) x)
    (β α σ ρ μ ν : Fin 5) :
    lieDeriv15_5 Z (penroseQuadForm5 T T) x β α σ ρ μ ν =
      penroseQuadForm5 (lieDeriv13_5 Z T) T x β α σ ρ μ ν +
      penroseQuadForm5 T (lieDeriv13_5 Z T) x β α σ ρ μ ν := by
  let term1 : (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 5, R₁ z s lam b m * R₂ z lam r n a
  let term2 : (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 5, R₁ z lam r b m * R₂ z s lam n a
  let term3 : (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 5, R₁ z lam n b m * R₂ z s r lam a
  let term5 : (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 5, R₁ z lam a b m * R₂ z s r n lam
  have ht1 : ∀ b a s r m n : Fin 5,
      lieDeriv15_5 Z (term1 T T) x b a s r m n =
        term1 (lieDeriv13_5 Z T) T x b a s r m n + term1 T (lieDeriv13_5 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 5,
        pderiv5 c (fun z => term1 T T z b a s r m n) x =
          ∑ lam : Fin 5, (pderiv5 c (fun z => T z s lam b m) x * T x lam r n a +
            T x s lam b m * pderiv5 c (fun z => T z lam r n a) x) := by
      intro c; dsimp only [term1]
      rw [pderiv5_sum univ (f := fun lam z => T z s lam b m * T z lam r n a)
        (fun lam _ => (hTd s lam b m).fun_mul (hTd lam r n a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hTd s lam b m) (hTd lam r n a) c
    unfold lieDeriv15_5; simp_rw [hp]; dsimp only [term1]; unfold lieDeriv13_5
    simp only [Fin.sum_univ_five]; ring
  have ht2 : ∀ b a s r m n : Fin 5,
      lieDeriv15_5 Z (term2 T T) x b a s r m n =
        term2 (lieDeriv13_5 Z T) T x b a s r m n + term2 T (lieDeriv13_5 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 5,
        pderiv5 c (fun z => term2 T T z b a s r m n) x =
          ∑ lam : Fin 5, (pderiv5 c (fun z => T z lam r b m) x * T x s lam n a +
            T x lam r b m * pderiv5 c (fun z => T z s lam n a) x) := by
      intro c; dsimp only [term2]
      rw [pderiv5_sum univ (f := fun lam z => T z lam r b m * T z s lam n a)
        (fun lam _ => (hTd lam r b m).fun_mul (hTd s lam n a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hTd lam r b m) (hTd s lam n a) c
    unfold lieDeriv15_5; simp_rw [hp]; dsimp only [term2]; unfold lieDeriv13_5
    simp only [Fin.sum_univ_five]; ring
  have ht3 : ∀ b a s r m n : Fin 5,
      lieDeriv15_5 Z (term3 T T) x b a s r m n =
        term3 (lieDeriv13_5 Z T) T x b a s r m n + term3 T (lieDeriv13_5 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 5,
        pderiv5 c (fun z => term3 T T z b a s r m n) x =
          ∑ lam : Fin 5, (pderiv5 c (fun z => T z lam n b m) x * T x s r lam a +
            T x lam n b m * pderiv5 c (fun z => T z s r lam a) x) := by
      intro c; dsimp only [term3]
      rw [pderiv5_sum univ (f := fun lam z => T z lam n b m * T z s r lam a)
        (fun lam _ => (hTd lam n b m).fun_mul (hTd s r lam a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hTd lam n b m) (hTd s r lam a) c
    unfold lieDeriv15_5; simp_rw [hp]; dsimp only [term3]; unfold lieDeriv13_5
    simp only [Fin.sum_univ_five]; ring
  have ht5 : ∀ b a s r m n : Fin 5,
      lieDeriv15_5 Z (term5 T T) x b a s r m n =
        term5 (lieDeriv13_5 Z T) T x b a s r m n + term5 T (lieDeriv13_5 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 5,
        pderiv5 c (fun z => term5 T T z b a s r m n) x =
          ∑ lam : Fin 5, (pderiv5 c (fun z => T z lam a b m) x * T x s r n lam +
            T x lam a b m * pderiv5 c (fun z => T z s r n lam) x) := by
      intro c; dsimp only [term5]
      rw [pderiv5_sum univ (f := fun lam z => T z lam a b m * T z s r n lam)
        (fun lam _ => (hTd lam a b m).fun_mul (hTd s r n lam)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hTd lam a b m) (hTd s r n lam) c
    unfold lieDeriv15_5; simp_rw [hp]; dsimp only [term5]; unfold lieDeriv13_5
    simp only [Fin.sum_univ_five]; ring
  let halfQ : (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      (Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ) →
      Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun R₁ R₂ z b a s r m n =>
      term1 R₁ R₂ z b a s r m n - term2 R₁ R₂ z b a s r m n -
      term3 R₁ R₂ z b a s r m n - term5 R₁ R₂ z b a s r m n
  have hd1 : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => term1 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd s lam b m).fun_mul (hTd lam r n a)
  have hd2 : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => term2 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam r b m).fun_mul (hTd s lam n a)
  have hd3 : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => term3 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam n b m).fun_mul (hTd s r lam a)
  have hd5 : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => term5 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam a b m).fun_mul (hTd s r n lam)
  have hhalf_d : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => halfQ T T z b a s r m n) x :=
    fun b a s r m n => (((hd1 b a s r m n).fun_sub (hd2 b a s r m n)).fun_sub (hd3 b a s r m n)).fun_sub
      (hd5 b a s r m n)
  have hhalf_eq : ∀ b a s r m n : Fin 5,
      lieDeriv15_5 Z (halfQ T T) x b a s r m n =
        halfQ (lieDeriv13_5 Z T) T x b a s r m n + halfQ T (lieDeriv13_5 Z T) x b a s r m n := by
    intro b a s r m n
    dsimp only [halfQ]
    rw [lieDeriv15_sub (((hd1 b a s r m n).fun_sub (hd2 b a s r m n)).fun_sub (hd3 b a s r m n)) (hd5 b a s r m n),
        lieDeriv15_sub ((hd1 b a s r m n).fun_sub (hd2 b a s r m n)) (hd3 b a s r m n),
        lieDeriv15_sub (hd1 b a s r m n) (hd2 b a s r m n),
        ht1 b a s r m n, ht2 b a s r m n, ht3 b a s r m n, ht5 b a s r m n]
    ring
  have hpen_def : penroseQuadForm5 T T = fun z b a s r m n =>
      halfQ T T z b a s r m n + halfQ T T z b m s r n a := rfl
  rw [hpen_def,
      lieDeriv15_add (Q₁ := halfQ T T) (Q₂ := fun z b a s r m n => halfQ T T z b m s r n a)
        (hhalf_d β α σ ρ μ ν) (hhalf_d β μ σ ρ ν α),
      hhalf_eq β α σ ρ μ ν]
  have hperm :
      lieDeriv15_5 Z (fun z b a s r m n => halfQ T T z b m s r n a) x β α σ ρ μ ν =
        lieDeriv15_5 Z (halfQ T T) x β μ σ ρ ν α := by
    unfold lieDeriv15_5; simp only [Fin.sum_univ_five]; ring
  rw [hperm, hhalf_eq β μ σ ρ ν α]
  change _ = (halfQ (lieDeriv13_5 Z T) T x β α σ ρ μ ν + halfQ (lieDeriv13_5 Z T) T x β μ σ ρ ν α) +
    (halfQ T (lieDeriv13_5 Z T) x β α σ ρ μ ν + halfQ T (lieDeriv13_5 Z T) x β μ σ ρ ν α)
  ring

/-- **Exact 5D Pure-Vacuum Linearized Penrose Curvature Wave Equation**
(Ionescu–Klainerman `arXiv:1108.3575`, §2.1, Lemma 2.8):
In any smooth 5D pure-vacuum spacetime (`SatisfiesEinsteinVacuum5 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z ∈ C^∞(U)` on an open subset `U ⊆ Ω`, the covariant geometric wave operator
`(□_g (ℒ_Z Riem))^σ_{ρμν} = ∑_{α, β} g^{βα} (∇_β ∇_α (ℒ_Z Riem))^σ_{ρμν}` equals an explicit
closed-form linear tensorial expression in `(ℒ_Z g, ℒ_Z Γ, ∇(ℒ_Z Γ), ℒ_Z Riem)` with background
coefficients `(g⁻¹, Riem, ∇Riem, ∇²Riem)` and zero derivatives of `ℒ_Z Riem` or `∇²(ℒ_Z Γ)`. -/
theorem linearized_penrose_wave_equation_lieDerivRiemann5
    {g : Sym2Field5} {Z : VecField5} {Ω U : Set Vec5}
    (hVac : SatisfiesEinsteinVacuum5 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    {x : Vec5} (hx : x ∈ U) (σ ρ μ ν : Fin 5) :
    ∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν =
      (∑ α : Fin 5, ∑ β : Fin 5,
        (∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ β p * lieDerivMetric5 Z g x p q * (g x)⁻¹ q α) *
          (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
           penroseQuadForm5 (riemann5 g) (riemann5 g) x β α σ ρ μ ν)) -
      (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (christoffelAct14_5 (lieDerivChristoffel5 Z g) (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
         christoffelAct13_5 (fun z s a l => covDeriv12_5 g (lieDerivChristoffel5 Z g) z β s a l)
           (riemann5 g) x α σ ρ μ ν +
         christoffelAct13_5 (lieDerivChristoffel5 Z g)
           (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x α σ ρ μ ν +
         penroseQuadForm5 (lieDerivRiemann5 Z g) (riemann5 g) x β α σ ρ μ ν +
         penroseQuadForm5 (riemann5 g) (lieDerivRiemann5 Z g) x β α σ ρ μ ν)) := by
  have hgU : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hZ_coord := smoothComponent5 hZ
  have hginv_sm : ∀ b a : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ b a) U :=
    fun b a => contDiffOn_matrix5_inv hgU hdetU b a
  have hΓ_sm := contDiffOn_christoffel5 hOpenU hgU hdetU
  have hR_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann5 g z s r m n) U := by
    intro s r m n; unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv5_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_5 g (riemann5 g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_5
    exact ((((contDiffOn_pderiv5_of_isOpen hOpenU (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  have hcov2R_sm : ∀ b a s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z b a s r m n) U := by
    intro b a s r m n; unfold covDeriv14_5
    exact (((((contDiffOn_pderiv5_of_isOpen hOpenU (hcovR_sm a s r m n) b).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s b lam).mul (hcovR_sm a lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b a).mul (hcovR_sm lam s r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b r).mul (hcovR_sm a s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b m).mul (hcovR_sm a s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b n).mul (hcovR_sm a s r m lam))
  have hB_sm : ∀ s a b : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel5 Z g z s a b) U := by
    intro s a b; unfold lieDerivChristoffel5
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv5_of_isOpen hOpenU (hΓ_sm s a b) c)).sub
      (ContDiffOn.sum fun c _ => (hΓ_sm c a b).mul
        (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s c b).mul
        (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord c) a))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s a c).mul
        (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord c) b))).add
      (contDiffOn_pderiv5_of_isOpen hOpenU (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord s) b) a)
  have hgid (b a : Fin 5) := differentiableComponent5 hOpenU hx (hginv_sm b a)
  have hRd (s r m n : Fin 5) := differentiableComponent5 hOpenU hx (hR_sm s r m n)
  have hQd_quad : ∀ b a s r m n : Fin 5,
      DifferentiableAt ℝ (fun z => penroseQuadForm5 (riemann5 g) (riemann5 g) z b a s r m n) x := by
    intro b a s r m n; unfold penroseQuadForm5
    exact (((((DifferentiableAt.fun_sum fun lam _ => (hRd s lam b m).fun_mul (hRd lam r n a)).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam r b m).fun_mul (hRd s lam n a))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam n b m).fun_mul (hRd s r lam a))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam a b m).fun_mul (hRd s r n lam))).fun_add
      ((((DifferentiableAt.fun_sum fun lam _ => (hRd s lam b n).fun_mul (hRd lam r a m)).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam r b n).fun_mul (hRd s lam a m))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam a b n).fun_mul (hRd s r lam m))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam m b n).fun_mul (hRd s r a lam))))
  have hleib_quad : ∀ β α : Fin 5,
      lieDeriv15_5 Z (penroseQuadForm5 (riemann5 g) (riemann5 g)) x β α σ ρ μ ν =
        penroseQuadForm5 (lieDerivRiemann5 Z g) (riemann5 g) x β α σ ρ μ ν +
        penroseQuadForm5 (riemann5 g) (lieDerivRiemann5 Z g) x β α σ ρ μ ν :=
    fun β α => lieDeriv15_penroseQuadForm5 hRd β α σ ρ μ ν
  -- Apply lieDeriv13_5 to the exact vacuum Penrose wave equation (BoxR + QuadR = 0 on U)
  let Q_tot : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun z b a s r m n =>
      covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z b a s r m n +
      penroseQuadForm5 (riemann5 g) (riemann5 g) z b a s r m n
  have hcov2Rd : ∀ b a s r m n : Fin 5,
      DifferentiableAt ℝ (fun z => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z b a s r m n) x :=
    fun b a s r m n => ((hcov2R_sm b a s r m n).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
  have hQtot_d : ∀ b a s r m n : Fin 5, DifferentiableAt ℝ (fun z => Q_tot z b a s r m n) x :=
    fun b a s r m n => (hcov2Rd b a s r m n).fun_add (hQd_quad b a s r m n)
  have hpen_zero : ∀ z ∈ U, ∀ s r m n : Fin 5,
      ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * Q_tot z β α s r m n = 0 := by
    intro z hz s r m n
    have hp := penrose_einstein_vacuum_riemann_wave_equation hVac (hU_Ω hz) s r m n
    change (∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α *
        covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) =
      - ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α *
        penroseQuadForm5 (riemann5 g) (riemann5 g) z β α s r m n at hp
    have hsplit_z :
        ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * Q_tot z β α s r m n =
          (∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α *
            covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) +
          (∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α *
            penroseQuadForm5 (riemann5 g) (riemann5 g) z β α s r m n) := by
      dsimp only [Q_tot]
      simp only [Fin.sum_univ_five]; ring
    linarith [hp, hsplit_z]
  have hlie_tot_zero :
      lieDeriv13_5 Z (fun z s r m n => ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * Q_tot z β α s r m n)
        x σ ρ μ ν = 0 := by
    unfold lieDeriv13_5
    have hp0 : ∀ c : Fin 5,
        pderiv5 c (fun z => ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * Q_tot z β α σ ρ μ ν) x = 0 := by
      intro c
      have hev : (fun z => ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * Q_tot z β α σ ρ μ ν) =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hOpenU.mem_nhds hx] with z hz
        exact hpen_zero z hz σ ρ μ ν
      rw [pderiv5_congr_nhds hev c]; exact pderiv5_const _ _ _
    simp_rw [hp0, hpen_zero x hx, mul_zero, zero_mul]
    simp
  have hexpand := lieDeriv13_sum_contr15 (Z := Z) hgid hQtot_d σ ρ μ ν
  rw [hlie_tot_zero] at hexpand
  have hlie_Qtot : ∀ β α : Fin 5,
      lieDeriv15_5 Z Q_tot x β α σ ρ μ ν =
        covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν +
        christoffelAct14_5 (lieDerivChristoffel5 Z g) (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
        christoffelAct13_5 (fun z s a l => covDeriv12_5 g (lieDerivChristoffel5 Z g) z β s a l)
          (riemann5 g) x α σ ρ μ ν +
        christoffelAct13_5 (lieDerivChristoffel5 Z g)
          (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x α σ ρ μ ν +
        penroseQuadForm5 (lieDerivRiemann5 Z g) (riemann5 g) x β α σ ρ μ ν +
        penroseQuadForm5 (riemann5 g) (lieDerivRiemann5 Z g) x β α σ ρ μ ν := by
    intro β α
    have h15_add :
        lieDeriv15_5 Z Q_tot x β α σ ρ μ ν =
          lieDeriv15_5 Z (covDeriv14_5 g (covDeriv13_5 g (riemann5 g))) x β α σ ρ μ ν +
          lieDeriv15_5 Z (penroseQuadForm5 (riemann5 g) (riemann5 g)) x β α σ ρ μ ν := by
      unfold lieDeriv15_5
      have hpa : ∀ c : Fin 5,
          pderiv5 c (fun z => Q_tot z β α σ ρ μ ν) x =
            pderiv5 c (fun z => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α σ ρ μ ν) x +
            pderiv5 c (fun z => penroseQuadForm5 (riemann5 g) (riemann5 g) z β α σ ρ μ ν) x :=
        fun c => pderiv5_add (hcov2Rd β α σ ρ μ ν) (hQd_quad β α σ ρ μ ν) c
      simp_rw [hpa]
      dsimp only [Q_tot]
      simp only [Fin.sum_univ_five]; ring
    have hc15 := lieDeriv15_covDeriv14_comm hOpenU hgU hZ hcovR_sm hdetU hx β α σ ρ μ ν
    have hlieR_sm : ∀ s r m n : Fin 5,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann5 Z g z s r m n) U := by
      intro s r m n; unfold lieDerivRiemann5
      exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
        (contDiffOn_pderiv5_of_isOpen hOpenU (hR_sm s r m n) c)).sub
        (ContDiffOn.sum fun c _ => (hR_sm c r m n).mul
          (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord s) c))).add
        (ContDiffOn.sum fun c _ => (hR_sm s c m n).mul
          (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord c) r))).add
        (ContDiffOn.sum fun c _ => (hR_sm s r c n).mul
          (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord c) m))).add
        (ContDiffOn.sum fun c _ => (hR_sm s r m c).mul
          (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord c) n))
    have hcov_lieR_sm : ∀ a s r m n : Fin 5,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_5 g (lieDerivRiemann5 Z g) z a s r m n) U := by
      intro a s r m n; unfold covDeriv13_5
      exact ((((contDiffOn_pderiv5_of_isOpen hOpenU (hlieR_sm s r m n) a).add
        (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hlieR_sm lam r m n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hlieR_sm s lam m n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hlieR_sm s r lam n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hlieR_sm s r m lam))
    have hact_sm : ∀ a s r m n : Fin 5,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffelAct13_5 (lieDerivChristoffel5 Z g) (riemann5 g) z a s r m n) U := by
      intro a s r m n; unfold christoffelAct13_5
      exact (((ContDiffOn.sum fun lam _ => (hB_sm s a lam).mul (hR_sm lam r m n)).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a r).mul (hR_sm s lam m n))).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a m).mul (hR_sm s r lam n))).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a n).mul (hR_sm s r m lam))
    have hcov14_split :
        covDeriv14_5 g (lieDeriv14_5 Z (covDeriv13_5 g (riemann5 g))) x β α σ ρ μ ν =
          covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν +
          covDeriv14_5 g (christoffelAct13_5 (lieDerivChristoffel5 Z g) (riemann5 g)) x β α σ ρ μ ν := by
      have hev_a : ∀ a s r m n : Fin 5,
          (fun z => lieDeriv14_5 Z (covDeriv13_5 g (riemann5 g)) z a s r m n) =ᶠ[nhds x]
          fun z => covDeriv13_5 g (lieDerivRiemann5 Z g) z a s r m n +
            christoffelAct13_5 (lieDerivChristoffel5 Z g) (riemann5 g) z a s r m n := by
        intro a s r m n
        filter_upwards [hOpenU.mem_nhds hx] with z hz
        have hc := lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hz a s r m n
        have hdef : lieDeriv13_5 Z (riemann5 g) = lieDerivRiemann5 Z g := rfl
        rw [hdef] at hc
        linarith
      have hcov_d : DifferentiableAt ℝ (fun z => covDeriv13_5 g (lieDerivRiemann5 Z g) z α σ ρ μ ν) x :=
        ((hcov_lieR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
      have hact_d : DifferentiableAt ℝ
          (fun z => christoffelAct13_5 (lieDerivChristoffel5 Z g) (riemann5 g) z α σ ρ μ ν) x :=
        ((hact_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
      unfold covDeriv14_5
      rw [pderiv5_congr_nhds (hev_a α σ ρ μ ν) β, pderiv5_add hcov_d hact_d β]
      have hpt : ∀ a s r m n : Fin 5,
          lieDeriv14_5 Z (covDeriv13_5 g (riemann5 g)) x a s r m n =
            covDeriv13_5 g (lieDerivRiemann5 Z g) x a s r m n +
            christoffelAct13_5 (lieDerivChristoffel5 Z g) (riemann5 g) x a s r m n := by
        intro a s r m n
        have hc := lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hx a s r m n
        have hdef : lieDeriv13_5 Z (riemann5 g) = lieDerivRiemann5 Z g := rfl
        rw [hdef] at hc
        linarith
      simp_rw [hpt]
      simp only [Fin.sum_univ_five]; ring
    have hact_leib := covDeriv14_christoffelAct13_eq hOpenU (g := g) hB_sm hR_sm hx β α σ ρ μ ν
    linarith [h15_add, hc15, hcov14_split, hact_leib, hleib_quad β α]
  have hinv_lie : ∀ β α : Fin 5,
      lieDeriv20_5 Z (fun z b a => (g z)⁻¹ b a) x β α =
        - ∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ β p * lieDerivMetric5 Z g x p q * (g x)⁻¹ q α :=
    fun β α => lieDeriv20_inv_metric5_eq hOpenU hgU hSymmU hdetU hx β α
  simp_rw [hinv_lie, hlie_Qtot] at hexpand
  dsimp only [Q_tot] at hexpand
  have hlin :
      (0 : ℝ) =
      -(∑ α : Fin 5, ∑ β : Fin 5,
          (∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ β p * lieDerivMetric5 Z g x p q * (g x)⁻¹ q α) *
            (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
             penroseQuadForm5 (riemann5 g) (riemann5 g) x β α σ ρ μ ν)) +
       (∑ α : Fin 5, ∑ β : Fin 5,
          (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν) +
       (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
          (christoffelAct14_5 (lieDerivChristoffel5 Z g) (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
           christoffelAct13_5 (fun z s a l => covDeriv12_5 g (lieDerivChristoffel5 Z g) z β s a l)
             (riemann5 g) x α σ ρ μ ν +
           christoffelAct13_5 (lieDerivChristoffel5 Z g)
             (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x α σ ρ μ ν +
           penroseQuadForm5 (lieDerivRiemann5 Z g) (riemann5 g) x β α σ ρ μ ν +
           penroseQuadForm5 (riemann5 g) (lieDerivRiemann5 Z g) x β α σ ρ μ ν)) := by
    rw [hexpand]
    simp only [Fin.sum_univ_five]; ring
  linarith [hlin]


end TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
