/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKMetricDeformation5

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

/-! ### 10. Exact 5D Pure-Vacuum Penrose–Eddington Geometric Curvature Wave Equation -/

/-- Fully covariant `(0, 4)` Riemann tensor `R_{τρμν}(x) = ∑_σ g_{τσ}(x) R^σ_{ρμν}(x)`. -/
def riemannLow5 (g : Sym2Field5) (x : Vec5) (τ ρ μ ν : Fin 5) : ℝ :=
  ∑ σ : Fin 5, g x τ σ * riemann5 g x σ ρ μ ν

/-- Covariant derivative `(∇_β S)^σ_{ρμν;α}` of a `(1, 4)` tensor `S(z, α, σ, ρ, μ, ν)` along `β`. -/
def covDeriv14_5 (g : Sym2Field5)
    (S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (β α σ ρ μ ν : Fin 5) : ℝ :=
  pderiv5 β (fun z => S z α σ ρ μ ν) x +
  (∑ lam : Fin 5, christoffel5 g x σ β lam * S x α lam ρ μ ν) -
  (∑ lam : Fin 5, christoffel5 g x lam β α * S x lam σ ρ μ ν) -
  (∑ lam : Fin 5, christoffel5 g x lam β ρ * S x α σ lam μ ν) -
  (∑ lam : Fin 5, christoffel5 g x lam β μ * S x α σ ρ lam ν) -
  (∑ lam : Fin 5, christoffel5 g x lam β ν * S x α σ ρ μ lam)

/-- **Levi-Civita Metric Compatibility `∇_α g_{μν} = 0`**. -/
theorem covDerivSym2_5_metric_eq_zero
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (α μ ν : Fin 5) :
    covDerivSym2_5 g g x α μ ν = 0 := by
  have hgs : ∀ a b : Fin 5, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  unfold covDerivSym2_5
  have h1 : ∑ lam : Fin 5, christoffel5 g x lam α μ * g x lam ν =
      ∑ lam : Fin 5, g x ν lam * christoffel5 g x lam α μ := by
    refine Finset.sum_congr rfl fun lam _ => by rw [hgs lam ν]; ring
  have h2 : ∑ lam : Fin 5, christoffel5 g x lam α ν * g x μ lam =
      ∑ lam : Fin 5, g x μ lam * christoffel5 g x lam α ν := by
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [h1, h2, sum_metric_mul_christoffel5 hdet hx ν α μ,
      sum_metric_mul_christoffel5 hdet hx μ α ν,
      pderiv5_metric_symm hOpen hSymm hx μ α ν,
      pderiv5_metric_symm hOpen hSymm hx ν α μ,
      pderiv5_metric_symm hOpen hSymm hx α μ ν]
  ring

/-- **Inverse Metric Covariant Constancy `∇_c g^{βα} = 0`**. -/
theorem pderiv5_inv_metric5_eq
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (c β α : Fin 5) :
    pderiv5 c (fun z => (g z)⁻¹ β α) x =
      -(∑ lam : Fin 5, christoffel5 g x β c lam * (g x)⁻¹ lam α) -
       (∑ lam : Fin 5, christoffel5 g x α c lam * (g x)⁻¹ β lam) := by
  have hgd (p q : Fin 5) := differentiableComponent5 hOpen hx (hg p q)
  have hgid (p q : Fin 5) := differentiableComponent5 hOpen hx (contDiffOn_matrix5_inv hg hdet p q)
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hlow : ∀ τ : Fin 5,
      ∑ ρ : Fin 5, g x τ ρ * pderiv5 c (fun z => (g z)⁻¹ ρ α) x =
        - ∑ ρ : Fin 5, pderiv5 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α := by
    intro τ
    have hev : (fun z => ∑ ρ : Fin 5, g z τ ρ * (g z)⁻¹ ρ α) =ᶠ[nhds x]
        fun _ => ((1 : Matrix (Fin 5) (Fin 5) ℝ) τ α) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      have hi : g z * (g z)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (g z) (isUnit_iff_ne_zero.mpr (hdet z hz))
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hi τ) α
    have hd0 : pderiv5 c (fun z => ∑ ρ : Fin 5, g z τ ρ * (g z)⁻¹ ρ α) x = 0 := by
      rw [pderiv5_congr_nhds hev c]; exact pderiv5_const _ _ _
    rw [pderiv5_sum univ (f := fun ρ z => g z τ ρ * (g z)⁻¹ ρ α)
      (fun ρ _ => (hgd τ ρ).fun_mul (hgid ρ α)) c] at hd0
    have hprod : (∑ ρ : Fin 5, pderiv5 c (fun z => g z τ ρ * (g z)⁻¹ ρ α) x) =
        (∑ ρ : Fin 5, pderiv5 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α) +
        (∑ ρ : Fin 5, g x τ ρ * pderiv5 c (fun z => (g z)⁻¹ ρ α) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => pderiv5_mul (hgd τ ρ) (hgid ρ α) c
    linarith
  have hdg_eq : ∀ τ ρ : Fin 5,
      pderiv5 c (fun z => g z τ ρ) x =
        (∑ lam : Fin 5, christoffel5 g x lam c τ * g x lam ρ) +
        (∑ lam : Fin 5, christoffel5 g x lam c ρ * g x τ lam) := by
    intro τ ρ
    have h0 := covDerivSym2_5_metric_eq_zero hOpen hSymm hdet hx c τ ρ
    unfold covDerivSym2_5 at h0
    linarith
  calc pderiv5 c (fun z => (g z)⁻¹ β α) x
      = ∑ ρ : Fin 5, ((g x)⁻¹ * g x) β ρ * pderiv5 c (fun z => (g z)⁻¹ ρ α) x := by
          rw [hinv_l]; simp [Matrix.one_apply]
    _ = ∑ τ : Fin 5, (g x)⁻¹ β τ * (∑ ρ : Fin 5, g x τ ρ * pderiv5 c (fun z => (g z)⁻¹ ρ α) x) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
    _ = - ∑ τ : Fin 5, (g x)⁻¹ β τ * (∑ ρ : Fin 5, pderiv5 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α) := by
          simp_rw [hlow]; simp only [Fin.sum_univ_five]; ring
    _ = -(∑ lam : Fin 5, christoffel5 g x β c lam * (g x)⁻¹ lam α) -
         (∑ lam : Fin 5, christoffel5 g x α c lam * (g x)⁻¹ β lam) := by
          simp_rw [hdg_eq]
          have h1 : - ∑ τ : Fin 5, (g x)⁻¹ β τ *
                (∑ ρ : Fin 5, ((∑ lam : Fin 5, christoffel5 g x lam c τ * g x lam ρ) +
                  (∑ lam : Fin 5, christoffel5 g x lam c ρ * g x τ lam)) * (g x)⁻¹ ρ α) =
              -(∑ τ : Fin 5, ∑ lam : Fin 5, (g x)⁻¹ β τ * christoffel5 g x lam c τ * ((g x * (g x)⁻¹) lam α)) -
               (∑ ρ : Fin 5, ∑ lam : Fin 5, ((g x)⁻¹ * g x) β lam * christoffel5 g x lam c ρ * (g x)⁻¹ ρ α) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
          rw [h1, hinv_r, hinv_l]
          have hs1 : (∑ τ : Fin 5, ∑ lam : Fin 5, (g x)⁻¹ β τ * christoffel5 g x lam c τ *
              (1 : Matrix (Fin 5) (Fin 5) ℝ) lam α) =
              ∑ lam : Fin 5, christoffel5 g x α c lam * (g x)⁻¹ β lam := by
            simp [Matrix.one_apply, mul_comm]
          have hs2 : (∑ ρ : Fin 5, ∑ lam : Fin 5, (1 : Matrix (Fin 5) (Fin 5) ℝ) β lam *
              christoffel5 g x lam c ρ * (g x)⁻¹ ρ α) =
              ∑ lam : Fin 5, christoffel5 g x β c lam * (g x)⁻¹ lam α := by
            simp [Matrix.one_apply]
          rw [hs1, hs2]
          ring

/-- **Exact Algebraic Symmetries of `riemann5` and `riemannLow5`**:
1. First algebraic Bianchi identity: `R^σ_{ρμν} + R^σ_{μνρ} + R^σ_{νρμ} = 0`,
2. Skew-symmetry in `(μ, ν)`: `R_{τρνμ} = - R_{τρμν}`,
3. Skew-symmetry in `(τ, ρ)`: `R_{ρτμν} = - R_{τρμν}`,
4. Pair symmetry: `R_{τρμν} = R_{μντρ}`. -/
theorem riemann5_algebraic_symmetries
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) :
    (∀ σ ρ μ ν : Fin 5,
      riemann5 g x σ ρ μ ν + riemann5 g x σ μ ν ρ + riemann5 g x σ ν ρ μ = 0) ∧
    (∀ τ ρ μ ν : Fin 5, riemannLow5 g x τ ρ ν μ = -riemannLow5 g x τ ρ μ ν) ∧
    (∀ τ ρ μ ν : Fin 5, riemannLow5 g x ρ τ μ ν = -riemannLow5 g x τ ρ μ ν) ∧
    (∀ τ ρ μ ν : Fin 5, riemannLow5 g x τ ρ μ ν = riemannLow5 g x μ ν τ ρ) := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hbianchi1 : ∀ σ ρ μ ν : Fin 5,
      riemann5 g x σ ρ μ ν + riemann5 g x σ μ ν ρ + riemann5 g x σ ν ρ μ = 0 := by
    intro σ ρ μ ν
    have hp_sym : ∀ c a b : Fin 5,
        pderiv5 c (fun z => christoffel5 g z σ a b) x =
          pderiv5 c (fun z => christoffel5 g z σ b a) x := by
      intro c a b
      refine pderiv5_congr_nhds ?_ c
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact christoffel5_symm hOpen hSymm hz σ a b
    unfold riemann5 Coordinate.riemann
    rw [hp_sym μ ν ρ, hp_sym ν ρ μ, hp_sym ρ μ ν]
    have hΓs : ∀ s a b : Fin 5, christoffel5 g x s a b = christoffel5 g x s b a :=
      fun s a b => christoffel5_symm hOpen hSymm hx s a b
    have hq :
        (∑ lam : Fin 5, (christoffel5 g x σ μ lam * christoffel5 g x lam ν ρ -
          christoffel5 g x σ ν lam * christoffel5 g x lam μ ρ)) +
        (∑ lam : Fin 5, (christoffel5 g x σ ν lam * christoffel5 g x lam ρ μ -
          christoffel5 g x σ ρ lam * christoffel5 g x lam ν μ)) +
        (∑ lam : Fin 5, (christoffel5 g x σ ρ lam * christoffel5 g x lam μ ν -
          christoffel5 g x σ μ lam * christoffel5 g x lam ρ ν)) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      convert Finset.sum_const_zero with lam _
      rw [hΓs lam ρ μ, hΓs lam ν μ, hΓs lam ρ ν]
      ring
    linarith
  have hskew_last : ∀ τ ρ μ ν : Fin 5, riemannLow5 g x τ ρ ν μ = -riemannLow5 g x τ ρ μ ν := by
    intro τ ρ μ ν
    unfold riemannLow5 riemann5 Coordinate.riemann
    simp only [Fin.sum_univ_five]; ring
  have hskew_first : ∀ τ ρ μ ν : Fin 5, riemannLow5 g x ρ τ μ ν = -riemannLow5 g x τ ρ μ ν := by
    intro τ ρ μ ν
    have hgd (a b : Fin 5) := differentiableComponent5 hOpen hx (hg a b)
    have hpgd (c a b : Fin 5) := differentiablePartial5 hOpen hx (hg a b) c
    have hΓd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a b)
    have hd_low : ∀ t c a b : Fin 5,
        ∑ σ : Fin 5, g x t σ * pderiv5 c (fun z => christoffel5 g z σ a b) x =
          (1 / 2 : ℝ) * (pderiv5 c (pderiv5 a (fun z => g z b t)) x +
            pderiv5 c (pderiv5 b (fun z => g z a t)) x -
            pderiv5 c (pderiv5 t (fun z => g z a b)) x) -
          ∑ σ : Fin 5, pderiv5 c (fun z => g z t σ) x * christoffel5 g x σ a b := by
      intro t c a b
      have hev : (fun z => ∑ σ : Fin 5, g z t σ * christoffel5 g z σ a b) =ᶠ[nhds x]
          fun z => (1 / 2 : ℝ) * (pderiv5 a (fun w => g w b t) z +
            pderiv5 b (fun w => g w a t) z - pderiv5 t (fun w => g w a b) z) := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact sum_metric_mul_christoffel5 hdet hz t a b
      have h1 := pderiv5_congr_nhds hev c
      rw [pderiv5_sum univ (f := fun σ z => g z t σ * christoffel5 g z σ a b)
        (fun σ _ => (hgd t σ).fun_mul (hΓd σ a b)) c] at h1
      have h1L : (∑ σ : Fin 5, pderiv5 c (fun z => g z t σ * christoffel5 g z σ a b) x) =
          (∑ σ : Fin 5, pderiv5 c (fun z => g z t σ) x * christoffel5 g x σ a b) +
          (∑ σ : Fin 5, g x t σ * pderiv5 c (fun z => christoffel5 g z σ a b) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => pderiv5_mul (hgd t σ) (hΓd σ a b) c
      have h1R : pderiv5 c (fun z => (1 / 2 : ℝ) * (pderiv5 a (fun w => g w b t) z +
            pderiv5 b (fun w => g w a t) z - pderiv5 t (fun w => g w a b) z)) x =
          (1 / 2 : ℝ) * (pderiv5 c (pderiv5 a (fun z => g z b t)) x +
            pderiv5 c (pderiv5 b (fun z => g z a t)) x -
            pderiv5 c (pderiv5 t (fun z => g z a b)) x) := by
        rw [pderiv5_const_mul (1 / 2 : ℝ) (((hpgd a b t).fun_add (hpgd b a t)).fun_sub (hpgd t a b)) c,
            pderiv5_sub ((hpgd a b t).fun_add (hpgd b a t)) (hpgd t a b) c,
            pderiv5_add (hpgd a b t) (hpgd b a t) c]
      linarith
    have hdg_eq : ∀ c a b : Fin 5,
        pderiv5 c (fun z => g z a b) x =
          (∑ lam : Fin 5, g x b lam * christoffel5 g x lam c a) +
          (∑ lam : Fin 5, g x a lam * christoffel5 g x lam c b) := by
      intro c a b
      have h0 := covDerivSym2_5_metric_eq_zero hOpen hSymm hdet hx c a b
      unfold covDerivSym2_5 at h0
      have hgs : ∀ p q : Fin 5, g x p q = g x q p := fun p q => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) q) p
      have hs1 : ∑ lam : Fin 5, christoffel5 g x lam c a * g x lam b =
          ∑ lam : Fin 5, g x b lam * christoffel5 g x lam c a := by
        refine Finset.sum_congr rfl fun lam _ => by rw [hgs lam b]; ring
      have hs2 : ∑ lam : Fin 5, christoffel5 g x lam c b * g x a lam =
          ∑ lam : Fin 5, g x a lam * christoffel5 g x lam c b := by
        refine Finset.sum_congr rfl fun lam _ => by ring
      linarith
    have hlow_formula : ∀ t r : Fin 5,
        riemannLow5 g x t r μ ν =
          (1 / 2 : ℝ) * (pderiv5 μ (pderiv5 r (fun z => g z ν t)) x -
            pderiv5 μ (pderiv5 t (fun z => g z ν r)) x -
            pderiv5 ν (pderiv5 r (fun z => g z μ t)) x +
            pderiv5 ν (pderiv5 t (fun z => g z μ r)) x) +
          ∑ σ : Fin 5, ∑ lam : Fin 5, g x σ lam *
            (christoffel5 g x lam ν t * christoffel5 g x σ μ r -
             christoffel5 g x lam μ t * christoffel5 g x σ ν r) := by
      intro t r
      unfold riemannLow5 riemann5 Coordinate.riemann
      have hdist :
          ∑ σ : Fin 5, g x t σ *
            (pderiv5 μ (fun z => christoffel5 g z σ ν r) x -
             pderiv5 ν (fun z => christoffel5 g z σ μ r) x +
             ∑ lam : Fin 5,
               (christoffel5 g x σ μ lam * christoffel5 g x lam ν r -
                christoffel5 g x σ ν lam * christoffel5 g x lam μ r)) =
          (∑ σ : Fin 5, g x t σ * pderiv5 μ (fun z => christoffel5 g z σ ν r) x) -
          (∑ σ : Fin 5, g x t σ * pderiv5 ν (fun z => christoffel5 g z σ μ r) x) +
          ∑ σ : Fin 5, ∑ lam : Fin 5, g x t σ *
            (christoffel5 g x σ μ lam * christoffel5 g x lam ν r -
             christoffel5 g x σ ν lam * christoffel5 g x lam μ r) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hdist, hd_low t μ ν r, hd_low t ν μ r]
      simp_rw [hdg_eq μ t _, hdg_eq ν t _]
      rw [pderiv5_comm hOpen (hg r t) hx μ ν]
      have hpm : pderiv5 ν (pderiv5 μ (fun z => g z r t)) x =
          pderiv5 ν (pderiv5 μ (fun z => g z t r)) x := by
        have hev : pderiv5 μ (fun z => g z r t) =ᶠ[nhds x] pderiv5 μ (fun z => g z t r) := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact pderiv5_metric_symm hOpen hSymm hz μ r t
        exact pderiv5_congr_nhds hev ν
      rw [hpm]
      simp only [Fin.sum_univ_five]; ring
    have hsum_zero : riemannLow5 g x ρ τ μ ν + riemannLow5 g x τ ρ μ ν = 0 := by
      rw [hlow_formula ρ τ, hlow_formula τ ρ]
      have hgs : ∀ a b : Fin 5, g x a b = g x b a := fun a b => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
      have hms : ∀ c d a b : Fin 5,
          pderiv5 c (pderiv5 d (fun z => g z a b)) x =
            pderiv5 c (pderiv5 d (fun z => g z b a)) x := by
        intro c d a b
        have hev : pderiv5 d (fun z => g z a b) =ᶠ[nhds x] pderiv5 d (fun z => g z b a) := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact pderiv5_metric_symm hOpen hSymm hz d a b
        exact pderiv5_congr_nhds hev c
      rw [hms μ τ ν ρ, hms μ ρ ν τ, hms ν τ μ ρ, hms ν ρ μ τ]
      have hquad_cancel :
          (∑ σ : Fin 5, ∑ lam : Fin 5, g x σ lam *
            (christoffel5 g x lam ν ρ * christoffel5 g x σ μ τ -
             christoffel5 g x lam μ ρ * christoffel5 g x σ ν τ)) +
          (∑ σ : Fin 5, ∑ lam : Fin 5, g x σ lam *
            (christoffel5 g x lam ν τ * christoffel5 g x σ μ ρ -
             christoffel5 g x lam μ τ * christoffel5 g x σ ν ρ)) = 0 := by
        have hswap :
            (∑ σ : Fin 5, ∑ lam : Fin 5, g x σ lam *
              (christoffel5 g x lam ν ρ * christoffel5 g x σ μ τ -
               christoffel5 g x lam μ ρ * christoffel5 g x σ ν τ)) =
            (∑ lam : Fin 5, ∑ σ : Fin 5, g x σ lam *
              (christoffel5 g x lam ν ρ * christoffel5 g x σ μ τ -
               christoffel5 g x lam μ ρ * christoffel5 g x σ ν τ)) := Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        convert Finset.sum_const_zero with a _
        rw [← Finset.sum_add_distrib]
        convert Finset.sum_const_zero with b _
        rw [hgs b a]
        ring
      linarith [hquad_cancel]
    linarith [hsum_zero]
  have hpair : ∀ τ ρ μ ν : Fin 5, riemannLow5 g x τ ρ μ ν = riemannLow5 g x μ ν τ ρ := by
    intro τ ρ μ ν
    have hbLow : ∀ a b c d : Fin 5,
        riemannLow5 g x a b c d + riemannLow5 g x a c d b + riemannLow5 g x a d b c = 0 := by
      intro a b c d
      unfold riemannLow5
      have hsum :
          (∑ σ : Fin 5, g x a σ * riemann5 g x σ b c d) +
          (∑ σ : Fin 5, g x a σ * riemann5 g x σ c d b) +
          (∑ σ : Fin 5, g x a σ * riemann5 g x σ d b c) =
          ∑ σ : Fin 5, g x a σ *
            (riemann5 g x σ b c d + riemann5 g x σ c d b + riemann5 g x σ d b c) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hsum]
      refine Finset.sum_eq_zero fun σ _ => by rw [hbianchi1 σ b c d, mul_zero]
    have e1 := hbLow τ ρ μ ν
    have e2 := hbLow ρ μ ν τ
    have e3 := hbLow μ ν τ ρ
    have e5 := hbLow ν τ ρ μ
    have s1 := hskew_first τ ρ μ ν
    have s2 := hskew_last ρ τ ν μ
    have s3 := hskew_first μ ν τ ρ
    have s5 := hskew_last ν μ ρ τ
    have s5 := hskew_first τ μ ν ρ
    have s6 := hskew_last μ τ ρ ν
    have s7 := hskew_first ρ ν τ μ
    have s8 := hskew_last ν ρ μ τ
    have s9 := hskew_first τ ν ρ μ
    have s10 := hskew_first ρ μ ν τ
    linarith
  exact ⟨hbianchi1, hskew_last, hskew_first, hpair⟩

lemma covDeriv13_5_riemann5_skew_last
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (c σ ρ μ ν : Fin 5) :
    covDeriv13_5 g (riemann5 g) x c σ ρ ν μ =
      -covDeriv13_5 g (riemann5 g) x c σ ρ μ ν := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann5 g z σ ρ μ ν) U := by
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm σ ν ρ) μ).sub
      (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm σ μ ρ) ν)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm σ μ lam).mul (hΓ_sm lam ν ρ)).sub ((hΓ_sm σ ν lam).mul (hΓ_sm lam μ ρ)))
  have hRd : DifferentiableAt ℝ (fun z => riemann5 g z σ ρ μ ν) x :=
    (hR_sm.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hskew : ∀ s r a b : Fin 5, ∀ z : Vec5,
      riemann5 g z s r b a = -riemann5 g z s r a b := by
    intro s r a b z; unfold riemann5 Coordinate.riemann; simp only [Fin.sum_univ_five]; ring
  have hp : pderiv5 c (fun z => riemann5 g z σ ρ ν μ) x =
      -pderiv5 c (fun z => riemann5 g z σ ρ μ ν) x := by
    have hfn : (fun z => riemann5 g z σ ρ ν μ) = fun z => (-1 : ℝ) * riemann5 g z σ ρ μ ν := by
      ext z; linarith [hskew σ ρ μ ν z]
    rw [hfn, pderiv5_const_mul (-1 : ℝ) hRd c]
    ring
  unfold covDeriv13_5
  rw [hp]
  have hs1 : ∑ lam : Fin 5, christoffel5 g x σ c lam * riemann5 g x lam ρ ν μ =
      - ∑ lam : Fin 5, christoffel5 g x σ c lam * riemann5 g x lam ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew lam ρ μ ν x]; ring
  have hs2 : ∑ lam : Fin 5, christoffel5 g x lam c ρ * riemann5 g x σ lam ν μ =
      - ∑ lam : Fin 5, christoffel5 g x lam c ρ * riemann5 g x σ lam μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ lam μ ν x]; ring
  have hs3 : ∑ lam : Fin 5, christoffel5 g x lam c ν * riemann5 g x σ ρ lam μ =
      - ∑ lam : Fin 5, christoffel5 g x lam c ν * riemann5 g x σ ρ μ lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ ρ μ lam x]; ring
  have hs5 : ∑ lam : Fin 5, christoffel5 g x lam c μ * riemann5 g x σ ρ ν lam =
      - ∑ lam : Fin 5, christoffel5 g x lam c μ * riemann5 g x σ ρ lam ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ ρ lam ν x]; ring
  linarith

/-- **Exact 5D Pure-Vacuum Curvature Divergence Vanishing**:
In any smooth 5D pure-vacuum spacetime (`SatisfiesEinsteinVacuum5 g Ω`, `Ric(g) = 0`), every
trace-divergence of `riemann5 g` vanishes identically:
1. `∑ α : Fin 5, (∇_α R)^α_{ρμν} = 0`,
2. `∑ α, ∑ β, g^{βα} (∇_β R)^σ_{ρνα} = 0`, and
3. `∑ α, ∑ β, g^{βα} (∇_β R)^σ_{ραμ} = 0`. -/
theorem riemann5_divergence_eq_zero_of_einsteinVacuum
    {g : Sym2Field5} {Ω : Set Vec5}
    (hVac : SatisfiesEinsteinVacuum5 g Ω)
    {x : Vec5} (hx : x ∈ Ω) :
    (∀ ρ μ ν : Fin 5, ∑ α : Fin 5, covDeriv13_5 g (riemann5 g) x α α ρ μ ν = 0) ∧
    (∀ σ ρ ν : Fin 5, ∑ α : Fin 5, ∑ β : Fin 5,
      (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β σ ρ ν α = 0) ∧
    (∀ σ ρ μ : Fin 5, ∑ α : Fin 5, ∑ β : Fin 5,
      (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β σ ρ α μ = 0) := by
  have hOpen := hVac.isOpen_domain
  have hg := hVac.smooth
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hR_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann5 g z s r m n) Ω := by
    intro s r m n
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hdiv_up : ∀ y ∈ Ω, ∀ ρ μ ν : Fin 5,
      ∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y α α ρ μ ν = 0 := by
    intro y hy ρ μ ν
    have hRd_y (s r m n : Fin 5) := differentiableComponent5 hOpen hy (hR_sm s r m n)
    have hsum_bianchi :
        (∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y α α ρ μ ν) +
        (∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y μ α ρ ν α) +
        (∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y ν α ρ α μ) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun α _ =>
        riemann5_second_bianchi hOpen hg hSymm hdet hy α ρ α μ ν
    have hcov_ric : ∀ c a b : Fin 5,
        ∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y c α a α b = 0 := by
      intro c a b
      unfold covDeriv13_5
      have hp_ric : ∑ α : Fin 5, pderiv5 c (fun z => riemann5 g z α a α b) y = 0 := by
        rw [← pderiv5_sum univ (fun α _ => hRd_y α a α b) c]
        have hev : (fun z => ∑ α : Fin 5, riemann5 g z α a α b) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen.mem_nhds hy] with z hz
          exact hVac.ricci_zero z hz a b
        rw [pderiv5_congr_nhds hev c]; exact pderiv5_const _ _ _
      have hric_y : ∀ p q : Fin 5, ∑ α : Fin 5, riemann5 g y α p α q = 0 :=
        fun p q => hVac.ricci_zero y hy p q
      have hsplit :
          ∑ α : Fin 5,
            (pderiv5 c (fun z => riemann5 g z α a α b) y +
             (∑ lam : Fin 5, christoffel5 g y α c lam * riemann5 g y lam a α b) -
             (∑ lam : Fin 5, christoffel5 g y lam c a * riemann5 g y α lam α b) -
             (∑ lam : Fin 5, christoffel5 g y lam c α * riemann5 g y α a lam b) -
             (∑ lam : Fin 5, christoffel5 g y lam c b * riemann5 g y α a α lam)) =
          (∑ α : Fin 5, pderiv5 c (fun z => riemann5 g z α a α b) y) -
          (∑ lam : Fin 5, christoffel5 g y lam c a * (∑ α : Fin 5, riemann5 g y α lam α b)) -
          (∑ lam : Fin 5, christoffel5 g y lam c b * (∑ α : Fin 5, riemann5 g y α a α lam)) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hsplit, hp_ric]
      simp_rw [hric_y, mul_zero]
      simp
    have hcov_ric_skew :
        ∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y μ α ρ ν α =
          - ∑ α : Fin 5, covDeriv13_5 g (riemann5 g) y μ α ρ α ν := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ =>
        covDeriv13_5_riemann5_skew_last hOpen hg hdet hy μ α ρ α ν
    rw [hcov_ric ν ρ μ, hcov_ric_skew, hcov_ric μ ρ ν] at hsum_bianchi
    linarith
  have hdiv_3 : ∀ σ ρ μ : Fin 5,
      ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β σ ρ α μ = 0 := by
    intro σ ρ μ
    have hlow_τ : ∀ τ : Fin 5,
        ∑ s : Fin 5, g x τ s *
          (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β s ρ α μ) = 0 := by
      intro τ
      have hgd (p q : Fin 5) := differentiableComponent5 hOpen hx (hg p q)
      have hRd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hR_sm s r m n)
      have hcov_low_pair : ∀ β α : Fin 5,
          ∑ s : Fin 5, g x τ s * covDeriv13_5 g (riemann5 g) x β s ρ α μ =
            ∑ s : Fin 5, g x α s * covDeriv13_5 g (riemann5 g) x β s μ τ ρ := by
        intro β α
        have hpair_ev : (fun z => riemannLow5 g z τ ρ α μ) =ᶠ[nhds x]
            fun z => riemannLow5 g z α μ τ ρ := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact (riemann5_algebraic_symmetries hOpen hg hSymm hdet hz).2.2.2 τ ρ α μ
        have hp_pair := pderiv5_congr_nhds hpair_ev β
        have hcov_low_expand : ∀ (a b c d : Fin 5),
            ∑ s : Fin 5, g x a s * covDeriv13_5 g (riemann5 g) x β s b c d =
              pderiv5 β (fun z => riemannLow5 g z a b c d) x -
              (∑ lam : Fin 5, christoffel5 g x lam β a * riemannLow5 g x lam b c d) -
              (∑ lam : Fin 5, christoffel5 g x lam β b * riemannLow5 g x a lam c d) -
              (∑ lam : Fin 5, christoffel5 g x lam β c * riemannLow5 g x a b lam d) -
              (∑ lam : Fin 5, christoffel5 g x lam β d * riemannLow5 g x a b c lam) := by
          intro a b c d
          unfold covDeriv13_5 riemannLow5
          have hp_prod :
              pderiv5 β (fun z => ∑ s : Fin 5, g z a s * riemann5 g z s b c d) x =
                (∑ s : Fin 5, pderiv5 β (fun z => g z a s) x * riemann5 g x s b c d) +
                (∑ s : Fin 5, g x a s * pderiv5 β (fun z => riemann5 g z s b c d) x) := by
            rw [pderiv5_sum univ (f := fun s z => g z a s * riemann5 g z s b c d)
              (fun s _ => (hgd a s).fun_mul (hRd s b c d)) β, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => pderiv5_mul (hgd a s) (hRd s b c d) β
          have hdg : ∀ s : Fin 5,
              pderiv5 β (fun z => g z a s) x =
                (∑ lam : Fin 5, christoffel5 g x lam β a * g x lam s) +
                (∑ lam : Fin 5, christoffel5 g x lam β s * g x a lam) := by
            intro s
            have h0 := covDerivSym2_5_metric_eq_zero hOpen hSymm hdet hx β a s
            unfold covDerivSym2_5 at h0
            linarith
          rw [hp_prod]
          simp_rw [hdg]
          simp only [Fin.sum_univ_five]; ring
        rw [hcov_low_expand τ ρ α μ, hcov_low_expand α μ τ ρ, hp_pair]
        have hp_pt : ∀ p q r s : Fin 5, riemannLow5 g x p q r s = riemannLow5 g x r s p q :=
          fun p q r s => (riemann5_algebraic_symmetries hOpen hg hSymm hdet hx).2.2.2 p q r s
        simp_rw [hp_pt τ ρ _ _, hp_pt τ _ α μ, hp_pt _ ρ α μ]
        ring
      have hex :
          ∑ s : Fin 5, g x τ s *
            (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β s ρ α μ) =
          ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
            (∑ s : Fin 5, g x τ s * covDeriv13_5 g (riemann5 g) x β s ρ α μ) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      simp_rw [hcov_low_pair]
      have hinv_l : (g x)⁻¹ * g x = 1 :=
        Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
      have hcoll :
          ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
            (∑ s : Fin 5, g x α s * covDeriv13_5 g (riemann5 g) x β s μ τ ρ) =
          ∑ β : Fin 5, ∑ s : Fin 5, ((g x)⁻¹ * g x) β s *
            covDeriv13_5 g (riemann5 g) x β s μ τ ρ := by
        simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
      rw [hcoll, hinv_l]
      have hone :
          ∑ β : Fin 5, ∑ s : Fin 5, (1 : Matrix (Fin 5) (Fin 5) ℝ) β s *
            covDeriv13_5 g (riemann5 g) x β s μ τ ρ =
          ∑ β : Fin 5, covDeriv13_5 g (riemann5 g) x β β μ τ ρ := by
        simp [Matrix.one_apply]
      rw [hone, hdiv_up x hx μ τ ρ]
    have hinv_l : (g x)⁻¹ * g x = 1 :=
      Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    calc ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β σ ρ α μ
        = ∑ s : Fin 5, ((g x)⁻¹ * g x) σ s *
            (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β s ρ α μ) := by
            rw [hinv_l]; simp [Matrix.one_apply]
      _ = ∑ τ : Fin 5, (g x)⁻¹ σ τ *
            (∑ s : Fin 5, g x τ s *
              (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β s ρ α μ)) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
      _ = 0 := by simp_rw [hlow_τ, mul_zero]; simp
  have hdiv_5 : ∀ σ ρ ν : Fin 5,
      ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β σ ρ ν α = 0 := by
    intro σ ρ ν
    have hcov_skew : ∀ β α : Fin 5,
        covDeriv13_5 g (riemann5 g) x β σ ρ ν α = -covDeriv13_5 g (riemann5 g) x β σ ρ α ν :=
      fun β α => covDeriv13_5_riemann5_skew_last hOpen hg hdet hx β σ ρ α ν
    simp_rw [hcov_skew]
    have hneg :
        ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * (-covDeriv13_5 g (riemann5 g) x β σ ρ α ν) =
          - ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv13_5 g (riemann5 g) x β σ ρ α ν := by
      simp only [Fin.sum_univ_five]; ring
    rw [hneg, hdiv_3 σ ρ ν, neg_zero]
  exact ⟨hdiv_up x hx, hdiv_5, hdiv_3⟩

/-- **Exact Ricci Commutator Identity for `(1, 3)` Curvature-Type Tensors**:
For any smooth symmetric nonsingular 5D metric `g` and smooth `(1, 3)` tensor `T` on an open set `U`,
`((∇_β ∇_μ - ∇_μ ∇_β) T)^σ_{ρ a b} = R^σ_{λ β μ} T^λ_{ρ a b} - R^λ_{ρ β μ} T^σ_{λ a b} - R^λ_{a β μ} T^σ_{ρ λ b} - R^λ_{b β μ} T^σ_{ρ a λ}`. -/
theorem covDeriv2_13_ricci_comm
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hT : ∀ s r a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r a b) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (β μ σ ρ a b : Fin 5) :
    covDeriv14_5 g (covDeriv13_5 g T) x β μ σ ρ a b -
    covDeriv14_5 g (covDeriv13_5 g T) x μ β σ ρ a b =
      (∑ lam : Fin 5, riemann5 g x σ lam β μ * T x lam ρ a b) -
      (∑ lam : Fin 5, riemann5 g x lam ρ β μ * T x σ lam a b) -
      (∑ lam : Fin 5, riemann5 g x lam a β μ * T x σ ρ lam b) -
      (∑ lam : Fin 5, riemann5 g x lam b β μ * T x σ ρ a lam) := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hΓd (s p q : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s p q)
  have hTd (s r p q : Fin 5) := differentiableComponent5 hOpen hx (hT s r p q)
  have hpTd : ∀ c s r p q : Fin 5, DifferentiableAt ℝ (pderiv5 c (fun z => T z s r p q)) x :=
    fun c s r p q =>
      ((contDiffOn_pderiv5_of_isOpen hOpen (hT s r p q) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_cov : ∀ d c : Fin 5,
      pderiv5 d (fun z => covDeriv13_5 g T z c σ ρ a b) x =
        pderiv5 d (pderiv5 c (fun z => T z σ ρ a b)) x +
        (∑ lam : Fin 5, (pderiv5 d (fun z => christoffel5 g z σ c lam) x * T x lam ρ a b +
          christoffel5 g x σ c lam * pderiv5 d (fun z => T z lam ρ a b) x)) -
        (∑ lam : Fin 5, (pderiv5 d (fun z => christoffel5 g z lam c ρ) x * T x σ lam a b +
          christoffel5 g x lam c ρ * pderiv5 d (fun z => T z σ lam a b) x)) -
        (∑ lam : Fin 5, (pderiv5 d (fun z => christoffel5 g z lam c a) x * T x σ ρ lam b +
          christoffel5 g x lam c a * pderiv5 d (fun z => T z σ ρ lam b) x)) -
        (∑ lam : Fin 5, (pderiv5 d (fun z => christoffel5 g z lam c b) x * T x σ ρ a lam +
          christoffel5 g x lam c b * pderiv5 d (fun z => T z σ ρ a lam) x)) := by
    intro d c
    unfold covDeriv13_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z σ c lam * T z lam ρ a b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd σ c lam).fun_mul (hTd lam ρ a b)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam c ρ * T z σ lam a b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c ρ).fun_mul (hTd σ lam a b)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam c a * T z σ ρ lam b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c a).fun_mul (hTd σ ρ lam b)
    have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam c b * T z σ ρ a lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c b).fun_mul (hTd σ ρ a lam)
    rw [pderiv5_sub ((((hpTd c σ ρ a b).fun_add hs1).fun_sub hs2).fun_sub hs3) hs5 d,
        pderiv5_sub (((hpTd c σ ρ a b).fun_add hs1).fun_sub hs2) hs3 d,
        pderiv5_sub ((hpTd c σ ρ a b).fun_add hs1) hs2 d,
        pderiv5_add (hpTd c σ ρ a b) hs1 d,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z σ c lam * T z lam ρ a b)
          (fun lam _ => (hΓd σ c lam).fun_mul (hTd lam ρ a b)) d,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam c ρ * T z σ lam a b)
          (fun lam _ => (hΓd lam c ρ).fun_mul (hTd σ lam a b)) d,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam c a * T z σ ρ lam b)
          (fun lam _ => (hΓd lam c a).fun_mul (hTd σ ρ lam b)) d,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam c b * T z σ ρ a lam)
          (fun lam _ => (hΓd lam c b).fun_mul (hTd σ ρ a lam)) d]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd σ c lam) (hTd lam ρ a b) d
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam c ρ) (hTd σ lam a b) d
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam c a) (hTd σ ρ lam b) d
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam c b) (hTd σ ρ a lam) d
  unfold covDeriv14_5
  have htor :
      (∑ lam : Fin 5, christoffel5 g x lam β μ * covDeriv13_5 g T x lam σ ρ a b) =
      (∑ lam : Fin 5, christoffel5 g x lam μ β * covDeriv13_5 g T x lam σ ρ a b) := by
    refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel5_symm hOpen hSymm hx lam β μ]
  rw [htor, hd_cov β μ, hd_cov μ β,
      pderiv5_comm hOpen (hT σ ρ a b) hx β μ]
  unfold covDeriv13_5 riemann5 Coordinate.riemann
  simp only [Fin.sum_univ_five]
  ring

private lemma sum_inv_metric_covDeriv14_last_eq_zero
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hS_sm : ∀ a s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hdiv : ∀ z ∈ U, ∀ s r m : Fin 5, ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * S z β s r m α = 0)
    {x : Vec5} (hx : x ∈ U) (c σ ρ ν : Fin 5) :
    ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * covDeriv14_5 g S x c β σ ρ ν α = 0 := by
  have hgid (p q : Fin 5) := differentiableComponent5 hOpen hx (contDiffOn_matrix5_inv hg hdet p q)
  have hSd (a s r m n : Fin 5) := differentiableComponent5 hOpen hx (hS_sm a s r m n)
  have hev : (fun z => ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * S z β σ ρ ν α) =ᶠ[nhds x]
      fun _ => (0 : ℝ) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact hdiv z hz σ ρ ν
  have hd0 : pderiv5 c (fun z => ∑ α : Fin 5, ∑ β : Fin 5, (g z)⁻¹ β α * S z β σ ρ ν α) x = 0 := by
    rw [pderiv5_congr_nhds hev c]; exact pderiv5_const _ _ _
  rw [pderiv5_sum univ (f := fun α z => ∑ β : Fin 5, (g z)⁻¹ β α * S z β σ ρ ν α)
    (fun α _ => DifferentiableAt.fun_sum fun β _ => (hgid β α).fun_mul (hSd β σ ρ ν α)) c] at hd0
  have hd_inner :
      (∑ α : Fin 5, pderiv5 c (fun z => ∑ β : Fin 5, (g z)⁻¹ β α * S z β σ ρ ν α) x) =
      (∑ α : Fin 5, ∑ β : Fin 5, pderiv5 c (fun z => (g z)⁻¹ β α) x * S x β σ ρ ν α) +
      (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * pderiv5 c (fun z => S z β σ ρ ν α) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv5_sum univ (f := fun β z => (g z)⁻¹ β α * S z β σ ρ ν α)
      (fun β _ => (hgid β α).fun_mul (hSd β σ ρ ν α)) c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => pderiv5_mul (hgid β α) (hSd β σ ρ ν α) c
  rw [hd_inner] at hd0
  simp_rw [pderiv5_inv_metric5_eq hOpen hg hSymm hdet hx c] at hd0
  unfold covDeriv14_5
  have hdiv_s : ∀ lam : Fin 5, ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * S x β lam ρ ν α = 0 :=
    fun lam => hdiv x hx lam ρ ν
  have hdiv_r : ∀ lam : Fin 5, ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * S x β σ lam ν α = 0 :=
    fun lam => hdiv x hx σ lam ν
  have hdiv_m : ∀ lam : Fin 5, ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * S x β σ ρ lam α = 0 :=
    fun lam => hdiv x hx σ ρ lam
  have hsplit :
      ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (pderiv5 c (fun z => S z β σ ρ ν α) x +
         (∑ lam : Fin 5, christoffel5 g x σ c lam * S x β lam ρ ν α) -
         (∑ lam : Fin 5, christoffel5 g x lam c β * S x lam σ ρ ν α) -
         (∑ lam : Fin 5, christoffel5 g x lam c ρ * S x β σ lam ν α) -
         (∑ lam : Fin 5, christoffel5 g x lam c ν * S x β σ ρ lam α) -
         (∑ lam : Fin 5, christoffel5 g x lam c α * S x β σ ρ ν lam)) =
      ((∑ α : Fin 5, ∑ β : Fin 5,
          (-(∑ lam : Fin 5, christoffel5 g x β c lam * (g x)⁻¹ lam α) -
            (∑ lam : Fin 5, christoffel5 g x α c lam * (g x)⁻¹ β lam)) * S x β σ ρ ν α) +
       (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * pderiv5 c (fun z => S z β σ ρ ν α) x)) +
      (∑ lam : Fin 5, christoffel5 g x σ c lam *
        (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * S x β lam ρ ν α)) -
      (∑ lam : Fin 5, christoffel5 g x lam c ρ *
        (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * S x β σ lam ν α)) -
      (∑ lam : Fin 5, christoffel5 g x lam c ν *
        (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α * S x β σ ρ lam α)) := by
    simp only [Fin.sum_univ_five]; ring
  rw [hsplit, hd0]
  simp_rw [hdiv_s, hdiv_r, hdiv_m, mul_zero]
  simp

private lemma covDeriv14_5_skew_last
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hS_sm : ∀ a s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hskew : ∀ z ∈ U, ∀ a s r m n : Fin 5, S z a s r n m = -S z a s r m n)
    {x : Vec5} (hx : x ∈ U) (β α σ ρ μ ν : Fin 5) :
    covDeriv14_5 g S x β α σ ρ ν μ = -covDeriv14_5 g S x β α σ ρ μ ν := by
  have hSd : DifferentiableAt ℝ (fun z => S z α σ ρ μ ν) x :=
    ((hS_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp : pderiv5 β (fun z => S z α σ ρ ν μ) x = -pderiv5 β (fun z => S z α σ ρ μ ν) x := by
    have hev : (fun z => S z α σ ρ ν μ) =ᶠ[nhds x] fun z => (-1 : ℝ) * S z α σ ρ μ ν := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      linarith [hskew z hz α σ ρ μ ν]
    rw [pderiv5_congr_nhds hev β, pderiv5_const_mul (-1 : ℝ) hSd β]
    ring
  unfold covDeriv14_5
  rw [hp]
  have hs1 : ∑ lam : Fin 5, christoffel5 g x σ β lam * S x α lam ρ ν μ =
      - ∑ lam : Fin 5, christoffel5 g x σ β lam * S x α lam ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α lam ρ μ ν]; ring
  have hs2 : ∑ lam : Fin 5, christoffel5 g x lam β α * S x lam σ ρ ν μ =
      - ∑ lam : Fin 5, christoffel5 g x lam β α * S x lam σ ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx lam σ ρ μ ν]; ring
  have hs3 : ∑ lam : Fin 5, christoffel5 g x lam β ρ * S x α σ lam ν μ =
      - ∑ lam : Fin 5, christoffel5 g x lam β ρ * S x α σ lam μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ lam μ ν]; ring
  have hs5 : ∑ lam : Fin 5, christoffel5 g x lam β ν * S x α σ ρ lam μ =
      - ∑ lam : Fin 5, christoffel5 g x lam β ν * S x α σ ρ μ lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ ρ μ lam]; ring
  have hs5 : ∑ lam : Fin 5, christoffel5 g x lam β μ * S x α σ ρ ν lam =
      - ∑ lam : Fin 5, christoffel5 g x lam β μ * S x α σ ρ lam ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ ρ lam ν]; ring
  linarith

/-- **Exact 5D Pure-Vacuum Penrose–Eddington Geometric Curvature Wave Equation**
(Penrose 1960; Ionescu–Klainerman `arXiv:1108.3575`, §2):
In any smooth 5D pure-vacuum spacetime (`SatisfiesEinsteinVacuum5 g Ω`, `Ric(g) = 0`), the
covariant geometric wave operator `(□_g Riem)^σ_{ρμν} = ∑_{α, β} g^{βα} (∇_β ∇_α R)^σ_{ρμν}` equals
an explicit purely algebraic quadratic curvature tensor `Riem * Riem` with zero curvature
derivatives on the right-hand side. -/
theorem penrose_einstein_vacuum_riemann_wave_equation
    {g : Sym2Field5} {Ω : Set Vec5}
    (hVac : SatisfiesEinsteinVacuum5 g Ω)
    {x : Vec5} (hx : x ∈ Ω) (σ ρ μ ν : Fin 5) :
    ∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν =
      - ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (((∑ lam : Fin 5, riemann5 g x σ lam β μ * riemann5 g x lam ρ ν α) -
          (∑ lam : Fin 5, riemann5 g x lam ρ β μ * riemann5 g x σ lam ν α) -
          (∑ lam : Fin 5, riemann5 g x lam ν β μ * riemann5 g x σ ρ lam α) -
          (∑ lam : Fin 5, riemann5 g x lam α β μ * riemann5 g x σ ρ ν lam)) +
         ((∑ lam : Fin 5, riemann5 g x σ lam β ν * riemann5 g x lam ρ α μ) -
          (∑ lam : Fin 5, riemann5 g x lam ρ β ν * riemann5 g x σ lam α μ) -
          (∑ lam : Fin 5, riemann5 g x lam α β ν * riemann5 g x σ ρ lam μ) -
          (∑ lam : Fin 5, riemann5 g x lam μ β ν * riemann5 g x σ ρ α lam))) := by
  have hOpen := hVac.isOpen_domain
  have hg := hVac.smooth
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hR_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann5 g z s r m n) Ω := by
    intro s r m n
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_5 g (riemann5 g) z a s r m n) Ω := by
    intro a s r m n
    unfold covDeriv13_5
    exact ((((contDiffOn_pderiv5_of_isOpen hOpen (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  -- Differentiate second Bianchi covariantly along β at x
  have hcov_bianchi : ∀ β α : Fin 5,
      covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
      covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β μ σ ρ ν α +
      covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β ν σ ρ α μ = 0 := by
    intro β α
    have hSd : ∀ a s r m n : Fin 5,
        DifferentiableAt ℝ (fun z => covDeriv13_5 g (riemann5 g) z a s r m n) x :=
      fun a s r m n => ((hcovR_sm a s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hev : (fun z =>
        covDeriv13_5 g (riemann5 g) z α σ ρ μ ν +
        covDeriv13_5 g (riemann5 g) z μ σ ρ ν α +
        covDeriv13_5 g (riemann5 g) z ν σ ρ α μ) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact riemann5_second_bianchi hOpen hg hSymm hdet hz σ ρ α μ ν
    have hp0 : pderiv5 β (fun z =>
        covDeriv13_5 g (riemann5 g) z α σ ρ μ ν +
        covDeriv13_5 g (riemann5 g) z μ σ ρ ν α +
        covDeriv13_5 g (riemann5 g) z ν σ ρ α μ) x = 0 := by
      rw [pderiv5_congr_nhds hev β]; exact pderiv5_const _ _ _
    rw [pderiv5_add ((hSd α σ ρ μ ν).fun_add (hSd μ σ ρ ν α)) (hSd ν σ ρ α μ) β,
        pderiv5_add (hSd α σ ρ μ ν) (hSd μ σ ρ ν α) β] at hp0
    have hb_s : ∀ lam : Fin 5,
        covDeriv13_5 g (riemann5 g) x α lam ρ μ ν +
        covDeriv13_5 g (riemann5 g) x μ lam ρ ν α +
        covDeriv13_5 g (riemann5 g) x ν lam ρ α μ = 0 :=
      fun lam => riemann5_second_bianchi hOpen hg hSymm hdet hx lam ρ α μ ν
    have hb_r : ∀ lam : Fin 5,
        covDeriv13_5 g (riemann5 g) x α σ lam μ ν +
        covDeriv13_5 g (riemann5 g) x μ σ lam ν α +
        covDeriv13_5 g (riemann5 g) x ν σ lam α μ = 0 :=
      fun lam => riemann5_second_bianchi hOpen hg hSymm hdet hx σ lam α μ ν
    have hb_1 : ∀ lam : Fin 5,
        covDeriv13_5 g (riemann5 g) x lam σ ρ μ ν +
        covDeriv13_5 g (riemann5 g) x μ σ ρ ν lam +
        covDeriv13_5 g (riemann5 g) x ν σ ρ lam μ = 0 :=
      fun lam => riemann5_second_bianchi hOpen hg hSymm hdet hx σ ρ lam μ ν
    have hb_2 : ∀ lam : Fin 5,
        covDeriv13_5 g (riemann5 g) x α σ ρ lam ν +
        covDeriv13_5 g (riemann5 g) x lam σ ρ ν α +
        covDeriv13_5 g (riemann5 g) x ν σ ρ α lam = 0 :=
      fun lam => riemann5_second_bianchi hOpen hg hSymm hdet hx σ ρ α lam ν
    have hb_3 : ∀ lam : Fin 5,
        covDeriv13_5 g (riemann5 g) x α σ ρ μ lam +
        covDeriv13_5 g (riemann5 g) x μ σ ρ lam α +
        covDeriv13_5 g (riemann5 g) x lam σ ρ α μ = 0 :=
      fun lam => riemann5_second_bianchi hOpen hg hSymm hdet hx σ ρ α μ lam
    unfold covDeriv14_5
    have hsplit :
        (pderiv5 β (fun z => covDeriv13_5 g (riemann5 g) z α σ ρ μ ν) x +
         (∑ lam : Fin 5, christoffel5 g x σ β lam * covDeriv13_5 g (riemann5 g) x α lam ρ μ ν) -
         (∑ lam : Fin 5, christoffel5 g x lam β α * covDeriv13_5 g (riemann5 g) x lam σ ρ μ ν) -
         (∑ lam : Fin 5, christoffel5 g x lam β ρ * covDeriv13_5 g (riemann5 g) x α σ lam μ ν) -
         (∑ lam : Fin 5, christoffel5 g x lam β μ * covDeriv13_5 g (riemann5 g) x α σ ρ lam ν) -
         (∑ lam : Fin 5, christoffel5 g x lam β ν * covDeriv13_5 g (riemann5 g) x α σ ρ μ lam)) +
        (pderiv5 β (fun z => covDeriv13_5 g (riemann5 g) z μ σ ρ ν α) x +
         (∑ lam : Fin 5, christoffel5 g x σ β lam * covDeriv13_5 g (riemann5 g) x μ lam ρ ν α) -
         (∑ lam : Fin 5, christoffel5 g x lam β μ * covDeriv13_5 g (riemann5 g) x lam σ ρ ν α) -
         (∑ lam : Fin 5, christoffel5 g x lam β ρ * covDeriv13_5 g (riemann5 g) x μ σ lam ν α) -
         (∑ lam : Fin 5, christoffel5 g x lam β ν * covDeriv13_5 g (riemann5 g) x μ σ ρ lam α) -
         (∑ lam : Fin 5, christoffel5 g x lam β α * covDeriv13_5 g (riemann5 g) x μ σ ρ ν lam)) +
        (pderiv5 β (fun z => covDeriv13_5 g (riemann5 g) z ν σ ρ α μ) x +
         (∑ lam : Fin 5, christoffel5 g x σ β lam * covDeriv13_5 g (riemann5 g) x ν lam ρ α μ) -
         (∑ lam : Fin 5, christoffel5 g x lam β ν * covDeriv13_5 g (riemann5 g) x lam σ ρ α μ) -
         (∑ lam : Fin 5, christoffel5 g x lam β ρ * covDeriv13_5 g (riemann5 g) x ν σ lam α μ) -
         (∑ lam : Fin 5, christoffel5 g x lam β α * covDeriv13_5 g (riemann5 g) x ν σ ρ lam μ) -
         (∑ lam : Fin 5, christoffel5 g x lam β μ * covDeriv13_5 g (riemann5 g) x ν σ ρ α lam)) =
        (pderiv5 β (fun z => covDeriv13_5 g (riemann5 g) z α σ ρ μ ν) x +
         pderiv5 β (fun z => covDeriv13_5 g (riemann5 g) z μ σ ρ ν α) x +
         pderiv5 β (fun z => covDeriv13_5 g (riemann5 g) z ν σ ρ α μ) x) +
        (∑ lam : Fin 5, christoffel5 g x σ β lam *
          (covDeriv13_5 g (riemann5 g) x α lam ρ μ ν +
           covDeriv13_5 g (riemann5 g) x μ lam ρ ν α +
           covDeriv13_5 g (riemann5 g) x ν lam ρ α μ)) -
        (∑ lam : Fin 5, christoffel5 g x lam β ρ *
          (covDeriv13_5 g (riemann5 g) x α σ lam μ ν +
           covDeriv13_5 g (riemann5 g) x μ σ lam ν α +
           covDeriv13_5 g (riemann5 g) x ν σ lam α μ)) -
        (∑ lam : Fin 5, christoffel5 g x lam β α *
          (covDeriv13_5 g (riemann5 g) x lam σ ρ μ ν +
           covDeriv13_5 g (riemann5 g) x μ σ ρ ν lam +
           covDeriv13_5 g (riemann5 g) x ν σ ρ lam μ)) -
        (∑ lam : Fin 5, christoffel5 g x lam β μ *
          (covDeriv13_5 g (riemann5 g) x α σ ρ lam ν +
           covDeriv13_5 g (riemann5 g) x lam σ ρ ν α +
           covDeriv13_5 g (riemann5 g) x ν σ ρ α lam)) -
        (∑ lam : Fin 5, christoffel5 g x lam β ν *
          (covDeriv13_5 g (riemann5 g) x α σ ρ μ lam +
           covDeriv13_5 g (riemann5 g) x μ σ ρ lam α +
           covDeriv13_5 g (riemann5 g) x lam σ ρ α μ)) := by
      simp only [mul_add,Finset.sum_add_distrib]
      abel
    rw [hsplit, hp0]
    simp_rw [hb_s, hb_r, hb_1, hb_2, hb_3, mul_zero]
    simp
  have hdiv_zero1 :
      ∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x μ β σ ρ ν α = 0 :=
    sum_inv_metric_covDeriv14_last_eq_zero hOpen hg hSymm hdet hcovR_sm
      (fun z hz => (riemann5_divergence_eq_zero_of_einsteinVacuum hVac hz).2.1) hx μ σ ρ ν
  have hdiv_zero2 :
      ∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ α μ = 0 := by
    have hsk : ∀ β α : Fin 5,
        covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ α μ =
          -covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ μ α :=
      fun β α => covDeriv14_5_skew_last hOpen hcovR_sm
        (fun z hz a s r m n => covDeriv13_5_riemann5_skew_last hOpen hg hdet hz a s r m n)
        hx ν β σ ρ μ α
    simp_rw [hsk]
    have hneg :
        ∑ α : Fin 5, ∑ β : Fin 5,
          (g x)⁻¹ β α * (-covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ μ α) =
        - ∑ α : Fin 5, ∑ β : Fin 5,
          (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ μ α := by
      simp_rw [mul_neg,Finset.sum_neg_distrib]
    rw [hneg,
        sum_inv_metric_covDeriv14_last_eq_zero hOpen hg hSymm hdet hcovR_sm
          (fun z hz => (riemann5_divergence_eq_zero_of_einsteinVacuum hVac hz).2.1) hx ν σ ρ μ,
        neg_zero]
  have hcomm1 : ∀ β α : Fin 5,
      covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β μ σ ρ ν α =
        covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x μ β σ ρ ν α +
        ((∑ lam : Fin 5, riemann5 g x σ lam β μ * riemann5 g x lam ρ ν α) -
         (∑ lam : Fin 5, riemann5 g x lam ρ β μ * riemann5 g x σ lam ν α) -
         (∑ lam : Fin 5, riemann5 g x lam ν β μ * riemann5 g x σ ρ lam α) -
         (∑ lam : Fin 5, riemann5 g x lam α β μ * riemann5 g x σ ρ ν lam)) := by
    intro β α
    linarith [covDeriv2_13_ricci_comm hOpen hg hR_sm hSymm hdet hx β μ σ ρ ν α]
  have hcomm2 : ∀ β α : Fin 5,
      covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β ν σ ρ α μ =
        covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ α μ +
        ((∑ lam : Fin 5, riemann5 g x σ lam β ν * riemann5 g x lam ρ α μ) -
         (∑ lam : Fin 5, riemann5 g x lam ρ β ν * riemann5 g x σ lam α μ) -
         (∑ lam : Fin 5, riemann5 g x lam α β ν * riemann5 g x σ ρ lam μ) -
         (∑ lam : Fin 5, riemann5 g x lam μ β ν * riemann5 g x σ ρ α lam)) := by
    intro β α
    linarith [covDeriv2_13_ricci_comm hOpen hg hR_sm hSymm hdet hx β ν σ ρ α μ]
  have htot :
      ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
         covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β μ σ ρ ν α +
         covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β ν σ ρ α μ) = 0 := by
    simp_rw [hcov_bianchi, mul_zero]; simp
  simp_rw [hcomm1, hcomm2] at htot
  have hsplit_tot :
      ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
         (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x μ β σ ρ ν α +
          ((∑ lam : Fin 5, riemann5 g x σ lam β μ * riemann5 g x lam ρ ν α) -
           (∑ lam : Fin 5, riemann5 g x lam ρ β μ * riemann5 g x σ lam ν α) -
           (∑ lam : Fin 5, riemann5 g x lam ν β μ * riemann5 g x σ ρ lam α) -
           (∑ lam : Fin 5, riemann5 g x lam α β μ * riemann5 g x σ ρ ν lam))) +
         (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ α μ +
          ((∑ lam : Fin 5, riemann5 g x σ lam β ν * riemann5 g x lam ρ α μ) -
           (∑ lam : Fin 5, riemann5 g x lam ρ β ν * riemann5 g x σ lam α μ) -
           (∑ lam : Fin 5, riemann5 g x lam α β ν * riemann5 g x σ ρ lam μ) -
           (∑ lam : Fin 5, riemann5 g x lam μ β ν * riemann5 g x σ ρ α lam)))) =
      (∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν) +
      (∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x μ β σ ρ ν α) +
      (∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x ν β σ ρ α μ) +
      (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (((∑ lam : Fin 5, riemann5 g x σ lam β μ * riemann5 g x lam ρ ν α) -
          (∑ lam : Fin 5, riemann5 g x lam ρ β μ * riemann5 g x σ lam ν α) -
          (∑ lam : Fin 5, riemann5 g x lam ν β μ * riemann5 g x σ ρ lam α) -
          (∑ lam : Fin 5, riemann5 g x lam α β μ * riemann5 g x σ ρ ν lam)) +
         ((∑ lam : Fin 5, riemann5 g x σ lam β ν * riemann5 g x lam ρ α μ) -
          (∑ lam : Fin 5, riemann5 g x lam ρ β ν * riemann5 g x σ lam α μ) -
          (∑ lam : Fin 5, riemann5 g x lam α β ν * riemann5 g x σ ρ lam μ) -
          (∑ lam : Fin 5, riemann5 g x lam μ β ν * riemann5 g x σ ρ α lam)))) := by
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    abel
  rw [hsplit_tot,hdiv_zero1,hdiv_zero2,add_zero,add_zero] at htot
  linarith only [htot]


end TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
