module

public import TruthMines.Results.RotatingDegenerateHawkingRigidity.KillingDeformation

@[expose] public section

noncomputable section

open Filter Finset intervalIntegral Matrix MeasureTheory Set
open scoped ContDiff Real Topology

open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.RotatingDegenerateHawkingRigidity

/-! ### 10. Exact 4D Pure-Vacuum Penrose–Eddington Geometric Curvature Wave Equation -/

/-- Fully covariant `(0, 4)` Riemann tensor `R_{τρμν}(x) = ∑_σ g_{τσ}(x) R^σ_{ρμν}(x)`. -/
def riemannLow4 (g : Sym2Field4) (x : Vec4) (τ ρ μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g x τ σ * riemann4 g x σ ρ μ ν

/-- Covariant derivative `(∇_β S)^σ_{ρμν;α}` of a `(1, 4)` tensor `S(z, α, σ, ρ, μ, ν)` along `β`. -/
def covDeriv14_4 (g : Sym2Field4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  pderiv4 β (fun z => S z α σ ρ μ ν) x +
  (∑ lam : Fin 4, christoffel4 g x σ β lam * S x α lam ρ μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β α * S x lam σ ρ μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β ρ * S x α σ lam μ ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β μ * S x α σ ρ lam ν) -
  (∑ lam : Fin 4, christoffel4 g x lam β ν * S x α σ ρ μ lam)

/-- **Levi-Civita Metric Compatibility `∇_α g_{μν} = 0`**. -/
theorem covDerivSym2_4_metric_eq_zero
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (α μ ν : Fin 4) :
    covDerivSym2_4 g g x α μ ν = 0 := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  unfold covDerivSym2_4
  have h1 : ∑ lam : Fin 4, christoffel4 g x lam α μ * g x lam ν =
      ∑ lam : Fin 4, g x ν lam * christoffel4 g x lam α μ := by
    refine Finset.sum_congr rfl fun lam _ => by rw [hgs lam ν]; ring
  have h2 : ∑ lam : Fin 4, christoffel4 g x lam α ν * g x μ lam =
      ∑ lam : Fin 4, g x μ lam * christoffel4 g x lam α ν := by
    refine Finset.sum_congr rfl fun lam _ => by ring
  rw [h1, h2, sum_metric_mul_christoffel4 hdet hx ν α μ,
      sum_metric_mul_christoffel4 hdet hx μ α ν,
      pderiv4_metric_symm hOpen hSymm hx μ α ν,
      pderiv4_metric_symm hOpen hSymm hx ν α μ,
      pderiv4_metric_symm hOpen hSymm hx α μ ν]
  ring

/-- **Inverse Metric Covariant Constancy `∇_c g^{βα} = 0`**. -/
theorem pderiv4_inv_metric4_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c β α : Fin 4) :
    pderiv4 c (fun z => (g z)⁻¹ β α) x =
      -(∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α) -
       (∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam) := by
  have hgd (p q : Fin 4) := differentiableComponent4 hOpen hx (hg p q)
  have hgid (p q : Fin 4) := differentiableComponent4 hOpen hx (contDiffOn_matrix4_inv hg hdet p q)
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hlow : ∀ τ : Fin 4,
      ∑ ρ : Fin 4, g x τ ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x =
        - ∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α := by
    intro τ
    have hev : (fun z => ∑ ρ : Fin 4, g z τ ρ * (g z)⁻¹ ρ α) =ᶠ[nhds x]
        fun _ => ((1 : Matrix (Fin 4) (Fin 4) ℝ) τ α) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      have hi : g z * (g z)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (g z) (isUnit_iff_ne_zero.mpr (hdet z hz))
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hi τ) α
    have hd0 : pderiv4 c (fun z => ∑ ρ : Fin 4, g z τ ρ * (g z)⁻¹ ρ α) x = 0 := by
      rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
    rw [pderiv4_sum univ (f := fun ρ z => g z τ ρ * (g z)⁻¹ ρ α)
      (fun ρ _ => (hgd τ ρ).fun_mul (hgid ρ α)) c] at hd0
    have hprod : (∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ * (g z)⁻¹ ρ α) x) =
        (∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α) +
        (∑ ρ : Fin 4, g x τ ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ρ _ => pderiv4_mul (hgd τ ρ) (hgid ρ α) c
    linarith
  have hdg_eq : ∀ τ ρ : Fin 4,
      pderiv4 c (fun z => g z τ ρ) x =
        (∑ lam : Fin 4, christoffel4 g x lam c τ * g x lam ρ) +
        (∑ lam : Fin 4, christoffel4 g x lam c ρ * g x τ lam) := by
    intro τ ρ
    have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx c τ ρ
    unfold covDerivSym2_4 at h0
    linarith
  calc pderiv4 c (fun z => (g z)⁻¹ β α) x
      = ∑ ρ : Fin 4, ((g x)⁻¹ * g x) β ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x := by
          rw [hinv_l]; simp [Matrix.one_apply]
    _ = ∑ τ : Fin 4, (g x)⁻¹ β τ * (∑ ρ : Fin 4, g x τ ρ * pderiv4 c (fun z => (g z)⁻¹ ρ α) x) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
    _ = - ∑ τ : Fin 4, (g x)⁻¹ β τ * (∑ ρ : Fin 4, pderiv4 c (fun z => g z τ ρ) x * (g x)⁻¹ ρ α) := by
          simp_rw [hlow]; simp only [Fin.sum_univ_four]; ring
    _ = -(∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α) -
         (∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam) := by
          simp_rw [hdg_eq]
          have h1 : - ∑ τ : Fin 4, (g x)⁻¹ β τ *
                (∑ ρ : Fin 4, ((∑ lam : Fin 4, christoffel4 g x lam c τ * g x lam ρ) +
                  (∑ lam : Fin 4, christoffel4 g x lam c ρ * g x τ lam)) * (g x)⁻¹ ρ α) =
              -(∑ τ : Fin 4, ∑ lam : Fin 4, (g x)⁻¹ β τ * christoffel4 g x lam c τ * ((g x * (g x)⁻¹) lam α)) -
               (∑ ρ : Fin 4, ∑ lam : Fin 4, ((g x)⁻¹ * g x) β lam * christoffel4 g x lam c ρ * (g x)⁻¹ ρ α) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
          rw [h1, hinv_r, hinv_l]
          have hs1 : (∑ τ : Fin 4, ∑ lam : Fin 4, (g x)⁻¹ β τ * christoffel4 g x lam c τ *
              (1 : Matrix (Fin 4) (Fin 4) ℝ) lam α) =
              ∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam := by
            simp [Matrix.one_apply, mul_comm]
          have hs2 : (∑ ρ : Fin 4, ∑ lam : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) β lam *
              christoffel4 g x lam c ρ * (g x)⁻¹ ρ α) =
              ∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α := by
            simp [Matrix.one_apply]
          rw [hs1, hs2]
          ring

/-- **Exact Algebraic Symmetries of `riemann4` and `riemannLow4`**:
1. First algebraic Bianchi identity: `R^σ_{ρμν} + R^σ_{μνρ} + R^σ_{νρμ} = 0`,
2. Skew-symmetry in `(μ, ν)`: `R_{τρνμ} = - R_{τρμν}`,
3. Skew-symmetry in `(τ, ρ)`: `R_{ρτμν} = - R_{τρμν}`,
4. Pair symmetry: `R_{τρμν} = R_{μντρ}`. -/
theorem riemann4_algebraic_symmetries
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) :
    (∀ σ ρ μ ν : Fin 4,
      riemann4 g x σ ρ μ ν + riemann4 g x σ μ ν ρ + riemann4 g x σ ν ρ μ = 0) ∧
    (∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ ν μ = -riemannLow4 g x τ ρ μ ν) ∧
    (∀ τ ρ μ ν : Fin 4, riemannLow4 g x ρ τ μ ν = -riemannLow4 g x τ ρ μ ν) ∧
    (∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ μ ν = riemannLow4 g x μ ν τ ρ) := by
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hbianchi1 : ∀ σ ρ μ ν : Fin 4,
      riemann4 g x σ ρ μ ν + riemann4 g x σ μ ν ρ + riemann4 g x σ ν ρ μ = 0 := by
    intro σ ρ μ ν
    have hp_sym : ∀ c a b : Fin 4,
        pderiv4 c (fun z => christoffel4 g z σ a b) x =
          pderiv4 c (fun z => christoffel4 g z σ b a) x := by
      intro c a b
      refine pderiv4_congr_nhds ?_ c
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact christoffel4_symm hOpen hSymm hz σ a b
    unfold riemann4 Coordinate.riemann
    rw [hp_sym μ ν ρ, hp_sym ν ρ μ, hp_sym ρ μ ν]
    have hΓs : ∀ s a b : Fin 4, christoffel4 g x s a b = christoffel4 g x s b a :=
      fun s a b => christoffel4_symm hOpen hSymm hx s a b
    have hq :
        (∑ lam : Fin 4, (christoffel4 g x σ μ lam * christoffel4 g x lam ν ρ -
          christoffel4 g x σ ν lam * christoffel4 g x lam μ ρ)) +
        (∑ lam : Fin 4, (christoffel4 g x σ ν lam * christoffel4 g x lam ρ μ -
          christoffel4 g x σ ρ lam * christoffel4 g x lam ν μ)) +
        (∑ lam : Fin 4, (christoffel4 g x σ ρ lam * christoffel4 g x lam μ ν -
          christoffel4 g x σ μ lam * christoffel4 g x lam ρ ν)) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      convert Finset.sum_const_zero with lam _
      rw [hΓs lam ρ μ, hΓs lam ν μ, hΓs lam ρ ν]
      ring
    linarith
  have hskew_last : ∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ ν μ = -riemannLow4 g x τ ρ μ ν := by
    intro τ ρ μ ν
    unfold riemannLow4 riemann4 Coordinate.riemann
    simp only [Fin.sum_univ_four]; ring
  have hskew_first : ∀ τ ρ μ ν : Fin 4, riemannLow4 g x ρ τ μ ν = -riemannLow4 g x τ ρ μ ν := by
    intro τ ρ μ ν
    have hgd (a b : Fin 4) := differentiableComponent4 hOpen hx (hg a b)
    have hpgd (c a b : Fin 4) := differentiablePartial4 hOpen hx (hg a b) c
    have hΓd (s a b : Fin 4) := differentiableComponent4 hOpen hx (hΓ_sm s a b)
    have hd_low : ∀ t c a b : Fin 4,
        ∑ σ : Fin 4, g x t σ * pderiv4 c (fun z => christoffel4 g z σ a b) x =
          (1 / 2 : ℝ) * (pderiv4 c (pderiv4 a (fun z => g z b t)) x +
            pderiv4 c (pderiv4 b (fun z => g z a t)) x -
            pderiv4 c (pderiv4 t (fun z => g z a b)) x) -
          ∑ σ : Fin 4, pderiv4 c (fun z => g z t σ) x * christoffel4 g x σ a b := by
      intro t c a b
      have hev : (fun z => ∑ σ : Fin 4, g z t σ * christoffel4 g z σ a b) =ᶠ[nhds x]
          fun z => (1 / 2 : ℝ) * (pderiv4 a (fun w => g w b t) z +
            pderiv4 b (fun w => g w a t) z - pderiv4 t (fun w => g w a b) z) := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact sum_metric_mul_christoffel4 hdet hz t a b
      have h1 := pderiv4_congr_nhds hev c
      rw [pderiv4_sum univ (f := fun σ z => g z t σ * christoffel4 g z σ a b)
        (fun σ _ => (hgd t σ).fun_mul (hΓd σ a b)) c] at h1
      have h1L : (∑ σ : Fin 4, pderiv4 c (fun z => g z t σ * christoffel4 g z σ a b) x) =
          (∑ σ : Fin 4, pderiv4 c (fun z => g z t σ) x * christoffel4 g x σ a b) +
          (∑ σ : Fin 4, g x t σ * pderiv4 c (fun z => christoffel4 g z σ a b) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ _ => pderiv4_mul (hgd t σ) (hΓd σ a b) c
      have h1R : pderiv4 c (fun z => (1 / 2 : ℝ) * (pderiv4 a (fun w => g w b t) z +
            pderiv4 b (fun w => g w a t) z - pderiv4 t (fun w => g w a b) z)) x =
          (1 / 2 : ℝ) * (pderiv4 c (pderiv4 a (fun z => g z b t)) x +
            pderiv4 c (pderiv4 b (fun z => g z a t)) x -
            pderiv4 c (pderiv4 t (fun z => g z a b)) x) := by
        rw [pderiv4_const_mul (1 / 2 : ℝ) (((hpgd a b t).fun_add (hpgd b a t)).fun_sub (hpgd t a b)) c,
            pderiv4_sub ((hpgd a b t).fun_add (hpgd b a t)) (hpgd t a b) c,
            pderiv4_add (hpgd a b t) (hpgd b a t) c]
      linarith
    have hdg_eq : ∀ c a b : Fin 4,
        pderiv4 c (fun z => g z a b) x =
          (∑ lam : Fin 4, g x b lam * christoffel4 g x lam c a) +
          (∑ lam : Fin 4, g x a lam * christoffel4 g x lam c b) := by
      intro c a b
      have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx c a b
      unfold covDerivSym2_4 at h0
      have hgs : ∀ p q : Fin 4, g x p q = g x q p := fun p q => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) q) p
      have hs1 : ∑ lam : Fin 4, christoffel4 g x lam c a * g x lam b =
          ∑ lam : Fin 4, g x b lam * christoffel4 g x lam c a := by
        refine Finset.sum_congr rfl fun lam _ => by rw [hgs lam b]; ring
      have hs2 : ∑ lam : Fin 4, christoffel4 g x lam c b * g x a lam =
          ∑ lam : Fin 4, g x a lam * christoffel4 g x lam c b := by
        refine Finset.sum_congr rfl fun lam _ => by ring
      linarith
    have hlow_formula : ∀ t r : Fin 4,
        riemannLow4 g x t r μ ν =
          (1 / 2 : ℝ) * (pderiv4 μ (pderiv4 r (fun z => g z ν t)) x -
            pderiv4 μ (pderiv4 t (fun z => g z ν r)) x -
            pderiv4 ν (pderiv4 r (fun z => g z μ t)) x +
            pderiv4 ν (pderiv4 t (fun z => g z μ r)) x) +
          ∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
            (christoffel4 g x lam ν t * christoffel4 g x σ μ r -
             christoffel4 g x lam μ t * christoffel4 g x σ ν r) := by
      intro t r
      unfold riemannLow4 riemann4 Coordinate.riemann
      have hdist :
          ∑ σ : Fin 4, g x t σ *
            (pderiv4 μ (fun z => christoffel4 g z σ ν r) x -
             pderiv4 ν (fun z => christoffel4 g z σ μ r) x +
             ∑ lam : Fin 4,
               (christoffel4 g x σ μ lam * christoffel4 g x lam ν r -
                christoffel4 g x σ ν lam * christoffel4 g x lam μ r)) =
          (∑ σ : Fin 4, g x t σ * pderiv4 μ (fun z => christoffel4 g z σ ν r) x) -
          (∑ σ : Fin 4, g x t σ * pderiv4 ν (fun z => christoffel4 g z σ μ r) x) +
          ∑ σ : Fin 4, ∑ lam : Fin 4, g x t σ *
            (christoffel4 g x σ μ lam * christoffel4 g x lam ν r -
             christoffel4 g x σ ν lam * christoffel4 g x lam μ r) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hdist, hd_low t μ ν r, hd_low t ν μ r]
      simp_rw [hdg_eq μ t _, hdg_eq ν t _]
      rw [pderiv4_comm_of_contDiffOn hOpen (hg r t) hx μ ν]
      have hpm : pderiv4 ν (pderiv4 μ (fun z => g z r t)) x =
          pderiv4 ν (pderiv4 μ (fun z => g z t r)) x := by
        have hev : pderiv4 μ (fun z => g z r t) =ᶠ[nhds x] pderiv4 μ (fun z => g z t r) := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact pderiv4_metric_symm hOpen hSymm hz μ r t
        exact pderiv4_congr_nhds hev ν
      rw [hpm]
      simp only [Fin.sum_univ_four]; ring
    have hsum_zero : riemannLow4 g x ρ τ μ ν + riemannLow4 g x τ ρ μ ν = 0 := by
      rw [hlow_formula ρ τ, hlow_formula τ ρ]
      have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
      have hms : ∀ c d a b : Fin 4,
          pderiv4 c (pderiv4 d (fun z => g z a b)) x =
            pderiv4 c (pderiv4 d (fun z => g z b a)) x := by
        intro c d a b
        have hev : pderiv4 d (fun z => g z a b) =ᶠ[nhds x] pderiv4 d (fun z => g z b a) := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact pderiv4_metric_symm hOpen hSymm hz d a b
        exact pderiv4_congr_nhds hev c
      rw [hms μ τ ν ρ, hms μ ρ ν τ, hms ν τ μ ρ, hms ν ρ μ τ]
      have hquad_cancel :
          (∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
            (christoffel4 g x lam ν ρ * christoffel4 g x σ μ τ -
             christoffel4 g x lam μ ρ * christoffel4 g x σ ν τ)) +
          (∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
            (christoffel4 g x lam ν τ * christoffel4 g x σ μ ρ -
             christoffel4 g x lam μ τ * christoffel4 g x σ ν ρ)) = 0 := by
        have hswap :
            (∑ σ : Fin 4, ∑ lam : Fin 4, g x σ lam *
              (christoffel4 g x lam ν ρ * christoffel4 g x σ μ τ -
               christoffel4 g x lam μ ρ * christoffel4 g x σ ν τ)) =
            (∑ lam : Fin 4, ∑ σ : Fin 4, g x σ lam *
              (christoffel4 g x lam ν ρ * christoffel4 g x σ μ τ -
               christoffel4 g x lam μ ρ * christoffel4 g x σ ν τ)) := Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        convert Finset.sum_const_zero with a _
        rw [← Finset.sum_add_distrib]
        convert Finset.sum_const_zero with b _
        rw [hgs b a]
        ring
      linarith [hquad_cancel]
    linarith [hsum_zero]
  have hpair : ∀ τ ρ μ ν : Fin 4, riemannLow4 g x τ ρ μ ν = riemannLow4 g x μ ν τ ρ := by
    intro τ ρ μ ν
    have hbLow : ∀ a b c d : Fin 4,
        riemannLow4 g x a b c d + riemannLow4 g x a c d b + riemannLow4 g x a d b c = 0 := by
      intro a b c d
      unfold riemannLow4
      have hsum :
          (∑ σ : Fin 4, g x a σ * riemann4 g x σ b c d) +
          (∑ σ : Fin 4, g x a σ * riemann4 g x σ c d b) +
          (∑ σ : Fin 4, g x a σ * riemann4 g x σ d b c) =
          ∑ σ : Fin 4, g x a σ *
            (riemann4 g x σ b c d + riemann4 g x σ c d b + riemann4 g x σ d b c) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsum]
      refine Finset.sum_eq_zero fun σ _ => by rw [hbianchi1 σ b c d, mul_zero]
    have e1 := hbLow τ ρ μ ν
    have e2 := hbLow ρ μ ν τ
    have e3 := hbLow μ ν τ ρ
    have e4 := hbLow ν τ ρ μ
    have s1 := hskew_first τ ρ μ ν
    have s2 := hskew_last ρ τ ν μ
    have s3 := hskew_first μ ν τ ρ
    have s4 := hskew_last ν μ ρ τ
    have s5 := hskew_first τ μ ν ρ
    have s6 := hskew_last μ τ ρ ν
    have s7 := hskew_first ρ ν τ μ
    have s8 := hskew_last ν ρ μ τ
    have s9 := hskew_first τ ν ρ μ
    have s10 := hskew_first ρ μ ν τ
    linarith
  exact ⟨hbianchi1, hskew_last, hskew_first, hpair⟩

lemma covDeriv13_4_riemann4_skew_last
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c σ ρ μ ν : Fin 4) :
    covDeriv13_4 g (riemann4 g) x c σ ρ ν μ =
      -covDeriv13_4 g (riemann4 g) x c σ ρ μ ν := by
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hR_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z σ ρ μ ν) U := by
    unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm σ ν ρ) μ).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm σ μ ρ) ν)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm σ μ lam).mul (hΓ_sm lam ν ρ)).sub ((hΓ_sm σ ν lam).mul (hΓ_sm lam μ ρ)))
  have hRd : DifferentiableAt ℝ (fun z => riemann4 g z σ ρ μ ν) x :=
    (hR_sm.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hskew : ∀ s r a b : Fin 4, ∀ z : Vec4,
      riemann4 g z s r b a = -riemann4 g z s r a b := by
    intro s r a b z; unfold riemann4 Coordinate.riemann; simp only [Fin.sum_univ_four]; ring
  have hp : pderiv4 c (fun z => riemann4 g z σ ρ ν μ) x =
      -pderiv4 c (fun z => riemann4 g z σ ρ μ ν) x := by
    have hfn : (fun z => riemann4 g z σ ρ ν μ) = fun z => (-1 : ℝ) * riemann4 g z σ ρ μ ν := by
      ext z; linarith [hskew σ ρ μ ν z]
    rw [hfn, pderiv4_const_mul (-1 : ℝ) hRd c]
    ring
  unfold covDeriv13_4
  rw [hp]
  have hs1 : ∑ lam : Fin 4, christoffel4 g x σ c lam * riemann4 g x lam ρ ν μ =
      - ∑ lam : Fin 4, christoffel4 g x σ c lam * riemann4 g x lam ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew lam ρ μ ν x]; ring
  have hs2 : ∑ lam : Fin 4, christoffel4 g x lam c ρ * riemann4 g x σ lam ν μ =
      - ∑ lam : Fin 4, christoffel4 g x lam c ρ * riemann4 g x σ lam μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ lam μ ν x]; ring
  have hs3 : ∑ lam : Fin 4, christoffel4 g x lam c ν * riemann4 g x σ ρ lam μ =
      - ∑ lam : Fin 4, christoffel4 g x lam c ν * riemann4 g x σ ρ μ lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ ρ μ lam x]; ring
  have hs4 : ∑ lam : Fin 4, christoffel4 g x lam c μ * riemann4 g x σ ρ ν lam =
      - ∑ lam : Fin 4, christoffel4 g x lam c μ * riemann4 g x σ ρ lam ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew σ ρ lam ν x]; ring
  linarith

/-- **Exact 4D Pure-Vacuum Curvature Divergence Vanishing**:
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), every
trace-divergence of `riemann4 g` vanishes identically:
1. `∑ α : Fin 4, (∇_α R)^α_{ρμν} = 0`,
2. `∑ α, ∑ β, g^{βα} (∇_β R)^σ_{ρνα} = 0`, and
3. `∑ α, ∑ β, g^{βα} (∇_β R)^σ_{ραμ} = 0`. -/
theorem riemann4_divergence_eq_zero_of_einsteinVacuum
    {g : Sym2Field4} {Ω : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    {x : Vec4} (hx : x ∈ Ω) :
    (∀ ρ μ ν : Fin 4, ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) x α α ρ μ ν = 0) ∧
    (∀ σ ρ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ ν α = 0) ∧
    (∀ σ ρ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
      (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α μ = 0) := by
  have hOpen := hVac.isOpen_domain
  have hg := hVac.smooth
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) Ω := by
    intro s r m n
    unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hdiv_up : ∀ y ∈ Ω, ∀ ρ μ ν : Fin 4,
      ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y α α ρ μ ν = 0 := by
    intro y hy ρ μ ν
    have hRd_y (s r m n : Fin 4) := differentiableComponent4 hOpen hy (hR_sm s r m n)
    have hsum_bianchi :
        (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y α α ρ μ ν) +
        (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y μ α ρ ν α) +
        (∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y ν α ρ α μ) = 0 := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun α _ =>
        riemann4_second_bianchi hOpen hg hSymm hdet hy α ρ α μ ν
    have hcov_ric : ∀ c a b : Fin 4,
        ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y c α a α b = 0 := by
      intro c a b
      unfold covDeriv13_4
      have hp_ric : ∑ α : Fin 4, pderiv4 c (fun z => riemann4 g z α a α b) y = 0 := by
        rw [← pderiv4_sum univ (fun α _ => hRd_y α a α b) c]
        have hev : (fun z => ∑ α : Fin 4, riemann4 g z α a α b) =ᶠ[nhds y] fun _ => (0 : ℝ) := by
          filter_upwards [hOpen.mem_nhds hy] with z hz
          exact hVac.ricci_zero z hz a b
        rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
      have hric_y : ∀ p q : Fin 4, ∑ α : Fin 4, riemann4 g y α p α q = 0 :=
        fun p q => hVac.ricci_zero y hy p q
      have hsplit :
          ∑ α : Fin 4,
            (pderiv4 c (fun z => riemann4 g z α a α b) y +
             (∑ lam : Fin 4, christoffel4 g y α c lam * riemann4 g y lam a α b) -
             (∑ lam : Fin 4, christoffel4 g y lam c a * riemann4 g y α lam α b) -
             (∑ lam : Fin 4, christoffel4 g y lam c α * riemann4 g y α a lam b) -
             (∑ lam : Fin 4, christoffel4 g y lam c b * riemann4 g y α a α lam)) =
          (∑ α : Fin 4, pderiv4 c (fun z => riemann4 g z α a α b) y) -
          (∑ lam : Fin 4, christoffel4 g y lam c a * (∑ α : Fin 4, riemann4 g y α lam α b)) -
          (∑ lam : Fin 4, christoffel4 g y lam c b * (∑ α : Fin 4, riemann4 g y α a α lam)) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsplit, hp_ric]
      simp_rw [hric_y, mul_zero]
      simp
    have hcov_ric_skew :
        ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y μ α ρ ν α =
          - ∑ α : Fin 4, covDeriv13_4 g (riemann4 g) y μ α ρ α ν := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ =>
        covDeriv13_4_riemann4_skew_last hOpen hg hdet hy μ α ρ α ν
    rw [hcov_ric ν ρ μ, hcov_ric_skew, hcov_ric μ ρ ν] at hsum_bianchi
    linarith
  have hdiv_3 : ∀ σ ρ μ : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α μ = 0 := by
    intro σ ρ μ
    have hlow_τ : ∀ τ : Fin 4,
        ∑ s : Fin 4, g x τ s *
          (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ) = 0 := by
      intro τ
      have hgd (p q : Fin 4) := differentiableComponent4 hOpen hx (hg p q)
      have hRd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hR_sm s r m n)
      have hcov_low_pair : ∀ β α : Fin 4,
          ∑ s : Fin 4, g x τ s * covDeriv13_4 g (riemann4 g) x β s ρ α μ =
            ∑ s : Fin 4, g x α s * covDeriv13_4 g (riemann4 g) x β s μ τ ρ := by
        intro β α
        have hpair_ev : (fun z => riemannLow4 g z τ ρ α μ) =ᶠ[nhds x]
            fun z => riemannLow4 g z α μ τ ρ := by
          filter_upwards [hOpen.mem_nhds hx] with z hz
          exact (riemann4_algebraic_symmetries hOpen hg hSymm hdet hz).2.2.2 τ ρ α μ
        have hp_pair := pderiv4_congr_nhds hpair_ev β
        have hcov_low_expand : ∀ (a b c d : Fin 4),
            ∑ s : Fin 4, g x a s * covDeriv13_4 g (riemann4 g) x β s b c d =
              pderiv4 β (fun z => riemannLow4 g z a b c d) x -
              (∑ lam : Fin 4, christoffel4 g x lam β a * riemannLow4 g x lam b c d) -
              (∑ lam : Fin 4, christoffel4 g x lam β b * riemannLow4 g x a lam c d) -
              (∑ lam : Fin 4, christoffel4 g x lam β c * riemannLow4 g x a b lam d) -
              (∑ lam : Fin 4, christoffel4 g x lam β d * riemannLow4 g x a b c lam) := by
          intro a b c d
          unfold covDeriv13_4 riemannLow4
          have hp_prod :
              pderiv4 β (fun z => ∑ s : Fin 4, g z a s * riemann4 g z s b c d) x =
                (∑ s : Fin 4, pderiv4 β (fun z => g z a s) x * riemann4 g x s b c d) +
                (∑ s : Fin 4, g x a s * pderiv4 β (fun z => riemann4 g z s b c d) x) := by
            rw [pderiv4_sum univ (f := fun s z => g z a s * riemann4 g z s b c d)
              (fun s _ => (hgd a s).fun_mul (hRd s b c d)) β, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => pderiv4_mul (hgd a s) (hRd s b c d) β
          have hdg : ∀ s : Fin 4,
              pderiv4 β (fun z => g z a s) x =
                (∑ lam : Fin 4, christoffel4 g x lam β a * g x lam s) +
                (∑ lam : Fin 4, christoffel4 g x lam β s * g x a lam) := by
            intro s
            have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx β a s
            unfold covDerivSym2_4 at h0
            linarith
          rw [hp_prod]
          simp_rw [hdg]
          simp only [Fin.sum_univ_four]; ring
        rw [hcov_low_expand τ ρ α μ, hcov_low_expand α μ τ ρ, hp_pair]
        have hp_pt : ∀ p q r s : Fin 4, riemannLow4 g x p q r s = riemannLow4 g x r s p q :=
          fun p q r s => (riemann4_algebraic_symmetries hOpen hg hSymm hdet hx).2.2.2 p q r s
        simp_rw [hp_pt τ ρ _ _, hp_pt τ _ α μ, hp_pt _ ρ α μ]
        ring
      have hex :
          ∑ s : Fin 4, g x τ s *
            (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ) =
          ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
            (∑ s : Fin 4, g x τ s * covDeriv13_4 g (riemann4 g) x β s ρ α μ) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      simp_rw [hcov_low_pair]
      have hinv_l : (g x)⁻¹ * g x = 1 :=
        Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
      have hcoll :
          ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
            (∑ s : Fin 4, g x α s * covDeriv13_4 g (riemann4 g) x β s μ τ ρ) =
          ∑ β : Fin 4, ∑ s : Fin 4, ((g x)⁻¹ * g x) β s *
            covDeriv13_4 g (riemann4 g) x β s μ τ ρ := by
        simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      rw [hcoll, hinv_l]
      have hone :
          ∑ β : Fin 4, ∑ s : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) β s *
            covDeriv13_4 g (riemann4 g) x β s μ τ ρ =
          ∑ β : Fin 4, covDeriv13_4 g (riemann4 g) x β β μ τ ρ := by
        simp [Matrix.one_apply]
      rw [hone, hdiv_up x hx μ τ ρ]
    have hinv_l : (g x)⁻¹ * g x = 1 :=
      Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
    calc ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α μ
        = ∑ s : Fin 4, ((g x)⁻¹ * g x) σ s *
            (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ) := by
            rw [hinv_l]; simp [Matrix.one_apply]
      _ = ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (∑ s : Fin 4, g x τ s *
              (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β s ρ α μ)) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = 0 := by simp_rw [hlow_τ, mul_zero]; simp
  have hdiv_4 : ∀ σ ρ ν : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ ν α = 0 := by
    intro σ ρ ν
    have hcov_skew : ∀ β α : Fin 4,
        covDeriv13_4 g (riemann4 g) x β σ ρ ν α = -covDeriv13_4 g (riemann4 g) x β σ ρ α ν :=
      fun β α => covDeriv13_4_riemann4_skew_last hOpen hg hdet hx β σ ρ α ν
    simp_rw [hcov_skew]
    have hneg :
        ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * (-covDeriv13_4 g (riemann4 g) x β σ ρ α ν) =
          - ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv13_4 g (riemann4 g) x β σ ρ α ν := by
      simp only [Fin.sum_univ_four]; ring
    rw [hneg, hdiv_3 σ ρ ν, neg_zero]
  exact ⟨hdiv_up x hx, hdiv_4, hdiv_3⟩

/-- **Exact Ricci Commutator Identity for `(1, 3)` Curvature-Type Tensors**:
For any smooth symmetric nonsingular 4D metric `g` and smooth `(1, 3)` tensor `T` on an open set `U`,
`((∇_β ∇_μ - ∇_μ ∇_β) T)^σ_{ρ a b} = R^σ_{λ β μ} T^λ_{ρ a b} - R^λ_{ρ β μ} T^σ_{λ a b} - R^λ_{a β μ} T^σ_{ρ λ b} - R^λ_{b β μ} T^σ_{ρ a λ}`. -/
theorem covDeriv2_13_ricci_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hT : ∀ s r a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r a b) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β μ σ ρ a b : Fin 4) :
    covDeriv14_4 g (covDeriv13_4 g T) x β μ σ ρ a b -
    covDeriv14_4 g (covDeriv13_4 g T) x μ β σ ρ a b =
      (∑ lam : Fin 4, riemann4 g x σ lam β μ * T x lam ρ a b) -
      (∑ lam : Fin 4, riemann4 g x lam ρ β μ * T x σ lam a b) -
      (∑ lam : Fin 4, riemann4 g x lam a β μ * T x σ ρ lam b) -
      (∑ lam : Fin 4, riemann4 g x lam b β μ * T x σ ρ a lam) := by
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hΓd (s p q : Fin 4) := differentiableComponent4 hOpen hx (hΓ_sm s p q)
  have hTd (s r p q : Fin 4) := differentiableComponent4 hOpen hx (hT s r p q)
  have hpTd : ∀ c s r p q : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => T z s r p q)) x :=
    fun c s r p q =>
      ((contDiffOn_pderiv4_of_isOpen hOpen (hT s r p q) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_cov : ∀ d c : Fin 4,
      pderiv4 d (fun z => covDeriv13_4 g T z c σ ρ a b) x =
        pderiv4 d (pderiv4 c (fun z => T z σ ρ a b)) x +
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z σ c lam) x * T x lam ρ a b +
          christoffel4 g x σ c lam * pderiv4 d (fun z => T z lam ρ a b) x)) -
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z lam c ρ) x * T x σ lam a b +
          christoffel4 g x lam c ρ * pderiv4 d (fun z => T z σ lam a b) x)) -
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z lam c a) x * T x σ ρ lam b +
          christoffel4 g x lam c a * pderiv4 d (fun z => T z σ ρ lam b) x)) -
        (∑ lam : Fin 4, (pderiv4 d (fun z => christoffel4 g z lam c b) x * T x σ ρ a lam +
          christoffel4 g x lam c b * pderiv4 d (fun z => T z σ ρ a lam) x)) := by
    intro d c
    unfold covDeriv13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z σ c lam * T z lam ρ a b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd σ c lam).fun_mul (hTd lam ρ a b)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam c ρ * T z σ lam a b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c ρ).fun_mul (hTd σ lam a b)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam c a * T z σ ρ lam b) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c a).fun_mul (hTd σ ρ lam b)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam c b * T z σ ρ a lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam c b).fun_mul (hTd σ ρ a lam)
    rw [pderiv4_sub ((((hpTd c σ ρ a b).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 d,
        pderiv4_sub (((hpTd c σ ρ a b).fun_add hs1).fun_sub hs2) hs3 d,
        pderiv4_sub ((hpTd c σ ρ a b).fun_add hs1) hs2 d,
        pderiv4_add (hpTd c σ ρ a b) hs1 d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z σ c lam * T z lam ρ a b)
          (fun lam _ => (hΓd σ c lam).fun_mul (hTd lam ρ a b)) d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam c ρ * T z σ lam a b)
          (fun lam _ => (hΓd lam c ρ).fun_mul (hTd σ lam a b)) d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam c a * T z σ ρ lam b)
          (fun lam _ => (hΓd lam c a).fun_mul (hTd σ ρ lam b)) d,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam c b * T z σ ρ a lam)
          (fun lam _ => (hΓd lam c b).fun_mul (hTd σ ρ a lam)) d]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd σ c lam) (hTd lam ρ a b) d
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam c ρ) (hTd σ lam a b) d
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam c a) (hTd σ ρ lam b) d
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam c b) (hTd σ ρ a lam) d
  unfold covDeriv14_4
  have htor :
      (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g T x lam σ ρ a b) =
      (∑ lam : Fin 4, christoffel4 g x lam μ β * covDeriv13_4 g T x lam σ ρ a b) := by
    refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_symm hOpen hSymm hx lam β μ]
  rw [htor, hd_cov β μ, hd_cov μ β,
      pderiv4_comm_of_contDiffOn hOpen (hT σ ρ a b) hx β μ]
  unfold covDeriv13_4 riemann4 Coordinate.riemann
  simp only [Fin.sum_univ_four]
  ring

private lemma sum_inv_metric_covDeriv14_last_eq_zero
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hS_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hdiv : ∀ z ∈ U, ∀ s r m : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * S z β s r m α = 0)
    {x : Vec4} (hx : x ∈ U) (c σ ρ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * covDeriv14_4 g S x c β σ ρ ν α = 0 := by
  have hgid (p q : Fin 4) := differentiableComponent4 hOpen hx (contDiffOn_matrix4_inv hg hdet p q)
  have hSd (a s r m n : Fin 4) := differentiableComponent4 hOpen hx (hS_sm a s r m n)
  have hev : (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α) =ᶠ[nhds x]
      fun _ => (0 : ℝ) := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact hdiv z hz σ ρ ν
  have hd0 : pderiv4 c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α) x = 0 := by
    rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
  rw [pderiv4_sum univ (f := fun α z => ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α)
    (fun α _ => DifferentiableAt.fun_sum fun β _ => (hgid β α).fun_mul (hSd β σ ρ ν α)) c] at hd0
  have hd_inner :
      (∑ α : Fin 4, pderiv4 c (fun z => ∑ β : Fin 4, (g z)⁻¹ β α * S z β σ ρ ν α) x) =
      (∑ α : Fin 4, ∑ β : Fin 4, pderiv4 c (fun z => (g z)⁻¹ β α) x * S x β σ ρ ν α) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * pderiv4 c (fun z => S z β σ ρ ν α) x) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum univ (f := fun β z => (g z)⁻¹ β α * S z β σ ρ ν α)
      (fun β _ => (hgid β α).fun_mul (hSd β σ ρ ν α)) c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => pderiv4_mul (hgid β α) (hSd β σ ρ ν α) c
  rw [hd_inner] at hd0
  simp_rw [pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx c] at hd0
  unfold covDeriv14_4
  have hdiv_s : ∀ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β lam ρ ν α = 0 :=
    fun lam => hdiv x hx lam ρ ν
  have hdiv_r : ∀ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ lam ν α = 0 :=
    fun lam => hdiv x hx σ lam ν
  have hdiv_m : ∀ lam : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ ρ lam α = 0 :=
    fun lam => hdiv x hx σ ρ lam
  have hsplit :
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (pderiv4 c (fun z => S z β σ ρ ν α) x +
         (∑ lam : Fin 4, christoffel4 g x σ c lam * S x β lam ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam c β * S x lam σ ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam c ρ * S x β σ lam ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam c ν * S x β σ ρ lam α) -
         (∑ lam : Fin 4, christoffel4 g x lam c α * S x β σ ρ ν lam)) =
      ((∑ α : Fin 4, ∑ β : Fin 4,
          (-(∑ lam : Fin 4, christoffel4 g x β c lam * (g x)⁻¹ lam α) -
            (∑ lam : Fin 4, christoffel4 g x α c lam * (g x)⁻¹ β lam)) * S x β σ ρ ν α) +
       (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * pderiv4 c (fun z => S z β σ ρ ν α) x)) +
      (∑ lam : Fin 4, christoffel4 g x σ c lam *
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β lam ρ ν α)) -
      (∑ lam : Fin 4, christoffel4 g x lam c ρ *
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ lam ν α)) -
      (∑ lam : Fin 4, christoffel4 g x lam c ν *
        (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α * S x β σ ρ lam α)) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit, hd0]
  simp_rw [hdiv_s, hdiv_r, hdiv_m, mul_zero]
  simp

private lemma covDeriv14_4_skew_last
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hS_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hskew : ∀ z ∈ U, ∀ a s r m n : Fin 4, S z a s r n m = -S z a s r m n)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g S x β α σ ρ ν μ = -covDeriv14_4 g S x β α σ ρ μ ν := by
  have hSd : DifferentiableAt ℝ (fun z => S z α σ ρ μ ν) x :=
    ((hS_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hp : pderiv4 β (fun z => S z α σ ρ ν μ) x = -pderiv4 β (fun z => S z α σ ρ μ ν) x := by
    have hev : (fun z => S z α σ ρ ν μ) =ᶠ[nhds x] fun z => (-1 : ℝ) * S z α σ ρ μ ν := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      linarith [hskew z hz α σ ρ μ ν]
    rw [pderiv4_congr_nhds hev β, pderiv4_const_mul (-1 : ℝ) hSd β]
    ring
  unfold covDeriv14_4
  rw [hp]
  have hs1 : ∑ lam : Fin 4, christoffel4 g x σ β lam * S x α lam ρ ν μ =
      - ∑ lam : Fin 4, christoffel4 g x σ β lam * S x α lam ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α lam ρ μ ν]; ring
  have hs2 : ∑ lam : Fin 4, christoffel4 g x lam β α * S x lam σ ρ ν μ =
      - ∑ lam : Fin 4, christoffel4 g x lam β α * S x lam σ ρ μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx lam σ ρ μ ν]; ring
  have hs3 : ∑ lam : Fin 4, christoffel4 g x lam β ρ * S x α σ lam ν μ =
      - ∑ lam : Fin 4, christoffel4 g x lam β ρ * S x α σ lam μ ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ lam μ ν]; ring
  have hs4 : ∑ lam : Fin 4, christoffel4 g x lam β ν * S x α σ ρ lam μ =
      - ∑ lam : Fin 4, christoffel4 g x lam β ν * S x α σ ρ μ lam := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ ρ μ lam]; ring
  have hs5 : ∑ lam : Fin 4, christoffel4 g x lam β μ * S x α σ ρ ν lam =
      - ∑ lam : Fin 4, christoffel4 g x lam β μ * S x α σ ρ lam ν := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => by rw [hskew x hx α σ ρ lam ν]; ring
  linarith

/-- **Exact 4D Pure-Vacuum Penrose–Eddington Geometric Curvature Wave Equation**
(Penrose 1960; Ionescu–Klainerman `arXiv:1108.3575`, §2):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), the
covariant geometric wave operator `(□_g Riem)^σ_{ρμν} = ∑_{α, β} g^{βα} (∇_β ∇_α R)^σ_{ρμν}` equals
an explicit purely algebraic quadratic curvature tensor `Riem * Riem` with zero curvature
derivatives on the right-hand side. -/
theorem penrose_einstein_vacuum_riemann_wave_equation
    {g : Sym2Field4} {Ω : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    {x : Vec4} (hx : x ∈ Ω) (σ ρ μ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν =
      - ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
          (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam)) +
         ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
          (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
          (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam))) := by
  have hOpen := hVac.isOpen_domain
  have hg := hVac.smooth
  have hSymm : ∀ z ∈ Ω, (g z).IsSymm := fun z hz => (hVac.lorentzian z hz).isSymm
  have hdet : ∀ z ∈ Ω, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z hz).det_neg.ne
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) Ω := by
    intro s r m n
    unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) Ω := by
    intro a s r m n
    unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpen (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  -- Differentiate second Bianchi covariantly along β at x
  have hcov_bianchi : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β μ σ ρ ν α +
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β ν σ ρ α μ = 0 := by
    intro β α
    have hSd : ∀ a s r m n : Fin 4,
        DifferentiableAt ℝ (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) x :=
      fun a s r m n => ((hcovR_sm a s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
    have hev : (fun z =>
        covDeriv13_4 g (riemann4 g) z α σ ρ μ ν +
        covDeriv13_4 g (riemann4 g) z μ σ ρ ν α +
        covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact riemann4_second_bianchi hOpen hg hSymm hdet hz σ ρ α μ ν
    have hp0 : pderiv4 β (fun z =>
        covDeriv13_4 g (riemann4 g) z α σ ρ μ ν +
        covDeriv13_4 g (riemann4 g) z μ σ ρ ν α +
        covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) x = 0 := by
      rw [pderiv4_congr_nhds hev β]; unfold pderiv4; simp
    rw [pderiv4_add ((hSd α σ ρ μ ν).fun_add (hSd μ σ ρ ν α)) (hSd ν σ ρ α μ) β,
        pderiv4_add (hSd α σ ρ μ ν) (hSd μ σ ρ ν α) β] at hp0
    have hb_s : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α lam ρ μ ν +
        covDeriv13_4 g (riemann4 g) x μ lam ρ ν α +
        covDeriv13_4 g (riemann4 g) x ν lam ρ α μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx lam ρ α μ ν
    have hb_r : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α σ lam μ ν +
        covDeriv13_4 g (riemann4 g) x μ σ lam ν α +
        covDeriv13_4 g (riemann4 g) x ν σ lam α μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ lam α μ ν
    have hb_1 : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x lam σ ρ μ ν +
        covDeriv13_4 g (riemann4 g) x μ σ ρ ν lam +
        covDeriv13_4 g (riemann4 g) x ν σ ρ lam μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ ρ lam μ ν
    have hb_2 : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α σ ρ lam ν +
        covDeriv13_4 g (riemann4 g) x lam σ ρ ν α +
        covDeriv13_4 g (riemann4 g) x ν σ ρ α lam = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ ρ α lam ν
    have hb_3 : ∀ lam : Fin 4,
        covDeriv13_4 g (riemann4 g) x α σ ρ μ lam +
        covDeriv13_4 g (riemann4 g) x μ σ ρ lam α +
        covDeriv13_4 g (riemann4 g) x lam σ ρ α μ = 0 :=
      fun lam => riemann4_second_bianchi hOpen hg hSymm hdet hx σ ρ α μ lam
    unfold covDeriv14_4
    have hsplit :
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z α σ ρ μ ν) x +
         (∑ lam : Fin 4, christoffel4 g x σ β lam * covDeriv13_4 g (riemann4 g) x α lam ρ μ ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β α * covDeriv13_4 g (riemann4 g) x lam σ ρ μ ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β ρ * covDeriv13_4 g (riemann4 g) x α σ lam μ ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g (riemann4 g) x α σ ρ lam ν) -
         (∑ lam : Fin 4, christoffel4 g x lam β ν * covDeriv13_4 g (riemann4 g) x α σ ρ μ lam)) +
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z μ σ ρ ν α) x +
         (∑ lam : Fin 4, christoffel4 g x σ β lam * covDeriv13_4 g (riemann4 g) x μ lam ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g (riemann4 g) x lam σ ρ ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam β ρ * covDeriv13_4 g (riemann4 g) x μ σ lam ν α) -
         (∑ lam : Fin 4, christoffel4 g x lam β ν * covDeriv13_4 g (riemann4 g) x μ σ ρ lam α) -
         (∑ lam : Fin 4, christoffel4 g x lam β α * covDeriv13_4 g (riemann4 g) x μ σ ρ ν lam)) +
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) x +
         (∑ lam : Fin 4, christoffel4 g x σ β lam * covDeriv13_4 g (riemann4 g) x ν lam ρ α μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β ν * covDeriv13_4 g (riemann4 g) x lam σ ρ α μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β ρ * covDeriv13_4 g (riemann4 g) x ν σ lam α μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β α * covDeriv13_4 g (riemann4 g) x ν σ ρ lam μ) -
         (∑ lam : Fin 4, christoffel4 g x lam β μ * covDeriv13_4 g (riemann4 g) x ν σ ρ α lam)) =
        (pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z α σ ρ μ ν) x +
         pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z μ σ ρ ν α) x +
         pderiv4 β (fun z => covDeriv13_4 g (riemann4 g) z ν σ ρ α μ) x) +
        (∑ lam : Fin 4, christoffel4 g x σ β lam *
          (covDeriv13_4 g (riemann4 g) x α lam ρ μ ν +
           covDeriv13_4 g (riemann4 g) x μ lam ρ ν α +
           covDeriv13_4 g (riemann4 g) x ν lam ρ α μ)) -
        (∑ lam : Fin 4, christoffel4 g x lam β ρ *
          (covDeriv13_4 g (riemann4 g) x α σ lam μ ν +
           covDeriv13_4 g (riemann4 g) x μ σ lam ν α +
           covDeriv13_4 g (riemann4 g) x ν σ lam α μ)) -
        (∑ lam : Fin 4, christoffel4 g x lam β α *
          (covDeriv13_4 g (riemann4 g) x lam σ ρ μ ν +
           covDeriv13_4 g (riemann4 g) x μ σ ρ ν lam +
           covDeriv13_4 g (riemann4 g) x ν σ ρ lam μ)) -
        (∑ lam : Fin 4, christoffel4 g x lam β μ *
          (covDeriv13_4 g (riemann4 g) x α σ ρ lam ν +
           covDeriv13_4 g (riemann4 g) x lam σ ρ ν α +
           covDeriv13_4 g (riemann4 g) x ν σ ρ α lam)) -
        (∑ lam : Fin 4, christoffel4 g x lam β ν *
          (covDeriv13_4 g (riemann4 g) x α σ ρ μ lam +
           covDeriv13_4 g (riemann4 g) x μ σ ρ lam α +
           covDeriv13_4 g (riemann4 g) x lam σ ρ α μ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hsplit, hp0]
    simp_rw [hb_s, hb_r, hb_1, hb_2, hb_3, mul_zero]
    simp
  have hdiv_zero1 :
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α = 0 :=
    sum_inv_metric_covDeriv14_last_eq_zero hOpen hg hSymm hdet hcovR_sm
      (fun z hz => (riemann4_divergence_eq_zero_of_einsteinVacuum hVac hz).2.1) hx μ σ ρ ν
  have hdiv_zero2 :
      ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ = 0 := by
    have hsk : ∀ β α : Fin 4,
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ =
          -covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ μ α :=
      fun β α => covDeriv14_4_skew_last hOpen hcovR_sm
        (fun z hz a s r m n => covDeriv13_4_riemann4_skew_last hOpen hg hdet hz a s r m n)
        hx ν β σ ρ μ α
    simp_rw [hsk]
    have hneg :
        ∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * (-covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ μ α) =
        - ∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ μ α := by
      simp only [Fin.sum_univ_four]; ring
    rw [hneg,
        sum_inv_metric_covDeriv14_last_eq_zero hOpen hg hSymm hdet hcovR_sm
          (fun z hz => (riemann4_divergence_eq_zero_of_einsteinVacuum hVac hz).2.1) hx ν σ ρ μ,
        neg_zero]
  have hcomm1 : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β μ σ ρ ν α =
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α +
        ((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
         (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
         (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
         (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam)) := by
    intro β α
    linarith [covDeriv2_13_ricci_comm hOpen hg hR_sm hSymm hdet hx β μ σ ρ ν α]
  have hcomm2 : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β ν σ ρ α μ =
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ +
        ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
         (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
         (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
         (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam)) := by
    intro β α
    linarith [covDeriv2_13_ricci_comm hOpen hg hR_sm hSymm hdet hx β ν σ ρ α μ]
  have htot :
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
         covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β μ σ ρ ν α +
         covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β ν σ ρ α μ) = 0 := by
    simp_rw [hcov_bianchi, mul_zero]; simp
  simp_rw [hcomm1, hcomm2] at htot
  have hsplit_tot :
      ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
         (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α +
          ((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
           (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
           (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
           (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam))) +
         (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ +
          ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
           (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
           (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
           (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam)))) =
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x μ β σ ρ ν α) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x ν β σ ρ α μ) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (((∑ lam : Fin 4, riemann4 g x σ lam β μ * riemann4 g x lam ρ ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β μ * riemann4 g x σ lam ν α) -
          (∑ lam : Fin 4, riemann4 g x lam ν β μ * riemann4 g x σ ρ lam α) -
          (∑ lam : Fin 4, riemann4 g x lam α β μ * riemann4 g x σ ρ ν lam)) +
         ((∑ lam : Fin 4, riemann4 g x σ lam β ν * riemann4 g x lam ρ α μ) -
          (∑ lam : Fin 4, riemann4 g x lam ρ β ν * riemann4 g x σ lam α μ) -
          (∑ lam : Fin 4, riemann4 g x lam α β ν * riemann4 g x σ ρ lam μ) -
          (∑ lam : Fin 4, riemann4 g x lam μ β ν * riemann4 g x σ ρ α lam)))) := by
    simp only [Fin.sum_univ_four]; ring
  linarith [htot, hsplit_tot, hdiv_zero1, hdiv_zero2]

/-! ### 11. Exact 4D Yano Lie–Covariant Commutators, Linearized Penrose Curvature Wave Equation, and Ionescu–Klainerman Palatini Cancellation -/

/-- General `(1, 3)` tensor Lie derivative `(ℒ_Z T)^σ_{ρμν}(x)`. Note that
`lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g` definitionally. -/
def lieDeriv13_4 (Z : VecField4)
    (T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => T z σ ρ μ ν) x) -
  (∑ c : Fin 4, T x c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
  (∑ c : Fin 4, T x σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
  (∑ c : Fin 4, T x σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
  (∑ c : Fin 4, T x σ ρ μ c * pderiv4 ν (fun z => Z z c) x)

/-- General `(1, 4)` tensor Lie derivative `(ℒ_Z S)_{α, σ, ρ, μ, ν}(x)` (`σ` contravariant,
`α, ρ, μ, ν` covariant, matching `covDeriv13_4`). -/
def lieDeriv14_4 (Z : VecField4)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ ρ μ ν) x) -
  (∑ c : Fin 4, S x α c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
  (∑ c : Fin 4, S x c σ ρ μ ν * pderiv4 α (fun z => Z z c) x) +
  (∑ c : Fin 4, S x α σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
  (∑ c : Fin 4, S x α σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
  (∑ c : Fin 4, S x α σ ρ μ c * pderiv4 ν (fun z => Z z c) x)

/-- General `(1, 5)` tensor Lie derivative `(ℒ_Z Q)_{β, α, σ, ρ, μ, ν}(x)` (`σ` contravariant,
`β, α, ρ, μ, ν` covariant, matching `covDeriv14_4`). -/
def lieDeriv15_4 (Z : VecField4)
    (Q : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => Q z β α σ ρ μ ν) x) -
  (∑ c : Fin 4, Q x β α c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
  (∑ c : Fin 4, Q x c α σ ρ μ ν * pderiv4 β (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β c σ ρ μ ν * pderiv4 α (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β α σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β α σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
  (∑ c : Fin 4, Q x β α σ ρ μ c * pderiv4 ν (fun z => Z z c) x)

/-- Contravariant `(2, 0)` Lie derivative `(ℒ_Z G)^{βα}(x)`. -/
def lieDeriv20_4 (Z : VecField4)
    (G : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α : Fin 4) : ℝ :=
  (∑ c : Fin 4, Z x c * pderiv4 c (fun z => G z β α) x) -
  (∑ c : Fin 4, G x c α * pderiv4 c (fun z => Z z β) x) -
  (∑ c : Fin 4, G x β c * pderiv4 c (fun z => Z z α) x)

/-- Tensorial action `(B_α ⊙ T)^σ_{ρμν}` of a `(1, 2)` connection-deformation tensor `B` on a
`(1, 3)` tensor `T` (Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2). -/
def christoffelAct13_4
    (B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ lam : Fin 4, B x σ α lam * T x lam ρ μ ν) -
  (∑ lam : Fin 4, B x lam α ρ * T x σ lam μ ν) -
  (∑ lam : Fin 4, B x lam α μ * T x σ ρ lam ν) -
  (∑ lam : Fin 4, B x lam α ν * T x σ ρ μ lam)

/-- Tensorial action `(B_β ⊙ S)_{α, σ, ρ, μ, ν}` of a `(1, 2)` connection-deformation tensor `B`
on a `(1, 4)` tensor `S` (Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2). -/
def christoffelAct14_4
    (B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  (∑ lam : Fin 4, B x σ β lam * S x α lam ρ μ ν) -
  (∑ lam : Fin 4, B x lam β α * S x lam σ ρ μ ν) -
  (∑ lam : Fin 4, B x lam β ρ * S x α σ lam μ ν) -
  (∑ lam : Fin 4, B x lam β μ * S x α σ ρ lam ν) -
  (∑ lam : Fin 4, B x lam β ν * S x α σ ρ μ lam)

/-- Bilinear Penrose `(1, 5)` curvature tensor `Q(R₁, R₂)_{β, α, σ, ρ, μ, ν}` governing the
algebraic right-hand side of `penrose_einstein_vacuum_riemann_wave_equation`. -/
def penroseQuadForm4
    (R₁ R₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ ρ μ ν : Fin 4) : ℝ :=
  ((∑ lam : Fin 4, R₁ x σ lam β μ * R₂ x lam ρ ν α) -
   (∑ lam : Fin 4, R₁ x lam ρ β μ * R₂ x σ lam ν α) -
   (∑ lam : Fin 4, R₁ x lam ν β μ * R₂ x σ ρ lam α) -
   (∑ lam : Fin 4, R₁ x lam α β μ * R₂ x σ ρ ν lam)) +
  ((∑ lam : Fin 4, R₁ x σ lam β ν * R₂ x lam ρ α μ) -
   (∑ lam : Fin 4, R₁ x lam ρ β ν * R₂ x σ lam α μ) -
   (∑ lam : Fin 4, R₁ x lam α β ν * R₂ x σ ρ lam μ) -
   (∑ lam : Fin 4, R₁ x lam μ β ν * R₂ x σ ρ α lam))

/-- **Contravariant Inverse-Metric Lie-Derivative Identity**:
`(ℒ_Z g⁻¹)^{βα} = - ∑_{p, q} g^{β p} (ℒ_Z g)_{p q} g^{q α}`. -/
theorem lieDeriv20_inv_metric4_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β α : Fin 4) :
    lieDeriv20_4 Z (fun z b a => (g z)⁻¹ b a) x β α =
      - ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α := by
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hdg_eq : ∀ c p q : Fin 4,
      pderiv4 c (fun z => g z p q) x =
        (∑ lam : Fin 4, christoffel4 g x lam c p * g x lam q) +
        (∑ lam : Fin 4, christoffel4 g x lam c q * g x p lam) := by
    intro c p q
    have h0 := covDerivSym2_4_metric_eq_zero hOpen hSymm hdet hx c p q
    unfold covDerivSym2_4 at h0
    linarith
  have hp_inv : ∀ c b a : Fin 4,
      pderiv4 c (fun z => (g z)⁻¹ b a) x =
        -(∑ lam : Fin 4, christoffel4 g x b c lam * (g x)⁻¹ lam a) -
         (∑ lam : Fin 4, christoffel4 g x a c lam * (g x)⁻¹ b lam) :=
    fun c b a => pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx c b a
  unfold lieDeriv20_4 lieDerivMetric4
  simp_rw [hp_inv, hdg_eq]
  have hsplit :
      - ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p *
          ((∑ c : Fin 4, Z x c *
            ((∑ lam : Fin 4, christoffel4 g x lam c p * g x lam q) +
             (∑ lam : Fin 4, christoffel4 g x lam c q * g x p lam))) +
           (∑ c : Fin 4, g x c q * pderiv4 p (fun z => Z z c) x) +
           (∑ c : Fin 4, g x p c * pderiv4 q (fun z => Z z c) x)) * (g x)⁻¹ q α =
      -(∑ c : Fin 4, ∑ p : Fin 4, ∑ lam : Fin 4,
          Z x c * (g x)⁻¹ β p * christoffel4 g x lam c p * ((g x * (g x)⁻¹) lam α)) -
       (∑ c : Fin 4, ∑ q : Fin 4, ∑ lam : Fin 4,
          Z x c * (((g x)⁻¹ * g x) β lam) * christoffel4 g x lam c q * (g x)⁻¹ q α) -
       (∑ p : Fin 4, ∑ c : Fin 4,
          (g x)⁻¹ β p * pderiv4 p (fun z => Z z c) x * ((g x * (g x)⁻¹) c α)) -
       (∑ q : Fin 4, ∑ c : Fin 4,
          (((g x)⁻¹ * g x) β c) * pderiv4 q (fun z => Z z c) x * (g x)⁻¹ q α) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
  rw [hsplit, hinv_r, hinv_l]
  have hs1 : (∑ c : Fin 4, ∑ p : Fin 4, ∑ lam : Fin 4,
      Z x c * (g x)⁻¹ β p * christoffel4 g x lam c p * (1 : Matrix (Fin 4) (Fin 4) ℝ) lam α) =
      ∑ c : Fin 4, ∑ p : Fin 4, Z x c * (g x)⁻¹ β p * christoffel4 g x α c p := by
    simp [Matrix.one_apply]
  have hs2 : (∑ c : Fin 4, ∑ q : Fin 4, ∑ lam : Fin 4,
      Z x c * (1 : Matrix (Fin 4) (Fin 4) ℝ) β lam * christoffel4 g x lam c q * (g x)⁻¹ q α) =
      ∑ c : Fin 4, ∑ q : Fin 4, Z x c * christoffel4 g x β c q * (g x)⁻¹ q α := by
    simp [Matrix.one_apply]
  have hs3 : (∑ p : Fin 4, ∑ c : Fin 4,
      (g x)⁻¹ β p * pderiv4 p (fun z => Z z c) x * (1 : Matrix (Fin 4) (Fin 4) ℝ) c α) =
      ∑ p : Fin 4, (g x)⁻¹ β p * pderiv4 p (fun z => Z z α) x := by
    simp [Matrix.one_apply]
  have hs4 : (∑ q : Fin 4, ∑ c : Fin 4,
      (1 : Matrix (Fin 4) (Fin 4) ℝ) β c * pderiv4 q (fun z => Z z c) x * (g x)⁻¹ q α) =
      ∑ q : Fin 4, pderiv4 q (fun z => Z z β) x * (g x)⁻¹ q α := by
    simp [Matrix.one_apply]
  rw [hs1, hs2, hs3, hs4]
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact 4D Yano `(1, 3)` Lie–Covariant Derivative Commutator**
(Yano 1957, Ch. III; Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2):
`ℒ_Z (∇ T) - ∇ (ℒ_Z T) = (ℒ_Z Γ) ⊙ T`. -/
theorem lieDeriv14_covDeriv13_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (α σ ρ μ ν : Fin 4) :
    lieDeriv14_4 Z (covDeriv13_4 g T) x α σ ρ μ ν -
      covDeriv13_4 g (lieDeriv13_4 Z T) x α σ ρ μ ν =
    christoffelAct13_4 (lieDerivChristoffel4 Z g) T x α σ ρ μ ν := by
  have hZ_coord := smoothComponent4 hZ
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hZd (a : Fin 4) := differentiableComponent4 hOpen hx (hZ_coord a)
  have hpZd (c a : Fin 4) := differentiablePartial4 hOpen hx (hZ_coord a) c
  have hTd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hT s r m n)
  have hpTd (c s r m n : Fin 4) := differentiablePartial4 hOpen hx (hT s r m n) c
  have hΓd (s a b : Fin 4) := differentiableComponent4 hOpen hx (hΓ_sm s a b)
  have hd_covT : ∀ c : Fin 4,
      pderiv4 c (fun z => covDeriv13_4 g T z α σ ρ μ ν) x =
        pderiv4 c (pderiv4 α (fun z => T z σ ρ μ ν)) x +
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z σ α lam) x * T x lam ρ μ ν +
          christoffel4 g x σ α lam * pderiv4 c (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam α ρ) x * T x σ lam μ ν +
          christoffel4 g x lam α ρ * pderiv4 c (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam α μ) x * T x σ ρ lam ν +
          christoffel4 g x lam α μ * pderiv4 c (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam α ν) x * T x σ ρ μ lam +
          christoffel4 g x lam α ν * pderiv4 c (fun z => T z σ ρ μ lam) x)) := by
    intro c
    unfold covDeriv13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z σ α lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd σ α lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam α ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam α μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam α ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam α ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv4_sub ((((hpTd α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 c,
        pderiv4_sub (((hpTd α σ ρ μ ν).fun_add hs1).fun_sub hs2) hs3 c,
        pderiv4_sub ((hpTd α σ ρ μ ν).fun_add hs1) hs2 c,
        pderiv4_add (hpTd α σ ρ μ ν) hs1 c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z σ α lam * T z lam ρ μ ν)
          (fun lam _ => (hΓd σ α lam).fun_mul (hTd lam ρ μ ν)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam α ρ * T z σ lam μ ν)
          (fun lam _ => (hΓd lam α ρ).fun_mul (hTd σ lam μ ν)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam α μ * T z σ ρ lam ν)
          (fun lam _ => (hΓd lam α μ).fun_mul (hTd σ ρ lam ν)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam α ν * T z σ ρ μ lam)
          (fun lam _ => (hΓd lam α ν).fun_mul (hTd σ ρ μ lam)) c]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd σ α lam) (hTd lam ρ μ ν) c
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam α ρ) (hTd σ lam μ ν) c
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam α μ) (hTd σ ρ lam ν) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam α ν) (hTd σ ρ μ lam) c
  have hd_lieT :
      pderiv4 α (fun z => lieDeriv13_4 Z T z σ ρ μ ν) x =
        (∑ c : Fin 4, (pderiv4 α (fun z => Z z c) x * pderiv4 c (fun z => T z σ ρ μ ν) x +
          Z x c * pderiv4 α (pderiv4 c (fun z => T z σ ρ μ ν)) x)) -
        (∑ c : Fin 4, (pderiv4 α (fun z => T z c ρ μ ν) x * pderiv4 c (fun z => Z z σ) x +
          T x c ρ μ ν * pderiv4 α (pderiv4 c (fun z => Z z σ)) x)) +
        (∑ c : Fin 4, (pderiv4 α (fun z => T z σ c μ ν) x * pderiv4 ρ (fun z => Z z c) x +
          T x σ c μ ν * pderiv4 α (pderiv4 ρ (fun z => Z z c)) x)) +
        (∑ c : Fin 4, (pderiv4 α (fun z => T z σ ρ c ν) x * pderiv4 μ (fun z => Z z c) x +
          T x σ ρ c ν * pderiv4 α (pderiv4 μ (fun z => Z z c)) x)) +
        (∑ c : Fin 4, (pderiv4 α (fun z => T z σ ρ μ c) x * pderiv4 ν (fun z => Z z c) x +
          T x σ ρ μ c * pderiv4 α (pderiv4 ν (fun z => Z z c)) x)) := by
    unfold lieDeriv13_4
    have ht1 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, Z z c * pderiv4 c (fun w => T w σ ρ μ ν) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hZd c).fun_mul (hpTd c σ ρ μ ν)
    have ht2 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z c ρ μ ν * pderiv4 c (fun w => Z w σ) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd c ρ μ ν).fun_mul (hpZd c σ)
    have ht3 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z σ c μ ν * pderiv4 ρ (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ c μ ν).fun_mul (hpZd ρ c)
    have ht4 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z σ ρ c ν * pderiv4 μ (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ ρ c ν).fun_mul (hpZd μ c)
    have ht5 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, T z σ ρ μ c * pderiv4 ν (fun w => Z w c) z) x :=
      DifferentiableAt.fun_sum fun c _ => (hTd σ ρ μ c).fun_mul (hpZd ν c)
    rw [pderiv4_add (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) ht5 α,
        pderiv4_add ((ht1.fun_sub ht2).fun_add ht3) ht4 α,
        pderiv4_add (ht1.fun_sub ht2) ht3 α,
        pderiv4_sub ht1 ht2 α,
        pderiv4_sum univ (f := fun c z => Z z c * pderiv4 c (fun w => T w σ ρ μ ν) z)
          (fun c _ => (hZd c).fun_mul (hpTd c σ ρ μ ν)) α,
        pderiv4_sum univ (f := fun c z => T z c ρ μ ν * pderiv4 c (fun w => Z w σ) z)
          (fun c _ => (hTd c ρ μ ν).fun_mul (hpZd c σ)) α,
        pderiv4_sum univ (f := fun c z => T z σ c μ ν * pderiv4 ρ (fun w => Z w c) z)
          (fun c _ => (hTd σ c μ ν).fun_mul (hpZd ρ c)) α,
        pderiv4_sum univ (f := fun c z => T z σ ρ c ν * pderiv4 μ (fun w => Z w c) z)
          (fun c _ => (hTd σ ρ c ν).fun_mul (hpZd μ c)) α,
        pderiv4_sum univ (f := fun c z => T z σ ρ μ c * pderiv4 ν (fun w => Z w c) z)
          (fun c _ => (hTd σ ρ μ c).fun_mul (hpZd ν c)) α]
    congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hZd c) (hpTd c σ ρ μ ν) α
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd c ρ μ ν) (hpZd c σ) α
        · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd σ c μ ν) (hpZd ρ c) α
      · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd σ ρ c ν) (hpZd μ c) α
    · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hTd σ ρ μ c) (hpZd ν c) α
  unfold lieDeriv14_4
  simp_rw [hd_covT]
  unfold covDeriv13_4
  rw [hd_lieT]
  unfold lieDeriv13_4 christoffelAct13_4 lieDerivChristoffel4
  have hT_comm : ∀ c : Fin 4,
      pderiv4 c (pderiv4 α (fun z => T z σ ρ μ ν)) x =
      pderiv4 α (pderiv4 c (fun z => T z σ ρ μ ν)) x :=
    fun c => pderiv4_comm_of_contDiffOn hOpen (hT σ ρ μ ν) hx c α
  simp_rw [hT_comm]
  simp only [Fin.sum_univ_four]
  ring

private lemma pderiv4_covDeriv14_eq
    {g : Sym2Field4} {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x)
    (hpSd : ∀ c a s r m n : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => S z a s r m n)) x)
    (hΓd : ∀ s a b : Fin 4, DifferentiableAt ℝ (fun z => christoffel4 g z s a b) x)
    (c β α σ ρ μ ν : Fin 4) :
    pderiv4 c (fun z => covDeriv14_4 g S z β α σ ρ μ ν) x =
      pderiv4 c (pderiv4 β (fun z => S z α σ ρ μ ν)) x +
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z σ β lam) x * S x α lam ρ μ ν +
        christoffel4 g x σ β lam * pderiv4 c (fun z => S z α lam ρ μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β α) x * S x lam σ ρ μ ν +
        christoffel4 g x lam β α * pderiv4 c (fun z => S z lam σ ρ μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β ρ) x * S x α σ lam μ ν +
        christoffel4 g x lam β ρ * pderiv4 c (fun z => S z α σ lam μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β μ) x * S x α σ ρ lam ν +
        christoffel4 g x lam β μ * pderiv4 c (fun z => S z α σ ρ lam ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam β ν) x * S x α σ ρ μ lam +
        christoffel4 g x lam β ν * pderiv4 c (fun z => S z α σ ρ μ lam) x)) := by
  unfold covDeriv14_4
  have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z σ β lam * S z α lam ρ μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd σ β lam).fun_mul (hSd α lam ρ μ ν)
  have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β α * S z lam σ ρ μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β α).fun_mul (hSd lam σ ρ μ ν)
  have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β ρ * S z α σ lam μ ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β ρ).fun_mul (hSd α σ lam μ ν)
  have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β μ * S z α σ ρ lam ν) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β μ).fun_mul (hSd α σ ρ lam ν)
  have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam β ν * S z α σ ρ μ lam) x :=
    DifferentiableAt.fun_sum fun lam _ => (hΓd lam β ν).fun_mul (hSd α σ ρ μ lam)
  rw [pderiv4_sub (((((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3).fun_sub hs4) hs5 c,
      pderiv4_sub ((((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2).fun_sub hs3) hs4 c,
      pderiv4_sub (((hpSd β α σ ρ μ ν).fun_add hs1).fun_sub hs2) hs3 c,
      pderiv4_sub ((hpSd β α σ ρ μ ν).fun_add hs1) hs2 c,
      pderiv4_add (hpSd β α σ ρ μ ν) hs1 c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z σ β lam * S z α lam ρ μ ν)
        (fun lam _ => (hΓd σ β lam).fun_mul (hSd α lam ρ μ ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β α * S z lam σ ρ μ ν)
        (fun lam _ => (hΓd lam β α).fun_mul (hSd lam σ ρ μ ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β ρ * S z α σ lam μ ν)
        (fun lam _ => (hΓd lam β ρ).fun_mul (hSd α σ lam μ ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β μ * S z α σ ρ lam ν)
        (fun lam _ => (hΓd lam β μ).fun_mul (hSd α σ ρ lam ν)) c,
      pderiv4_sum univ (f := fun lam z => christoffel4 g z lam β ν * S z α σ ρ μ lam)
        (fun lam _ => (hΓd lam β ν).fun_mul (hSd α σ ρ μ lam)) c]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd σ β lam) (hSd α lam ρ μ ν) c
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β α) (hSd lam σ ρ μ ν) c
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β ρ) (hSd α σ lam μ ν) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β μ) (hSd α σ ρ lam ν) c
  · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam β ν) (hSd α σ ρ μ lam) c

private lemma pderiv4_lieDeriv14_eq
    {Z : VecField4} {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hZd : ∀ a : Fin 4, DifferentiableAt ℝ (fun z => Z z a) x)
    (hpZd : ∀ c a : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => Z z a)) x)
    (hSd : ∀ a s r m n : Fin 4, DifferentiableAt ℝ (fun z => S z a s r m n) x)
    (hpSd : ∀ c a s r m n : Fin 4, DifferentiableAt ℝ (pderiv4 c (fun z => S z a s r m n)) x)
    (β α σ ρ μ ν : Fin 4) :
    pderiv4 β (fun z => lieDeriv14_4 Z S z α σ ρ μ ν) x =
      (∑ c : Fin 4, (pderiv4 β (fun z => Z z c) x * pderiv4 c (fun z => S z α σ ρ μ ν) x +
        Z x c * pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x)) -
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α c ρ μ ν) x * pderiv4 c (fun z => Z z σ) x +
        S x α c ρ μ ν * pderiv4 β (pderiv4 c (fun z => Z z σ)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z c σ ρ μ ν) x * pderiv4 α (fun z => Z z c) x +
        S x c σ ρ μ ν * pderiv4 β (pderiv4 α (fun z => Z z c)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ c μ ν) x * pderiv4 ρ (fun z => Z z c) x +
        S x α σ c μ ν * pderiv4 β (pderiv4 ρ (fun z => Z z c)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ c ν) x * pderiv4 μ (fun z => Z z c) x +
        S x α σ ρ c ν * pderiv4 β (pderiv4 μ (fun z => Z z c)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ μ c) x * pderiv4 ν (fun z => Z z c) x +
        S x α σ ρ μ c * pderiv4 β (pderiv4 ν (fun z => Z z c)) x)) := by
  unfold lieDeriv14_4
  have ht1 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, Z z c * pderiv4 c (fun w => S w α σ ρ μ ν) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hZd c).fun_mul (hpSd c α σ ρ μ ν)
  have ht2 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α c ρ μ ν * pderiv4 c (fun w => Z w σ) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α c ρ μ ν).fun_mul (hpZd c σ)
  have ht3 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z c σ ρ μ ν * pderiv4 α (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd c σ ρ μ ν).fun_mul (hpZd α c)
  have ht4 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α σ c μ ν * pderiv4 ρ (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ c μ ν).fun_mul (hpZd ρ c)
  have ht5 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α σ ρ c ν * pderiv4 μ (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ ρ c ν).fun_mul (hpZd μ c)
  have ht6 : DifferentiableAt ℝ (fun z => ∑ c : Fin 4, S z α σ ρ μ c * pderiv4 ν (fun w => Z w c) z) x :=
    DifferentiableAt.fun_sum fun c _ => (hSd α σ ρ μ c).fun_mul (hpZd ν c)
  rw [pderiv4_add ((((ht1.fun_sub ht2).fun_add ht3).fun_add ht4).fun_add ht5) ht6 β,
      pderiv4_add (((ht1.fun_sub ht2).fun_add ht3).fun_add ht4) ht5 β,
      pderiv4_add ((ht1.fun_sub ht2).fun_add ht3) ht4 β,
      pderiv4_add (ht1.fun_sub ht2) ht3 β,
      pderiv4_sub ht1 ht2 β,
      pderiv4_sum univ (f := fun c z => Z z c * pderiv4 c (fun w => S w α σ ρ μ ν) z)
        (fun c _ => (hZd c).fun_mul (hpSd c α σ ρ μ ν)) β,
      pderiv4_sum univ (f := fun c z => S z α c ρ μ ν * pderiv4 c (fun w => Z w σ) z)
        (fun c _ => (hSd α c ρ μ ν).fun_mul (hpZd c σ)) β,
      pderiv4_sum univ (f := fun c z => S z c σ ρ μ ν * pderiv4 α (fun w => Z w c) z)
        (fun c _ => (hSd c σ ρ μ ν).fun_mul (hpZd α c)) β,
      pderiv4_sum univ (f := fun c z => S z α σ c μ ν * pderiv4 ρ (fun w => Z w c) z)
        (fun c _ => (hSd α σ c μ ν).fun_mul (hpZd ρ c)) β,
      pderiv4_sum univ (f := fun c z => S z α σ ρ c ν * pderiv4 μ (fun w => Z w c) z)
        (fun c _ => (hSd α σ ρ c ν).fun_mul (hpZd μ c)) β,
      pderiv4_sum univ (f := fun c z => S z α σ ρ μ c * pderiv4 ν (fun w => Z w c) z)
        (fun c _ => (hSd α σ ρ μ c).fun_mul (hpZd ν c)) β]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hZd c) (hpSd c α σ ρ μ ν) β
          · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α c ρ μ ν) (hpZd c σ) β
        · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd c σ ρ μ ν) (hpZd α c) β
      · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α σ c μ ν) (hpZd ρ c) β
    · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α σ ρ c ν) (hpZd μ c) β
  · refine Finset.sum_congr rfl fun c _ => pderiv4_mul (hSd α σ ρ μ c) (hpZd ν c) β

private lemma lieDeriv15_covDeriv14_part1
    (Z : VecField4) (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Vec4) (β α σ ρ μ ν : Fin 4) :
    (∑ c : Fin 4, Z x c * (pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x +
      (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z σ β lam) x * S x α lam ρ μ ν +
        Γ x σ β lam * pderiv4 c (fun z => S z α lam ρ μ ν) x)) -
      (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β α) x * S x lam σ ρ μ ν +
        Γ x lam β α * pderiv4 c (fun z => S z lam σ ρ μ ν) x)))) -
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α c ρ μ ν) x +
      (∑ lam : Fin 4, Γ x c β lam * S x α lam ρ μ ν) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam c ρ μ ν)) * pderiv4 c (fun z => Z z σ) x) +
    (∑ c : Fin 4, (pderiv4 c (fun z => S z α σ ρ μ ν) x +
      (∑ lam : Fin 4, Γ x σ c lam * S x α lam ρ μ ν) -
      (∑ lam : Fin 4, Γ x lam c α * S x lam σ ρ μ ν)) * pderiv4 β (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z c σ ρ μ ν) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x c lam ρ μ ν) -
      (∑ lam : Fin 4, Γ x lam β c * S x lam σ ρ μ ν)) * pderiv4 α (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ c μ ν) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x α lam c μ ν) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam σ c μ ν)) * pderiv4 ρ (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ c ν) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x α lam ρ c ν) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam σ ρ c ν)) * pderiv4 μ (fun z => Z z c) x) +
    (∑ c : Fin 4, (pderiv4 β (fun z => S z α σ ρ μ c) x +
      (∑ lam : Fin 4, Γ x σ β lam * S x α lam ρ μ c) -
      (∑ lam : Fin 4, Γ x lam β α * S x lam σ ρ μ c)) * pderiv4 ν (fun z => Z z c) x) -
    (((∑ c : Fin 4, (pderiv4 β (fun z => Z z c) x * pderiv4 c (fun z => S z α σ ρ μ ν) x +
        Z x c * pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x)) -
      (∑ c : Fin 4, (pderiv4 β (fun z => S z α c ρ μ ν) x * pderiv4 c (fun z => Z z σ) x +
        S x α c ρ μ ν * pderiv4 β (pderiv4 c (fun z => Z z σ)) x)) +
      (∑ c : Fin 4, (pderiv4 β (fun z => S z c σ ρ μ ν) x * pderiv4 α (fun z => Z z c) x +
        S x c σ ρ μ ν * pderiv4 β (pderiv4 α (fun z => Z z c)) x)) +
      (∑ c : Fin 4, pderiv4 β (fun z => S z α σ c μ ν) x * pderiv4 ρ (fun z => Z z c) x) +
      (∑ c : Fin 4, pderiv4 β (fun z => S z α σ ρ c ν) x * pderiv4 μ (fun z => Z z c) x) +
      (∑ c : Fin 4, pderiv4 β (fun z => S z α σ ρ μ c) x * pderiv4 ν (fun z => Z z c) x)) +
     (∑ lam : Fin 4, Γ x σ β lam *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α lam ρ μ ν) x) -
        (∑ c : Fin 4, S x α c ρ μ ν * pderiv4 c (fun z => Z z lam) x) +
        (∑ c : Fin 4, S x c lam ρ μ ν * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α lam c μ ν * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α lam ρ c ν * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α lam ρ μ c * pderiv4 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 4, Γ x lam β α *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z lam σ ρ μ ν) x) -
        (∑ c : Fin 4, S x lam c ρ μ ν * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ ρ μ ν * pderiv4 lam (fun z => Z z c) x) +
        (∑ c : Fin 4, S x lam σ c μ ν * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x lam σ ρ c ν * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x lam σ ρ μ c * pderiv4 ν (fun z => Z z c) x)))) =
    (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z σ β lam) x) -
       (∑ c : Fin 4, Γ x c β lam * pderiv4 c (fun z => Z z σ) x) +
       (∑ c : Fin 4, Γ x σ c lam * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x σ β c * pderiv4 lam (fun z => Z z c) x) +
       pderiv4 β (pderiv4 lam (fun z => Z z σ)) x) * S x α lam ρ μ ν) -
    (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β α) x) -
       (∑ c : Fin 4, Γ x c β α * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c α * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 α (fun z => Z z c) x) +
       pderiv4 β (pderiv4 α (fun z => Z z lam)) x) * S x lam σ ρ μ ν) := by
  simp only [Fin.sum_univ_four]; ring

private lemma lieDeriv15_covDeriv14_part2
    (Z : VecField4) (S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Vec4) (β α σ ρ μ ν : Fin 4) :
    (∑ c : Fin 4, Z x c * (
      -(∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β ρ) x * S x α σ lam μ ν +
         Γ x lam β ρ * pderiv4 c (fun z => S z α σ lam μ ν) x)) -
       (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β μ) x * S x α σ ρ lam ν +
         Γ x lam β μ * pderiv4 c (fun z => S z α σ ρ lam ν) x)) -
       (∑ lam : Fin 4, (pderiv4 c (fun z => Γ z lam β ν) x * S x α σ ρ μ lam +
         Γ x lam β ν * pderiv4 c (fun z => S z α σ ρ μ lam) x)))) -
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x α c lam μ ν) -
       (∑ lam : Fin 4, Γ x lam β μ * S x α c ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x α c ρ μ lam)) * pderiv4 c (fun z => Z z σ) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam c ρ * S x α σ lam μ ν) -
       (∑ lam : Fin 4, Γ x lam c μ * S x α σ ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam c ν * S x α σ ρ μ lam)) * pderiv4 β (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x c σ lam μ ν) -
       (∑ lam : Fin 4, Γ x lam β μ * S x c σ ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x c σ ρ μ lam)) * pderiv4 α (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β c * S x α σ lam μ ν) -
       (∑ lam : Fin 4, Γ x lam β μ * S x α σ c lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x α σ c μ lam)) * pderiv4 ρ (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x α σ lam c ν) -
       (∑ lam : Fin 4, Γ x lam β c * S x α σ ρ lam ν) -
       (∑ lam : Fin 4, Γ x lam β ν * S x α σ ρ c lam)) * pderiv4 μ (fun z => Z z c) x) +
    (∑ c : Fin 4, (
      -(∑ lam : Fin 4, Γ x lam β ρ * S x α σ lam μ c) -
       (∑ lam : Fin 4, Γ x lam β μ * S x α σ ρ lam c) -
       (∑ lam : Fin 4, Γ x lam β c * S x α σ ρ μ lam)) * pderiv4 ν (fun z => Z z c) x) -
    ((∑ c : Fin 4, S x α σ c μ ν * pderiv4 β (pderiv4 ρ (fun z => Z z c)) x) +
     (∑ c : Fin 4, S x α σ ρ c ν * pderiv4 β (pderiv4 μ (fun z => Z z c)) x) +
     (∑ c : Fin 4, S x α σ ρ μ c * pderiv4 β (pderiv4 ν (fun z => Z z c)) x) -
     (∑ lam : Fin 4, Γ x lam β ρ *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ lam μ ν) x) -
        (∑ c : Fin 4, S x α c lam μ ν * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ lam μ ν * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ c μ ν * pderiv4 lam (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ lam c ν * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ lam μ c * pderiv4 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 4, Γ x lam β μ *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ ρ lam ν) x) -
        (∑ c : Fin 4, S x α c ρ lam ν * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ ρ lam ν * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ c lam ν * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ c ν * pderiv4 lam (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ lam c * pderiv4 ν (fun z => Z z c) x))) -
     (∑ lam : Fin 4, Γ x lam β ν *
       ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => S z α σ ρ μ lam) x) -
        (∑ c : Fin 4, S x α c ρ μ lam * pderiv4 c (fun z => Z z σ) x) +
        (∑ c : Fin 4, S x c σ ρ μ lam * pderiv4 α (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ c μ lam * pderiv4 ρ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ c lam * pderiv4 μ (fun z => Z z c) x) +
        (∑ c : Fin 4, S x α σ ρ μ c * pderiv4 lam (fun z => Z z c) x)))) =
    -(∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β ρ) x) -
       (∑ c : Fin 4, Γ x c β ρ * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c ρ * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 ρ (fun z => Z z c) x) +
       pderiv4 β (pderiv4 ρ (fun z => Z z lam)) x) * S x α σ lam μ ν) -
     (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β μ) x) -
       (∑ c : Fin 4, Γ x c β μ * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c μ * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 μ (fun z => Z z c) x) +
       pderiv4 β (pderiv4 μ (fun z => Z z lam)) x) * S x α σ ρ lam ν) -
     (∑ lam : Fin 4,
      ((∑ c : Fin 4, Z x c * pderiv4 c (fun z => Γ z lam β ν) x) -
       (∑ c : Fin 4, Γ x c β ν * pderiv4 c (fun z => Z z lam) x) +
       (∑ c : Fin 4, Γ x lam c ν * pderiv4 β (fun z => Z z c) x) +
       (∑ c : Fin 4, Γ x lam β c * pderiv4 ν (fun z => Z z c) x) +
       pderiv4 β (pderiv4 ν (fun z => Z z lam)) x) * S x α σ ρ μ lam) := by
  simp only [Fin.sum_univ_four]; ring

/-- **Exact 4D Yano `(1, 4)` Lie–Covariant Derivative Commutator**
(Yano 1957, Ch. III; Ionescu–Klainerman `arXiv:1108.3575`, Lemma 2.2):
`ℒ_Z (∇ S) - ∇ (ℒ_Z S) = (ℒ_Z Γ) ⊙ S`. -/
theorem lieDeriv15_covDeriv14_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hS : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    lieDeriv15_4 Z (covDeriv14_4 g S) x β α σ ρ μ ν -
      covDeriv14_4 g (lieDeriv14_4 Z S) x β α σ ρ μ ν =
    christoffelAct14_4 (lieDerivChristoffel4 Z g) S x β α σ ρ μ ν := by
  have hZ_coord := smoothComponent4 hZ
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hZd (a : Fin 4) := differentiableComponent4 hOpen hx (hZ_coord a)
  have hpZd (c a : Fin 4) := differentiablePartial4 hOpen hx (hZ_coord a) c
  have hSd (a s r m n : Fin 4) := differentiableComponent4 hOpen hx (hS a s r m n)
  have hpSd (c a s r m n : Fin 4) := differentiablePartial4 hOpen hx (hS a s r m n) c
  have hΓd (s a b : Fin 4) := differentiableComponent4 hOpen hx (hΓ_sm s a b)
  have hS_comm : ∀ c : Fin 4,
      pderiv4 c (pderiv4 β (fun z => S z α σ ρ μ ν)) x =
      pderiv4 β (pderiv4 c (fun z => S z α σ ρ μ ν)) x :=
    fun c => pderiv4_comm_of_contDiffOn hOpen (hS α σ ρ μ ν) hx c β
  unfold lieDeriv15_4
  simp_rw [pderiv4_covDeriv14_eq hSd hpSd hΓd _ β α σ ρ μ ν, hS_comm]
  unfold covDeriv14_4
  rw [pderiv4_lieDeriv14_eq hZd hpZd hSd hpSd β α σ ρ μ ν]
  unfold lieDeriv14_4 christoffelAct14_4 lieDerivChristoffel4
  generalize christoffel4 g = Γ
  have hadd_parts := congrArg₂ (· + ·)
    (lieDeriv15_covDeriv14_part1 Z S Γ x β α σ ρ μ ν)
    (lieDeriv15_covDeriv14_part2 Z S Γ x β α σ ρ μ ν)
  convert hadd_parts using 1
  · simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, neg_add_rev, neg_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]
    abel
  · abel

/-- **Covariant Leibniz Rule for `christoffelAct13_4`**:
`∇_β (B_α ⊙ T) = (∇_β B)_α ⊙ T + B_α ⊙ (∇_β T)`. -/
theorem covDeriv14_christoffelAct13_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {B : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hB : ∀ s a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B z s a b) U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g (christoffelAct13_4 B T) x β α σ ρ μ ν =
      christoffelAct13_4 (fun z s a l => covDeriv12_4 g B z β s a l) T x α σ ρ μ ν +
      christoffelAct13_4 B (fun z s r m n => covDeriv13_4 g T z β s r m n) x α σ ρ μ ν := by
  have hBd (s a b : Fin 4) := differentiableComponent4 hOpen hx (hB s a b)
  have hTd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hT s r m n)
  have hp_act :
      pderiv4 β (fun z => christoffelAct13_4 B T z α σ ρ μ ν) x =
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z σ α lam) x * T x lam ρ μ ν +
          B x σ α lam * pderiv4 β (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z lam α ρ) x * T x σ lam μ ν +
          B x lam α ρ * pderiv4 β (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z lam α μ) x * T x σ ρ lam ν +
          B x lam α μ * pderiv4 β (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => B z lam α ν) x * T x σ ρ μ lam +
          B x lam α ν * pderiv4 β (fun z => T z σ ρ μ lam) x)) := by
    unfold christoffelAct13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z σ α lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd σ α lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z lam α ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z lam α μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, B z lam α ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hBd lam α ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv4_sub ((hs1.fun_sub hs2).fun_sub hs3) hs4 β,
        pderiv4_sub (hs1.fun_sub hs2) hs3 β,
        pderiv4_sub hs1 hs2 β,
        pderiv4_sum univ (f := fun lam z => B z σ α lam * T z lam ρ μ ν)
          (fun lam _ => (hBd σ α lam).fun_mul (hTd lam ρ μ ν)) β,
        pderiv4_sum univ (f := fun lam z => B z lam α ρ * T z σ lam μ ν)
          (fun lam _ => (hBd lam α ρ).fun_mul (hTd σ lam μ ν)) β,
        pderiv4_sum univ (f := fun lam z => B z lam α μ * T z σ ρ lam ν)
          (fun lam _ => (hBd lam α μ).fun_mul (hTd σ ρ lam ν)) β,
        pderiv4_sum univ (f := fun lam z => B z lam α ν * T z σ ρ μ lam)
          (fun lam _ => (hBd lam α ν).fun_mul (hTd σ ρ μ lam)) β]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd σ α lam) (hTd lam ρ μ ν) β
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd lam α ρ) (hTd σ lam μ ν) β
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd lam α μ) (hTd σ ρ lam ν) β
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hBd lam α ν) (hTd σ ρ μ lam) β
  unfold covDeriv14_4
  rw [hp_act]
  unfold christoffelAct13_4 covDeriv12_4 covDeriv13_4
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact 4D Full 64-Component Transverse Transport Identity for `ℒ_Z Γ`**:
Contracting Yano's curvature Lie-derivative identity with `L₀^μ` yields the radial covariant
derivative of all components `(ℒ_Z Γ)^σ_{νρ}` along `L₀`:
`∇_{L₀} (ℒ_Z Γ)^σ_{νρ} = L₀^μ (ℒ_Z Riem)^σ_{ρμν} + (∇_ν b)^σ_ρ - (∇_ν L₀)^μ (ℒ_Z Γ)^σ_{μρ}`. -/
theorem transverse_geodesic_transport_full_lieDerivChristoffel4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ ν ρ : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ =
      (∑ μ : Fin 4, L₀ x μ * lieDerivRiemann4 Z g x σ ρ μ ν) +
      covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x ν σ ρ -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * lieDerivChristoffel4 Z g x σ μ ρ) := by
  have hZ_coord := smoothComponent4 hZ
  have hL₀_coord := smoothComponent4 hL₀
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hB_sm : ∀ s a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a b) U := by
    intro s a b; unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a b) c)).sub
      (ContDiffOn.sum fun c _ => (hΓ_sm c a b).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s c b).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) a))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s a c).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) b))).add
      (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) b) a)
  have hL₀d (μ : Fin 4) := differentiableComponent4 hOpen hx (hL₀_coord μ)
  have hBd (s a b : Fin 4) := differentiableComponent4 hOpen hx (hB_sm s a b)
  have hyano : ∀ μ : Fin 4,
      lieDerivRiemann4 Z g x σ ρ μ ν =
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ ν ρ -
        covDeriv12_4 g (lieDerivChristoffel4 Z g) x ν σ μ ρ :=
    fun μ => lieDerivRiemann4_eq_covDeriv_lieDerivChristoffel4 hOpen hg hZ hSymm hdet hx σ ρ μ ν
  have hsymB : ∀ s a b : Fin 4,
      lieDerivChristoffel4 Z g x s a b = lieDerivChristoffel4 Z g x s b a :=
    fun s a b => lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hx s a b
  have hp_b :
      pderiv4 ν (fun z => transverseChristoffelDef4 Z L₀ g z σ ρ) x =
        ∑ μ : Fin 4, (pderiv4 ν (fun z => L₀ z μ) x * lieDerivChristoffel4 Z g x σ μ ρ +
          L₀ x μ * pderiv4 ν (fun z => lieDerivChristoffel4 Z g z σ μ ρ) x) := by
    have hev : (fun z => transverseChristoffelDef4 Z L₀ g z σ ρ) =ᶠ[nhds x]
        fun z => ∑ μ : Fin 4, L₀ z μ * lieDerivChristoffel4 Z g z σ μ ρ := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      unfold transverseChristoffelDef4
      refine Finset.sum_congr rfl fun μ _ => by
        rw [lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hz σ ρ μ]
    rw [pderiv4_congr_nhds hev ν,
        pderiv4_sum univ (f := fun μ z => L₀ z μ * lieDerivChristoffel4 Z g z σ μ ρ)
          (fun μ _ => (hL₀d μ).fun_mul (hBd σ μ ρ)) ν]
    refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hBd σ μ ρ) ν
  have hb_sym : ∀ s a : Fin 4,
      transverseChristoffelDef4 Z L₀ g x s a =
        ∑ μ : Fin 4, L₀ x μ * lieDerivChristoffel4 Z g x s μ a := by
    intro s a
    unfold transverseChristoffelDef4
    refine Finset.sum_congr rfl fun μ _ => by rw [hsymB s a μ]
  simp_rw [hyano]
  unfold covDeriv11_4
  rw [hp_b]
  simp_rw [hb_sym]
  unfold covDeriv12_4 covDerivVec10_4 Coordinate.covariant
  simp only [Fin.sum_univ_four]
  ring

private lemma lieDeriv13_sum_contr15
    {Z : VecField4} {G : Vec4 → Fin 4 → Fin 4 → ℝ}
    {Q : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hGd : ∀ b a : Fin 4, DifferentiableAt ℝ (fun z => G z b a) x)
    (hQd : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => Q z b a s r m n) x)
    (σ ρ μ ν : Fin 4) :
    lieDeriv13_4 Z (fun z s r m n => ∑ α : Fin 4, ∑ β : Fin 4, G z β α * Q z β α s r m n)
      x σ ρ μ ν =
    (∑ α : Fin 4, ∑ β : Fin 4, lieDeriv20_4 Z G x β α * Q x β α σ ρ μ ν) +
    (∑ α : Fin 4, ∑ β : Fin 4, G x β α * lieDeriv15_4 Z Q x β α σ ρ μ ν) := by
  have hp_sum : ∀ c : Fin 4,
      pderiv4 c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, G z β α * Q z β α σ ρ μ ν) x =
        ∑ α : Fin 4, ∑ β : Fin 4,
          (pderiv4 c (fun z => G z β α) x * Q x β α σ ρ μ ν +
           G x β α * pderiv4 c (fun z => Q z β α σ ρ μ ν) x) := by
    intro c
    rw [pderiv4_sum univ (f := fun α z => ∑ β : Fin 4, G z β α * Q z β α σ ρ μ ν)
      (fun α _ => DifferentiableAt.fun_sum fun β _ => (hGd β α).fun_mul (hQd β α σ ρ μ ν)) c]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [pderiv4_sum univ (f := fun β z => G z β α * Q z β α σ ρ μ ν)
      (fun β _ => (hGd β α).fun_mul (hQd β α σ ρ μ ν)) c]
    refine Finset.sum_congr rfl fun β _ => pderiv4_mul (hGd β α) (hQd β α σ ρ μ ν) c
  unfold lieDeriv13_4
  simp_rw [hp_sum]
  unfold lieDeriv20_4 lieDeriv15_4
  simp only [Fin.sum_univ_four]
  ring

private lemma lieDeriv15_add
    {Z : VecField4} {Q₁ Q₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    {β α σ ρ μ ν : Fin 4}
    (hQ₁ : DifferentiableAt ℝ (fun z => Q₁ z β α σ ρ μ ν) x)
    (hQ₂ : DifferentiableAt ℝ (fun z => Q₂ z β α σ ρ μ ν) x) :
    lieDeriv15_4 Z (fun z b a s r m n => Q₁ z b a s r m n + Q₂ z b a s r m n) x β α σ ρ μ ν =
      lieDeriv15_4 Z Q₁ x β α σ ρ μ ν + lieDeriv15_4 Z Q₂ x β α σ ρ μ ν := by
  unfold lieDeriv15_4
  have hp : ∀ c : Fin 4,
      pderiv4 c (fun z => Q₁ z β α σ ρ μ ν + Q₂ z β α σ ρ μ ν) x =
        pderiv4 c (fun z => Q₁ z β α σ ρ μ ν) x + pderiv4 c (fun z => Q₂ z β α σ ρ μ ν) x :=
    fun c => pderiv4_add hQ₁ hQ₂ c
  simp_rw [hp]
  simp only [Fin.sum_univ_four]; ring

private lemma lieDeriv15_sub
    {Z : VecField4} {Q₁ Q₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    {β α σ ρ μ ν : Fin 4}
    (hQ₁ : DifferentiableAt ℝ (fun z => Q₁ z β α σ ρ μ ν) x)
    (hQ₂ : DifferentiableAt ℝ (fun z => Q₂ z β α σ ρ μ ν) x) :
    lieDeriv15_4 Z (fun z b a s r m n => Q₁ z b a s r m n - Q₂ z b a s r m n) x β α σ ρ μ ν =
      lieDeriv15_4 Z Q₁ x β α σ ρ μ ν - lieDeriv15_4 Z Q₂ x β α σ ρ μ ν := by
  unfold lieDeriv15_4
  have hp : ∀ c : Fin 4,
      pderiv4 c (fun z => Q₁ z β α σ ρ μ ν - Q₂ z β α σ ρ μ ν) x =
        pderiv4 c (fun z => Q₁ z β α σ ρ μ ν) x - pderiv4 c (fun z => Q₂ z β α σ ρ μ ν) x :=
    fun c => pderiv4_sub hQ₁ hQ₂ c
  simp_rw [hp]
  simp only [Fin.sum_univ_four]; ring

private lemma lieDeriv15_penroseQuadForm4
    {Z : VecField4} {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {x : Vec4}
    (hTd : ∀ s r m n : Fin 4, DifferentiableAt ℝ (fun z => T z s r m n) x)
    (β α σ ρ μ ν : Fin 4) :
    lieDeriv15_4 Z (penroseQuadForm4 T T) x β α σ ρ μ ν =
      penroseQuadForm4 (lieDeriv13_4 Z T) T x β α σ ρ μ ν +
      penroseQuadForm4 T (lieDeriv13_4 Z T) x β α σ ρ μ ν := by
  let term1 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z s lam b m * R₂ z lam r n a
  let term2 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z lam r b m * R₂ z s lam n a
  let term3 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z lam n b m * R₂ z s r lam a
  let term4 : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n => ∑ lam : Fin 4, R₁ z lam a b m * R₂ z s r n lam
  have ht1 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term1 T T) x b a s r m n =
        term1 (lieDeriv13_4 Z T) T x b a s r m n + term1 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term1 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z s lam b m) x * T x lam r n a +
            T x s lam b m * pderiv4 c (fun z => T z lam r n a) x) := by
      intro c; dsimp only [term1]
      rw [pderiv4_sum univ (f := fun lam z => T z s lam b m * T z lam r n a)
        (fun lam _ => (hTd s lam b m).fun_mul (hTd lam r n a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd s lam b m) (hTd lam r n a) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term1]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  have ht2 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term2 T T) x b a s r m n =
        term2 (lieDeriv13_4 Z T) T x b a s r m n + term2 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term2 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z lam r b m) x * T x s lam n a +
            T x lam r b m * pderiv4 c (fun z => T z s lam n a) x) := by
      intro c; dsimp only [term2]
      rw [pderiv4_sum univ (f := fun lam z => T z lam r b m * T z s lam n a)
        (fun lam _ => (hTd lam r b m).fun_mul (hTd s lam n a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd lam r b m) (hTd s lam n a) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term2]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  have ht3 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term3 T T) x b a s r m n =
        term3 (lieDeriv13_4 Z T) T x b a s r m n + term3 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term3 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z lam n b m) x * T x s r lam a +
            T x lam n b m * pderiv4 c (fun z => T z s r lam a) x) := by
      intro c; dsimp only [term3]
      rw [pderiv4_sum univ (f := fun lam z => T z lam n b m * T z s r lam a)
        (fun lam _ => (hTd lam n b m).fun_mul (hTd s r lam a)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd lam n b m) (hTd s r lam a) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term3]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  have ht4 : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (term4 T T) x b a s r m n =
        term4 (lieDeriv13_4 Z T) T x b a s r m n + term4 T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    have hp : ∀ c : Fin 4,
        pderiv4 c (fun z => term4 T T z b a s r m n) x =
          ∑ lam : Fin 4, (pderiv4 c (fun z => T z lam a b m) x * T x s r n lam +
            T x lam a b m * pderiv4 c (fun z => T z s r n lam) x) := by
      intro c; dsimp only [term4]
      rw [pderiv4_sum univ (f := fun lam z => T z lam a b m * T z s r n lam)
        (fun lam _ => (hTd lam a b m).fun_mul (hTd s r n lam)) c]
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hTd lam a b m) (hTd s r n lam) c
    unfold lieDeriv15_4; simp_rw [hp]; dsimp only [term4]; unfold lieDeriv13_4
    simp only [Fin.sum_univ_four]; ring
  let halfQ : (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      (Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) →
      Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun R₁ R₂ z b a s r m n =>
      term1 R₁ R₂ z b a s r m n - term2 R₁ R₂ z b a s r m n -
      term3 R₁ R₂ z b a s r m n - term4 R₁ R₂ z b a s r m n
  have hd1 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term1 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd s lam b m).fun_mul (hTd lam r n a)
  have hd2 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term2 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam r b m).fun_mul (hTd s lam n a)
  have hd3 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term3 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam n b m).fun_mul (hTd s r lam a)
  have hd4 : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => term4 T T z b a s r m n) x :=
    fun b a s r m n => DifferentiableAt.fun_sum fun lam _ => (hTd lam a b m).fun_mul (hTd s r n lam)
  have hhalf_d : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => halfQ T T z b a s r m n) x :=
    fun b a s r m n => (((hd1 b a s r m n).fun_sub (hd2 b a s r m n)).fun_sub (hd3 b a s r m n)).fun_sub
      (hd4 b a s r m n)
  have hhalf_eq : ∀ b a s r m n : Fin 4,
      lieDeriv15_4 Z (halfQ T T) x b a s r m n =
        halfQ (lieDeriv13_4 Z T) T x b a s r m n + halfQ T (lieDeriv13_4 Z T) x b a s r m n := by
    intro b a s r m n
    dsimp only [halfQ]
    rw [lieDeriv15_sub (((hd1 b a s r m n).fun_sub (hd2 b a s r m n)).fun_sub (hd3 b a s r m n)) (hd4 b a s r m n),
        lieDeriv15_sub ((hd1 b a s r m n).fun_sub (hd2 b a s r m n)) (hd3 b a s r m n),
        lieDeriv15_sub (hd1 b a s r m n) (hd2 b a s r m n),
        ht1 b a s r m n, ht2 b a s r m n, ht3 b a s r m n, ht4 b a s r m n]
    ring
  have hpen_def : penroseQuadForm4 T T = fun z b a s r m n =>
      halfQ T T z b a s r m n + halfQ T T z b m s r n a := rfl
  rw [hpen_def,
      lieDeriv15_add (Q₁ := halfQ T T) (Q₂ := fun z b a s r m n => halfQ T T z b m s r n a)
        (hhalf_d β α σ ρ μ ν) (hhalf_d β μ σ ρ ν α),
      hhalf_eq β α σ ρ μ ν]
  have hperm :
      lieDeriv15_4 Z (fun z b a s r m n => halfQ T T z b m s r n a) x β α σ ρ μ ν =
        lieDeriv15_4 Z (halfQ T T) x β μ σ ρ ν α := by
    unfold lieDeriv15_4; simp only [Fin.sum_univ_four]; ring
  rw [hperm, hhalf_eq β μ σ ρ ν α]
  change _ = (halfQ (lieDeriv13_4 Z T) T x β α σ ρ μ ν + halfQ (lieDeriv13_4 Z T) T x β μ σ ρ ν α) +
    (halfQ T (lieDeriv13_4 Z T) x β α σ ρ μ ν + halfQ T (lieDeriv13_4 Z T) x β μ σ ρ ν α)
  ring

/-- **Exact 4D Pure-Vacuum Linearized Penrose Curvature Wave Equation**
(Ionescu–Klainerman `arXiv:1108.3575`, §2.1, Lemma 2.8):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z ∈ C^∞(U)` on an open subset `U ⊆ Ω`, the covariant geometric wave operator
`(□_g (ℒ_Z Riem))^σ_{ρμν} = ∑_{α, β} g^{βα} (∇_β ∇_α (ℒ_Z Riem))^σ_{ρμν}` equals an explicit
closed-form linear tensorial expression in `(ℒ_Z g, ℒ_Z Γ, ∇(ℒ_Z Γ), ℒ_Z Riem)` with background
coefficients `(g⁻¹, Riem, ∇Riem, ∇²Riem)` and zero derivatives of `ℒ_Z Riem` or `∇²(ℒ_Z Γ)`. -/
theorem linearized_penrose_wave_equation_lieDerivRiemann4
    {g : Sym2Field4} {Z : VecField4} {Ω U : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν =
      (∑ α : Fin 4, ∑ β : Fin 4,
        (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α) *
          (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) -
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
         christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
           (riemann4 g) x α σ ρ μ ν +
         christoffelAct13_4 (lieDerivChristoffel4 Z g)
           (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
         penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
         penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν)) := by
  have hgU : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hZ_coord := smoothComponent4 hZ
  have hginv_sm : ∀ b a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ b a) U :=
    fun b a => contDiffOn_matrix4_inv hgU hdetU b a
  have hΓ_sm := contDiffOn_christoffel4 hOpenU hgU hdetU
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (riemann4 g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hR_sm s r m lam))
  have hcov2R_sm : ∀ b a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n) U := by
    intro b a s r m n; unfold covDeriv14_4
    exact (((((contDiffOn_pderiv4_of_isOpen hOpenU (hcovR_sm a s r m n) b).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s b lam).mul (hcovR_sm a lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b a).mul (hcovR_sm lam s r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b r).mul (hcovR_sm a s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b m).mul (hcovR_sm a s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam b n).mul (hcovR_sm a s r m lam))
  have hB_sm : ∀ s a b : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a b) U := by
    intro s a b; unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s a b) c)).sub
      (ContDiffOn.sum fun c _ => (hΓ_sm c a b).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s c b).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) a))).add
      (ContDiffOn.sum fun c _ => (hΓ_sm s a c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) b))).add
      (contDiffOn_pderiv4_of_isOpen hOpenU (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) b) a)
  have hgid (b a : Fin 4) := differentiableComponent4 hOpenU hx (hginv_sm b a)
  have hRd (s r m n : Fin 4) := differentiableComponent4 hOpenU hx (hR_sm s r m n)
  have hQd_quad : ∀ b a s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => penroseQuadForm4 (riemann4 g) (riemann4 g) z b a s r m n) x := by
    intro b a s r m n; unfold penroseQuadForm4
    exact (((((DifferentiableAt.fun_sum fun lam _ => (hRd s lam b m).fun_mul (hRd lam r n a)).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam r b m).fun_mul (hRd s lam n a))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam n b m).fun_mul (hRd s r lam a))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam a b m).fun_mul (hRd s r n lam))).fun_add
      ((((DifferentiableAt.fun_sum fun lam _ => (hRd s lam b n).fun_mul (hRd lam r a m)).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam r b n).fun_mul (hRd s lam a m))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam a b n).fun_mul (hRd s r lam m))).fun_sub
      (DifferentiableAt.fun_sum fun lam _ => (hRd lam m b n).fun_mul (hRd s r a lam))))
  have hleib_quad : ∀ β α : Fin 4,
      lieDeriv15_4 Z (penroseQuadForm4 (riemann4 g) (riemann4 g)) x β α σ ρ μ ν =
        penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
        penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν :=
    fun β α => lieDeriv15_penroseQuadForm4 hRd β α σ ρ μ ν
  -- Apply lieDeriv13_4 to the exact vacuum Penrose wave equation (BoxR + QuadR = 0 on U)
  let Q_tot : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun z b a s r m n =>
      covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n +
      penroseQuadForm4 (riemann4 g) (riemann4 g) z b a s r m n
  have hcov2Rd : ∀ b a s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z b a s r m n) x :=
    fun b a s r m n => ((hcov2R_sm b a s r m n).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
  have hQtot_d : ∀ b a s r m n : Fin 4, DifferentiableAt ℝ (fun z => Q_tot z b a s r m n) x :=
    fun b a s r m n => (hcov2Rd b a s r m n).fun_add (hQd_quad b a s r m n)
  have hpen_zero : ∀ z ∈ U, ∀ s r m n : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α s r m n = 0 := by
    intro z hz s r m n
    have hp := penrose_einstein_vacuum_riemann_wave_equation hVac (hU_Ω hz) s r m n
    change (∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
        covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) =
      - ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
        penroseQuadForm4 (riemann4 g) (riemann4 g) z β α s r m n at hp
    have hsplit_z :
        ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α s r m n =
          (∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
            covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) +
          (∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α *
            penroseQuadForm4 (riemann4 g) (riemann4 g) z β α s r m n) := by
      dsimp only [Q_tot]
      simp only [Fin.sum_univ_four]; ring
    linarith [hp, hsplit_z]
  have hlie_tot_zero :
      lieDeriv13_4 Z (fun z s r m n => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α s r m n)
        x σ ρ μ ν = 0 := by
    unfold lieDeriv13_4
    have hp0 : ∀ c : Fin 4,
        pderiv4 c (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α σ ρ μ ν) x = 0 := by
      intro c
      have hev : (fun z => ∑ α : Fin 4, ∑ β : Fin 4, (g z)⁻¹ β α * Q_tot z β α σ ρ μ ν) =ᶠ[nhds x]
          fun _ => (0 : ℝ) := by
        filter_upwards [hOpenU.mem_nhds hx] with z hz
        exact hpen_zero z hz σ ρ μ ν
      rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
    simp_rw [hp0, hpen_zero x hx, mul_zero, zero_mul]
    simp
  have hexpand := lieDeriv13_sum_contr15 (Z := Z) hgid hQtot_d σ ρ μ ν
  rw [hlie_tot_zero] at hexpand
  have hlie_Qtot : ∀ β α : Fin 4,
      lieDeriv15_4 Z Q_tot x β α σ ρ μ ν =
        covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
        christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
        christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
          (riemann4 g) x α σ ρ μ ν +
        christoffelAct13_4 (lieDerivChristoffel4 Z g)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
        penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
        penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν := by
    intro β α
    have h15_add :
        lieDeriv15_4 Z Q_tot x β α σ ρ μ ν =
          lieDeriv15_4 Z (covDeriv14_4 g (covDeriv13_4 g (riemann4 g))) x β α σ ρ μ ν +
          lieDeriv15_4 Z (penroseQuadForm4 (riemann4 g) (riemann4 g)) x β α σ ρ μ ν := by
      unfold lieDeriv15_4
      have hpa : ∀ c : Fin 4,
          pderiv4 c (fun z => Q_tot z β α σ ρ μ ν) x =
            pderiv4 c (fun z => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α σ ρ μ ν) x +
            pderiv4 c (fun z => penroseQuadForm4 (riemann4 g) (riemann4 g) z β α σ ρ μ ν) x :=
        fun c => pderiv4_add (hcov2Rd β α σ ρ μ ν) (hQd_quad β α σ ρ μ ν) c
      simp_rw [hpa]
      dsimp only [Q_tot]
      simp only [Fin.sum_univ_four]; ring
    have hc15 := lieDeriv15_covDeriv14_comm hOpenU hgU hZ hcovR_sm hdetU hx β α σ ρ μ ν
    have hlieR_sm : ∀ s r m n : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
      intro s r m n; unfold lieDerivRiemann4
      exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) c)).sub
        (ContDiffOn.sum fun c _ => (hR_sm c r m n).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
        (ContDiffOn.sum fun c _ => (hR_sm s c m n).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) r))).add
        (ContDiffOn.sum fun c _ => (hR_sm s r c n).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) m))).add
        (ContDiffOn.sum fun c _ => (hR_sm s r m c).mul
          (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) n))
    have hcov_lieR_sm : ∀ a s r m n : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n) U := by
      intro a s r m n; unfold covDeriv13_4
      exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hlieR_sm s r m n) a).add
        (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hlieR_sm lam r m n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hlieR_sm s lam m n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hlieR_sm s r lam n))).sub
        (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hlieR_sm s r m lam))
    have hact_sm : ∀ a s r m n : Fin 4,
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) z a s r m n) U := by
      intro a s r m n; unfold christoffelAct13_4
      exact (((ContDiffOn.sum fun lam _ => (hB_sm s a lam).mul (hR_sm lam r m n)).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a r).mul (hR_sm s lam m n))).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a m).mul (hR_sm s r lam n))).sub
        (ContDiffOn.sum fun lam _ => (hB_sm lam a n).mul (hR_sm s r m lam))
    have hcov14_split :
        covDeriv14_4 g (lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g))) x β α σ ρ μ ν =
          covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
          covDeriv14_4 g (christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g)) x β α σ ρ μ ν := by
      have hev_a : ∀ a s r m n : Fin 4,
          (fun z => lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g)) z a s r m n) =ᶠ[nhds x]
          fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n +
            christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) z a s r m n := by
        intro a s r m n
        filter_upwards [hOpenU.mem_nhds hx] with z hz
        have hc := lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hz a s r m n
        have hdef : lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g := rfl
        rw [hdef] at hc
        linarith
      have hcov_d : DifferentiableAt ℝ (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z α σ ρ μ ν) x :=
        ((hcov_lieR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
      have hact_d : DifferentiableAt ℝ
          (fun z => christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) z α σ ρ μ ν) x :=
        ((hact_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
      unfold covDeriv14_4
      rw [pderiv4_congr_nhds (hev_a α σ ρ μ ν) β, pderiv4_add hcov_d hact_d β]
      have hpt : ∀ a s r m n : Fin 4,
          lieDeriv14_4 Z (covDeriv13_4 g (riemann4 g)) x a s r m n =
            covDeriv13_4 g (lieDerivRiemann4 Z g) x a s r m n +
            christoffelAct13_4 (lieDerivChristoffel4 Z g) (riemann4 g) x a s r m n := by
        intro a s r m n
        have hc := lieDeriv14_covDeriv13_comm hOpenU hgU hZ hR_sm hdetU hx a s r m n
        have hdef : lieDeriv13_4 Z (riemann4 g) = lieDerivRiemann4 Z g := rfl
        rw [hdef] at hc
        linarith
      simp_rw [hpt]
      simp only [Fin.sum_univ_four]; ring
    have hact_leib := covDeriv14_christoffelAct13_eq hOpenU (g := g) hB_sm hR_sm hx β α σ ρ μ ν
    linarith [h15_add, hc15, hcov14_split, hact_leib, hleib_quad β α]
  have hinv_lie : ∀ β α : Fin 4,
      lieDeriv20_4 Z (fun z b a => (g z)⁻¹ b a) x β α =
        - ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α :=
    fun β α => lieDeriv20_inv_metric4_eq hOpenU hgU hSymmU hdetU hx β α
  simp_rw [hinv_lie, hlie_Qtot] at hexpand
  dsimp only [Q_tot] at hexpand
  have hlin :
      (0 : ℝ) =
      -(∑ α : Fin 4, ∑ β : Fin 4,
          (∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α) *
            (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
             penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) +
       (∑ α : Fin 4, ∑ β : Fin 4,
          (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν) +
       (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
             (riemann4 g) x α σ ρ μ ν +
           christoffelAct13_4 (lieDerivChristoffel4 Z g)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
           penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν)) := by
    rw [hexpand]
    simp only [Fin.sum_univ_four]; ring
  linarith [hlin]

/-- Ionescu–Klainerman `(1, 1)` auxiliary deformation tensor
`B_IK^σ_b = (1/2) g^{στ} ((ℒ_Z g)_{bτ} + A_aux_{bτ})` (`arXiv:1108.3575`, Definition 2.3, second
index raised). -/
def ikDeformB4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ b : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ * (lieDerivMetric4 Z g x b τ + A_aux x b τ)

/-- Ionescu–Klainerman `(1, 2)` torsion-adjusted deformation curl tensor
`P_IK^σ_{bα} = g^{στ} (∇_b (ℒ_Z g)_{τα} - ∇_τ (ℒ_Z g)_{bα} - ∇_α A_aux_{bτ})`
(`arXiv:1108.3575`, Definition 2.3, middle index `τ` raised to `σ`). -/
def ikCurlP4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ b α : Fin 4) : ℝ :=
  ∑ τ : Fin 4, (g x)⁻¹ σ τ *
    (covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α -
     covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α -
     covDerivSym2_4 g A_aux x α b τ)

/-- Ionescu–Klainerman modified `(1, 3)` Weyl-curvature deformation tensor
`W_IK = ℒ_Z Riem + B_IK ⊙ Riem` (`arXiv:1108.3575`, Definition 2.3 & Lemma 2.8, `(1, 3)` form). -/
def ikModifiedCurvature4 (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  lieDerivRiemann4 Z g x σ ρ μ ν +
  ((∑ lam : Fin 4, ikDeformB4 g Z A_aux x σ lam * riemann4 g x lam ρ μ ν) -
   (∑ lam : Fin 4, ikDeformB4 g Z A_aux x lam ρ * riemann4 g x σ lam μ ν) -
   (∑ lam : Fin 4, ikDeformB4 g Z A_aux x lam μ * riemann4 g x σ ρ lam ν) -
   (∑ lam : Fin 4, ikDeformB4 g Z A_aux x lam ν * riemann4 g x σ ρ μ lam))

/-- **Ionescu–Klainerman Palatini Second-Derivative Cancellation Identity**
(`arXiv:1108.3575`, §2.1, Proof of Lemma 2.4 & Lemma 2.8):
For any smooth `(0, 2)` auxiliary 2-form/tensor `A_aux` on `U`,
`(ℒ_Z Γ)^σ_{α b} - (∇_α B_IK)^σ_b = (1/2) P_IK^σ_{b α}`, eliminating all second derivatives of
`(ℒ_Z g, A_aux)` from `□_g W_IK` into first covariant derivatives of `P_IK`. -/
theorem ionescu_klainerman_palatini_cancellation
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (σ α b : Fin 4) :
    lieDerivChristoffel4 Z g x σ α b -
      covDeriv11_4 g (ikDeformB4 g Z A_aux) x α σ b =
    (1 / 2 : ℝ) * ikCurlP4 g Z A_aux x σ b α := by
  have hZ_coord := smoothComponent4 hZ
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) q))
  have hgid (p q : Fin 4) := differentiableComponent4 hOpen hx (contDiffOn_matrix4_inv hg hdet p q)
  have hpid (p q : Fin 4) := differentiableComponent4 hOpen hx (hpi_sm p q)
  have hAd (p q : Fin 4) := differentiableComponent4 hOpen hx (hA p q)
  have hp_B :
      pderiv4 α (fun z => ikDeformB4 g Z A_aux z σ b) x =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (pderiv4 α (fun z => (g z)⁻¹ σ τ) x * (lieDerivMetric4 Z g x b τ + A_aux x b τ) +
           (g x)⁻¹ σ τ * (pderiv4 α (fun z => lieDerivMetric4 Z g z b τ) x +
             pderiv4 α (fun z => A_aux z b τ) x)) := by
    unfold ikDeformB4
    have hsum_d : DifferentiableAt ℝ
        (fun z => ∑ τ : Fin 4, (g z)⁻¹ σ τ * (lieDerivMetric4 Z g z b τ + A_aux z b τ)) x :=
      DifferentiableAt.fun_sum fun τ _ => (hgid σ τ).fun_mul ((hpid b τ).fun_add (hAd b τ))
    rw [pderiv4_const_mul (1 / 2 : ℝ) hsum_d α,
        pderiv4_sum univ (f := fun τ z => (g z)⁻¹ σ τ * (lieDerivMetric4 Z g z b τ + A_aux z b τ))
          (fun τ _ => (hgid σ τ).fun_mul ((hpid b τ).fun_add (hAd b τ))) α]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [pderiv4_mul (hgid σ τ) ((hpid b τ).fun_add (hAd b τ)) α,
        pderiv4_add (hpid b τ) (hAd b τ) α]
  have hcov_pi_sym : ∀ d p q : Fin 4,
      covDerivSym2_4 g (lieDerivMetric4 Z g) x d p q =
        covDerivSym2_4 g (lieDerivMetric4 Z g) x d q p := by
    intro d p q
    unfold covDerivSym2_4
    have hev : (fun z => lieDerivMetric4 Z g z p q) =ᶠ[nhds x]
        fun z => lieDerivMetric4 Z g z q p := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact lieDerivMetric4_symm hOpen hSymm hz p q
    rw [pderiv4_congr_nhds hev d]
    have hs1 : ∑ lam : Fin 4, christoffel4 g x lam d p * lieDerivMetric4 Z g x lam q =
        ∑ lam : Fin 4, christoffel4 g x lam d p * lieDerivMetric4 Z g x q lam := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric4_symm hOpen hSymm hx lam q]
    have hs2 : ∑ lam : Fin 4, christoffel4 g x lam d q * lieDerivMetric4 Z g x p lam =
        ∑ lam : Fin 4, christoffel4 g x lam d q * lieDerivMetric4 Z g x lam p := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric4_symm hOpen hSymm hx p lam]
    linarith
  rw [lieDerivChristoffel4_eq_palatini hOpen hg hZ hSymm hdet hx σ α b]
  have hcovB_eq :
      covDeriv11_4 g (ikDeformB4 g Z A_aux) x α σ b =
        (1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x α b τ +
           covDerivSym2_4 g A_aux x α b τ) := by
    unfold covDeriv11_4
    rw [hp_B]
    simp_rw [pderiv4_inv_metric4_eq hOpen hg hSymm hdet hx α σ _]
    unfold ikDeformB4 covDerivSym2_4
    generalize christoffel4 g = Γ
    simp only [Fin.sum_univ_four]
    ring
  rw [hcovB_eq]
  unfold ikCurlP4
  have hpal_sym :
      ∑ τ : Fin 4, (g x)⁻¹ σ τ *
        (covDerivSym2_4 g (lieDerivMetric4 Z g) x α b τ +
         covDerivSym2_4 g (lieDerivMetric4 Z g) x b α τ -
         covDerivSym2_4 g (lieDerivMetric4 Z g) x τ α b) =
      ∑ τ : Fin 4, (g x)⁻¹ σ τ *
        (covDerivSym2_4 g (lieDerivMetric4 Z g) x α b τ +
         covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α -
         covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α) := by
    refine Finset.sum_congr rfl fun τ _ => by
      rw [hcov_pi_sym b α τ, hcov_pi_sym τ α b]
  rw [hpal_sym]
  simp only [Fin.sum_univ_four]
  ring

/-! ### 12. Closed Derivative-Loss-Free Ionescu–Klainerman Wave–Transport System and All-Order Jet Propagation -/

/-- `(1, 1)` endomorphism action `(M ⊙ T)^σ_{ρμν}` on a `(1, 3)` tensor `T`. -/
def endomorphAct13_4
    (M : Vec4 → Fin 4 → Fin 4 → ℝ)
    (T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  (∑ lam : Fin 4, M x σ lam * T x lam ρ μ ν) -
  (∑ lam : Fin 4, M x lam ρ * T x σ lam μ ν) -
  (∑ lam : Fin 4, M x lam μ * T x σ ρ lam ν) -
  (∑ lam : Fin 4, M x lam ν * T x σ ρ μ lam)

/-- Second covariant derivative `(∇_β ∇_α M)^σ_b(x)` of a `(1, 1)` tensor field `M`. -/
def covDeriv2_11_4 (g : Sym2Field4) (M : Vec4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (β α σ b : Fin 4) : ℝ :=
  covDeriv12_4 g (fun z s a l => covDeriv11_4 g M z a s l) x β σ α b

/-- Radial covariant derivative `Ḃ_IK^σ_b = ∑_μ L₀^μ (∇_μ B_IK)^σ_b` of the Ionescu–Klainerman
auxiliary deformation tensor `B_IK` along `L₀` (`arXiv:1108.3575`, Proposition 2.9). -/
def ikDeformBdot4 (g : Sym2Field4) (Z L₀ : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ b : Fin 4) : ℝ :=
  ∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b

lemma ikModifiedCurvature4_eq_add_endomorphAct13
    (g : Sym2Field4) (Z : VecField4) (A_aux : Sym2Field4)
    (x : Vec4) (σ ρ μ ν : Fin 4) :
    ikModifiedCurvature4 g Z A_aux x σ ρ μ ν =
      lieDerivRiemann4 Z g x σ ρ μ ν +
      endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ ρ μ ν := rfl

/-- **Exact `(1, 1)` Ricci Curvature Commutator Identity**:
For any smooth symmetric nonsingular 4D metric `g` and smooth `(1, 1)` tensor field `M` on open `U`,
`(∇_μ ∇_α M)^σ_b - (∇_α ∇_μ M)^σ_b = ∑_λ R^σ_{λ μ α} M^λ_b - ∑_λ R^λ_{b μ α} M^σ_λ`. -/
theorem covDeriv2_11_ricci_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hM : ∀ s b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s b) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ α σ b : Fin 4) :
    covDeriv2_11_4 g M x μ α σ b - covDeriv2_11_4 g M x α μ σ b =
      (∑ lam : Fin 4, riemann4 g x σ lam μ α * M x lam b) -
      (∑ lam : Fin 4, riemann4 g x lam b μ α * M x σ lam) := by
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hMd (s c : Fin 4) := differentiableComponent4 hOpen hx (hM s c)
  have hpMd (d s c : Fin 4) := differentiablePartial4 hOpen hx (hM s c) d
  have hΓd (s a c : Fin 4) := differentiableComponent4 hOpen hx (hΓ_sm s a c)
  have hp_cov11 : ∀ c d s l : Fin 4,
      pderiv4 c (fun z => covDeriv11_4 g M z d s l) x =
        pderiv4 c (pderiv4 d (fun z => M z s l)) x +
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z s d lam) x * M x lam l +
          christoffel4 g x s d lam * pderiv4 c (fun z => M z lam l) x)) -
        (∑ lam : Fin 4, (pderiv4 c (fun z => christoffel4 g z lam d l) x * M x s lam +
          christoffel4 g x lam d l * pderiv4 c (fun z => M z s lam) x)) := by
    intro c d s l
    unfold covDeriv11_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z s d lam * M z lam l) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd s d lam).fun_mul (hMd lam l)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam d l * M z s lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d l).fun_mul (hMd s lam)
    rw [pderiv4_sub ((hpMd d s l).fun_add hs1) hs2 c,
        pderiv4_add (hpMd d s l) hs1 c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z s d lam * M z lam l)
          (fun lam _ => (hΓd s d lam).fun_mul (hMd lam l)) c,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam d l * M z s lam)
          (fun lam _ => (hΓd lam d l).fun_mul (hMd s lam)) c]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd s d lam) (hMd lam l) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam d l) (hMd s lam) c
  have hM_comm : pderiv4 μ (pderiv4 α (fun z => M z σ b)) x =
      pderiv4 α (pderiv4 μ (fun z => M z σ b)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hM σ b) hx μ α
  have hΓ_sym : ∀ lam : Fin 4, christoffel4 g x lam μ α = christoffel4 g x lam α μ :=
    fun lam => christoffel4_symm hOpen hSymm hx lam μ α
  unfold covDeriv2_11_4 covDeriv12_4
  rw [hp_cov11 μ α σ b, hp_cov11 α μ σ b, hM_comm]
  simp_rw [hΓ_sym]
  unfold covDeriv11_4 riemann4 Coordinate.riemann
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **First Covariant Leibniz Rule for `endomorphAct13_4`**:
`∇_α (M ⊙ T) = (∇_α M) ⊙ T + M ⊙ (∇_α T)`. -/
theorem covDeriv13_endomorphAct13_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    {x : Vec4} (hx : x ∈ U) (α σ ρ μ ν : Fin 4) :
    covDeriv13_4 g (endomorphAct13_4 M T) x α σ ρ μ ν =
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z α s l) T x σ ρ μ ν +
      endomorphAct13_4 M (fun z s r m n => covDeriv13_4 g T z α s r m n) x σ ρ μ ν := by
  have hMd (s l : Fin 4) := differentiableComponent4 hOpen hx (hM s l)
  have hTd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hT s r m n)
  have hp_act :
      pderiv4 α (fun z => endomorphAct13_4 M T z σ ρ μ ν) x =
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z σ lam) x * T x lam ρ μ ν +
          M x σ lam * pderiv4 α (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z lam ρ) x * T x σ lam μ ν +
          M x lam ρ * pderiv4 α (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z lam μ) x * T x σ ρ lam ν +
          M x lam μ * pderiv4 α (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 α (fun z => M z lam ν) x * T x σ ρ μ lam +
          M x lam ν * pderiv4 α (fun z => T z σ ρ μ lam) x)) := by
    unfold endomorphAct13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z σ lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd σ lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam μ).fun_mul (hTd σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv4_sub ((hs1.fun_sub hs2).fun_sub hs3) hs4 α,
        pderiv4_sub (hs1.fun_sub hs2) hs3 α,
        pderiv4_sub hs1 hs2 α,
        pderiv4_sum univ (f := fun lam z => M z σ lam * T z lam ρ μ ν)
          (fun lam _ => (hMd σ lam).fun_mul (hTd lam ρ μ ν)) α,
        pderiv4_sum univ (f := fun lam z => M z lam ρ * T z σ lam μ ν)
          (fun lam _ => (hMd lam ρ).fun_mul (hTd σ lam μ ν)) α,
        pderiv4_sum univ (f := fun lam z => M z lam μ * T z σ ρ lam ν)
          (fun lam _ => (hMd lam μ).fun_mul (hTd σ ρ lam ν)) α,
        pderiv4_sum univ (f := fun lam z => M z lam ν * T z σ ρ μ lam)
          (fun lam _ => (hMd lam ν).fun_mul (hTd σ ρ μ lam)) α]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd σ lam) (hTd lam ρ μ ν) α
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd lam ρ) (hTd σ lam μ ν) α
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd lam μ) (hTd σ ρ lam ν) α
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd lam ν) (hTd σ ρ μ lam) α
  unfold covDeriv13_4
  rw [hp_act]
  unfold endomorphAct13_4 covDeriv11_4
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

private lemma covDeriv14_endomorphAct13_right_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {S : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hS : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g (fun z a s r m n =>
        endomorphAct13_4 M (fun w s' r' m' n' => S w a s' r' m' n') z s r m n) x β α σ ρ μ ν =
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z β s l)
        (fun w s' r' m' n' => S w α s' r' m' n') x σ ρ μ ν +
      endomorphAct13_4 M (fun w s' r' m' n' => covDeriv14_4 g S w β α s' r' m' n') x σ ρ μ ν := by
  have hMd (s l : Fin 4) := differentiableComponent4 hOpen hx (hM s l)
  have hSd (a s r m n : Fin 4) := differentiableComponent4 hOpen hx (hS a s r m n)
  have hp_act :
      pderiv4 β (fun z => endomorphAct13_4 M (fun w s' r' m' n' => S w α s' r' m' n') z σ ρ μ ν) x =
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z σ lam) x * S x α lam ρ μ ν +
          M x σ lam * pderiv4 β (fun z => S z α lam ρ μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z lam ρ) x * S x α σ lam μ ν +
          M x lam ρ * pderiv4 β (fun z => S z α σ lam μ ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z lam μ) x * S x α σ ρ lam ν +
          M x lam μ * pderiv4 β (fun z => S z α σ ρ lam ν) x)) -
        (∑ lam : Fin 4, (pderiv4 β (fun z => M z lam ν) x * S x α σ ρ μ lam +
          M x lam ν * pderiv4 β (fun z => S z α σ ρ μ lam) x)) := by
    unfold endomorphAct13_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z σ lam * S z α lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd σ lam).fun_mul (hSd α lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ρ * S z α σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ρ).fun_mul (hSd α σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam μ * S z α σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam μ).fun_mul (hSd α σ ρ lam ν)
    have hs4 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, M z lam ν * S z α σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ν).fun_mul (hSd α σ ρ μ lam)
    rw [pderiv4_sub ((hs1.fun_sub hs2).fun_sub hs3) hs4 β,
        pderiv4_sub (hs1.fun_sub hs2) hs3 β,
        pderiv4_sub hs1 hs2 β,
        pderiv4_sum univ (f := fun lam z => M z σ lam * S z α lam ρ μ ν)
          (fun lam _ => (hMd σ lam).fun_mul (hSd α lam ρ μ ν)) β,
        pderiv4_sum univ (f := fun lam z => M z lam ρ * S z α σ lam μ ν)
          (fun lam _ => (hMd lam ρ).fun_mul (hSd α σ lam μ ν)) β,
        pderiv4_sum univ (f := fun lam z => M z lam μ * S z α σ ρ lam ν)
          (fun lam _ => (hMd lam μ).fun_mul (hSd α σ ρ lam ν)) β,
        pderiv4_sum univ (f := fun lam z => M z lam ν * S z α σ ρ μ lam)
          (fun lam _ => (hMd lam ν).fun_mul (hSd α σ ρ μ lam)) β]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd σ lam) (hSd α lam ρ μ ν) β
        · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd lam ρ) (hSd α σ lam μ ν) β
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd lam μ) (hSd α σ ρ lam ν) β
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hMd lam ν) (hSd α σ ρ μ lam) β
  unfold covDeriv14_4
  rw [hp_act]
  unfold endomorphAct13_4 covDeriv11_4
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **Second Covariant Leibniz Rule for `endomorphAct13_4`**:
`∇_β ∇_α (M ⊙ T) = (∇_β ∇_α M) ⊙ T + (∇_α M) ⊙ (∇_β T) + (∇_β M) ⊙ (∇_α T) + M ⊙ (∇_β ∇_α T)`. -/
theorem covDeriv14_covDeriv13_endomorphAct13_eq
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    {T : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hT : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β α σ ρ μ ν : Fin 4) :
    covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 M T)) x β α σ ρ μ ν =
      endomorphAct13_4 (fun z s l => covDeriv2_11_4 g M z β α s l) T x σ ρ μ ν +
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z α s l)
        (fun z s r m n => covDeriv13_4 g T z β s r m n) x σ ρ μ ν +
      endomorphAct13_4 (fun z s l => covDeriv11_4 g M z β s l)
        (fun z s r m n => covDeriv13_4 g T z α s r m n) x σ ρ μ ν +
      endomorphAct13_4 M
        (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g T) z β α s r m n) x σ ρ μ ν := by
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hcovM_sm : ∀ s a l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g M z a s l) U := by
    intro s a l; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hM s l) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hM lam l))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a l).mul (hM s lam))
  have hcovT_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g T z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpen (hT s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hT lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hT s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hT s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hT s r m lam))
  let S₁ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    christoffelAct13_4 (fun z s a l => covDeriv11_4 g M z a s l) T
  let S₂ : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun z a s r m n => endomorphAct13_4 M (fun w s' r' m' n' => covDeriv13_4 g T w a s' r' m' n') z s r m n
  have hS₁_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₁ z a s r m n) U := by
    intro a s r m n; dsimp only [S₁]; unfold christoffelAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hcovM_sm s a lam).mul (hT lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a r).mul (hT s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a m).mul (hT s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a n).mul (hT s r m lam))
  have hS₂_sm : ∀ a s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₂ z a s r m n) U := by
    intro a s r m n; dsimp only [S₂]; unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hM s lam).mul (hcovT_sm a lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hM lam r).mul (hcovT_sm a s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hM lam m).mul (hcovT_sm a s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hM lam n).mul (hcovT_sm a s r m lam))
  have hev : (fun z => covDeriv13_4 g (endomorphAct13_4 M T) z α σ ρ μ ν) =ᶠ[nhds x]
      fun z => S₁ z α σ ρ μ ν + S₂ z α σ ρ μ ν := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact covDeriv13_endomorphAct13_eq hOpen hM hT hz α σ ρ μ ν
  have hpt : ∀ a s r m n : Fin 4,
      covDeriv13_4 g (endomorphAct13_4 M T) x a s r m n = S₁ x a s r m n + S₂ x a s r m n :=
    fun a s r m n => covDeriv13_endomorphAct13_eq hOpen hM hT hx a s r m n
  have hS₁_d : DifferentiableAt ℝ (fun z => S₁ z α σ ρ μ ν) x :=
    ((hS₁_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hS₂_d : DifferentiableAt ℝ (fun z => S₂ z α σ ρ μ ν) x :=
    ((hS₂_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hsplit :
      covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 M T)) x β α σ ρ μ ν =
        covDeriv14_4 g S₁ x β α σ ρ μ ν + covDeriv14_4 g S₂ x β α σ ρ μ ν := by
    unfold covDeriv14_4
    rw [pderiv4_congr_nhds hev β, pderiv4_add hS₁_d hS₂_d β]
    simp_rw [hpt]
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit]
  have h1 := covDeriv14_christoffelAct13_eq hOpen (g := g) hcovM_sm hT hx β α σ ρ μ ν
  have h2 := covDeriv14_endomorphAct13_right_eq hOpen (g := g) hM hcovT_sm hx β α σ ρ μ ν
  dsimp only [S₁, S₂]
  rw [h1, h2]
  unfold christoffelAct13_4 endomorphAct13_4 covDeriv2_11_4
  ring

/-- **Metric Lie Derivative Reconstruction from `ikDeformB4`**:
Whenever `A_aux` is antisymmetric at `x` (`∀ p q, A_aux x p q + A_aux x q p = 0`), the metric Lie
derivative `π_{pq} = (ℒ_Z g)_{pq}` is recovered purely algebraically from `B_IK = ikDeformB4`:
`π_{pq} = ∑_σ g_{pσ} B_IK^σ_q + ∑_σ g_{qσ} B_IK^σ_p`, and its raised contraction satisfies
`∑_{p, q} g^{βp} π_{pq} g^{qα} = ∑_q B_IK^β_q g^{qα} + ∑_p g^{βp} B_IK^α_p`. -/
theorem lieDerivMetric4_eq_symm_ikDeformB4
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U)
    (hA_skew : ∀ p q : Fin 4, A_aux x p q + A_aux x q p = 0) :
    (∀ p q : Fin 4,
      lieDerivMetric4 Z g x p q =
        (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) +
        (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p)) ∧
    (∀ β α : Fin 4,
      ∑ p : Fin 4, ∑ q : Fin 4, (g x)⁻¹ β p * lieDerivMetric4 Z g x p q * (g x)⁻¹ q α =
        (∑ q : Fin 4, ikDeformB4 g Z A_aux x β q * (g x)⁻¹ q α) +
        (∑ p : Fin 4, (g x)⁻¹ β p * ikDeformB4 g Z A_aux x α p)) := by
  have hgs : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hlow : ∀ p q : Fin 4,
      ∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q =
        (1 / 2 : ℝ) * (lieDerivMetric4 Z g x q p + A_aux x q p) := by
    intro p q
    unfold ikDeformB4
    calc ∑ σ : Fin 4, g x p σ * ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
            (lieDerivMetric4 Z g x q τ + A_aux x q τ))
        = (1 / 2 : ℝ) * ∑ τ : Fin 4, ((g x * (g x)⁻¹) p τ) *
            (lieDerivMetric4 Z g x q τ + A_aux x q τ) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = (1 / 2 : ℝ) * (lieDerivMetric4 Z g x q p + A_aux x q p) := by
            rw [hinv_r]; simp [Matrix.one_apply]
  have h1 : ∀ p q : Fin 4,
      lieDerivMetric4 Z g x p q =
        (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) +
        (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) := by
    intro p q
    rw [hlow p q, hlow q p, lieDerivMetric4_symm hOpen hSymm hx q p]
    linarith [hA_skew p q]
  refine ⟨h1, ?_⟩
  intro β α
  simp_rw [h1]
  have hraise1 :
      ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α =
        ∑ q : Fin 4, ikDeformB4 g Z A_aux x β q * (g x)⁻¹ q α := by
    calc ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ β p * (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α
        = ∑ q : Fin 4, (∑ σ : Fin 4, ((g x)⁻¹ * g x) β σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ∑ q : Fin 4, ikDeformB4 g Z A_aux x β q * (g x)⁻¹ q α := by
            rw [hinv_l]; simp [Matrix.one_apply]
  have hraise2 :
      ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ q α =
        ∑ p : Fin 4, (g x)⁻¹ β p * ikDeformB4 g Z A_aux x α p := by
    have hinv_symm : ((g x)⁻¹).IsSymm := by
      change ((g x)⁻¹)ᵀ = (g x)⁻¹
      rw [Matrix.transpose_nonsing_inv, (hSymm x hx).eq]
    have hgis : ∀ a b : Fin 4, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinv_symm b) a
    calc ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ q α
        = ∑ p : Fin 4, ∑ q : Fin 4,
            (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ α q := by
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by rw [hgis q α]
      _ = ∑ p : Fin 4, (g x)⁻¹ β p * (∑ σ : Fin 4, ((g x)⁻¹ * g x) α σ * ikDeformB4 g Z A_aux x σ p) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_four]; ring
      _ = ∑ p : Fin 4, (g x)⁻¹ β p * ikDeformB4 g Z A_aux x α p := by
            rw [hinv_l]; simp [Matrix.one_apply]
  have hsplit :
      ∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * ((∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) +
            (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p)) * (g x)⁻¹ q α =
        (∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x p σ * ikDeformB4 g Z A_aux x σ q) * (g x)⁻¹ q α) +
        (∑ p : Fin 4, ∑ q : Fin 4,
          (g x)⁻¹ β p * (∑ σ : Fin 4, g x q σ * ikDeformB4 g Z A_aux x σ p) * (g x)⁻¹ q α) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hsplit, hraise1, hraise2]

/-- **Covariant Derivative of the Ionescu–Klainerman Palatini Cancellation**:
`(∇_β (ℒ_Z Γ))^σ_{α b} - (∇_β ∇_α B_IK)^σ_b = (1 / 2) (∇_β P_IK)^σ_{b α}`. -/
theorem covDeriv12_palatini_cancellation
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (β σ α b : Fin 4) :
    covDeriv12_4 g (lieDerivChristoffel4 Z g) x β σ α b -
      covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x β α σ b =
    (1 / 2 : ℝ) * covDeriv12_4 g (ikCurlP4 g Z A_aux) x β σ b α := by
  have hZ_coord := smoothComponent4 hZ
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hginv_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix4_inv hg hdet s c
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hcovB_sm : ∀ a s c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z a s c) U := by
    intro a s c; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hB_sm s c) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam c))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a c).mul (hB_sm s lam))
  have hlieΓ_sm : ∀ s a c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel4 Z g z s a c) U := by
    intro s a c; unfold lieDerivChristoffel4
    exact ((((ContDiffOn.sum fun d _ => (hZ_coord d).mul
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s a c) d)).sub
      (ContDiffOn.sum fun d _ => (hΓ_sm d a c).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) d))).add
      (ContDiffOn.sum fun d _ => (hΓ_sm s d c).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord d) a))).add
      (ContDiffOn.sum fun d _ => (hΓ_sm s a d).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord d) c))).add
      (contDiffOn_pderiv4_of_isOpen hOpen (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) c) a)
  have hlieΓ_d : DifferentiableAt ℝ (fun z => lieDerivChristoffel4 Z g z σ α b) x :=
    ((hlieΓ_sm σ α b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovB_d : DifferentiableAt ℝ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x :=
    ((hcovB_sm α σ b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hP_d : DifferentiableAt ℝ (fun z => ikCurlP4 g Z A_aux z σ b α) x := by
    have hev : (fun z => ikCurlP4 g Z A_aux z σ b α) =ᶠ[nhds x]
        fun z => 2 * (lieDerivChristoffel4 Z g z σ α b -
          covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      linarith [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hz σ α b]
    exact ((differentiableAt_const (2 : ℝ)).fun_mul (hlieΓ_d.fun_sub hcovB_d)).congr_of_eventuallyEq
      hev
  have hev_pal : (fun z => lieDerivChristoffel4 Z g z σ α b -
      covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) =ᶠ[nhds x]
      fun z => (1 / 2 : ℝ) * ikCurlP4 g Z A_aux z σ b α := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hz σ α b
  have hp_diff :
      pderiv4 β (fun z => lieDerivChristoffel4 Z g z σ α b) x -
        pderiv4 β (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x =
      (1 / 2 : ℝ) * pderiv4 β (fun z => ikCurlP4 g Z A_aux z σ b α) x := by
    rw [← pderiv4_sub hlieΓ_d hcovB_d β, pderiv4_congr_nhds hev_pal β,
        pderiv4_const_mul (1 / 2 : ℝ) hP_d β]
  have hpt : ∀ s a c : Fin 4,
      lieDerivChristoffel4 Z g x s a c =
        covDeriv11_4 g (ikDeformB4 g Z A_aux) x a s c +
        (1 / 2 : ℝ) * ikCurlP4 g Z A_aux x s c a := fun s a c => by
    linarith [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx s a c]
  unfold covDeriv2_11_4 covDeriv12_4
  have hsub_p :
      pderiv4 β (fun z => lieDerivChristoffel4 Z g z σ α b) x =
        pderiv4 β (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x +
        (1 / 2 : ℝ) * pderiv4 β (fun z => ikCurlP4 g Z A_aux z σ b α) x := by
    linarith [hp_diff]
  rw [hsub_p]
  simp_rw [hpt]
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **Exact Closed Derivative-Loss-Free Ionescu–Klainerman Modified Curvature Wave Equation**
(`arXiv:1108.3575`, §2.1, Lemma 2.8 & Proposition 2.9):
In any smooth 4D pure-vacuum spacetime (`SatisfiesEinsteinVacuum4 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z` and smooth antisymmetric `(0, 2)` tensor `A_aux` on an open set `U ⊆ Ω`,
`(□_g W_IK)^σ_{ρμν}` equals an explicit closed-form linear combination of
`(B_IK, ∇B_IK, P_IK, ∇P_IK, W_IK)` with background curvature coefficients `(g⁻¹, Riem, ∇Riem, ∇²Riem)`
and **zero** second derivatives of `(ℒ_Z g, A_aux)`. -/
theorem ionescu_klainerman_modified_curvature_wave_equation
    {g : Sym2Field4} {Z : VecField4} {A_aux : Sym2Field4} {Ω U : Set Vec4}
    (hVac : SatisfiesEinsteinVacuum4 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 4, A_aux z p q + A_aux z q p = 0)
    {x : Vec4} (hx : x ∈ U) (σ ρ μ ν : Fin 4) :
    let B_IK := ikDeformB4 g Z A_aux
    let P_IK := ikCurlP4 g Z A_aux
    let W_IK := ikModifiedCurvature4 g Z A_aux
    let Γ_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s a c => covDeriv11_4 g B_IK z a s c + (1 / 2 : ℝ) * P_IK z s c a
    let dR_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s r m n => W_IK z s r m n - endomorphAct13_4 B_IK (riemann4 g) z s r m n
    ∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν =
      (∑ α : Fin 4, ∑ β : Fin 4,
        ((∑ q : Fin 4, B_IK x β q * (g x)⁻¹ q α) +
         (∑ p : Fin 4, (g x)⁻¹ β p * B_IK x α p)) *
          (covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) (riemann4 g) x β α σ ρ μ ν)) +
      (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
        (endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
           (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
         endomorphAct13_4 B_IK
           (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
         christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
         endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
           (riemann4 g) x σ ρ μ ν -
         endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
           (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
         penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
         penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)) := by
  intro B_IK P_IK W_IK Γ_eff dR_eff
  have hgU : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hZ_coord := smoothComponent4 hZ
  have hginv_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix4_inv hgU hdetU s c
  have hΓ_sm := contDiffOn_christoffel4 hOpenU hgU hdetU
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hgU p q) s)).add
      (ContDiffOn.sum fun s _ => (hgU s q).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hgU p s).mul (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s c) U := by
    intro s c; dsimp only [B_IK]; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hlieR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
    intro s r m n; unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpenU (hR_sm s r m n) c)).sub
      (ContDiffOn.sum fun c _ => (hR_sm c r m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord s) c))).add
      (ContDiffOn.sum fun c _ => (hR_sm s c m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) r))).add
      (ContDiffOn.sum fun c _ => (hR_sm s r c n).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) m))).add
      (ContDiffOn.sum fun c _ => (hR_sm s r m c).mul
        (contDiffOn_pderiv4_of_isOpen hOpenU (hZ_coord c) n))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_4 B_IK (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hB_sm s lam).mul (hR_sm lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam n).mul (hR_sm s r m lam))
  have hcov_lieR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hlieR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hlieR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hlieR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hlieR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hlieR_sm s r m lam))
  have hcov_BR_sm : ∀ a s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_4
    exact ((((contDiffOn_pderiv4_of_isOpen hOpenU (hBR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hBR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hBR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hBR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hBR_sm s r m lam))
  -- Split ∇_β ∇_α W_IK = ∇_β ∇_α (ℒ_Z Riem) + ∇_β ∇_α (B_IK ⊙ Riem)
  have hW_cov13 : ∀ z ∈ U, ∀ a s r m n : Fin 4,
      covDeriv13_4 g W_IK z a s r m n =
        covDeriv13_4 g (lieDerivRiemann4 Z g) z a s r m n +
        covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z a s r m n := by
    intro z hz a s r m n
    have hd1 : DifferentiableAt ℝ (fun w => lieDerivRiemann4 Z g w s r m n) z :=
      ((hlieR_sm s r m n).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun w => endomorphAct13_4 B_IK (riemann4 g) w s r m n) z :=
      ((hBR_sm s r m n).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hw_def : W_IK = fun w s' r' m' n' =>
        lieDerivRiemann4 Z g w s' r' m' n' + endomorphAct13_4 B_IK (riemann4 g) w s' r' m' n' := rfl
    rw [hw_def]
    unfold covDeriv13_4
    rw [pderiv4_add hd1 hd2 a]
    simp only [Fin.sum_univ_four]; ring
  have hW_cov14 : ∀ β α : Fin 4,
      covDeriv14_4 g (covDeriv13_4 g W_IK) x β α σ ρ μ ν =
        covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
        covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g))) x β α σ ρ μ ν := by
    intro β α
    have hev : (fun z => covDeriv13_4 g W_IK z α σ ρ μ ν) =ᶠ[nhds x]
        fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z α σ ρ μ ν +
          covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z α σ ρ μ ν := by
      filter_upwards [hOpenU.mem_nhds hx] with z hz
      exact hW_cov13 z hz α σ ρ μ ν
    have hd1 : DifferentiableAt ℝ (fun z => covDeriv13_4 g (lieDerivRiemann4 Z g) z α σ ρ μ ν) x :=
      ((hcov_lieR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ
        (fun z => covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) z α σ ρ μ ν) x :=
      ((hcov_BR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    unfold covDeriv14_4
    rw [pderiv4_congr_nhds hev β, pderiv4_add hd1 hd2 β]
    simp_rw [hW_cov13 x hx]
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hW_cov14]
  have hbox_split :
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * (covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν +
          covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g))) x β α σ ρ μ ν)) =
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (lieDerivRiemann4 Z g)) x β α σ ρ μ ν) +
      (∑ α : Fin 4, ∑ β : Fin 4,
        (g x)⁻¹ β α * covDeriv14_4 g (covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g))) x β α σ ρ μ ν) := by
    simp only [Fin.sum_univ_four]; ring
  rw [hbox_split,
      linearized_penrose_wave_equation_lieDerivRiemann4 hVac hOpenU hU_Ω hZ hx σ ρ μ ν]
  simp_rw [covDeriv14_covDeriv13_endomorphAct13_eq hOpenU hgU hB_sm hR_sm hdetU hx _ _ σ ρ μ ν]
  have hpi_B := (lieDerivMetric4_eq_symm_ikDeformB4 (Z := Z) hOpenU hSymmU hdetU hx (hA_skew x hx)).2
  simp_rw [hpi_B]
  have hpal_pt : ∀ s a c : Fin 4,
      lieDerivChristoffel4 Z g x s a c = Γ_eff x s a c := fun s a c => by
    dsimp only [Γ_eff, B_IK, P_IK]
    linarith [ionescu_klainerman_palatini_cancellation hOpenU hgU hZ hA hSymmU hdetU hx s a c]
  have hpal_cov : ∀ β s a c : Fin 4,
      covDeriv12_4 g (lieDerivChristoffel4 Z g) x β s a c -
        covDeriv2_11_4 g B_IK x β a s c =
      (1 / 2 : ℝ) * covDeriv12_4 g P_IK x β s c a :=
    fun β s a c => covDeriv12_palatini_cancellation hOpenU hgU hZ hA hSymmU hdetU hx β s a c
  have hdR_pt : ∀ s r m n : Fin 4,
      lieDerivRiemann4 Z g x s r m n = dR_eff x s r m n := fun s r m n => by
    dsimp only [dR_eff, W_IK, B_IK]
    rw [ikModifiedCurvature4_eq_add_endomorphAct13]
    ring
  have hact14_eq : ∀ β α : Fin 4,
      christoffelAct14_4 (lieDerivChristoffel4 Z g) (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν =
        christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν := by
    intro β α
    unfold christoffelAct14_4
    simp_rw [hpal_pt]
  have hquad1_eq : ∀ β α : Fin 4,
      penroseQuadForm4 (lieDerivRiemann4 Z g) (riemann4 g) x β α σ ρ μ ν =
        penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν := by
    intro β α; unfold penroseQuadForm4; simp_rw [hdR_pt]
  have hquad2_eq : ∀ β α : Fin 4,
      penroseQuadForm4 (riemann4 g) (lieDerivRiemann4 Z g) x β α σ ρ μ ν =
        penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν := by
    intro β α; unfold penroseQuadForm4; simp_rw [hdR_pt]
  have hcancel_2nd : ∀ β α : Fin 4,
      endomorphAct13_4 (fun z s l => covDeriv2_11_4 g B_IK z β α s l) (riemann4 g) x σ ρ μ ν -
        christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
          (riemann4 g) x α σ ρ μ ν =
      - endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
          (riemann4 g) x σ ρ μ ν := by
    intro β α
    have hsub_s : ∀ s l : Fin 4,
        covDeriv2_11_4 g B_IK x β α s l - covDeriv12_4 g (lieDerivChristoffel4 Z g) x β s α l =
          - ((1 / 2 : ℝ) * covDeriv12_4 g P_IK x β s l α) :=
      fun s l => by linarith [hpal_cov β s α l]
    unfold endomorphAct13_4 christoffelAct13_4
    have hrew : ∀ (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
        ((∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α σ lam * T lam ρ μ ν) -
         (∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α lam ρ * T σ lam μ ν) -
         (∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α lam μ * T σ ρ lam ν) -
         (∑ lam : Fin 4, covDeriv2_11_4 g B_IK x β α lam ν * T σ ρ μ lam)) -
        ((∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β σ α lam * T lam ρ μ ν) -
         (∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ρ * T σ lam μ ν) -
         (∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α μ * T σ ρ lam ν) -
         (∑ lam : Fin 4, covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ν * T σ ρ μ lam)) =
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α σ lam -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β σ α lam) * T lam ρ μ ν) -
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α lam ρ -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ρ) * T σ lam μ ν) -
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α lam μ -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α μ) * T σ ρ lam ν) -
        (∑ lam : Fin 4, (covDeriv2_11_4 g B_IK x β α lam ν -
            covDeriv12_4 g (lieDerivChristoffel4 Z g) x β lam α ν) * T σ ρ μ lam) := by
      intro T; simp only [Fin.sum_univ_four]; ring
    rw [hrew (riemann4 g x)]
    simp_rw [hsub_s]
    generalize riemann4 g x = R_x
    simp only [Fin.sum_univ_four]; ring
  have hcancel_1st : ∀ β α : Fin 4,
      endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z α s l)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
        christoffelAct13_4 (lieDerivChristoffel4 Z g)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν =
      - endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
          (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν := by
    intro β α
    unfold endomorphAct13_4 christoffelAct13_4
    simp_rw [hpal_pt]
    dsimp only [Γ_eff]
    generalize covDeriv13_4 g (riemann4 g) x β = dR_x
    simp only [Fin.sum_univ_four]; ring
  simp_rw [hact14_eq, hquad1_eq, hquad2_eq]
  have hcomb_inner : ∀ β α : Fin 4,
      (endomorphAct13_4 (fun z s l => covDeriv2_11_4 g B_IK z β α s l) (riemann4 g) x σ ρ μ ν +
       endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z α s l)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν +
       endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
       endomorphAct13_4 B_IK
         (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν) -
      (christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
       christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
         (riemann4 g) x α σ ρ μ ν +
       christoffelAct13_4 (lieDerivChristoffel4 Z g)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
       penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν +
       penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν) =
      endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
       endomorphAct13_4 B_IK
         (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
       christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
       endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
         (riemann4 g) x σ ρ μ ν -
       endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
         (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
       penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
       penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν :=
    fun β α => by linarith [hcancel_2nd β α, hcancel_1st β α]
  have hfinal_sum :
      -(∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν +
           christoffelAct13_4 (fun z s a l => covDeriv12_4 g (lieDerivChristoffel4 Z g) z β s a l)
             (riemann4 g) x α σ ρ μ ν +
           christoffelAct13_4 (lieDerivChristoffel4 Z g)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x α σ ρ μ ν +
           penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν +
           penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν)) +
       (∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (endomorphAct13_4 (fun z s l => covDeriv2_11_4 g B_IK z β α s l) (riemann4 g) x σ ρ μ ν +
           endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z α s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν +
           endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_4 B_IK
             (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν)) =
       ∑ α : Fin 4, ∑ β : Fin 4, (g x)⁻¹ β α *
          (endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z β s l)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_4 B_IK
             (fun z s r m n => covDeriv14_4 g (covDeriv13_4 g (riemann4 g)) z β α s r m n) x σ ρ μ ν -
           christoffelAct14_4 Γ_eff (covDeriv13_4 g (riemann4 g)) x β α σ ρ μ ν -
           endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * covDeriv12_4 g P_IK z β s l α)
             (riemann4 g) x σ ρ μ ν -
           endomorphAct13_4 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
             (fun z s r m n => covDeriv13_4 g (riemann4 g) z β s r m n) x σ ρ μ ν -
           penroseQuadForm4 dR_eff (riemann4 g) x β α σ ρ μ ν -
           penroseQuadForm4 (riemann4 g) dR_eff x β α σ ρ μ ν) := by
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_sub, hcomb_inner β α]
  linarith [hfinal_sum]

/-- **Exact Closed Ionescu–Klainerman Geodesic Transport System**
(`arXiv:1108.3575`, §2.1, Lemmas 2.6–2.7, eqs. (2.10), (2.12)–(2.13), and Proposition 2.9):
On an open set `U` where `L₀` is geodesic (`∇_{L₀} L₀ = 0`), `L₀^μ (ℒ_Z g)_{μν} = 0`, and `A_aux`
solves the auxiliary transport ODE `(∇_{L₀} A_aux)_{ντ} = (∇_τ L₀)^μ π_{νμ} - (∇_ν L₀)^μ π_{τμ}`,
the tensors `B_IK`, `Ḃ_IK = ∇_{L₀} B_IK`, `P_IK`, and `W_IK` satisfy:
1. `∑_α L₀^α P_IK^σ_{b α} = 0`,
2. `Ḃ_IK^σ_b = b^σ_b = L₀^ρ (ℒ_Z Γ)^σ_{b ρ}`,
3. `∇_{L₀} Ḃ_IK^σ_ν + 2 (∇_ν L₀)^μ Ḃ_IK^σ_μ = L₀^μ L₀^ρ (W_IK - B_IK ⊙ Riem)^σ_{ρμν}`, and
4. `(1/2) ∇_{L₀} P_IK^σ_{b α} + (1/2) (∇_α L₀)^μ P_IK^σ_{b μ} = L₀^μ W_IK^σ_{b μ α} + L₀^μ (B_IK^λ_μ R^σ_{b λ α} + B_IK^λ_α R^σ_{b μ λ})`. -/
theorem ionescu_klainerman_transport_equations
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ)) :
    (∀ x ∈ U, ∀ σ b : Fin 4, ∑ α : Fin 4, L₀ x α * ikCurlP4 g Z A_aux x σ b α = 0) ∧
    (∀ x ∈ U, ∀ σ b : Fin 4,
      ikDeformBdot4 g Z L₀ A_aux x σ b = transverseChristoffelDef4 Z L₀ g x σ b) ∧
    (∀ x ∈ U, ∀ σ ν : Fin 4,
      (∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x μ σ ν) +
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * ikDeformBdot4 g Z L₀ A_aux x σ μ) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        (ikModifiedCurvature4 g Z A_aux x σ ρ μ ν -
         endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ ρ μ ν)) ∧
    (∀ x ∈ U, ∀ σ b α : Fin 4,
      (1 / 2 : ℝ) * (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (ikCurlP4 g Z A_aux) x μ σ b α) +
      (1 / 2 : ℝ) * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * ikCurlP4 g Z A_aux x σ b μ) =
      (∑ μ : Fin 4, L₀ x μ * ikModifiedCurvature4 g Z A_aux x σ b μ α) +
      (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ x μ *
        (ikDeformB4 g Z A_aux x lam μ * riemann4 g x σ b lam α +
         ikDeformB4 g Z A_aux x lam α * riemann4 g x σ b μ lam))) := by
  have hZ_coord := smoothComponent4 hZ
  have hL₀_coord := smoothComponent4 hL₀
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB4 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (contDiffOn_matrix4_inv hg hdet s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hcovB_sm : ∀ a s c : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z a s c) U := by
    intro a s c; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hB_sm s c) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam c))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a c).mul (hB_sm s lam))
  -- Differentiate L₀^α π_{τα} = 0 covariantly in direction c
  have hgauge_cov : ∀ x ∈ U, ∀ c τ : Fin 4,
      ∑ α : Fin 4, L₀ x α * covDerivSym2_4 g (lieDerivMetric4 Z g) x c τ α =
        - ∑ α : Fin 4, covDerivVec10_4 g L₀ x c α * lieDerivMetric4 Z g x τ α := by
    intro x hx c τ
    have hL₀d (α : Fin 4) := differentiableComponent4 hOpen hx (hL₀_coord α)
    have hpid (α : Fin 4) := differentiableComponent4 hOpen hx (hpi_sm τ α)
    have hev : (fun z => ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z τ α) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      have hs : ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z τ α =
          ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z α τ :=
        Finset.sum_congr rfl fun α _ => by rw [lieDerivMetric4_symm hOpen hSymm hz τ α]
      rw [hs, hL₀_gauge z hz τ]
    have hd0 : pderiv4 c (fun z => ∑ α : Fin 4, L₀ z α * lieDerivMetric4 Z g z τ α) x = 0 := by
      rw [pderiv4_congr_nhds hev c]; unfold pderiv4; simp
    rw [pderiv4_sum univ (f := fun α z => L₀ z α * lieDerivMetric4 Z g z τ α)
      (fun α _ => (hL₀d α).fun_mul (hpid α)) c] at hd0
    have hprod : (∑ α : Fin 4, pderiv4 c (fun z => L₀ z α * lieDerivMetric4 Z g z τ α) x) =
        (∑ α : Fin 4, pderiv4 c (fun z => L₀ z α) x * lieDerivMetric4 Z g x τ α) +
        (∑ α : Fin 4, L₀ x α * pderiv4 c (fun z => lieDerivMetric4 Z g z τ α) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => pderiv4_mul (hL₀d α) (hpid α) c
    rw [hprod] at hd0
    have hmid_zero :
        ∑ α : Fin 4, L₀ x α *
          (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α) = 0 := by
      have hex : ∑ α : Fin 4, L₀ x α *
            (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α) =
          ∑ lam : Fin 4, christoffel4 g x lam c τ *
            (∑ α : Fin 4, L₀ x α * lieDerivMetric4 Z g x lam α) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun lam _ => ?_
      have hs : ∑ α : Fin 4, L₀ x α * lieDerivMetric4 Z g x lam α =
          ∑ α : Fin 4, L₀ x α * lieDerivMetric4 Z g x α lam :=
        Finset.sum_congr rfl fun α _ => by rw [lieDerivMetric4_symm hOpen hSymm hx lam α]
      rw [hs, hL₀_gauge x hx lam, mul_zero]
    unfold covDerivSym2_4 covDerivVec10_4 Coordinate.covariant
    have hre :
        (∑ α : Fin 4, L₀ x α *
          (pderiv4 c (fun z => lieDerivMetric4 Z g z τ α) x -
           (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α) -
           (∑ lam : Fin 4, christoffel4 g x lam c α * lieDerivMetric4 Z g x τ lam))) +
        (∑ α : Fin 4, (pderiv4 c (fun z => L₀ z α) x +
          ∑ lam : Fin 4, christoffel4 g x α c lam * L₀ x lam) * lieDerivMetric4 Z g x τ α) =
        ((∑ α : Fin 4, pderiv4 c (fun z => L₀ z α) x * lieDerivMetric4 Z g x τ α) +
         (∑ α : Fin 4, L₀ x α * pderiv4 c (fun z => lieDerivMetric4 Z g z τ α) x)) -
        (∑ α : Fin 4, L₀ x α *
          (∑ lam : Fin 4, christoffel4 g x lam c τ * lieDerivMetric4 Z g x lam α)) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hd0, hmid_zero, hre]
  -- 1. L₀^α P_IK^σ_{b α} = 0
  have hP_trans_zero : ∀ x ∈ U, ∀ σ b : Fin 4,
      ∑ α : Fin 4, L₀ x α * ikCurlP4 g Z A_aux x σ b α = 0 := by
    intro x hx σ b
    unfold ikCurlP4
    have hex :
        ∑ α : Fin 4, L₀ x α * (∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α -
           covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α -
           covDerivSym2_4 g A_aux x α b τ)) =
        ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          ((∑ α : Fin 4, L₀ x α * covDerivSym2_4 g (lieDerivMetric4 Z g) x b τ α) -
           (∑ α : Fin 4, L₀ x α * covDerivSym2_4 g (lieDerivMetric4 Z g) x τ b α) -
           (∑ α : Fin 4, L₀ x α * covDerivSym2_4 g A_aux x α b τ)) := by
      simp only [Fin.sum_univ_four]; ring
    rw [hex]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [hgauge_cov x hx b τ, hgauge_cov x hx τ b, hA_ode x hx b τ]
    ring
  -- 2. Ḃ_IK = b = transverseChristoffelDef4
  have hBdot_eq_b : ∀ x ∈ U, ∀ σ b : Fin 4,
      ikDeformBdot4 g Z L₀ A_aux x σ b = transverseChristoffelDef4 Z L₀ g x σ b := by
    intro x hx σ b
    have hsum_pal :
        (∑ α : Fin 4, L₀ x α * lieDerivChristoffel4 Z g x σ α b) -
        (∑ α : Fin 4, L₀ x α * covDeriv11_4 g (ikDeformB4 g Z A_aux) x α σ b) =
        (1 / 2 : ℝ) * (∑ α : Fin 4, L₀ x α * ikCurlP4 g Z A_aux x σ b α) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hp := ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx σ α b
      linear_combination (L₀ x α) * hp
    rw [hP_trans_zero x hx σ b, mul_zero] at hsum_pal
    have hb_sym : transverseChristoffelDef4 Z L₀ g x σ b =
        ∑ α : Fin 4, L₀ x α * lieDerivChristoffel4 Z g x σ α b := by
      unfold transverseChristoffelDef4
      refine Finset.sum_congr rfl fun α _ => by
        rw [lieDerivChristoffel4_symm hOpen hg hZ hSymm hdet hx σ b α]
    unfold ikDeformBdot4
    linarith [hsum_pal, hb_sym]
  -- Helper: covDeriv11_4 agrees on Ḃ_IK and b on U
  have hcov_Bdot_eq_b : ∀ x ∈ U, ∀ c σ b : Fin 4,
      covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x c σ b =
        covDeriv11_4 g (transverseChristoffelDef4 Z L₀ g) x c σ b := by
    intro x hx c σ b
    have hev : (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) =ᶠ[nhds x]
        fun z => transverseChristoffelDef4 Z L₀ g z σ b := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hBdot_eq_b z hz σ b
    unfold covDeriv11_4
    rw [pderiv4_congr_nhds hev c]
    simp_rw [hBdot_eq_b x hx]
  -- 3. Geodesic transport ODE for Ḃ_IK
  have htrans_M := transverse_geodesic_transport_lieDerivMetric4 hOpen hg hZ hL₀ hSymm hdet
    hL₀_geod hL₀_gauge
  have htrans_b := transverse_geodesic_transport_lieDerivChristoffel4 hOpen hg hZ hL₀ hSymm hdet
    hL₀_geod htrans_M.2
  have hBdot_ode : ∀ x ∈ U, ∀ σ ν : Fin 4,
      (∑ μ : Fin 4, L₀ x μ * covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x μ σ ν) +
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x ν μ * ikDeformBdot4 g Z L₀ A_aux x σ μ) =
      ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ x μ * L₀ x ρ *
        (ikModifiedCurvature4 g Z A_aux x σ ρ μ ν -
         endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ ρ μ ν) := by
    intro x hx σ ν
    simp_rw [hcov_Bdot_eq_b x hx _ σ ν, hBdot_eq_b x hx σ _]
    rw [htrans_b x hx σ ν]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [ikModifiedCurvature4_eq_add_endomorphAct13]
    ring
  -- 4. Geodesic transport ODE for P_IK
  refine ⟨hP_trans_zero, hBdot_eq_b, hBdot_ode, ?_⟩
  intro x hx σ b α
  have hL₀d (μ : Fin 4) := differentiableComponent4 hOpen hx (hL₀_coord μ)
  have hcovBd : ∀ μ s c : Fin 4,
      DifferentiableAt ℝ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z μ s c) x :=
    fun μ s c => ((hcovB_sm μ s c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcov11_Bdot_expand :
      covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) x α σ b =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) +
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x α μ σ b) := by
    let dB : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := covDeriv11_4 g (ikDeformB4 g Z A_aux)
    have hp_Bdot :
        pderiv4 α (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) x =
          ∑ μ : Fin 4, (pderiv4 α (fun z => L₀ z μ) x * dB x μ σ b +
            L₀ x μ * pderiv4 α (fun z => dB z μ σ b) x) := by
      change pderiv4 α (fun z => ∑ μ : Fin 4, L₀ z μ * dB z μ σ b) x = _
      rw [pderiv4_sum univ (f := fun μ z => L₀ z μ * dB z μ σ b)
        (fun μ _ => (hL₀d μ).fun_mul (hcovBd μ σ b)) α]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hcovBd μ σ b) α
    unfold covDeriv11_4
    rw [hp_Bdot]
    change (∑ μ : Fin 4, (pderiv4 α (fun z => L₀ z μ) x * dB x μ σ b +
              L₀ x μ * pderiv4 α (fun z => dB z μ σ b) x)) +
           (∑ lam : Fin 4, christoffel4 g x σ α lam * (∑ μ : Fin 4, L₀ x μ * dB x μ lam b)) -
           (∑ lam : Fin 4, christoffel4 g x lam α b * (∑ μ : Fin 4, L₀ x μ * dB x μ σ lam)) =
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * dB x μ σ b) +
      (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (fun z s a l => dB z a s l) x α σ μ b)
    unfold covDerivVec10_4 Coordinate.covariant covDeriv12_4
    generalize christoffel4 g x = Γx
    simp only [Fin.sum_univ_four]
    ring
  have hsum_pal_cov :
      (1 / 2 : ℝ) * (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (ikCurlP4 g Z A_aux) x μ σ b α) =
        (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (lieDerivChristoffel4 Z g) x μ σ α b) -
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x μ α σ b) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hc := covDeriv12_palatini_cancellation hOpen hg hZ hA hSymm hdet hx μ σ α b
    linear_combination - (L₀ x μ) * hc
  have hfull := transverse_geodesic_transport_full_lieDerivChristoffel4 hOpen hg hZ hL₀ hSymm hdet
    hx σ α b
  have hcomm_sum :
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x μ α σ b =
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g (ikDeformB4 g Z A_aux) x α μ σ b) +
        (∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ α * ikDeformB4 g Z A_aux x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ α * ikDeformB4 g Z A_aux x σ lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_11_ricci_comm hOpen hg hB_sm hSymm hdet hx μ α σ b
    linear_combination (L₀ x μ) * hrc
  have hdL_pal :
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * lieDerivChristoffel4 Z g x σ μ b) =
      - (1 / 2 : ℝ) * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * ikCurlP4 g Z A_aux x σ b μ) := by
    have h1 :
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ * lieDerivChristoffel4 Z g x σ μ b) =
        - ∑ μ : Fin 4, covDerivVec10_4 g L₀ x α μ *
          (lieDerivChristoffel4 Z g x σ μ b - covDeriv11_4 g (ikDeformB4 g Z A_aux) x μ σ b) := by
      simp only [Fin.sum_univ_four]; ring
    rw [h1]
    simp_rw [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx σ _ b]
    simp only [Fin.sum_univ_four]; ring
  have hcurv_cancel :
      (∑ μ : Fin 4, L₀ x μ * lieDerivRiemann4 Z g x σ b μ α) -
      (∑ μ : Fin 4, L₀ x μ *
        ((∑ lam : Fin 4, riemann4 g x σ lam μ α * ikDeformB4 g Z A_aux x lam b) -
         (∑ lam : Fin 4, riemann4 g x lam b μ α * ikDeformB4 g Z A_aux x σ lam))) =
      (∑ μ : Fin 4, L₀ x μ * ikModifiedCurvature4 g Z A_aux x σ b μ α) +
      (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ x μ *
        (ikDeformB4 g Z A_aux x lam μ * riemann4 g x σ b lam α +
         ikDeformB4 g Z A_aux x lam α * riemann4 g x σ b μ lam)) := by
    have hlieR_eq : ∀ μ : Fin 4,
        lieDerivRiemann4 Z g x σ b μ α =
          ikModifiedCurvature4 g Z A_aux x σ b μ α -
          endomorphAct13_4 (ikDeformB4 g Z A_aux) (riemann4 g) x σ b μ α := fun μ => by
      rw [ikModifiedCurvature4_eq_add_endomorphAct13]; ring
    simp_rw [hlieR_eq]
    unfold endomorphAct13_4
    generalize ikModifiedCurvature4 g Z A_aux x = Wx
    generalize ikDeformB4 g Z A_aux x = Bx
    generalize riemann4 g x = Rx
    simp only [Fin.sum_univ_four]; ring
  have hb_cov_match := hcov_Bdot_eq_b x hx α σ b
  linarith [hsum_pal_cov, hfull, hcomm_sum, hcov11_Bdot_expand, hb_cov_match, hdL_pal, hcurv_cancel]

private def HasFlatJetsOn4 (U H : Set Vec4) (L₀ : VecField4) (f : Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ ∀ m : ℕ, ∀ x ∈ H, iterLieScalar4 m L₀ f x = 0

private lemma hasFlatJetsOn4_add {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {f₁ f₂ : Vec4 → ℝ}
    (h₁ : HasFlatJetsOn4 U H L₀ f₁) (h₂ : HasFlatJetsOn4 U H L₀ f₂) :
    HasFlatJetsOn4 U H L₀ (fun z => f₁ z + f₂ z) := by
  refine ⟨h₁.1.add h₂.1, fun m x hxH => ?_⟩
  rw [iterLieScalar4_add hOpen hL₀ h₁.1 h₂.1 m (hH_U hxH), h₁.2 m x hxH, h₂.2 m x hxH, add_zero]

private lemma hasFlatJetsOn4_sub {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {f₁ f₂ : Vec4 → ℝ}
    (h₁ : HasFlatJetsOn4 U H L₀ f₁) (h₂ : HasFlatJetsOn4 U H L₀ f₂) :
    HasFlatJetsOn4 U H L₀ (fun z => f₁ z - f₂ z) := by
  refine ⟨h₁.1.sub h₂.1, fun m x hxH => ?_⟩
  rw [iterLieScalar4_sub hOpen hL₀ h₁.1 h₂.1 m (hH_U hxH), h₁.2 m x hxH, h₂.2 m x hxH, sub_self]

private lemma hasFlatJetsOn4_sum {ι : Type*} (s : Finset ι) {U H : Set Vec4}
    (hOpen : IsOpen U) (hH_U : H ⊆ U) {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    {f : ι → Vec4 → ℝ} (hf : ∀ i ∈ s, HasFlatJetsOn4 U H L₀ (f i)) :
    HasFlatJetsOn4 U H L₀ (fun z => ∑ i ∈ s, f i z) := by
  refine ⟨ContDiffOn.sum fun i hi => (hf i hi).1, fun m x hxH => ?_⟩
  rw [iterLieScalar4_sum s hOpen hL₀ (fun i hi => (hf i hi).1) m (hH_U hxH)]
  exact Finset.sum_eq_zero fun i hi => (hf i hi).2 m x hxH

private lemma hasFlatJetsOn4_mul_left {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {c f : Vec4 → ℝ}
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U) (hf : HasFlatJetsOn4 U H L₀ f) :
    HasFlatJetsOn4 U H L₀ (fun z => c z * f z) := by
  refine ⟨hc.mul hf.1, fun m x hxH => ?_⟩
  exact iterLieScalar4_mul_zero_of_le hOpen hL₀ m hc hf.1 (hH_U hxH) (fun k _ => hf.2 k x hxH)

private lemma hasFlatJetsOn4_mul_right {U H : Set Vec4} (hOpen : IsOpen U) (hH_U : H ⊆ U)
    {L₀ : VecField4} (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U) {f c : Vec4 → ℝ}
    (hf : HasFlatJetsOn4 U H L₀ f) (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U) :
    HasFlatJetsOn4 U H L₀ (fun z => f z * c z) := by
  have heq : (fun z => f z * c z) = fun z => c z * f z := funext fun z => mul_comm _ _
  rw [heq]
  exact hasFlatJetsOn4_mul_left hOpen hH_U hL₀ hc hf

private lemma hasFlatJetsOn4_pderiv4 {U H : Set Vec4} (hOpen : IsOpen U)
    {L₀ : VecField4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    {f : Vec4 → ℝ} (hf : HasFlatJetsOn4 U H L₀ f) (α : Fin 4) :
    HasFlatJetsOn4 U H L₀ (pderiv4 α f) :=
  ⟨contDiffOn_pderiv4_of_isOpen hOpen hf.1 α,
   fun m x hxH => all_transverse_jets_pderiv4_eq_zero hOpen hH_ra hL₀ hra_sm hL₀_cal hf.1 hf.2 m α x hxH⟩

/-- **All-Order Horizon Jet Vanishing for the Full Ionescu–Klainerman `(A_aux, B_IK, ∇B_IK, Ḃ_IK,
∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∂W_IK)` System**:
On any calibrated collar `(U, H, L₀, r_aff)` (`H = {z ∈ U | r_aff z = 0}`, `dr_aff(L₀)|_H = 1`),
whenever `A_aux|_H = 0`, `A_aux` solves `(∇_{L₀} A_aux)_{ντ} = (∇_τ L₀)^μ π_{νμ} - (∇_ν L₀)^μ π_{τμ}`,
and all transverse jets `(D_{L₀})^m (ℒ_Z g)|_H = 0` vanish (`∀ m : ℕ`), all transverse jets
`(D_{L₀})^m|_H = 0` vanish to every order `m ∈ ℕ` for `A_aux`, `B_IK`, `∇B_IK`, `Ḃ_IK`, `∇Ḃ_IK`,
`P_IK`, `∇P_IK`, `W_IK`, and `∂_α W_IK`. -/
theorem all_transverse_jets_ikSystem_of_metric_jets
    {U H : Set Vec4} (hOpen : IsOpen U)
    {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4} {r_aff : Vec4 → ℝ}
    (hH_ra : H = {z ∈ U | r_aff z = 0})
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀_sm : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hra_sm : ContDiffOn ℝ (⊤ : ℕ∞) r_aff U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_cal : ∀ x ∈ H, ∑ μ : Fin 4, L₀ x μ * pderiv4 μ r_aff x = 1)
    (hA_H : ∀ x ∈ H, ∀ ν τ : Fin 4, A_aux x ν τ = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    (hjets : ∀ m : ℕ, ∀ x ∈ H, ∀ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => lieDerivMetric4 Z g z μ ν) x = 0) :
    (∀ m : ℕ, ∀ x ∈ H, ∀ ν τ : Fin 4,
      iterLieScalar4 m L₀ (fun z => A_aux z ν τ) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikDeformB4 g Z A_aux z σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ b : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z α σ b) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ b α : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikCurlP4 g Z A_aux z σ b α) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ β σ b α : Fin 4,
      iterLieScalar4 m L₀ (fun z => covDeriv12_4 g (ikCurlP4 g Z A_aux) z β σ b α) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν) x = 0) ∧
    (∀ m : ℕ, ∀ x ∈ H, ∀ α σ ρ μ ν : Fin 4,
      iterLieScalar4 m L₀ (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν)) x = 0) := by
  have hH_U : H ⊆ U := by intro z hz; rw [hH_ra] at hz; exact hz.1
  have hZ_coord := smoothComponent4 hZ
  have hL₀_coord := smoothComponent4 hL₀_sm
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hginv_sm : ∀ s c : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix4_inv hg hdet s c
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hcovL₀_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_4 g L₀ z a μ) U := by
    intro a μ; unfold covDerivVec10_4 Coordinate.covariant
    exact (contDiffOn_pderiv4_of_isOpen hOpen (hL₀_coord μ) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm μ a lam).mul (hL₀_coord lam))
  have hpi_flat : ∀ p q : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => lieDerivMetric4 Z g z p q) := by
    intro p q
    refine ⟨?_, fun m x hxH => hjets m x hxH p q⟩
    unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) q))
  -- 1. Strong induction on M for A_aux jets along H using hA_ode and hA_H
  have hA_ode_lie : ∀ ν τ : Fin 4,
      EqOn (iterLieScalar4 1 L₀ (fun z => A_aux z ν τ))
        (fun z =>
          (∑ μ : Fin 4, L₀ z μ *
            ((∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) +
             (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))) +
          ((∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
           (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))) U := by
    intro ν τ z hz
    have hod := hA_ode z hz ν τ
    unfold covDerivSym2_4 at hod
    have h1 : iterLieScalar4 1 L₀ (fun w => A_aux w ν τ) z =
        ∑ μ : Fin 4, L₀ z μ * pderiv4 μ (fun w => A_aux w ν τ) z := rfl
    rw [h1]
    have halg :
        (∑ μ : Fin 4, L₀ z μ *
          (pderiv4 μ (fun w => A_aux w ν τ) z -
           (∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) -
           (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))) +
        (∑ μ : Fin 4, L₀ z μ *
          ((∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) +
           (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))) =
        ∑ μ : Fin 4, L₀ z μ * pderiv4 μ (fun w => A_aux w ν τ) z := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hod, halg]
  have hA_strong : ∀ M : ℕ, ∀ k ≤ M, ∀ x ∈ H, ∀ ν τ : Fin 4,
      iterLieScalar4 k L₀ (fun z => A_aux z ν τ) x = 0 := by
    intro M
    induction M with
    | zero =>
        intro k hk x hxH ν τ
        rcases Nat.le_zero.mp hk with rfl
        exact hA_H x hxH ν τ
    | succ M ih =>
        intro k hk x hxH ν τ
        rcases Nat.of_le_succ hk with hle | rfl
        · exact ih k hle x hxH ν τ
        · have hxU : x ∈ U := hH_U hxH
          rw [iterLieScalar4_succ_right,
              iterLieScalar4_congr_on_open hOpen M L₀ (hA_ode_lie ν τ) hxU]
          let f_hom : Vec4 → ℝ := fun z =>
            ∑ μ : Fin 4, L₀ z μ *
              ((∑ lam : Fin 4, christoffel4 g z lam μ ν * A_aux z lam τ) +
               (∑ lam : Fin 4, christoffel4 g z lam μ τ * A_aux z ν lam))
          let f_src : Vec4 → ℝ := fun z =>
            (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
            (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ)
          have hf_src_flat : HasFlatJetsOn4 U H L₀ f_src :=
            hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
              (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun μ _ =>
                hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hcovL₀_sm τ μ) (hpi_flat ν μ))
              (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun μ _ =>
                hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hcovL₀_sm ν μ) (hpi_flat τ μ))
          have hf_hom_sm : ContDiffOn ℝ (⊤ : ℕ∞) f_hom U :=
            ContDiffOn.sum fun μ _ => (hL₀_coord μ).mul
              ((ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)).add
               (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)))
          rw [iterLieScalar4_add hOpen hL₀_sm hf_hom_sm hf_src_flat.1 M hxU,
              hf_src_flat.2 M x hxH, add_zero]
          dsimp only [f_hom]
          rw [iterLieScalar4_sum univ hOpen hL₀_sm
            (fun μ _ => (hL₀_coord μ).mul
              ((ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)).add
               (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)))) M hxU]
          refine Finset.sum_eq_zero fun μ _ => ?_
          refine iterLieScalar4_mul_zero_of_le hOpen hL₀_sm M (hL₀_coord μ)
            ((ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)).add
             (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam))) hxU ?_
          intro j hj
          rw [iterLieScalar4_add hOpen hL₀_sm
            (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ))
            (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)) j hxU,
            iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm lam μ ν).mul (hA lam τ)) j hxU,
            iterLieScalar4_sum univ hOpen hL₀_sm (fun lam _ => (hΓ_sm lam μ τ).mul (hA ν lam)) j hxU]
          have hs1 : ∑ lam : Fin 4,
              iterLieScalar4 j L₀ (fun z => christoffel4 g z lam μ ν * A_aux z lam τ) x = 0 :=
            Finset.sum_eq_zero fun lam _ =>
              iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j (hΓ_sm lam μ ν) (hA lam τ) hxU
                (fun r hr => ih r (hr.trans hj) x hxH lam τ)
          have hs2 : ∑ lam : Fin 4,
              iterLieScalar4 j L₀ (fun z => christoffel4 g z lam μ τ * A_aux z ν lam) x = 0 :=
            Finset.sum_eq_zero fun lam _ =>
              iterLieScalar4_mul_zero_of_le hOpen hL₀_sm j (hΓ_sm lam μ τ) (hA ν lam) hxU
                (fun r hr => ih r (hr.trans hj) x hxH ν lam)
          rw [hs1, hs2, add_zero]
  have hA_flat : ∀ ν τ : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => A_aux z ν τ) :=
    fun ν τ => ⟨hA ν τ, fun m x hxH => hA_strong m m (le_refl m) x hxH ν τ⟩
  -- Compositional propagation to B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∂W_IK
  have hcovSym2_flat : ∀ {S : Sym2Field4},
      (∀ p q : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => S z p q)) →
      ∀ α p q : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => covDerivSym2_4 g S z α p q) := by
    intro S hS α p q
    exact hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
      (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hS p q) α)
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam α p) (hS lam q)))
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam α q) (hS p lam))
  have hcov11_flat : ∀ {M : Vec4 → Fin 4 → Fin 4 → ℝ},
      (∀ s c : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => M z s c)) →
      ∀ α s c : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => covDeriv11_4 g M z α s c) := by
    intro M hM α s c
    exact hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
      (hasFlatJetsOn4_add hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hM s c) α)
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm s α lam) (hM lam c)))
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam α c) (hM s lam))
  have hB_flat : ∀ σ b : Fin 4, HasFlatJetsOn4 U H L₀ (fun z => ikDeformB4 g Z A_aux z σ b) := by
    intro σ b
    exact hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm contDiffOn_const
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun τ _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hginv_sm σ τ)
          (hasFlatJetsOn4_add hOpen hH_U hL₀_sm (hpi_flat b τ) (hA_flat b τ)))
  have hcovB_flat : ∀ α σ b : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => covDeriv11_4 g (ikDeformB4 g Z A_aux) z α σ b) :=
    hcov11_flat hB_flat
  have hBdot_flat : ∀ σ b : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => ikDeformBdot4 g Z L₀ A_aux z σ b) := fun σ b =>
    hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun μ _ =>
      hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hL₀_coord μ) (hcovB_flat μ σ b)
  have hcovBdot_flat : ∀ α σ b : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => covDeriv11_4 g (ikDeformBdot4 g Z L₀ A_aux) z α σ b) :=
    hcov11_flat hBdot_flat
  have hP_flat : ∀ σ b α : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => ikCurlP4 g Z A_aux z σ b α) := by
    intro σ b α
    exact hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun τ _ =>
      hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hginv_sm σ τ)
        (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
          (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
            (hcovSym2_flat hpi_flat b τ α)
            (hcovSym2_flat hpi_flat τ b α))
          (hcovSym2_flat hA_flat α b τ))
  have hcovP_flat : ∀ β σ b α : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => covDeriv12_4 g (ikCurlP4 g Z A_aux) z β σ b α) := by
    intro β σ b α
    exact hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
      (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_add hOpen hH_U hL₀_sm
          (hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hP_flat σ b α) β)
          (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
            hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm σ β lam) (hP_flat lam b α)))
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam β b) (hP_flat σ lam α)))
      (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
        hasFlatJetsOn4_mul_left hOpen hH_U hL₀_sm (hΓ_sm lam β α) (hP_flat σ b lam))
  have hCR_jets := all_transverse_jets_christoffel_and_riemann_of_metric_jets
    hOpen hH_ra hg hZ hL₀_sm hra_sm hSymm hdet hL₀_cal hjets
  have hlieR_flat : ∀ σ ρ μ ν : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => lieDerivRiemann4 Z g z σ ρ μ ν) := by
    intro σ ρ μ ν
    refine ⟨?_, fun m x hxH => hCR_jets.2.2.2.1 m x hxH σ ρ μ ν⟩
    unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun c _ => (hZ_coord c).mul
      (contDiffOn_pderiv4_of_isOpen hOpen (hR_sm σ ρ μ ν) c)).sub
      (ContDiffOn.sum fun c _ => (hR_sm c ρ μ ν).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord σ) c))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ c μ ν).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) ρ))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ ρ c ν).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) μ))).add
      (ContDiffOn.sum fun c _ => (hR_sm σ ρ μ c).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord c) ν))
  have hW_flat : ∀ σ ρ μ ν : Fin 4,
      HasFlatJetsOn4 U H L₀ (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν) := by
    intro σ ρ μ ν
    exact hasFlatJetsOn4_add hOpen hH_U hL₀_sm (hlieR_flat σ ρ μ ν)
      (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
        (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
          (hasFlatJetsOn4_sub hOpen hH_U hL₀_sm
            (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
              hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat σ lam) (hR_sm lam ρ μ ν))
            (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
              hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat lam ρ) (hR_sm σ lam μ ν)))
          (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
            hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat lam μ) (hR_sm σ ρ lam ν)))
        (hasFlatJetsOn4_sum univ hOpen hH_U hL₀_sm fun lam _ =>
          hasFlatJetsOn4_mul_right hOpen hH_U hL₀_sm (hB_flat lam ν) (hR_sm σ ρ μ lam)))
  have hpW_flat : ∀ α σ ρ μ ν : Fin 4,
      HasFlatJetsOn4 U H L₀ (pderiv4 α (fun z => ikModifiedCurvature4 g Z A_aux z σ ρ μ ν)) :=
    fun α σ ρ μ ν => hasFlatJetsOn4_pderiv4 hOpen hH_ra hL₀_sm hra_sm hL₀_cal (hW_flat σ ρ μ ν) α
  exact ⟨fun m x hxH ν τ => (hA_flat ν τ).2 m x hxH,
         fun m x hxH σ b => (hB_flat σ b).2 m x hxH,
         fun m x hxH α σ b => (hcovB_flat α σ b).2 m x hxH,
         fun m x hxH σ b => (hBdot_flat σ b).2 m x hxH,
         fun m x hxH α σ b => (hcovBdot_flat α σ b).2 m x hxH,
         fun m x hxH σ b α => (hP_flat σ b α).2 m x hxH,
         fun m x hxH β σ b α => (hcovP_flat β σ b α).2 m x hxH,
         fun m x hxH σ ρ μ ν => (hW_flat σ ρ μ ν).2 m x hxH,
         fun m x hxH α σ ρ μ ν => (hpW_flat α σ ρ μ ν).2 m x hxH⟩

/-! ### 13. Auxiliary Two-Form Gauge Propagation and First-Derivative Ionescu–Klainerman Geodesic Transport Closure -/

/-- Second covariant derivative `(∇_c ∇_ν X)^μ(x)` of a `(1, 0)` vector field `X`. -/
def covDeriv2Vec10_4 (g : Sym2Field4) (X : VecField4)
    (x : Vec4) (c ν μ : Fin 4) : ℝ :=
  covDeriv11_4 g (fun z m n => covDerivVec10_4 g X z n m) x c μ ν

/-- Second covariant derivative `(∇_μ ∇_c P)^σ_{b α}(x)` of a `(1, 2)` tensor field `P`. -/
def covDeriv2_12_4 (g : Sym2Field4) (P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Vec4) (μ c σ b α : Fin 4) : ℝ :=
  covDeriv13_4 g (fun z s d l a => covDeriv12_4 g P z d s l a) x μ σ c b α

/-- **Exact `(1, 2)` Ricci Curvature Commutator Identity**:
For any smooth symmetric nonsingular 4D metric `g` and smooth `(1, 2)` tensor field `P` on open `U`,
`(∇_μ ∇_c P)^σ_{b α} - (∇_c ∇_μ P)^σ_{b α} = ∑_λ R^σ_{λ μ c} P^λ_{b α} - ∑_λ R^λ_{b μ c} P^σ_{λ α} - ∑_λ R^λ_{α μ c} P^σ_{b λ}`. -/
theorem covDeriv2_12_ricci_comm
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4}
    {P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hP : ∀ s l a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P z s l a) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (μ c σ b α : Fin 4) :
    covDeriv2_12_4 g P x μ c σ b α - covDeriv2_12_4 g P x c μ σ b α =
      (∑ lam : Fin 4, riemann4 g x σ lam μ c * P x lam b α) -
      (∑ lam : Fin 4, riemann4 g x lam b μ c * P x σ lam α) -
      (∑ lam : Fin 4, riemann4 g x lam α μ c * P x σ b lam) := by
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hPd (s l a : Fin 4) := differentiableComponent4 hOpen hx (hP s l a)
  have hpPd (d s l a : Fin 4) := differentiablePartial4 hOpen hx (hP s l a) d
  have hΓd (s a d : Fin 4) := differentiableComponent4 hOpen hx (hΓ_sm s a d)
  have hp_cov12 : ∀ e d s l a : Fin 4,
      pderiv4 e (fun z => covDeriv12_4 g P z d s l a) x =
        pderiv4 e (pderiv4 d (fun z => P z s l a)) x +
        (∑ lam : Fin 4, (pderiv4 e (fun z => christoffel4 g z s d lam) x * P x lam l a +
          christoffel4 g x s d lam * pderiv4 e (fun z => P z lam l a) x)) -
        (∑ lam : Fin 4, (pderiv4 e (fun z => christoffel4 g z lam d l) x * P x s lam a +
          christoffel4 g x lam d l * pderiv4 e (fun z => P z s lam a) x)) -
        (∑ lam : Fin 4, (pderiv4 e (fun z => christoffel4 g z lam d a) x * P x s l lam +
          christoffel4 g x lam d a * pderiv4 e (fun z => P z s l lam) x)) := by
    intro e d s l a
    unfold covDeriv12_4
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z s d lam * P z lam l a) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd s d lam).fun_mul (hPd lam l a)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam d l * P z s lam a) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d l).fun_mul (hPd s lam a)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 4, christoffel4 g z lam d a * P z s l lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d a).fun_mul (hPd s l lam)
    rw [pderiv4_sub (((hpPd d s l a).fun_add hs1).fun_sub hs2) hs3 e,
        pderiv4_sub ((hpPd d s l a).fun_add hs1) hs2 e,
        pderiv4_add (hpPd d s l a) hs1 e,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z s d lam * P z lam l a)
          (fun lam _ => (hΓd s d lam).fun_mul (hPd lam l a)) e,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam d l * P z s lam a)
          (fun lam _ => (hΓd lam d l).fun_mul (hPd s lam a)) e,
        pderiv4_sum univ (f := fun lam z => christoffel4 g z lam d a * P z s l lam)
          (fun lam _ => (hΓd lam d a).fun_mul (hPd s l lam)) e]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd s d lam) (hPd lam l a) e
      · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam d l) (hPd s lam a) e
    · refine Finset.sum_congr rfl fun lam _ => pderiv4_mul (hΓd lam d a) (hPd s l lam) e
  have hP_comm : pderiv4 μ (pderiv4 c (fun z => P z σ b α)) x =
      pderiv4 c (pderiv4 μ (fun z => P z σ b α)) x :=
    pderiv4_comm_of_contDiffOn hOpen (hP σ b α) hx μ c
  have hΓ_sym : ∀ lam : Fin 4, christoffel4 g x lam μ c = christoffel4 g x lam c μ :=
    fun lam => christoffel4_symm hOpen hSymm hx lam μ c
  unfold covDeriv2_12_4 covDeriv13_4
  rw [hp_cov12 μ c σ b α, hp_cov12 c μ σ b α, hP_comm]
  simp_rw [hΓ_sym]
  unfold covDeriv12_4 riemann4 Coordinate.riemann
  generalize christoffel4 g = Γ
  simp only [Fin.sum_univ_four]
  ring

/-- **Universal `(1, 1)` Covariant-Derivative Transverse Transport Identity**:
For any smooth `(1, 1)` tensor field `M` and smooth vector field `L₀` on open `U`,
`∑_μ L₀^μ (∇_μ ∇_c M)^σ_b = (∇_c (∇_{L₀} M))^σ_b - ∑_μ (∇_c L₀)^μ (∇_μ M)^σ_b + ∑_μ L₀^μ (R^σ_{λ μ c} M^λ_b - R^λ_{b μ c} M^σ_λ)`. -/
theorem transverse_transport_covDeriv11
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    {M : Vec4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hM : ∀ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c σ b : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x μ c σ b =
      covDeriv11_4 g (fun z s l => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g M z μ s l) x c σ b -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g M x μ σ b) +
      ∑ μ : Fin 4, L₀ x μ *
        ((∑ lam : Fin 4, riemann4 g x σ lam μ c * M x lam b) -
         (∑ lam : Fin 4, riemann4 g x lam b μ c * M x σ lam)) := by
  have hL₀_coord := smoothComponent4 hL₀
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hcovM_sm : ∀ μ s l : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g M z μ s l) U := by
    intro μ s l; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hM s l) μ).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s μ lam).mul (hM lam l))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ l).mul (hM s lam))
  have hL₀d (μ : Fin 4) := differentiableComponent4 hOpen hx (hL₀_coord μ)
  have hcovMd (μ s l : Fin 4) := differentiableComponent4 hOpen hx (hcovM_sm μ s l)
  let dM : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := covDeriv11_4 g M
  have hleib :
      covDeriv11_4 g (fun z s l => ∑ μ : Fin 4, L₀ z μ * dM z μ s l) x c σ b =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dM x μ σ b) +
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x c μ σ b) := by
    have hp :
        pderiv4 c (fun z => ∑ μ : Fin 4, L₀ z μ * dM z μ σ b) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dM x μ σ b +
            L₀ x μ * pderiv4 c (fun z => dM z μ σ b) x) := by
      rw [pderiv4_sum univ (f := fun μ z => L₀ z μ * dM z μ σ b)
        (fun μ _ => (hL₀d μ).fun_mul (hcovMd μ σ b)) c]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hcovMd μ σ b) c
    unfold covDeriv11_4
    rw [hp]
    change (∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dM x μ σ b +
              L₀ x μ * pderiv4 c (fun z => dM z μ σ b) x)) +
           (∑ lam : Fin 4, christoffel4 g x σ c lam * (∑ μ : Fin 4, L₀ x μ * dM x μ lam b)) -
           (∑ lam : Fin 4, christoffel4 g x lam c b * (∑ μ : Fin 4, L₀ x μ * dM x μ σ lam)) =
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dM x μ σ b) +
      (∑ μ : Fin 4, L₀ x μ * covDeriv12_4 g (fun z s a l => dM z a s l) x c σ μ b)
    unfold covDerivVec10_4 Coordinate.covariant covDeriv12_4
    generalize christoffel4 g x = Γx
    simp only [Fin.sum_univ_four]
    ring
  have hcomm :
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x μ c σ b =
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g M x c μ σ b) +
        (∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * M x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * M x σ lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_11_ricci_comm hOpen hg hM hSymm hdet hx μ c σ b
    linear_combination (L₀ x μ) * hrc
  dsimp only [dM] at hleib
  linarith [hleib, hcomm]

/-- **Universal `(1, 2)` Covariant-Derivative Transverse Transport Identity**:
For any smooth `(1, 2)` tensor field `P` and smooth vector field `L₀` on open `U`,
`∑_μ L₀^μ (∇_μ ∇_c P)^σ_{b α} = (∇_c (∇_{L₀} P))^σ_{b α} - ∑_μ (∇_c L₀)^μ (∇_μ P)^σ_{b α} + ∑_μ L₀^μ (R^σ_{λ μ c} P^λ_{b α} - R^λ_{b μ c} P^σ_{λ α} - R^λ_{α μ c} P^σ_{b λ})`. -/
theorem transverse_transport_covDeriv12
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {L₀ : VecField4}
    {P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hg : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hP : ∀ s l a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P z s l a) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec4} (hx : x ∈ U) (c σ b α : Fin 4) :
    ∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x μ c σ b α =
      covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P z μ s l a) x c σ b α -
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv12_4 g P x μ σ b α) +
      ∑ μ : Fin 4, L₀ x μ *
        ((∑ lam : Fin 4, riemann4 g x σ lam μ c * P x lam b α) -
         (∑ lam : Fin 4, riemann4 g x lam b μ c * P x σ lam α) -
         (∑ lam : Fin 4, riemann4 g x lam α μ c * P x σ b lam)) := by
  have hL₀_coord := smoothComponent4 hL₀
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hcovP_sm : ∀ μ s l a : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv12_4 g P z μ s l a) U := by
    intro μ s l a; unfold covDeriv12_4
    exact (((contDiffOn_pderiv4_of_isOpen hOpen (hP s l a) μ).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s μ lam).mul (hP lam l a))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ l).mul (hP s lam a))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ a).mul (hP s l lam))
  have hL₀d (μ : Fin 4) := differentiableComponent4 hOpen hx (hL₀_coord μ)
  have hcovPd (μ s l a : Fin 4) := differentiableComponent4 hOpen hx (hcovP_sm μ s l a)
  let dP : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := covDeriv12_4 g P
  have hleib :
      covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * dP z μ s l a) x c σ b α =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dP x μ σ b α) +
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x c μ σ b α) := by
    have hp :
        pderiv4 c (fun z => ∑ μ : Fin 4, L₀ z μ * dP z μ σ b α) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dP x μ σ b α +
            L₀ x μ * pderiv4 c (fun z => dP z μ σ b α) x) := by
      rw [pderiv4_sum univ (f := fun μ z => L₀ z μ * dP z μ σ b α)
        (fun μ _ => (hL₀d μ).fun_mul (hcovPd μ σ b α)) c]
      refine Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hcovPd μ σ b α) c
    unfold covDeriv12_4
    rw [hp]
    change (∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * dP x μ σ b α +
              L₀ x μ * pderiv4 c (fun z => dP z μ σ b α) x)) +
           (∑ lam : Fin 4, christoffel4 g x σ c lam * (∑ μ : Fin 4, L₀ x μ * dP x μ lam b α)) -
           (∑ lam : Fin 4, christoffel4 g x lam c b * (∑ μ : Fin 4, L₀ x μ * dP x μ σ lam α)) -
           (∑ lam : Fin 4, christoffel4 g x lam c α * (∑ μ : Fin 4, L₀ x μ * dP x μ σ b lam)) =
      (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * dP x μ σ b α) +
      (∑ μ : Fin 4, L₀ x μ * covDeriv13_4 g (fun z s d l a => dP z d s l a) x c σ μ b α)
    unfold covDerivVec10_4 Coordinate.covariant covDeriv13_4
    generalize christoffel4 g x = Γx
    simp only [Fin.sum_univ_four]
    ring
  have hcomm :
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x μ c σ b α =
        (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P x c μ σ b α) +
        (∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * P x lam b α) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * P x σ lam α) -
           (∑ lam : Fin 4, riemann4 g x lam α μ c * P x σ b lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_12_ricci_comm hOpen hg hP hSymm hdet hx μ c σ b α
    linear_combination (L₀ x μ) * hrc
  dsimp only [dP] at hleib
  linarith [hleib, hcomm]

private lemma covDeriv12_L0W_alg
    (L₀ dL₀ : Fin 4 → ℝ) (W dW : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α)) +
    (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, L₀ μ * W lam b μ α)) -
    (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, L₀ μ * W σ lam μ α)) -
    (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, L₀ μ * W σ b μ lam)) =
    ∑ μ : Fin 4,
      ((dL₀ μ + ∑ lam : Fin 4, Γ μ c lam * L₀ lam) * W σ b μ α +
       L₀ μ * (dW σ b μ α +
         (∑ lam : Fin 4, Γ σ c lam * W lam b μ α) -
         (∑ lam : Fin 4, Γ lam c b * W σ lam μ α) -
         (∑ lam : Fin 4, Γ lam c μ * W σ b lam α) -
         (∑ lam : Fin 4, Γ lam c α * W σ b μ lam))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_dLP_alg
    (dL ddL : Fin 4 → Fin 4 → ℝ) (P dP : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
    (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, dL α μ * P lam b μ)) -
    (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, dL α μ * P σ lam μ)) -
    (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, dL lam μ * P σ b μ)) =
    ∑ μ : Fin 4,
      ((ddL α μ + (∑ lam : Fin 4, Γ μ c lam * dL α lam) -
        (∑ lam : Fin 4, Γ lam c α * dL lam μ)) * P σ b μ +
       dL α μ * (dP σ b μ +
         (∑ lam : Fin 4, Γ σ c lam * P lam b μ) -
         (∑ lam : Fin 4, Γ lam c b * P σ lam μ) -
         (∑ lam : Fin 4, Γ lam c μ * P σ b lam))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_L0BR_part1_alg
    (L₀ dL₀ : Fin 4 → ℝ) (B dB : Fin 4 → Fin 4 → ℝ)
    (R dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, ∑ lam : Fin 4,
      (dL₀ μ * (B lam μ * R σ b lam α) +
       L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α))) +
    (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R τ b lam α))) -
    (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ τ lam α))) -
    (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ b lam τ))) =
    ∑ μ : Fin 4, ∑ lam : Fin 4,
      ((dL₀ μ + ∑ τ : Fin 4, Γ μ c τ * L₀ τ) * (B lam μ * R σ b lam α) +
       L₀ μ *
         ((dB lam μ + (∑ τ : Fin 4, Γ lam c τ * B τ μ) - (∑ τ : Fin 4, Γ τ c μ * B lam τ)) *
            R σ b lam α +
          B lam μ *
            (dR σ b lam α +
             (∑ τ : Fin 4, Γ σ c τ * R τ b lam α) -
             (∑ τ : Fin 4, Γ τ c b * R σ τ lam α) -
             (∑ τ : Fin 4, Γ τ c lam * R σ b τ α) -
             (∑ τ : Fin 4, Γ τ c α * R σ b lam τ)))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_L0BR_part2_alg
    (L₀ dL₀ : Fin 4 → ℝ) (B dB : Fin 4 → Fin 4 → ℝ)
    (R dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (∑ μ : Fin 4, ∑ lam : Fin 4,
      (dL₀ μ * (B lam α * R σ b μ lam) +
       L₀ μ * (dB lam α * R σ b μ lam + B lam α * dR σ b μ lam))) +
    (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R τ b μ lam))) -
    (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R σ τ μ lam))) -
    (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam τ * R σ b μ lam))) =
    ∑ μ : Fin 4, ∑ lam : Fin 4,
      ((dL₀ μ + ∑ τ : Fin 4, Γ μ c τ * L₀ τ) * (B lam α * R σ b μ lam) +
       L₀ μ *
         ((dB lam α + (∑ τ : Fin 4, Γ lam c τ * B τ α) - (∑ τ : Fin 4, Γ τ c α * B lam τ)) *
            R σ b μ lam +
          B lam α *
            (dR σ b μ lam +
             (∑ τ : Fin 4, Γ σ c τ * R τ b μ lam) -
             (∑ τ : Fin 4, Γ τ c b * R σ τ μ lam) -
             (∑ τ : Fin 4, Γ τ c μ * R σ b τ lam) -
             (∑ τ : Fin 4, Γ τ c lam * R σ b μ τ)))) := by
  simp only [Fin.sum_univ_four]; ring

private lemma covDeriv12_split_lhs_alg
    (L₀ dL₀ : Fin 4 → ℝ)
    (W dW R dR : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (B dB dL ddL : Fin 4 → Fin 4 → ℝ)
    (P dP Γ : Fin 4 → Fin 4 → Fin 4 → ℝ) (c σ b α : Fin 4) :
    (1 / 2 : ℝ) *
      ((2 * ∑ μ : Fin 4, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α) +
        2 * ∑ μ : Fin 4, ∑ lam : Fin 4,
          (dL₀ μ * (B lam μ * R σ b lam α + B lam α * R σ b μ lam) +
           L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α +
             dB lam α * R σ b μ lam + B lam α * dR σ b μ lam)) -
        ∑ μ : Fin 4, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
       (∑ lam : Fin 4, Γ σ c lam *
         (2 * ∑ μ : Fin 4, L₀ μ * W lam b μ α +
          2 * ∑ μ : Fin 4, ∑ τ : Fin 4, L₀ μ * (B τ μ * R lam b τ α + B τ α * R lam b μ τ) -
          ∑ μ : Fin 4, dL α μ * P lam b μ)) -
       (∑ lam : Fin 4, Γ lam c b *
         (2 * ∑ μ : Fin 4, L₀ μ * W σ lam μ α +
          2 * ∑ μ : Fin 4, ∑ τ : Fin 4, L₀ μ * (B τ μ * R σ lam τ α + B τ α * R σ lam μ τ) -
          ∑ μ : Fin 4, dL α μ * P σ lam μ)) -
       (∑ lam : Fin 4, Γ lam c α *
         (2 * ∑ μ : Fin 4, L₀ μ * W σ b μ lam +
          2 * ∑ μ : Fin 4, ∑ τ : Fin 4, L₀ μ * (B τ μ * R σ b τ lam + B τ lam * R σ b μ τ) -
          ∑ μ : Fin 4, dL lam μ * P σ b μ))) =
    ((∑ μ : Fin 4, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α)) +
     (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, L₀ μ * W lam b μ α)) -
     (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, L₀ μ * W σ lam μ α)) -
     (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, L₀ μ * W σ b μ lam))) +
    ((∑ μ : Fin 4, ∑ lam : Fin 4,
       (dL₀ μ * (B lam μ * R σ b lam α) +
        L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α))) +
     (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R τ b lam α))) -
     (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ τ lam α))) -
     (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam μ * R σ b lam τ)))) +
    ((∑ μ : Fin 4, ∑ lam : Fin 4,
       (dL₀ μ * (B lam α * R σ b μ lam) +
        L₀ μ * (dB lam α * R σ b μ lam + B lam α * dR σ b μ lam))) +
     (∑ τ : Fin 4, Γ σ c τ * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R τ b μ lam))) -
     (∑ τ : Fin 4, Γ τ c b * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam α * R σ τ μ lam))) -
     (∑ τ : Fin 4, Γ τ c α * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ μ * (B lam τ * R σ b μ lam)))) -
    (1 / 2 : ℝ) *
    ((∑ μ : Fin 4, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
     (∑ lam : Fin 4, Γ σ c lam * (∑ μ : Fin 4, dL α μ * P lam b μ)) -
     (∑ lam : Fin 4, Γ lam c b * (∑ μ : Fin 4, dL α μ * P σ lam μ)) -
     (∑ lam : Fin 4, Γ lam c α * (∑ μ : Fin 4, dL lam μ * P σ b μ))) := by
  simp only [Fin.sum_univ_four]; ring

/-- **Complete First-Covariant-Derivative Ionescu–Klainerman Geodesic Transport System**
(`arXiv:1108.3575`, §2.1, Proposition 2.9, eq. (2.20)):
Under the hypotheses of `ionescu_klainerman_transport_equations`, the first covariant derivatives
`∇_c B_IK`, `∇_c Ḃ_IK`, and `∇_c P_IK` satisfy closed radial transport ODEs along `L₀` driven
purely algebraically by `(B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∇W_IK)` with smooth
background coefficients `(L₀, ∇L₀, ∇²L₀, Riem, ∇Riem)` — closing the entire 6-component transport
hierarchy against `(W_IK, ∇W_IK)` with zero derivative loss. -/
theorem ionescu_klainerman_first_deriv_transport_equations
    {U : Set Vec4} (hOpen : IsOpen U) {g : Sym2Field4} {Z L₀ : VecField4} {A_aux : Sym2Field4}
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec4 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 4, ∑ μ : Fin 4, L₀ z μ * lieDerivMetric4 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 4,
      ∑ μ : Fin 4, L₀ z μ * covDerivSym2_4 g A_aux z μ ν τ =
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z τ μ * lieDerivMetric4 Z g z ν μ) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * lieDerivMetric4 Z g z τ μ))
    {x : Vec4} (hx : x ∈ U) :
    let B_IK := ikDeformB4 g Z A_aux
    let Bdot_IK := ikDeformBdot4 g Z L₀ A_aux
    let P_IK := ikCurlP4 g Z A_aux
    let W_IK := ikModifiedCurvature4 g Z A_aux
    let dR_eff : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun z s r m n => W_IK z s r m n - endomorphAct13_4 B_IK (riemann4 g) z s r m n
    (∀ c σ b : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g B_IK x μ c σ b =
        covDeriv11_4 g Bdot_IK x c σ b -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g B_IK x μ σ b) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * B_IK x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * B_IK x σ lam))) ∧
    (∀ c σ ν : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g Bdot_IK x μ c σ ν =
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ *
             (covDeriv13_4 g W_IK x c σ ρ μ ν -
              endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
              endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
                x σ ρ μ ν))) -
        2 * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
           covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g Bdot_IK x μ σ ν) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * Bdot_IK x lam ν) -
           (∑ lam : Fin 4, riemann4 g x lam ν μ c * Bdot_IK x σ lam))) ∧
    (∀ c σ b α : Fin 4,
      (1 / 2 : ℝ) * (∑ μ : Fin 4, L₀ x μ * covDeriv2_12_4 g P_IK x μ c σ b α) =
        (∑ μ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
           L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ *
            (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
             B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
             covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
             B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
           covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) -
        (1 / 2 : ℝ) * (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv12_4 g P_IK x μ σ b α) +
        (1 / 2 : ℝ) * ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * P_IK x lam b α) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * P_IK x σ lam α) -
           (∑ lam : Fin 4, riemann4 g x lam α μ c * P_IK x σ b lam))) := by
  intro B_IK Bdot_IK P_IK W_IK dR_eff
  have hZ_coord := smoothComponent4 hZ
  have hL₀_coord := smoothComponent4 hL₀
  have hΓ_sm := contDiffOn_christoffel4 hOpen hg hdet
  have hginv_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s d) U :=
    fun s d => contDiffOn_matrix4_inv hg hdet s d
  have hR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann4 g z s r m n) U := by
    intro s r m n; unfold riemann4 Coordinate.riemann
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv4_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric4 Z g z p q) U := by
    intro p q; unfold lieDerivMetric4
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) q))
  have hB_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s d) U := by
    intro s d; dsimp only [B_IK]; unfold ikDeformB4
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm d τ).add (hA d τ)))
  have hcovB_sm : ∀ a s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_4 g B_IK z a s d) U := by
    intro a s d; unfold covDeriv11_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hB_sm s d) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam d))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a d).mul (hB_sm s lam))
  have hBdot_sm : ∀ s d : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Bdot_IK z s d) U :=
    fun s d => ContDiffOn.sum fun μ _ => (hL₀_coord μ).mul (hcovB_sm μ s d)
  have hcovSym2_sm : ∀ {S : Sym2Field4},
      (∀ p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z p q) U) →
      ∀ a p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivSym2_4 g S z a p q) U := by
    intro S hS a p q; unfold covDerivSym2_4
    exact ((contDiffOn_pderiv4_of_isOpen hOpen (hS p q) a).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a p).mul (hS lam q))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a q).mul (hS p lam))
  have hP_sm : ∀ s d a : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P_IK z s d a) U := by
    intro s d a; dsimp only [P_IK]; unfold ikCurlP4
    exact ContDiffOn.sum fun τ _ => (hginv_sm s τ).mul
      (((hcovSym2_sm hpi_sm d τ a).sub (hcovSym2_sm hpi_sm τ d a)).sub (hcovSym2_sm hA a d τ))
  have hlieR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann4 Z g z s r m n) U := by
    intro s r m n; unfold lieDerivRiemann4
    exact ((((ContDiffOn.sum fun d _ => (hZ_coord d).mul
      (contDiffOn_pderiv4_of_isOpen hOpen (hR_sm s r m n) d)).sub
      (ContDiffOn.sum fun d _ => (hR_sm d r m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord s) d))).add
      (ContDiffOn.sum fun d _ => (hR_sm s d m n).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord d) r))).add
      (ContDiffOn.sum fun d _ => (hR_sm s r d n).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord d) m))).add
      (ContDiffOn.sum fun d _ => (hR_sm s r m d).mul
        (contDiffOn_pderiv4_of_isOpen hOpen (hZ_coord d) n))
  have hBR_sm : ∀ s r m n : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_4 B_IK (riemann4 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_4
    exact (((ContDiffOn.sum fun lam _ => (hB_sm s lam).mul (hR_sm lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam n).mul (hR_sm s r m lam))
  have hW_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W_IK z s r m n) U :=
    fun s r m n => (hlieR_sm s r m n).add (hBR_sm s r m n)
  have hdR_sm : ∀ s r m n : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => dR_eff z s r m n) U :=
    fun s r m n => (hW_sm s r m n).sub (hBR_sm s r m n)
  have hcovL₀_sm : ∀ a μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_4 g L₀ z a μ) U := by
    intro a μ; unfold covDerivVec10_4 Coordinate.covariant
    exact (contDiffOn_pderiv4_of_isOpen hOpen (hL₀_coord μ) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm μ a lam).mul (hL₀_coord lam))
  have htrans := ionescu_klainerman_transport_equations hOpen hg hZ hL₀ hA hSymm hdet
    hL₀_geod hL₀_gauge hA_ode
  -- 1. ∇_{L₀} (∇_c B_IK)
  have h1 : ∀ c σ b : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g B_IK x μ c σ b =
        covDeriv11_4 g Bdot_IK x c σ b -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g B_IK x μ σ b) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * B_IK x lam b) -
           (∑ lam : Fin 4, riemann4 g x lam b μ c * B_IK x σ lam)) :=
    fun c σ b => transverse_transport_covDeriv11 hOpen hg hL₀ hB_sm hSymm hdet hx c σ b
  -- Differentiability at x
  have hL₀d (μ : Fin 4) := differentiableComponent4 hOpen hx (hL₀_coord μ)
  have hcovL₀d (a μ : Fin 4) := differentiableComponent4 hOpen hx (hcovL₀_sm a μ)
  have hBd (s d : Fin 4) := differentiableComponent4 hOpen hx (hB_sm s d)
  have hBdotd (s d : Fin 4) := differentiableComponent4 hOpen hx (hBdot_sm s d)
  have hPd (s d a : Fin 4) := differentiableComponent4 hOpen hx (hP_sm s d a)
  have hWd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hW_sm s r m n)
  have hBRd : ∀ s r m n : Fin 4,
      DifferentiableAt ℝ (fun z => endomorphAct13_4 B_IK (riemann4 g) z s r m n) x :=
    fun s r m n => ((hBR_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hdRd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hdR_sm s r m n)
  have hRd (s r m n : Fin 4) := differentiableComponent4 hOpen hx (hR_sm s r m n)
  -- 2. ∇_{L₀} (∇_c Ḃ_IK)
  have h2 : ∀ c σ ν : Fin 4,
      ∑ μ : Fin 4, L₀ x μ * covDeriv2_11_4 g Bdot_IK x μ c σ ν =
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ *
             (covDeriv13_4 g W_IK x c σ ρ μ ν -
              endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
              endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
                x σ ρ μ ν))) -
        2 * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
           covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) -
        (∑ μ : Fin 4, covDerivVec10_4 g L₀ x c μ * covDeriv11_4 g Bdot_IK x μ σ ν) +
        ∑ μ : Fin 4, L₀ x μ *
          ((∑ lam : Fin 4, riemann4 g x σ lam μ c * Bdot_IK x lam ν) -
           (∑ lam : Fin 4, riemann4 g x lam ν μ c * Bdot_IK x σ lam)) := by
    intro c σ ν
    rw [transverse_transport_covDeriv11 hOpen hg hL₀ hBdot_sm hSymm hdet hx c σ ν]
    let RHS_Bdot : Vec4 → Fin 4 → Fin 4 → ℝ := fun z s n =>
      (∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z s ρ μ n) -
      2 * (∑ μ : Fin 4, covDerivVec10_4 g L₀ z n μ * Bdot_IK z s μ)
    have hpt_rhs : ∀ z ∈ U, ∀ s n : Fin 4,
        (∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ s n) = RHS_Bdot z s n := by
      intro z hz s n
      dsimp only [RHS_Bdot, dR_eff, Bdot_IK, W_IK, B_IK]
      linarith [htrans.2.2.1 z hz s n]
    have hev_rhs : (fun z => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ σ ν) =ᶠ[nhds x]
        fun z => RHS_Bdot z σ ν := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hpt_rhs z hz σ ν
    have hcov_dR : ∀ μ ρ : Fin 4,
        covDeriv13_4 g dR_eff x c σ ρ μ ν =
          covDeriv13_4 g W_IK x c σ ρ μ ν -
          endomorphAct13_4 (fun z s l => covDeriv11_4 g B_IK z c s l) (riemann4 g) x σ ρ μ ν -
          endomorphAct13_4 B_IK (fun z s r m n => covDeriv13_4 g (riemann4 g) z c s r m n)
            x σ ρ μ ν := by
      intro μ ρ
      have hsub_cov :
          covDeriv13_4 g dR_eff x c σ ρ μ ν =
            covDeriv13_4 g W_IK x c σ ρ μ ν -
            covDeriv13_4 g (endomorphAct13_4 B_IK (riemann4 g)) x c σ ρ μ ν := by
        unfold covDeriv13_4
        dsimp only [dR_eff]
        rw [pderiv4_sub (hWd σ ρ μ ν) (hBRd σ ρ μ ν) c]
        simp only [Fin.sum_univ_four]; ring
      rw [hsub_cov, covDeriv13_endomorphAct13_eq hOpen hB_sm hR_sm hx c σ ρ μ ν]
      ring
    have hcov_congr :
        covDeriv11_4 g (fun z s n => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ s n) x c σ ν =
          covDeriv11_4 g RHS_Bdot x c σ ν := by
      unfold covDeriv11_4
      have hev' : (fun z => ∑ μ : Fin 4, L₀ z μ *
          (pderiv4 μ (fun w => Bdot_IK w σ ν) z +
           (∑ lam : Fin 4, christoffel4 g z σ μ lam * Bdot_IK z lam ν) -
           (∑ lam : Fin 4, christoffel4 g z lam μ ν * Bdot_IK z σ lam))) =ᶠ[nhds x]
          fun z => RHS_Bdot z σ ν := hev_rhs
      rw [pderiv4_congr_nhds hev' c]
      have hpt' : ∀ s n : Fin 4,
          (∑ μ : Fin 4, L₀ x μ *
            (pderiv4 μ (fun w => Bdot_IK w s n) x +
             (∑ lam : Fin 4, christoffel4 g x s μ lam * Bdot_IK x lam n) -
             (∑ lam : Fin 4, christoffel4 g x lam μ n * Bdot_IK x s lam))) =
          RHS_Bdot x s n := hpt_rhs x hx
      simp_rw [hpt']
    have hcov_RHS :
        covDeriv11_4 g (fun z s n => ∑ μ : Fin 4, L₀ z μ * covDeriv11_4 g Bdot_IK z μ s n) x c σ ν =
          (∑ μ : Fin 4, ∑ ρ : Fin 4,
            (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
             L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
             L₀ x μ * L₀ x ρ * covDeriv13_4 g dR_eff x c σ ρ μ ν)) -
          2 * (∑ μ : Fin 4,
            (covDeriv2Vec10_4 g L₀ x c ν μ * Bdot_IK x σ μ +
             covDerivVec10_4 g L₀ x ν μ * covDeriv11_4 g Bdot_IK x c σ μ)) := by
      rw [hcov_congr]
      have hRHS_open :
          covDeriv11_4 g RHS_Bdot x c σ ν =
            pderiv4 c (fun z => RHS_Bdot z σ ν) x +
            (∑ lam : Fin 4, christoffel4 g x σ c lam * RHS_Bdot x lam ν) -
            (∑ lam : Fin 4, christoffel4 g x lam c ν * RHS_Bdot x σ lam) := rfl
      rw [hRHS_open]
      have ht1_d : DifferentiableAt ℝ
          (fun z => ∑ μ : Fin 4, ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν) x :=
        DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
          ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)
      have ht2_d : DifferentiableAt ℝ
          (fun z => ∑ μ : Fin 4, covDerivVec10_4 g L₀ z ν μ * Bdot_IK z σ μ) x :=
        DifferentiableAt.fun_sum fun μ _ => (hcovL₀d ν μ).fun_mul (hBdotd σ μ)
      dsimp only [RHS_Bdot]
      rw [pderiv4_sub ht1_d ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d) c,
          pderiv4_const_mul (2 : ℝ) ht2_d c,
          pderiv4_sum univ (f := fun μ z => ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν)
            (fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
              ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)) c,
          pderiv4_sum univ (f := fun μ z => covDerivVec10_4 g L₀ z ν μ * Bdot_IK z σ μ)
            (fun μ _ => (hcovL₀d ν μ).fun_mul (hBdotd σ μ)) c]
      have hp1 :
          ∑ μ : Fin 4, pderiv4 c (fun z => ∑ ρ : Fin 4, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν) x =
            ∑ μ : Fin 4, ∑ ρ : Fin 4,
              (pderiv4 c (fun z => L₀ z μ) x * L₀ x ρ * dR_eff x σ ρ μ ν +
               L₀ x μ * pderiv4 c (fun z => L₀ z ρ) x * dR_eff x σ ρ μ ν +
               L₀ x μ * L₀ x ρ * pderiv4 c (fun z => dR_eff z σ ρ μ ν) x) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_sum univ (f := fun ρ z => L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν)
          (fun ρ _ => ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)) c]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [pderiv4_mul ((hL₀d μ).fun_mul (hL₀d ρ)) (hdRd σ ρ μ ν) c,
            pderiv4_mul (hL₀d μ) (hL₀d ρ) c]
        ring
      have hp2 :
          ∑ μ : Fin 4, pderiv4 c (fun z => covDerivVec10_4 g L₀ z ν μ * Bdot_IK z σ μ) x =
            ∑ μ : Fin 4,
              (pderiv4 c (fun z => covDerivVec10_4 g L₀ z ν μ) x * Bdot_IK x σ μ +
               covDerivVec10_4 g L₀ x ν μ * pderiv4 c (fun z => Bdot_IK z σ μ) x) :=
        Finset.sum_congr rfl fun μ _ => pderiv4_mul (hcovL₀d ν μ) (hBdotd σ μ) c
      rw [hp1, hp2]
      let dL : Vec4 → Fin 4 → Fin 4 → ℝ := covDerivVec10_4 g L₀
      change _ =
        (∑ μ : Fin 4, ∑ ρ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_4 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ * covDeriv13_4 g dR_eff x c σ ρ μ ν)) -
        2 * (∑ μ : Fin 4,
          (covDeriv11_4 g (fun z m n => dL z n m) x c μ ν * Bdot_IK x σ μ +
           dL x ν μ * covDeriv11_4 g Bdot_IK x c σ μ))
      unfold covDeriv13_4 covDeriv11_4
      -- Unfold ONLY the two c-covDerivVec10_4 factors while keeping dL opaque!
      have hdL_c : ∀ a : Fin 4, covDerivVec10_4 g L₀ x c a =
          pderiv4 c (fun z => L₀ z a) x + ∑ lam : Fin 4, christoffel4 g x a c lam * L₀ x lam :=
        fun _ => rfl
      simp_rw [hdL_c]
      dsimp only [dL]
      generalize covDerivVec10_4 g L₀ = dL_fn
      generalize dR_eff = dR_fn
      generalize Bdot_IK = Bdot_fn
      generalize christoffel4 g = Γ_fn
      simp only [Fin.sum_univ_four]
      ring
    rw [hcov_RHS]
    simp_rw [hcov_dR]
  -- 3. (1/2) ∇_{L₀} (∇_c P_IK)
  refine ⟨h1, h2, ?_⟩
  intro c σ b α
  rw [transverse_transport_covDeriv12 hOpen hg hL₀ hP_sm hSymm hdet hx c σ b α]
  let RHS_P : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun z s l a =>
    2 * (∑ μ : Fin 4, L₀ z μ * W_IK z s l μ a) +
    2 * (∑ μ : Fin 4, ∑ lam : Fin 4, L₀ z μ *
      (B_IK z lam μ * riemann4 g z s l lam a + B_IK z lam a * riemann4 g z s l μ lam)) -
    (∑ μ : Fin 4, covDerivVec10_4 g L₀ z a μ * P_IK z s l μ)
  have hpt_P : ∀ z ∈ U, ∀ s l a : Fin 4,
      (∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ s l a) = RHS_P z s l a := by
    intro z hz s l a
    dsimp only [RHS_P, P_IK, W_IK, B_IK]
    linarith [htrans.2.2.2 z hz s l a]
  have hev_P : (fun z => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ σ b α) =ᶠ[nhds x]
      fun z => RHS_P z σ b α := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact hpt_P z hz σ b α
  have hcovP_congr :
      covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ s l a)
        x c σ b α =
        covDeriv12_4 g RHS_P x c σ b α := by
    unfold covDeriv12_4
    have hev' : (fun z => ∑ μ : Fin 4, L₀ z μ *
        (pderiv4 μ (fun w => P_IK w σ b α) z +
         (∑ lam : Fin 4, christoffel4 g z σ μ lam * P_IK z lam b α) -
         (∑ lam : Fin 4, christoffel4 g z lam μ b * P_IK z σ lam α) -
         (∑ lam : Fin 4, christoffel4 g z lam μ α * P_IK z σ b lam))) =ᶠ[nhds x]
        fun z => RHS_P z σ b α := hev_P
    rw [pderiv4_congr_nhds hev' c]
    have hpt' : ∀ s l a : Fin 4,
        (∑ μ : Fin 4, L₀ x μ *
          (pderiv4 μ (fun w => P_IK w s l a) x +
           (∑ lam : Fin 4, christoffel4 g x s μ lam * P_IK x lam l a) -
           (∑ lam : Fin 4, christoffel4 g x lam μ l * P_IK x s lam a) -
           (∑ lam : Fin 4, christoffel4 g x lam μ a * P_IK x s l lam))) =
        RHS_P x s l a := hpt_P x hx
    simp_rw [hpt']
  have hcov_RHSP :
      (1 / 2 : ℝ) *
        covDeriv12_4 g (fun z s l a => ∑ μ : Fin 4, L₀ z μ * covDeriv12_4 g P_IK z μ s l a)
          x c σ b α =
        (∑ μ : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
           L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ *
            (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
             B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
             covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
             B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
        (1 / 2 : ℝ) * (∑ μ : Fin 4,
          (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
           covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) := by
    rw [hcovP_congr]
    have hRHSP_open :
        covDeriv12_4 g RHS_P x c σ b α =
          pderiv4 c (fun z => RHS_P z σ b α) x +
          (∑ lam : Fin 4, christoffel4 g x σ c lam * RHS_P x lam b α) -
          (∑ lam : Fin 4, christoffel4 g x lam c b * RHS_P x σ lam α) -
          (∑ lam : Fin 4, christoffel4 g x lam c α * RHS_P x σ b lam) := rfl
    rw [hRHSP_open]
    have ht1_d : DifferentiableAt ℝ (fun z => ∑ μ : Fin 4, L₀ z μ * W_IK z σ b μ α) x :=
      DifferentiableAt.fun_sum fun μ _ => (hL₀d μ).fun_mul (hWd σ b μ α)
    have ht2_d : DifferentiableAt ℝ
        (fun z => ∑ μ : Fin 4, ∑ lam : Fin 4, L₀ z μ *
          (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam)) x :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun lam _ =>
        (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
          ((hBd lam α).fun_mul (hRd σ b μ lam)))
    have ht3_d : DifferentiableAt ℝ
        (fun z => ∑ μ : Fin 4, covDerivVec10_4 g L₀ z α μ * P_IK z σ b μ) x :=
      DifferentiableAt.fun_sum fun μ _ => (hcovL₀d α μ).fun_mul (hPd σ b μ)
    dsimp only [RHS_P]
    rw [pderiv4_sub
          (((differentiableAt_const (2 : ℝ)).fun_mul ht1_d).fun_add
            ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d)) ht3_d c,
        pderiv4_add
          ((differentiableAt_const (2 : ℝ)).fun_mul ht1_d)
          ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d) c,
        pderiv4_const_mul (2 : ℝ) ht1_d c,
        pderiv4_const_mul (2 : ℝ) ht2_d c,
        pderiv4_sum univ (f := fun μ z => L₀ z μ * W_IK z σ b μ α)
          (fun μ _ => (hL₀d μ).fun_mul (hWd σ b μ α)) c,
        pderiv4_sum univ
          (f := fun μ z => ∑ lam : Fin 4, L₀ z μ *
            (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam))
          (fun μ _ => DifferentiableAt.fun_sum fun lam _ =>
            (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
              ((hBd lam α).fun_mul (hRd σ b μ lam)))) c,
        pderiv4_sum univ (f := fun μ z => covDerivVec10_4 g L₀ z α μ * P_IK z σ b μ)
          (fun μ _ => (hcovL₀d α μ).fun_mul (hPd σ b μ)) c]
    have hp1 :
        ∑ μ : Fin 4, pderiv4 c (fun z => L₀ z μ * W_IK z σ b μ α) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => L₀ z μ) x * W_IK x σ b μ α +
            L₀ x μ * pderiv4 c (fun z => W_IK z σ b μ α) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hL₀d μ) (hWd σ b μ α) c
    have hp2 :
        ∑ μ : Fin 4, pderiv4 c
          (fun z => ∑ lam : Fin 4, L₀ z μ *
            (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam)) x =
          ∑ μ : Fin 4, ∑ lam : Fin 4,
            (pderiv4 c (fun z => L₀ z μ) x *
              (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
             L₀ x μ *
              (pderiv4 c (fun z => B_IK z lam μ) x * riemann4 g x σ b lam α +
               B_IK x lam μ * pderiv4 c (fun z => riemann4 g z σ b lam α) x +
               pderiv4 c (fun z => B_IK z lam α) x * riemann4 g x σ b μ lam +
               B_IK x lam α * pderiv4 c (fun z => riemann4 g z σ b μ lam) x)) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_sum univ
        (f := fun lam z => L₀ z μ *
          (B_IK z lam μ * riemann4 g z σ b lam α + B_IK z lam α * riemann4 g z σ b μ lam))
        (fun lam _ => (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
          ((hBd lam α).fun_mul (hRd σ b μ lam)))) c]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [pderiv4_mul (hL₀d μ)
            (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add ((hBd lam α).fun_mul (hRd σ b μ lam))) c,
          pderiv4_add ((hBd lam μ).fun_mul (hRd σ b lam α))
            ((hBd lam α).fun_mul (hRd σ b μ lam)) c,
          pderiv4_mul (hBd lam μ) (hRd σ b lam α) c,
          pderiv4_mul (hBd lam α) (hRd σ b μ lam) c]
      ring
    have hp3 :
        ∑ μ : Fin 4, pderiv4 c (fun z => covDerivVec10_4 g L₀ z α μ * P_IK z σ b μ) x =
          ∑ μ : Fin 4, (pderiv4 c (fun z => covDerivVec10_4 g L₀ z α μ) x * P_IK x σ b μ +
            covDerivVec10_4 g L₀ x α μ * pderiv4 c (fun z => P_IK z σ b μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv4_mul (hcovL₀d α μ) (hPd σ b μ) c
    rw [hp1, hp2, hp3]
    have hpartW := covDeriv12_L0W_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (W_IK x) (fun s r m n => pderiv4 c (fun z => W_IK z s r m n) x)
      (christoffel4 g x) c σ b α
    have hpartP := covDeriv12_dLP_alg
      (covDerivVec10_4 g L₀ x) (fun a m => pderiv4 c (fun z => covDerivVec10_4 g L₀ z a m) x)
      (P_IK x) (fun s l a => pderiv4 c (fun z => P_IK z s l a) x)
      (christoffel4 g x) c σ b α
    have hpartBR1 := covDeriv12_L0BR_part1_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (B_IK x) (fun s l => pderiv4 c (fun z => B_IK z s l) x)
      (riemann4 g x) (fun s r m n => pderiv4 c (fun z => riemann4 g z s r m n) x)
      (christoffel4 g x) c σ b α
    have hpartBR2 := covDeriv12_L0BR_part2_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (B_IK x) (fun s l => pderiv4 c (fun z => B_IK z s l) x)
      (riemann4 g x) (fun s r m n => pderiv4 c (fun z => riemann4 g z s r m n) x)
      (christoffel4 g x) c σ b α
    have hsplit_lhs := covDeriv12_split_lhs_alg
      (L₀ x) (fun μ => pderiv4 c (fun z => L₀ z μ) x)
      (W_IK x) (fun s r m n => pderiv4 c (fun z => W_IK z s r m n) x)
      (riemann4 g x) (fun s r m n => pderiv4 c (fun z => riemann4 g z s r m n) x)
      (B_IK x) (fun s l => pderiv4 c (fun z => B_IK z s l) x)
      (covDerivVec10_4 g L₀ x) (fun a m => pderiv4 c (fun z => covDerivVec10_4 g L₀ z a m) x)
      (P_IK x) (fun s l a => pderiv4 c (fun z => P_IK z s l a) x)
      (christoffel4 g x) c σ b α
    rw [hsplit_lhs, hpartW, hpartBR1, hpartBR2, hpartP]
    have hmergeBR :
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * (B_IK x lam μ * riemann4 g x σ b lam α) +
           L₀ x μ *
             (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
              B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α))) +
        (∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ * (B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
             (covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
              B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) =
        ∑ μ : Fin 4, ∑ lam : Fin 4,
          (covDerivVec10_4 g L₀ x c μ *
            (B_IK x lam μ * riemann4 g x σ b lam α + B_IK x lam α * riemann4 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
             B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α +
             covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
             B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => by ring
    change (∑ μ : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * W_IK x σ b μ α +
               L₀ x μ * covDeriv13_4 g W_IK x c σ b μ α)) +
           (∑ μ : Fin 4, ∑ lam : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * (B_IK x lam μ * riemann4 g x σ b lam α) +
               L₀ x μ *
                 (covDeriv11_4 g B_IK x c lam μ * riemann4 g x σ b lam α +
                  B_IK x lam μ * covDeriv13_4 g (riemann4 g) x c σ b lam α))) +
           (∑ μ : Fin 4, ∑ lam : Fin 4,
              (covDerivVec10_4 g L₀ x c μ * (B_IK x lam α * riemann4 g x σ b μ lam) +
               L₀ x μ *
                 (covDeriv11_4 g B_IK x c lam α * riemann4 g x σ b μ lam +
                  B_IK x lam α * covDeriv13_4 g (riemann4 g) x c σ b μ lam))) -
           (1 / 2 : ℝ) * (∑ μ : Fin 4,
              (covDeriv2Vec10_4 g L₀ x c α μ * P_IK x σ b μ +
               covDerivVec10_4 g L₀ x α μ * covDeriv12_4 g P_IK x c σ b μ)) = _
    linarith [hmergeBR]
  linarith [hcov_RHSP]

end TruthMines.Results.RotatingDegenerateHawkingRigidity
