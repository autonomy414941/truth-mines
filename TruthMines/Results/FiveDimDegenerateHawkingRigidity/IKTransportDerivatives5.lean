/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKModifiedCurvatureWave5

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

/-! ### 13. Auxiliary Two-Form Gauge Propagation and First-Derivative Ionescu–Klainerman Geodesic Transport Closure -/

/-- Second covariant derivative `(∇_c ∇_ν X)^μ(x)` of a `(1, 0)` vector field `X`. -/
def covDeriv2Vec10_5 (g : Sym2Field5) (X : VecField5)
    (x : Vec5) (c ν μ : Fin 5) : ℝ :=
  covDeriv11_5 g (fun z m n => covDerivVec10_5 g X z n m) x c μ ν

/-- Second covariant derivative `(∇_μ ∇_c P)^σ_{b α}(x)` of a `(1, 2)` tensor field `P`. -/
def covDeriv2_12_5 (g : Sym2Field5) (P : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (μ c σ b α : Fin 5) : ℝ :=
  covDeriv13_5 g (fun z s d l a => covDeriv12_5 g P z d s l a) x μ σ c b α

/-- **Exact `(1, 2)` Ricci Curvature Commutator Identity**:
For any smooth symmetric nonsingular 5D metric `g` and smooth `(1, 2)` tensor field `P` on open `U`,
`(∇_μ ∇_c P)^σ_{b α} - (∇_c ∇_μ P)^σ_{b α} = ∑_λ R^σ_{λ μ c} P^λ_{b α} - ∑_λ R^λ_{b μ c} P^σ_{λ α} - ∑_λ R^λ_{α μ c} P^σ_{b λ}`. -/
theorem covDeriv2_12_ricci_comm
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {P : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hP : ∀ s l a : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P z s l a) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (μ c σ b α : Fin 5) :
    covDeriv2_12_5 g P x μ c σ b α - covDeriv2_12_5 g P x c μ σ b α =
      (∑ lam : Fin 5, riemann5 g x σ lam μ c * P x lam b α) -
      (∑ lam : Fin 5, riemann5 g x lam b μ c * P x σ lam α) -
      (∑ lam : Fin 5, riemann5 g x lam α μ c * P x σ b lam) := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hPd (s l a : Fin 5) := differentiableComponent5 hOpen hx (hP s l a)
  have hpPd (d s l a : Fin 5) := differentiablePartial5 hOpen hx (hP s l a) d
  have hΓd (s a d : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a d)
  have hp_cov12 : ∀ e d s l a : Fin 5,
      pderiv5 e (fun z => covDeriv12_5 g P z d s l a) x =
        pderiv5 e (pderiv5 d (fun z => P z s l a)) x +
        (∑ lam : Fin 5, (pderiv5 e (fun z => christoffel5 g z s d lam) x * P x lam l a +
          christoffel5 g x s d lam * pderiv5 e (fun z => P z lam l a) x)) -
        (∑ lam : Fin 5, (pderiv5 e (fun z => christoffel5 g z lam d l) x * P x s lam a +
          christoffel5 g x lam d l * pderiv5 e (fun z => P z s lam a) x)) -
        (∑ lam : Fin 5, (pderiv5 e (fun z => christoffel5 g z lam d a) x * P x s l lam +
          christoffel5 g x lam d a * pderiv5 e (fun z => P z s l lam) x)) := by
    intro e d s l a
    unfold covDeriv12_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z s d lam * P z lam l a) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd s d lam).fun_mul (hPd lam l a)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam d l * P z s lam a) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d l).fun_mul (hPd s lam a)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam d a * P z s l lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d a).fun_mul (hPd s l lam)
    rw [pderiv5_sub (((hpPd d s l a).fun_add hs1).fun_sub hs2) hs3 e,
        pderiv5_sub ((hpPd d s l a).fun_add hs1) hs2 e,
        pderiv5_add (hpPd d s l a) hs1 e,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z s d lam * P z lam l a)
          (fun lam _ => (hΓd s d lam).fun_mul (hPd lam l a)) e,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam d l * P z s lam a)
          (fun lam _ => (hΓd lam d l).fun_mul (hPd s lam a)) e,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam d a * P z s l lam)
          (fun lam _ => (hΓd lam d a).fun_mul (hPd s l lam)) e]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd s d lam) (hPd lam l a) e
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam d l) (hPd s lam a) e
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam d a) (hPd s l lam) e
  have hP_comm : pderiv5 μ (pderiv5 c (fun z => P z σ b α)) x =
      pderiv5 c (pderiv5 μ (fun z => P z σ b α)) x :=
    pderiv5_comm_of_contDiffOn hOpen (hP σ b α) hx μ c
  have hΓ_sym : ∀ lam : Fin 5, christoffel5 g x lam μ c = christoffel5 g x lam c μ :=
    fun lam => christoffel5_symm hOpen hSymm hx lam μ c
  unfold covDeriv2_12_5 covDeriv13_5
  rw [hp_cov12 μ c σ b α, hp_cov12 c μ σ b α, hP_comm]
  simp_rw [hΓ_sym]
  unfold covDeriv12_5 riemann5 Coordinate.riemann
  generalize christoffel5 g = Γ
  simp only [Fin.sum_univ_five]
  ring

/-- **Universal `(1, 1)` Covariant-Derivative Transverse Transport Identity**:
For any smooth `(1, 1)` tensor field `M` and smooth vector field `L₀` on open `U`,
`∑_μ L₀^μ (∇_μ ∇_c M)^σ_b = (∇_c (∇_{L₀} M))^σ_b - ∑_μ (∇_c L₀)^μ (∇_μ M)^σ_b + ∑_μ L₀^μ (R^σ_{λ μ c} M^λ_b - R^λ_{b μ c} M^σ_λ)`. -/
theorem transverse_transport_covDeriv11
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {L₀ : VecField5}
    {M : Vec5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hM : ∀ s l : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (c σ b : Fin 5) :
    ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g M x μ c σ b =
      covDeriv11_5 g (fun z s l => ∑ μ : Fin 5, L₀ z μ * covDeriv11_5 g M z μ s l) x c σ b -
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv11_5 g M x μ σ b) +
      ∑ μ : Fin 5, L₀ x μ *
        ((∑ lam : Fin 5, riemann5 g x σ lam μ c * M x lam b) -
         (∑ lam : Fin 5, riemann5 g x lam b μ c * M x σ lam)) := by
  have hL₀_coord := smoothComponent5 hL₀
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hcovM_sm : ∀ μ s l : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_5 g M z μ s l) U := by
    intro μ s l; unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hM s l) μ).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s μ lam).mul (hM lam l))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ l).mul (hM s lam))
  have hL₀d (μ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord μ)
  have hcovMd (μ s l : Fin 5) := differentiableComponent5 hOpen hx (hcovM_sm μ s l)
  let dM : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ := covDeriv11_5 g M
  have hleib :
      covDeriv11_5 g (fun z s l => ∑ μ : Fin 5, L₀ z μ * dM z μ s l) x c σ b =
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * dM x μ σ b) +
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g M x c μ σ b) := by
    have hp :
        pderiv5 c (fun z => ∑ μ : Fin 5, L₀ z μ * dM z μ σ b) x =
          ∑ μ : Fin 5, (pderiv5 c (fun z => L₀ z μ) x * dM x μ σ b +
            L₀ x μ * pderiv5 c (fun z => dM z μ σ b) x) := by
      rw [pderiv5_sum univ (f := fun μ z => L₀ z μ * dM z μ σ b)
        (fun μ _ => (hL₀d μ).fun_mul (hcovMd μ σ b)) c]
      refine Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hcovMd μ σ b) c
    unfold covDeriv11_5
    rw [hp]
    change (∑ μ : Fin 5, (pderiv5 c (fun z => L₀ z μ) x * dM x μ σ b +
              L₀ x μ * pderiv5 c (fun z => dM z μ σ b) x)) +
           (∑ lam : Fin 5, christoffel5 g x σ c lam * (∑ μ : Fin 5, L₀ x μ * dM x μ lam b)) -
           (∑ lam : Fin 5, christoffel5 g x lam c b * (∑ μ : Fin 5, L₀ x μ * dM x μ σ lam)) =
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * dM x μ σ b) +
      (∑ μ : Fin 5, L₀ x μ * covDeriv12_5 g (fun z s a l => dM z a s l) x c σ μ b)
    unfold covDerivVec10_5 Coordinate.covariant covDeriv12_5
    generalize christoffel5 g x = Γx
    simp only [Fin.sum_univ_five]
    ring
  have hcomm :
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g M x μ c σ b =
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g M x c μ σ b) +
        (∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * M x lam b) -
           (∑ lam : Fin 5, riemann5 g x lam b μ c * M x σ lam))) := by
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
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {L₀ : VecField5}
    {P : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hP : ∀ s l a : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P z s l a) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (c σ b α : Fin 5) :
    ∑ μ : Fin 5, L₀ x μ * covDeriv2_12_5 g P x μ c σ b α =
      covDeriv12_5 g (fun z s l a => ∑ μ : Fin 5, L₀ z μ * covDeriv12_5 g P z μ s l a) x c σ b α -
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv12_5 g P x μ σ b α) +
      ∑ μ : Fin 5, L₀ x μ *
        ((∑ lam : Fin 5, riemann5 g x σ lam μ c * P x lam b α) -
         (∑ lam : Fin 5, riemann5 g x lam b μ c * P x σ lam α) -
         (∑ lam : Fin 5, riemann5 g x lam α μ c * P x σ b lam)) := by
  have hL₀_coord := smoothComponent5 hL₀
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hcovP_sm : ∀ μ s l a : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv12_5 g P z μ s l a) U := by
    intro μ s l a; unfold covDeriv12_5
    exact (((contDiffOn_pderiv5_of_isOpen hOpen (hP s l a) μ).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s μ lam).mul (hP lam l a))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ l).mul (hP s lam a))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam μ a).mul (hP s l lam))
  have hL₀d (μ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord μ)
  have hcovPd (μ s l a : Fin 5) := differentiableComponent5 hOpen hx (hcovP_sm μ s l a)
  let dP : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ := covDeriv12_5 g P
  have hleib :
      covDeriv12_5 g (fun z s l a => ∑ μ : Fin 5, L₀ z μ * dP z μ s l a) x c σ b α =
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * dP x μ σ b α) +
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_12_5 g P x c μ σ b α) := by
    have hp :
        pderiv5 c (fun z => ∑ μ : Fin 5, L₀ z μ * dP z μ σ b α) x =
          ∑ μ : Fin 5, (pderiv5 c (fun z => L₀ z μ) x * dP x μ σ b α +
            L₀ x μ * pderiv5 c (fun z => dP z μ σ b α) x) := by
      rw [pderiv5_sum univ (f := fun μ z => L₀ z μ * dP z μ σ b α)
        (fun μ _ => (hL₀d μ).fun_mul (hcovPd μ σ b α)) c]
      refine Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hcovPd μ σ b α) c
    unfold covDeriv12_5
    rw [hp]
    change (∑ μ : Fin 5, (pderiv5 c (fun z => L₀ z μ) x * dP x μ σ b α +
              L₀ x μ * pderiv5 c (fun z => dP z μ σ b α) x)) +
           (∑ lam : Fin 5, christoffel5 g x σ c lam * (∑ μ : Fin 5, L₀ x μ * dP x μ lam b α)) -
           (∑ lam : Fin 5, christoffel5 g x lam c b * (∑ μ : Fin 5, L₀ x μ * dP x μ σ lam α)) -
           (∑ lam : Fin 5, christoffel5 g x lam c α * (∑ μ : Fin 5, L₀ x μ * dP x μ σ b lam)) =
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * dP x μ σ b α) +
      (∑ μ : Fin 5, L₀ x μ * covDeriv13_5 g (fun z s d l a => dP z d s l a) x c σ μ b α)
    unfold covDerivVec10_5 Coordinate.covariant covDeriv13_5
    generalize christoffel5 g x = Γx
    simp only [Fin.sum_univ_five]
    ring
  have hcomm :
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_12_5 g P x μ c σ b α =
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_12_5 g P x c μ σ b α) +
        (∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * P x lam b α) -
           (∑ lam : Fin 5, riemann5 g x lam b μ c * P x σ lam α) -
           (∑ lam : Fin 5, riemann5 g x lam α μ c * P x σ b lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_12_ricci_comm hOpen hg hP hSymm hdet hx μ c σ b α
    linear_combination (L₀ x μ) * hrc
  dsimp only [dP] at hleib
  linarith [hleib, hcomm]

private lemma covDeriv12_L0W_alg
    (L₀ dL₀ : Fin 5 → ℝ) (W dW : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (Γ : Fin 5 → Fin 5 → Fin 5 → ℝ) (c σ b α : Fin 5) :
    (∑ μ : Fin 5, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α)) +
    (∑ lam : Fin 5, Γ σ c lam * (∑ μ : Fin 5, L₀ μ * W lam b μ α)) -
    (∑ lam : Fin 5, Γ lam c b * (∑ μ : Fin 5, L₀ μ * W σ lam μ α)) -
    (∑ lam : Fin 5, Γ lam c α * (∑ μ : Fin 5, L₀ μ * W σ b μ lam)) =
    ∑ μ : Fin 5,
      ((dL₀ μ + ∑ lam : Fin 5, Γ μ c lam * L₀ lam) * W σ b μ α +
       L₀ μ * (dW σ b μ α +
         (∑ lam : Fin 5, Γ σ c lam * W lam b μ α) -
         (∑ lam : Fin 5, Γ lam c b * W σ lam μ α) -
         (∑ lam : Fin 5, Γ lam c μ * W σ b lam α) -
         (∑ lam : Fin 5, Γ lam c α * W σ b μ lam))) := by
  simp only [Fin.sum_univ_five]; ring

private lemma covDeriv12_dLP_alg
    (dL ddL : Fin 5 → Fin 5 → ℝ) (P dP : Fin 5 → Fin 5 → Fin 5 → ℝ)
    (Γ : Fin 5 → Fin 5 → Fin 5 → ℝ) (c σ b α : Fin 5) :
    (∑ μ : Fin 5, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
    (∑ lam : Fin 5, Γ σ c lam * (∑ μ : Fin 5, dL α μ * P lam b μ)) -
    (∑ lam : Fin 5, Γ lam c b * (∑ μ : Fin 5, dL α μ * P σ lam μ)) -
    (∑ lam : Fin 5, Γ lam c α * (∑ μ : Fin 5, dL lam μ * P σ b μ)) =
    ∑ μ : Fin 5,
      ((ddL α μ + (∑ lam : Fin 5, Γ μ c lam * dL α lam) -
        (∑ lam : Fin 5, Γ lam c α * dL lam μ)) * P σ b μ +
       dL α μ * (dP σ b μ +
         (∑ lam : Fin 5, Γ σ c lam * P lam b μ) -
         (∑ lam : Fin 5, Γ lam c b * P σ lam μ) -
         (∑ lam : Fin 5, Γ lam c μ * P σ b lam))) := by
  simp only [Fin.sum_univ_five]; ring

private lemma covDeriv12_L0BR_part1_alg
    (L₀ dL₀ : Fin 5 → ℝ) (B dB : Fin 5 → Fin 5 → ℝ)
    (R dR : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (Γ : Fin 5 → Fin 5 → Fin 5 → ℝ) (c σ b α : Fin 5) :
    (∑ μ : Fin 5, ∑ lam : Fin 5,
      (dL₀ μ * (B lam μ * R σ b lam α) +
       L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α))) +
    (∑ τ : Fin 5, Γ σ c τ * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam μ * R τ b lam α))) -
    (∑ τ : Fin 5, Γ τ c b * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam μ * R σ τ lam α))) -
    (∑ τ : Fin 5, Γ τ c α * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam μ * R σ b lam τ))) =
    ∑ μ : Fin 5, ∑ lam : Fin 5,
      ((dL₀ μ + ∑ τ : Fin 5, Γ μ c τ * L₀ τ) * (B lam μ * R σ b lam α) +
       L₀ μ *
         ((dB lam μ + (∑ τ : Fin 5, Γ lam c τ * B τ μ) - (∑ τ : Fin 5, Γ τ c μ * B lam τ)) *
            R σ b lam α +
          B lam μ *
            (dR σ b lam α +
             (∑ τ : Fin 5, Γ σ c τ * R τ b lam α) -
             (∑ τ : Fin 5, Γ τ c b * R σ τ lam α) -
             (∑ τ : Fin 5, Γ τ c lam * R σ b τ α) -
             (∑ τ : Fin 5, Γ τ c α * R σ b lam τ)))) := by
  simp only [Fin.sum_univ_five]; ring

private lemma covDeriv12_L0BR_part2_alg
    (L₀ dL₀ : Fin 5 → ℝ) (B dB : Fin 5 → Fin 5 → ℝ)
    (R dR : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (Γ : Fin 5 → Fin 5 → Fin 5 → ℝ) (c σ b α : Fin 5) :
    (∑ μ : Fin 5, ∑ lam : Fin 5,
      (dL₀ μ * (B lam α * R σ b μ lam) +
       L₀ μ * (dB lam α * R σ b μ lam + B lam α * dR σ b μ lam))) +
    (∑ τ : Fin 5, Γ σ c τ * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam α * R τ b μ lam))) -
    (∑ τ : Fin 5, Γ τ c b * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam α * R σ τ μ lam))) -
    (∑ τ : Fin 5, Γ τ c α * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam τ * R σ b μ lam))) =
    ∑ μ : Fin 5, ∑ lam : Fin 5,
      ((dL₀ μ + ∑ τ : Fin 5, Γ μ c τ * L₀ τ) * (B lam α * R σ b μ lam) +
       L₀ μ *
         ((dB lam α + (∑ τ : Fin 5, Γ lam c τ * B τ α) - (∑ τ : Fin 5, Γ τ c α * B lam τ)) *
            R σ b μ lam +
          B lam α *
            (dR σ b μ lam +
             (∑ τ : Fin 5, Γ σ c τ * R τ b μ lam) -
             (∑ τ : Fin 5, Γ τ c b * R σ τ μ lam) -
             (∑ τ : Fin 5, Γ τ c μ * R σ b τ lam) -
             (∑ τ : Fin 5, Γ τ c lam * R σ b μ τ)))) := by
  simp only [Fin.sum_univ_five]; ring

private lemma covDeriv12_split_lhs_alg
    (L₀ dL₀ : Fin 5 → ℝ)
    (W dW R dR : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (B dB dL ddL : Fin 5 → Fin 5 → ℝ)
    (P dP Γ : Fin 5 → Fin 5 → Fin 5 → ℝ) (c σ b α : Fin 5) :
    (1 / 2 : ℝ) *
      ((2 * ∑ μ : Fin 5, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α) +
        2 * ∑ μ : Fin 5, ∑ lam : Fin 5,
          (dL₀ μ * (B lam μ * R σ b lam α + B lam α * R σ b μ lam) +
           L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α +
             dB lam α * R σ b μ lam + B lam α * dR σ b μ lam)) -
        ∑ μ : Fin 5, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
       (∑ lam : Fin 5, Γ σ c lam *
         (2 * ∑ μ : Fin 5, L₀ μ * W lam b μ α +
          2 * ∑ μ : Fin 5, ∑ τ : Fin 5, L₀ μ * (B τ μ * R lam b τ α + B τ α * R lam b μ τ) -
          ∑ μ : Fin 5, dL α μ * P lam b μ)) -
       (∑ lam : Fin 5, Γ lam c b *
         (2 * ∑ μ : Fin 5, L₀ μ * W σ lam μ α +
          2 * ∑ μ : Fin 5, ∑ τ : Fin 5, L₀ μ * (B τ μ * R σ lam τ α + B τ α * R σ lam μ τ) -
          ∑ μ : Fin 5, dL α μ * P σ lam μ)) -
       (∑ lam : Fin 5, Γ lam c α *
         (2 * ∑ μ : Fin 5, L₀ μ * W σ b μ lam +
          2 * ∑ μ : Fin 5, ∑ τ : Fin 5, L₀ μ * (B τ μ * R σ b τ lam + B τ lam * R σ b μ τ) -
          ∑ μ : Fin 5, dL lam μ * P σ b μ))) =
    ((∑ μ : Fin 5, (dL₀ μ * W σ b μ α + L₀ μ * dW σ b μ α)) +
     (∑ lam : Fin 5, Γ σ c lam * (∑ μ : Fin 5, L₀ μ * W lam b μ α)) -
     (∑ lam : Fin 5, Γ lam c b * (∑ μ : Fin 5, L₀ μ * W σ lam μ α)) -
     (∑ lam : Fin 5, Γ lam c α * (∑ μ : Fin 5, L₀ μ * W σ b μ lam))) +
    ((∑ μ : Fin 5, ∑ lam : Fin 5,
       (dL₀ μ * (B lam μ * R σ b lam α) +
        L₀ μ * (dB lam μ * R σ b lam α + B lam μ * dR σ b lam α))) +
     (∑ τ : Fin 5, Γ σ c τ * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam μ * R τ b lam α))) -
     (∑ τ : Fin 5, Γ τ c b * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam μ * R σ τ lam α))) -
     (∑ τ : Fin 5, Γ τ c α * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam μ * R σ b lam τ)))) +
    ((∑ μ : Fin 5, ∑ lam : Fin 5,
       (dL₀ μ * (B lam α * R σ b μ lam) +
        L₀ μ * (dB lam α * R σ b μ lam + B lam α * dR σ b μ lam))) +
     (∑ τ : Fin 5, Γ σ c τ * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam α * R τ b μ lam))) -
     (∑ τ : Fin 5, Γ τ c b * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam α * R σ τ μ lam))) -
     (∑ τ : Fin 5, Γ τ c α * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ μ * (B lam τ * R σ b μ lam)))) -
    (1 / 2 : ℝ) *
    ((∑ μ : Fin 5, (ddL α μ * P σ b μ + dL α μ * dP σ b μ)) +
     (∑ lam : Fin 5, Γ σ c lam * (∑ μ : Fin 5, dL α μ * P lam b μ)) -
     (∑ lam : Fin 5, Γ lam c b * (∑ μ : Fin 5, dL α μ * P σ lam μ)) -
     (∑ lam : Fin 5, Γ lam c α * (∑ μ : Fin 5, dL lam μ * P σ b μ))) := by
  simp only [Fin.sum_univ_five]; ring

/-- **Complete First-Covariant-Derivative Ionescu–Klainerman Geodesic Transport System**
(`arXiv:1108.3575`, §2.1, Proposition 2.9, eq. (2.20)):
Under the hypotheses of `ionescu_klainerman_transport_equations`, the first covariant derivatives
`∇_c B_IK`, `∇_c Ḃ_IK`, and `∇_c P_IK` satisfy closed radial transport ODEs along `L₀` driven
purely algebraically by `(B_IK, ∇B_IK, Ḃ_IK, ∇Ḃ_IK, P_IK, ∇P_IK, W_IK, ∇W_IK)` with smooth
background coefficients `(L₀, ∇L₀, ∇²L₀, Riem, ∇Riem)` — closing the entire 6-component transport
hierarchy against `(W_IK, ∇W_IK)` with zero derivative loss. -/
theorem ionescu_klainerman_first_deriv_transport_equations
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z L₀ : VecField5} {A_aux : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hL₀ : ContDiffOn ℝ (⊤ : ℕ∞) L₀ U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    (hL₀_geod : ∀ z ∈ U, covDerivVec5 g L₀ L₀ z = 0)
    (hL₀_gauge : ∀ z ∈ U, ∀ β : Fin 5, ∑ μ : Fin 5, L₀ z μ * lieDerivMetric5 Z g z μ β = 0)
    (hA_ode : ∀ z ∈ U, ∀ ν τ : Fin 5,
      ∑ μ : Fin 5, L₀ z μ * covDerivSym2_5 g A_aux z μ ν τ =
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ z τ μ * lieDerivMetric5 Z g z ν μ) -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ z ν μ * lieDerivMetric5 Z g z τ μ))
    {x : Vec5} (hx : x ∈ U) :
    let B_IK := ikDeformB5 g Z A_aux
    let Bdot_IK := ikDeformBdot5 g Z L₀ A_aux
    let P_IK := ikCurlP5 g Z A_aux
    let W_IK := ikModifiedCurvature5 g Z A_aux
    let dR_eff : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
      fun z s r m n => W_IK z s r m n - endomorphAct13_5 B_IK (riemann5 g) z s r m n
    (∀ c σ b : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g B_IK x μ c σ b =
        covDeriv11_5 g Bdot_IK x c σ b -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv11_5 g B_IK x μ σ b) +
        ∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * B_IK x lam b) -
           (∑ lam : Fin 5, riemann5 g x lam b μ c * B_IK x σ lam))) ∧
    (∀ c σ ν : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g Bdot_IK x μ c σ ν =
        (∑ μ : Fin 5, ∑ ρ : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_5 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ *
             (covDeriv13_5 g W_IK x c σ ρ μ ν -
              endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z c s l) (riemann5 g) x σ ρ μ ν -
              endomorphAct13_5 B_IK (fun z s r m n => covDeriv13_5 g (riemann5 g) z c s r m n)
                x σ ρ μ ν))) -
        2 * (∑ μ : Fin 5,
          (covDeriv2Vec10_5 g L₀ x c ν μ * Bdot_IK x σ μ +
           covDerivVec10_5 g L₀ x ν μ * covDeriv11_5 g Bdot_IK x c σ μ)) -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv11_5 g Bdot_IK x μ σ ν) +
        ∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * Bdot_IK x lam ν) -
           (∑ lam : Fin 5, riemann5 g x lam ν μ c * Bdot_IK x σ lam))) ∧
    (∀ c σ b α : Fin 5,
      (1 / 2 : ℝ) * (∑ μ : Fin 5, L₀ x μ * covDeriv2_12_5 g P_IK x μ c σ b α) =
        (∑ μ : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * W_IK x σ b μ α +
           L₀ x μ * covDeriv13_5 g W_IK x c σ b μ α)) +
        (∑ μ : Fin 5, ∑ lam : Fin 5,
          (covDerivVec10_5 g L₀ x c μ *
            (B_IK x lam μ * riemann5 g x σ b lam α + B_IK x lam α * riemann5 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_5 g B_IK x c lam μ * riemann5 g x σ b lam α +
             B_IK x lam μ * covDeriv13_5 g (riemann5 g) x c σ b lam α +
             covDeriv11_5 g B_IK x c lam α * riemann5 g x σ b μ lam +
             B_IK x lam α * covDeriv13_5 g (riemann5 g) x c σ b μ lam))) -
        (1 / 2 : ℝ) * (∑ μ : Fin 5,
          (covDeriv2Vec10_5 g L₀ x c α μ * P_IK x σ b μ +
           covDerivVec10_5 g L₀ x α μ * covDeriv12_5 g P_IK x c σ b μ)) -
        (1 / 2 : ℝ) * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv12_5 g P_IK x μ σ b α) +
        (1 / 2 : ℝ) * ∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * P_IK x lam b α) -
           (∑ lam : Fin 5, riemann5 g x lam b μ c * P_IK x σ lam α) -
           (∑ lam : Fin 5, riemann5 g x lam α μ c * P_IK x σ b lam))) := by
  intro B_IK Bdot_IK P_IK W_IK dR_eff
  have hZ_coord := smoothComponent5 hZ
  have hL₀_coord := smoothComponent5 hL₀
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hginv_sm : ∀ s d : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s d) U :=
    fun s d => contDiffOn_matrix5_inv hg hdet s d
  have hR_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann5 g z s r m n) U := by
    intro s r m n; unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z p q) U := by
    intro p q; unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) q))
  have hB_sm : ∀ s d : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s d) U := by
    intro s d; dsimp only [B_IK]; unfold ikDeformB5
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm d τ).add (hA d τ)))
  have hcovB_sm : ∀ a s d : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_5 g B_IK z a s d) U := by
    intro a s d; unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hB_sm s d) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam d))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a d).mul (hB_sm s lam))
  have hBdot_sm : ∀ s d : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => Bdot_IK z s d) U :=
    fun s d => ContDiffOn.sum fun μ _ => (hL₀_coord μ).mul (hcovB_sm μ s d)
  have hcovSym2_sm : ∀ {S : Sym2Field5},
      (∀ p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z p q) U) →
      ∀ a p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivSym2_5 g S z a p q) U := by
    intro S hS a p q; unfold covDerivSym2_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hS p q) a).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a p).mul (hS lam q))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a q).mul (hS p lam))
  have hP_sm : ∀ s d a : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => P_IK z s d a) U := by
    intro s d a; dsimp only [P_IK]; unfold ikCurlP5
    exact ContDiffOn.sum fun τ _ => (hginv_sm s τ).mul
      (((hcovSym2_sm hpi_sm d τ a).sub (hcovSym2_sm hpi_sm τ d a)).sub (hcovSym2_sm hA a d τ))
  have hlieR_sm : ∀ s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivRiemann5 Z g z s r m n) U := by
    intro s r m n; unfold lieDerivRiemann5
    exact ((((ContDiffOn.sum fun d _ => (hZ_coord d).mul
      (contDiffOn_pderiv5_of_isOpen hOpen (hR_sm s r m n) d)).sub
      (ContDiffOn.sum fun d _ => (hR_sm d r m n).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) d))).add
      (ContDiffOn.sum fun d _ => (hR_sm s d m n).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord d) r))).add
      (ContDiffOn.sum fun d _ => (hR_sm s r d n).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord d) m))).add
      (ContDiffOn.sum fun d _ => (hR_sm s r m d).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord d) n))
  have hBR_sm : ∀ s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_5 B_IK (riemann5 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_5
    exact (((ContDiffOn.sum fun lam _ => (hB_sm s lam).mul (hR_sm lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam n).mul (hR_sm s r m lam))
  have hW_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => W_IK z s r m n) U :=
    fun s r m n => (hlieR_sm s r m n).add (hBR_sm s r m n)
  have hdR_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => dR_eff z s r m n) U :=
    fun s r m n => (hW_sm s r m n).sub (hBR_sm s r m n)
  have hcovL₀_sm : ∀ a μ : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDerivVec10_5 g L₀ z a μ) U := by
    intro a μ; unfold covDerivVec10_5 Coordinate.covariant
    exact (contDiffOn_pderiv5_of_isOpen hOpen (hL₀_coord μ) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm μ a lam).mul (hL₀_coord lam))
  have htrans := ionescu_klainerman_transport_equations hOpen hg hZ hL₀ hA hSymm hdet
    hL₀_geod hL₀_gauge hA_ode
  -- 1. ∇_{L₀} (∇_c B_IK)
  have h1 : ∀ c σ b : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g B_IK x μ c σ b =
        covDeriv11_5 g Bdot_IK x c σ b -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv11_5 g B_IK x μ σ b) +
        ∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * B_IK x lam b) -
           (∑ lam : Fin 5, riemann5 g x lam b μ c * B_IK x σ lam)) :=
    fun c σ b => transverse_transport_covDeriv11 hOpen hg hL₀ hB_sm hSymm hdet hx c σ b
  -- Differentiability at x
  have hL₀d (μ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord μ)
  have hcovL₀d (a μ : Fin 5) := differentiableComponent5 hOpen hx (hcovL₀_sm a μ)
  have hBd (s d : Fin 5) := differentiableComponent5 hOpen hx (hB_sm s d)
  have hBdotd (s d : Fin 5) := differentiableComponent5 hOpen hx (hBdot_sm s d)
  have hPd (s d a : Fin 5) := differentiableComponent5 hOpen hx (hP_sm s d a)
  have hWd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hW_sm s r m n)
  have hBRd : ∀ s r m n : Fin 5,
      DifferentiableAt ℝ (fun z => endomorphAct13_5 B_IK (riemann5 g) z s r m n) x :=
    fun s r m n => ((hBR_sm s r m n).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hdRd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hdR_sm s r m n)
  have hRd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hR_sm s r m n)
  -- 2. ∇_{L₀} (∇_c Ḃ_IK)
  have h2 : ∀ c σ ν : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g Bdot_IK x μ c σ ν =
        (∑ μ : Fin 5, ∑ ρ : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_5 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ *
             (covDeriv13_5 g W_IK x c σ ρ μ ν -
              endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z c s l) (riemann5 g) x σ ρ μ ν -
              endomorphAct13_5 B_IK (fun z s r m n => covDeriv13_5 g (riemann5 g) z c s r m n)
                x σ ρ μ ν))) -
        2 * (∑ μ : Fin 5,
          (covDeriv2Vec10_5 g L₀ x c ν μ * Bdot_IK x σ μ +
           covDerivVec10_5 g L₀ x ν μ * covDeriv11_5 g Bdot_IK x c σ μ)) -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x c μ * covDeriv11_5 g Bdot_IK x μ σ ν) +
        ∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ c * Bdot_IK x lam ν) -
           (∑ lam : Fin 5, riemann5 g x lam ν μ c * Bdot_IK x σ lam)) := by
    intro c σ ν
    rw [transverse_transport_covDeriv11 hOpen hg hL₀ hBdot_sm hSymm hdet hx c σ ν]
    let RHS_Bdot : Vec5 → Fin 5 → Fin 5 → ℝ := fun z s n =>
      (∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ z μ * L₀ z ρ * dR_eff z s ρ μ n) -
      2 * (∑ μ : Fin 5, covDerivVec10_5 g L₀ z n μ * Bdot_IK z s μ)
    have hpt_rhs : ∀ z ∈ U, ∀ s n : Fin 5,
        (∑ μ : Fin 5, L₀ z μ * covDeriv11_5 g Bdot_IK z μ s n) = RHS_Bdot z s n := by
      intro z hz s n
      dsimp only [RHS_Bdot, dR_eff, Bdot_IK, W_IK, B_IK]
      linarith [htrans.2.2.1 z hz s n]
    have hev_rhs : (fun z => ∑ μ : Fin 5, L₀ z μ * covDeriv11_5 g Bdot_IK z μ σ ν) =ᶠ[nhds x]
        fun z => RHS_Bdot z σ ν := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hpt_rhs z hz σ ν
    have hcov_dR : ∀ μ ρ : Fin 5,
        covDeriv13_5 g dR_eff x c σ ρ μ ν =
          covDeriv13_5 g W_IK x c σ ρ μ ν -
          endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z c s l) (riemann5 g) x σ ρ μ ν -
          endomorphAct13_5 B_IK (fun z s r m n => covDeriv13_5 g (riemann5 g) z c s r m n)
            x σ ρ μ ν := by
      intro μ ρ
      have hsub_cov :
          covDeriv13_5 g dR_eff x c σ ρ μ ν =
            covDeriv13_5 g W_IK x c σ ρ μ ν -
            covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g)) x c σ ρ μ ν := by
        unfold covDeriv13_5
        dsimp only [dR_eff]
        rw [pderiv5_sub (hWd σ ρ μ ν) (hBRd σ ρ μ ν) c]
        simp only [Fin.sum_univ_five]; ring
      rw [hsub_cov, covDeriv13_endomorphAct13_eq hOpen hB_sm hR_sm hx c σ ρ μ ν]
      ring
    have hcov_congr :
        covDeriv11_5 g (fun z s n => ∑ μ : Fin 5, L₀ z μ * covDeriv11_5 g Bdot_IK z μ s n) x c σ ν =
          covDeriv11_5 g RHS_Bdot x c σ ν := by
      unfold covDeriv11_5
      have hev' : (fun z => ∑ μ : Fin 5, L₀ z μ *
          (pderiv5 μ (fun w => Bdot_IK w σ ν) z +
           (∑ lam : Fin 5, christoffel5 g z σ μ lam * Bdot_IK z lam ν) -
           (∑ lam : Fin 5, christoffel5 g z lam μ ν * Bdot_IK z σ lam))) =ᶠ[nhds x]
          fun z => RHS_Bdot z σ ν := hev_rhs
      rw [pderiv5_congr_nhds hev' c]
      have hpt' : ∀ s n : Fin 5,
          (∑ μ : Fin 5, L₀ x μ *
            (pderiv5 μ (fun w => Bdot_IK w s n) x +
             (∑ lam : Fin 5, christoffel5 g x s μ lam * Bdot_IK x lam n) -
             (∑ lam : Fin 5, christoffel5 g x lam μ n * Bdot_IK x s lam))) =
          RHS_Bdot x s n := hpt_rhs x hx
      simp_rw [hpt']
    have hcov_RHS :
        covDeriv11_5 g (fun z s n => ∑ μ : Fin 5, L₀ z μ * covDeriv11_5 g Bdot_IK z μ s n) x c σ ν =
          (∑ μ : Fin 5, ∑ ρ : Fin 5,
            (covDerivVec10_5 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
             L₀ x μ * covDerivVec10_5 g L₀ x c ρ * dR_eff x σ ρ μ ν +
             L₀ x μ * L₀ x ρ * covDeriv13_5 g dR_eff x c σ ρ μ ν)) -
          2 * (∑ μ : Fin 5,
            (covDeriv2Vec10_5 g L₀ x c ν μ * Bdot_IK x σ μ +
             covDerivVec10_5 g L₀ x ν μ * covDeriv11_5 g Bdot_IK x c σ μ)) := by
      rw [hcov_congr]
      have hRHS_open :
          covDeriv11_5 g RHS_Bdot x c σ ν =
            pderiv5 c (fun z => RHS_Bdot z σ ν) x +
            (∑ lam : Fin 5, christoffel5 g x σ c lam * RHS_Bdot x lam ν) -
            (∑ lam : Fin 5, christoffel5 g x lam c ν * RHS_Bdot x σ lam) := rfl
      rw [hRHS_open]
      have ht1_d : DifferentiableAt ℝ
          (fun z => ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν) x :=
        DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
          ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)
      have ht2_d : DifferentiableAt ℝ
          (fun z => ∑ μ : Fin 5, covDerivVec10_5 g L₀ z ν μ * Bdot_IK z σ μ) x :=
        DifferentiableAt.fun_sum fun μ _ => (hcovL₀d ν μ).fun_mul (hBdotd σ μ)
      dsimp only [RHS_Bdot]
      rw [pderiv5_sub ht1_d ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d) c,
          pderiv5_const_mul (2 : ℝ) ht2_d c,
          pderiv5_sum univ (f := fun μ z => ∑ ρ : Fin 5, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν)
            (fun μ _ => DifferentiableAt.fun_sum fun ρ _ =>
              ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)) c,
          pderiv5_sum univ (f := fun μ z => covDerivVec10_5 g L₀ z ν μ * Bdot_IK z σ μ)
            (fun μ _ => (hcovL₀d ν μ).fun_mul (hBdotd σ μ)) c]
      have hp1 :
          ∑ μ : Fin 5, pderiv5 c (fun z => ∑ ρ : Fin 5, L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν) x =
            ∑ μ : Fin 5, ∑ ρ : Fin 5,
              (pderiv5 c (fun z => L₀ z μ) x * L₀ x ρ * dR_eff x σ ρ μ ν +
               L₀ x μ * pderiv5 c (fun z => L₀ z ρ) x * dR_eff x σ ρ μ ν +
               L₀ x μ * L₀ x ρ * pderiv5 c (fun z => dR_eff z σ ρ μ ν) x) := by
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv5_sum univ (f := fun ρ z => L₀ z μ * L₀ z ρ * dR_eff z σ ρ μ ν)
          (fun ρ _ => ((hL₀d μ).fun_mul (hL₀d ρ)).fun_mul (hdRd σ ρ μ ν)) c]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [pderiv5_mul ((hL₀d μ).fun_mul (hL₀d ρ)) (hdRd σ ρ μ ν) c,
            pderiv5_mul (hL₀d μ) (hL₀d ρ) c]
        ring
      have hp2 :
          ∑ μ : Fin 5, pderiv5 c (fun z => covDerivVec10_5 g L₀ z ν μ * Bdot_IK z σ μ) x =
            ∑ μ : Fin 5,
              (pderiv5 c (fun z => covDerivVec10_5 g L₀ z ν μ) x * Bdot_IK x σ μ +
               covDerivVec10_5 g L₀ x ν μ * pderiv5 c (fun z => Bdot_IK z σ μ) x) :=
        Finset.sum_congr rfl fun μ _ => pderiv5_mul (hcovL₀d ν μ) (hBdotd σ μ) c
      rw [hp1, hp2]
      let dL : Vec5 → Fin 5 → Fin 5 → ℝ := covDerivVec10_5 g L₀
      change _ =
        (∑ μ : Fin 5, ∑ ρ : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * L₀ x ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * covDerivVec10_5 g L₀ x c ρ * dR_eff x σ ρ μ ν +
           L₀ x μ * L₀ x ρ * covDeriv13_5 g dR_eff x c σ ρ μ ν)) -
        2 * (∑ μ : Fin 5,
          (covDeriv11_5 g (fun z m n => dL z n m) x c μ ν * Bdot_IK x σ μ +
           dL x ν μ * covDeriv11_5 g Bdot_IK x c σ μ))
      unfold covDeriv13_5 covDeriv11_5
      -- Unfold ONLY the two c-covDerivVec10_5 factors while keeping dL opaque!
      have hdL_c : ∀ a : Fin 5, covDerivVec10_5 g L₀ x c a =
          pderiv5 c (fun z => L₀ z a) x + ∑ lam : Fin 5, christoffel5 g x a c lam * L₀ x lam :=
        fun _ => rfl
      simp_rw [hdL_c]
      dsimp only [dL]
      generalize covDerivVec10_5 g L₀ = dL_fn
      generalize dR_eff = dR_fn
      generalize Bdot_IK = Bdot_fn
      generalize christoffel5 g = Γ_fn
      simp only [Fin.sum_univ_five]
      ring
    rw [hcov_RHS]
    simp_rw [hcov_dR]
  -- 3. (1/2) ∇_{L₀} (∇_c P_IK)
  refine ⟨h1, h2, ?_⟩
  intro c σ b α
  rw [transverse_transport_covDeriv12 hOpen hg hL₀ hP_sm hSymm hdet hx c σ b α]
  let RHS_P : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ := fun z s l a =>
    2 * (∑ μ : Fin 5, L₀ z μ * W_IK z s l μ a) +
    2 * (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ z μ *
      (B_IK z lam μ * riemann5 g z s l lam a + B_IK z lam a * riemann5 g z s l μ lam)) -
    (∑ μ : Fin 5, covDerivVec10_5 g L₀ z a μ * P_IK z s l μ)
  have hpt_P : ∀ z ∈ U, ∀ s l a : Fin 5,
      (∑ μ : Fin 5, L₀ z μ * covDeriv12_5 g P_IK z μ s l a) = RHS_P z s l a := by
    intro z hz s l a
    dsimp only [RHS_P, P_IK, W_IK, B_IK]
    linarith [htrans.2.2.2 z hz s l a]
  have hev_P : (fun z => ∑ μ : Fin 5, L₀ z μ * covDeriv12_5 g P_IK z μ σ b α) =ᶠ[nhds x]
      fun z => RHS_P z σ b α := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact hpt_P z hz σ b α
  have hcovP_congr :
      covDeriv12_5 g (fun z s l a => ∑ μ : Fin 5, L₀ z μ * covDeriv12_5 g P_IK z μ s l a)
        x c σ b α =
        covDeriv12_5 g RHS_P x c σ b α := by
    unfold covDeriv12_5
    have hev' : (fun z => ∑ μ : Fin 5, L₀ z μ *
        (pderiv5 μ (fun w => P_IK w σ b α) z +
         (∑ lam : Fin 5, christoffel5 g z σ μ lam * P_IK z lam b α) -
         (∑ lam : Fin 5, christoffel5 g z lam μ b * P_IK z σ lam α) -
         (∑ lam : Fin 5, christoffel5 g z lam μ α * P_IK z σ b lam))) =ᶠ[nhds x]
        fun z => RHS_P z σ b α := hev_P
    rw [pderiv5_congr_nhds hev' c]
    have hpt' : ∀ s l a : Fin 5,
        (∑ μ : Fin 5, L₀ x μ *
          (pderiv5 μ (fun w => P_IK w s l a) x +
           (∑ lam : Fin 5, christoffel5 g x s μ lam * P_IK x lam l a) -
           (∑ lam : Fin 5, christoffel5 g x lam μ l * P_IK x s lam a) -
           (∑ lam : Fin 5, christoffel5 g x lam μ a * P_IK x s l lam))) =
        RHS_P x s l a := hpt_P x hx
    simp_rw [hpt']
  have hcov_RHSP :
      (1 / 2 : ℝ) *
        covDeriv12_5 g (fun z s l a => ∑ μ : Fin 5, L₀ z μ * covDeriv12_5 g P_IK z μ s l a)
          x c σ b α =
        (∑ μ : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * W_IK x σ b μ α +
           L₀ x μ * covDeriv13_5 g W_IK x c σ b μ α)) +
        (∑ μ : Fin 5, ∑ lam : Fin 5,
          (covDerivVec10_5 g L₀ x c μ *
            (B_IK x lam μ * riemann5 g x σ b lam α + B_IK x lam α * riemann5 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_5 g B_IK x c lam μ * riemann5 g x σ b lam α +
             B_IK x lam μ * covDeriv13_5 g (riemann5 g) x c σ b lam α +
             covDeriv11_5 g B_IK x c lam α * riemann5 g x σ b μ lam +
             B_IK x lam α * covDeriv13_5 g (riemann5 g) x c σ b μ lam))) -
        (1 / 2 : ℝ) * (∑ μ : Fin 5,
          (covDeriv2Vec10_5 g L₀ x c α μ * P_IK x σ b μ +
           covDerivVec10_5 g L₀ x α μ * covDeriv12_5 g P_IK x c σ b μ)) := by
    rw [hcovP_congr]
    have hRHSP_open :
        covDeriv12_5 g RHS_P x c σ b α =
          pderiv5 c (fun z => RHS_P z σ b α) x +
          (∑ lam : Fin 5, christoffel5 g x σ c lam * RHS_P x lam b α) -
          (∑ lam : Fin 5, christoffel5 g x lam c b * RHS_P x σ lam α) -
          (∑ lam : Fin 5, christoffel5 g x lam c α * RHS_P x σ b lam) := rfl
    rw [hRHSP_open]
    have ht1_d : DifferentiableAt ℝ (fun z => ∑ μ : Fin 5, L₀ z μ * W_IK z σ b μ α) x :=
      DifferentiableAt.fun_sum fun μ _ => (hL₀d μ).fun_mul (hWd σ b μ α)
    have ht2_d : DifferentiableAt ℝ
        (fun z => ∑ μ : Fin 5, ∑ lam : Fin 5, L₀ z μ *
          (B_IK z lam μ * riemann5 g z σ b lam α + B_IK z lam α * riemann5 g z σ b μ lam)) x :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun lam _ =>
        (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
          ((hBd lam α).fun_mul (hRd σ b μ lam)))
    have ht3_d : DifferentiableAt ℝ
        (fun z => ∑ μ : Fin 5, covDerivVec10_5 g L₀ z α μ * P_IK z σ b μ) x :=
      DifferentiableAt.fun_sum fun μ _ => (hcovL₀d α μ).fun_mul (hPd σ b μ)
    dsimp only [RHS_P]
    rw [pderiv5_sub
          (((differentiableAt_const (2 : ℝ)).fun_mul ht1_d).fun_add
            ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d)) ht3_d c,
        pderiv5_add
          ((differentiableAt_const (2 : ℝ)).fun_mul ht1_d)
          ((differentiableAt_const (2 : ℝ)).fun_mul ht2_d) c,
        pderiv5_const_mul (2 : ℝ) ht1_d c,
        pderiv5_const_mul (2 : ℝ) ht2_d c,
        pderiv5_sum univ (f := fun μ z => L₀ z μ * W_IK z σ b μ α)
          (fun μ _ => (hL₀d μ).fun_mul (hWd σ b μ α)) c,
        pderiv5_sum univ
          (f := fun μ z => ∑ lam : Fin 5, L₀ z μ *
            (B_IK z lam μ * riemann5 g z σ b lam α + B_IK z lam α * riemann5 g z σ b μ lam))
          (fun μ _ => DifferentiableAt.fun_sum fun lam _ =>
            (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
              ((hBd lam α).fun_mul (hRd σ b μ lam)))) c,
        pderiv5_sum univ (f := fun μ z => covDerivVec10_5 g L₀ z α μ * P_IK z σ b μ)
          (fun μ _ => (hcovL₀d α μ).fun_mul (hPd σ b μ)) c]
    have hp1 :
        ∑ μ : Fin 5, pderiv5 c (fun z => L₀ z μ * W_IK z σ b μ α) x =
          ∑ μ : Fin 5, (pderiv5 c (fun z => L₀ z μ) x * W_IK x σ b μ α +
            L₀ x μ * pderiv5 c (fun z => W_IK z σ b μ α) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hWd σ b μ α) c
    have hp2 :
        ∑ μ : Fin 5, pderiv5 c
          (fun z => ∑ lam : Fin 5, L₀ z μ *
            (B_IK z lam μ * riemann5 g z σ b lam α + B_IK z lam α * riemann5 g z σ b μ lam)) x =
          ∑ μ : Fin 5, ∑ lam : Fin 5,
            (pderiv5 c (fun z => L₀ z μ) x *
              (B_IK x lam μ * riemann5 g x σ b lam α + B_IK x lam α * riemann5 g x σ b μ lam) +
             L₀ x μ *
              (pderiv5 c (fun z => B_IK z lam μ) x * riemann5 g x σ b lam α +
               B_IK x lam μ * pderiv5 c (fun z => riemann5 g z σ b lam α) x +
               pderiv5 c (fun z => B_IK z lam α) x * riemann5 g x σ b μ lam +
               B_IK x lam α * pderiv5 c (fun z => riemann5 g z σ b μ lam) x)) := by
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv5_sum univ
        (f := fun lam z => L₀ z μ *
          (B_IK z lam μ * riemann5 g z σ b lam α + B_IK z lam α * riemann5 g z σ b μ lam))
        (fun lam _ => (hL₀d μ).fun_mul (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add
          ((hBd lam α).fun_mul (hRd σ b μ lam)))) c]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [pderiv5_mul (hL₀d μ)
            (((hBd lam μ).fun_mul (hRd σ b lam α)).fun_add ((hBd lam α).fun_mul (hRd σ b μ lam))) c,
          pderiv5_add ((hBd lam μ).fun_mul (hRd σ b lam α))
            ((hBd lam α).fun_mul (hRd σ b μ lam)) c,
          pderiv5_mul (hBd lam μ) (hRd σ b lam α) c,
          pderiv5_mul (hBd lam α) (hRd σ b μ lam) c]
      ring
    have hp3 :
        ∑ μ : Fin 5, pderiv5 c (fun z => covDerivVec10_5 g L₀ z α μ * P_IK z σ b μ) x =
          ∑ μ : Fin 5, (pderiv5 c (fun z => covDerivVec10_5 g L₀ z α μ) x * P_IK x σ b μ +
            covDerivVec10_5 g L₀ x α μ * pderiv5 c (fun z => P_IK z σ b μ) x) :=
      Finset.sum_congr rfl fun μ _ => pderiv5_mul (hcovL₀d α μ) (hPd σ b μ) c
    rw [hp1, hp2, hp3]
    have hpartW := covDeriv12_L0W_alg
      (L₀ x) (fun μ => pderiv5 c (fun z => L₀ z μ) x)
      (W_IK x) (fun s r m n => pderiv5 c (fun z => W_IK z s r m n) x)
      (christoffel5 g x) c σ b α
    have hpartP := covDeriv12_dLP_alg
      (covDerivVec10_5 g L₀ x) (fun a m => pderiv5 c (fun z => covDerivVec10_5 g L₀ z a m) x)
      (P_IK x) (fun s l a => pderiv5 c (fun z => P_IK z s l a) x)
      (christoffel5 g x) c σ b α
    have hpartBR1 := covDeriv12_L0BR_part1_alg
      (L₀ x) (fun μ => pderiv5 c (fun z => L₀ z μ) x)
      (B_IK x) (fun s l => pderiv5 c (fun z => B_IK z s l) x)
      (riemann5 g x) (fun s r m n => pderiv5 c (fun z => riemann5 g z s r m n) x)
      (christoffel5 g x) c σ b α
    have hpartBR2 := covDeriv12_L0BR_part2_alg
      (L₀ x) (fun μ => pderiv5 c (fun z => L₀ z μ) x)
      (B_IK x) (fun s l => pderiv5 c (fun z => B_IK z s l) x)
      (riemann5 g x) (fun s r m n => pderiv5 c (fun z => riemann5 g z s r m n) x)
      (christoffel5 g x) c σ b α
    have hsplit_lhs := covDeriv12_split_lhs_alg
      (L₀ x) (fun μ => pderiv5 c (fun z => L₀ z μ) x)
      (W_IK x) (fun s r m n => pderiv5 c (fun z => W_IK z s r m n) x)
      (riemann5 g x) (fun s r m n => pderiv5 c (fun z => riemann5 g z s r m n) x)
      (B_IK x) (fun s l => pderiv5 c (fun z => B_IK z s l) x)
      (covDerivVec10_5 g L₀ x) (fun a m => pderiv5 c (fun z => covDerivVec10_5 g L₀ z a m) x)
      (P_IK x) (fun s l a => pderiv5 c (fun z => P_IK z s l a) x)
      (christoffel5 g x) c σ b α
    rw [hsplit_lhs, hpartW, hpartBR1, hpartBR2, hpartP]
    have hmergeBR :
        (∑ μ : Fin 5, ∑ lam : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * (B_IK x lam μ * riemann5 g x σ b lam α) +
           L₀ x μ *
             (covDeriv11_5 g B_IK x c lam μ * riemann5 g x σ b lam α +
              B_IK x lam μ * covDeriv13_5 g (riemann5 g) x c σ b lam α))) +
        (∑ μ : Fin 5, ∑ lam : Fin 5,
          (covDerivVec10_5 g L₀ x c μ * (B_IK x lam α * riemann5 g x σ b μ lam) +
           L₀ x μ *
             (covDeriv11_5 g B_IK x c lam α * riemann5 g x σ b μ lam +
              B_IK x lam α * covDeriv13_5 g (riemann5 g) x c σ b μ lam))) =
        ∑ μ : Fin 5, ∑ lam : Fin 5,
          (covDerivVec10_5 g L₀ x c μ *
            (B_IK x lam μ * riemann5 g x σ b lam α + B_IK x lam α * riemann5 g x σ b μ lam) +
           L₀ x μ *
            (covDeriv11_5 g B_IK x c lam μ * riemann5 g x σ b lam α +
             B_IK x lam μ * covDeriv13_5 g (riemann5 g) x c σ b lam α +
             covDeriv11_5 g B_IK x c lam α * riemann5 g x σ b μ lam +
             B_IK x lam α * covDeriv13_5 g (riemann5 g) x c σ b μ lam)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => by ring
    change (∑ μ : Fin 5,
              (covDerivVec10_5 g L₀ x c μ * W_IK x σ b μ α +
               L₀ x μ * covDeriv13_5 g W_IK x c σ b μ α)) +
           (∑ μ : Fin 5, ∑ lam : Fin 5,
              (covDerivVec10_5 g L₀ x c μ * (B_IK x lam μ * riemann5 g x σ b lam α) +
               L₀ x μ *
                 (covDeriv11_5 g B_IK x c lam μ * riemann5 g x σ b lam α +
                  B_IK x lam μ * covDeriv13_5 g (riemann5 g) x c σ b lam α))) +
           (∑ μ : Fin 5, ∑ lam : Fin 5,
              (covDerivVec10_5 g L₀ x c μ * (B_IK x lam α * riemann5 g x σ b μ lam) +
               L₀ x μ *
                 (covDeriv11_5 g B_IK x c lam α * riemann5 g x σ b μ lam +
                  B_IK x lam α * covDeriv13_5 g (riemann5 g) x c σ b μ lam))) -
           (1 / 2 : ℝ) * (∑ μ : Fin 5,
              (covDeriv2Vec10_5 g L₀ x c α μ * P_IK x σ b μ +
               covDerivVec10_5 g L₀ x α μ * covDeriv12_5 g P_IK x c σ b μ)) = _
    linarith [hmergeBR]
  linarith [hcov_RHSP]


end TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
