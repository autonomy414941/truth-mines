/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKLinearizedWave5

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

/-- Ionescu–Klainerman `(1, 1)` auxiliary deformation tensor
`B_IK^σ_b = (1/2) g^{στ} ((ℒ_Z g)_{bτ} + A_aux_{bτ})` (`arXiv:1108.3575`, Definition 2.3, second
index raised). -/
def ikDeformB5 (g : Sym2Field5) (Z : VecField5) (A_aux : Sym2Field5)
    (x : Vec5) (σ b : Fin 5) : ℝ :=
  (1 / 2 : ℝ) * ∑ τ : Fin 5, (g x)⁻¹ σ τ * (lieDerivMetric5 Z g x b τ + A_aux x b τ)

/-- Ionescu–Klainerman `(1, 2)` torsion-adjusted deformation curl tensor
`P_IK^σ_{bα} = g^{στ} (∇_b (ℒ_Z g)_{τα} - ∇_τ (ℒ_Z g)_{bα} - ∇_α A_aux_{bτ})`
(`arXiv:1108.3575`, Definition 2.3, middle index `τ` raised to `σ`). -/
def ikCurlP5 (g : Sym2Field5) (Z : VecField5) (A_aux : Sym2Field5)
    (x : Vec5) (σ b α : Fin 5) : ℝ :=
  ∑ τ : Fin 5, (g x)⁻¹ σ τ *
    (covDerivSym2_5 g (lieDerivMetric5 Z g) x b τ α -
     covDerivSym2_5 g (lieDerivMetric5 Z g) x τ b α -
     covDerivSym2_5 g A_aux x α b τ)

/-- Ionescu–Klainerman modified `(1, 3)` Weyl-curvature deformation tensor
`W_IK = ℒ_Z Riem + B_IK ⊙ Riem` (`arXiv:1108.3575`, Definition 2.3 & Lemma 2.8, `(1, 3)` form). -/
def ikModifiedCurvature5 (g : Sym2Field5) (Z : VecField5) (A_aux : Sym2Field5)
    (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  lieDerivRiemann5 Z g x σ ρ μ ν +
  ((∑ lam : Fin 5, ikDeformB5 g Z A_aux x σ lam * riemann5 g x lam ρ μ ν) -
   (∑ lam : Fin 5, ikDeformB5 g Z A_aux x lam ρ * riemann5 g x σ lam μ ν) -
   (∑ lam : Fin 5, ikDeformB5 g Z A_aux x lam μ * riemann5 g x σ ρ lam ν) -
   (∑ lam : Fin 5, ikDeformB5 g Z A_aux x lam ν * riemann5 g x σ ρ μ lam))

/-- **Ionescu–Klainerman Palatini Second-Derivative Cancellation Identity**
(`arXiv:1108.3575`, §2.1, Proof of Lemma 2.4 & Lemma 2.8):
For any smooth `(0, 2)` auxiliary 2-form/tensor `A_aux` on `U`,
`(ℒ_Z Γ)^σ_{α b} - (∇_α B_IK)^σ_b = (1/2) P_IK^σ_{b α}`, eliminating all second derivatives of
`(ℒ_Z g, A_aux)` from `□_g W_IK` into first covariant derivatives of `P_IK`. -/
theorem ionescu_klainerman_palatini_cancellation
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5} {A_aux : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (σ α b : Fin 5) :
    lieDerivChristoffel5 Z g x σ α b -
      covDeriv11_5 g (ikDeformB5 g Z A_aux) x α σ b =
    (1 / 2 : ℝ) * ikCurlP5 g Z A_aux x σ b α := by
  have hZ_coord := smoothComponent5 hZ
  have hpi_sm : ∀ p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z p q) U := by
    intro p q; unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) q))
  have hgid (p q : Fin 5) := differentiableComponent5 hOpen hx (contDiffOn_matrix5_inv hg hdet p q)
  have hpid (p q : Fin 5) := differentiableComponent5 hOpen hx (hpi_sm p q)
  have hAd (p q : Fin 5) := differentiableComponent5 hOpen hx (hA p q)
  have hp_B :
      pderiv5 α (fun z => ikDeformB5 g Z A_aux z σ b) x =
        (1 / 2 : ℝ) * ∑ τ : Fin 5,
          (pderiv5 α (fun z => (g z)⁻¹ σ τ) x * (lieDerivMetric5 Z g x b τ + A_aux x b τ) +
           (g x)⁻¹ σ τ * (pderiv5 α (fun z => lieDerivMetric5 Z g z b τ) x +
             pderiv5 α (fun z => A_aux z b τ) x)) := by
    unfold ikDeformB5
    have hsum_d : DifferentiableAt ℝ
        (fun z => ∑ τ : Fin 5, (g z)⁻¹ σ τ * (lieDerivMetric5 Z g z b τ + A_aux z b τ)) x :=
      DifferentiableAt.fun_sum fun τ _ => (hgid σ τ).fun_mul ((hpid b τ).fun_add (hAd b τ))
    rw [pderiv5_const_mul (1 / 2 : ℝ) hsum_d α,
        pderiv5_sum univ (f := fun τ z => (g z)⁻¹ σ τ * (lieDerivMetric5 Z g z b τ + A_aux z b τ))
          (fun τ _ => (hgid σ τ).fun_mul ((hpid b τ).fun_add (hAd b τ))) α]
    congr 1
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [pderiv5_mul (hgid σ τ) ((hpid b τ).fun_add (hAd b τ)) α,
        pderiv5_add (hpid b τ) (hAd b τ) α]
  have hcov_pi_sym : ∀ d p q : Fin 5,
      covDerivSym2_5 g (lieDerivMetric5 Z g) x d p q =
        covDerivSym2_5 g (lieDerivMetric5 Z g) x d q p := by
    intro d p q
    unfold covDerivSym2_5
    have hev : (fun z => lieDerivMetric5 Z g z p q) =ᶠ[nhds x]
        fun z => lieDerivMetric5 Z g z q p := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact lieDerivMetric5_symm hOpen hSymm hz p q
    rw [pderiv5_congr_nhds hev d]
    have hs1 : ∑ lam : Fin 5, christoffel5 g x lam d p * lieDerivMetric5 Z g x lam q =
        ∑ lam : Fin 5, christoffel5 g x lam d p * lieDerivMetric5 Z g x q lam := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric5_symm hOpen hSymm hx lam q]
    have hs2 : ∑ lam : Fin 5, christoffel5 g x lam d q * lieDerivMetric5 Z g x p lam =
        ∑ lam : Fin 5, christoffel5 g x lam d q * lieDerivMetric5 Z g x lam p := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric5_symm hOpen hSymm hx p lam]
    linarith
  rw [lieDerivChristoffel5_eq_palatini hOpen hg hZ hSymm hdet hx σ α b]
  have hcovB_eq :
      covDeriv11_5 g (ikDeformB5 g Z A_aux) x α σ b =
        (1 / 2 : ℝ) * ∑ τ : Fin 5, (g x)⁻¹ σ τ *
          (covDerivSym2_5 g (lieDerivMetric5 Z g) x α b τ +
           covDerivSym2_5 g A_aux x α b τ) := by
    unfold covDeriv11_5
    rw [hp_B]
    simp_rw [pderiv5_inv_metric5_eq hOpen hg hSymm hdet hx α σ _]
    unfold ikDeformB5 covDerivSym2_5
    generalize christoffel5 g = Γ
    simp only [Fin.sum_univ_five]
    ring
  rw [hcovB_eq]
  unfold ikCurlP5
  have hpal_sym :
      ∑ τ : Fin 5, (g x)⁻¹ σ τ *
        (covDerivSym2_5 g (lieDerivMetric5 Z g) x α b τ +
         covDerivSym2_5 g (lieDerivMetric5 Z g) x b α τ -
         covDerivSym2_5 g (lieDerivMetric5 Z g) x τ α b) =
      ∑ τ : Fin 5, (g x)⁻¹ σ τ *
        (covDerivSym2_5 g (lieDerivMetric5 Z g) x α b τ +
         covDerivSym2_5 g (lieDerivMetric5 Z g) x b τ α -
         covDerivSym2_5 g (lieDerivMetric5 Z g) x τ b α) := by
    refine Finset.sum_congr rfl fun τ _ => by
      rw [hcov_pi_sym b α τ, hcov_pi_sym τ α b]
  rw [hpal_sym]
  simp only [Fin.sum_univ_five]
  ring

/-! ### 12. Closed Derivative-Loss-Free Ionescu–Klainerman Wave–Transport System and All-Order Jet Propagation -/

/-- `(1, 1)` endomorphism action `(M ⊙ T)^σ_{ρμν}` on a `(1, 3)` tensor `T`. -/
def endomorphAct13_5
    (M : Vec5 → Fin 5 → Fin 5 → ℝ)
    (T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (σ ρ μ ν : Fin 5) : ℝ :=
  (∑ lam : Fin 5, M x σ lam * T x lam ρ μ ν) -
  (∑ lam : Fin 5, M x lam ρ * T x σ lam μ ν) -
  (∑ lam : Fin 5, M x lam μ * T x σ ρ lam ν) -
  (∑ lam : Fin 5, M x lam ν * T x σ ρ μ lam)

/-- Second covariant derivative `(∇_β ∇_α M)^σ_b(x)` of a `(1, 1)` tensor field `M`. -/
def covDeriv2_11_5 (g : Sym2Field5) (M : Vec5 → Fin 5 → Fin 5 → ℝ)
    (x : Vec5) (β α σ b : Fin 5) : ℝ :=
  covDeriv12_5 g (fun z s a l => covDeriv11_5 g M z a s l) x β σ α b

/-- Radial covariant derivative `Ḃ_IK^σ_b = ∑_μ L₀^μ (∇_μ B_IK)^σ_b` of the Ionescu–Klainerman
auxiliary deformation tensor `B_IK` along `L₀` (`arXiv:1108.3575`, Proposition 2.9). -/
def ikDeformBdot5 (g : Sym2Field5) (Z L₀ : VecField5) (A_aux : Sym2Field5)
    (x : Vec5) (σ b : Fin 5) : ℝ :=
  ∑ μ : Fin 5, L₀ x μ * covDeriv11_5 g (ikDeformB5 g Z A_aux) x μ σ b

lemma ikModifiedCurvature5_eq_add_endomorphAct13
    (g : Sym2Field5) (Z : VecField5) (A_aux : Sym2Field5)
    (x : Vec5) (σ ρ μ ν : Fin 5) :
    ikModifiedCurvature5 g Z A_aux x σ ρ μ ν =
      lieDerivRiemann5 Z g x σ ρ μ ν +
      endomorphAct13_5 (ikDeformB5 g Z A_aux) (riemann5 g) x σ ρ μ ν := rfl

/-- **Exact `(1, 1)` Ricci Curvature Commutator Identity**:
For any smooth symmetric nonsingular 5D metric `g` and smooth `(1, 1)` tensor field `M` on open `U`,
`(∇_μ ∇_α M)^σ_b - (∇_α ∇_μ M)^σ_b = ∑_λ R^σ_{λ μ α} M^λ_b - ∑_λ R^λ_{b μ α} M^σ_λ`. -/
theorem covDeriv2_11_ricci_comm
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {M : Vec5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hM : ∀ s b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s b) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (μ α σ b : Fin 5) :
    covDeriv2_11_5 g M x μ α σ b - covDeriv2_11_5 g M x α μ σ b =
      (∑ lam : Fin 5, riemann5 g x σ lam μ α * M x lam b) -
      (∑ lam : Fin 5, riemann5 g x lam b μ α * M x σ lam) := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hMd (s c : Fin 5) := differentiableComponent5 hOpen hx (hM s c)
  have hpMd (d s c : Fin 5) := differentiablePartial5 hOpen hx (hM s c) d
  have hΓd (s a c : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a c)
  have hp_cov11 : ∀ c d s l : Fin 5,
      pderiv5 c (fun z => covDeriv11_5 g M z d s l) x =
        pderiv5 c (pderiv5 d (fun z => M z s l)) x +
        (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z s d lam) x * M x lam l +
          christoffel5 g x s d lam * pderiv5 c (fun z => M z lam l) x)) -
        (∑ lam : Fin 5, (pderiv5 c (fun z => christoffel5 g z lam d l) x * M x s lam +
          christoffel5 g x lam d l * pderiv5 c (fun z => M z s lam) x)) := by
    intro c d s l
    unfold covDeriv11_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z s d lam * M z lam l) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd s d lam).fun_mul (hMd lam l)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, christoffel5 g z lam d l * M z s lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hΓd lam d l).fun_mul (hMd s lam)
    rw [pderiv5_sub ((hpMd d s l).fun_add hs1) hs2 c,
        pderiv5_add (hpMd d s l) hs1 c,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z s d lam * M z lam l)
          (fun lam _ => (hΓd s d lam).fun_mul (hMd lam l)) c,
        pderiv5_sum univ (f := fun lam z => christoffel5 g z lam d l * M z s lam)
          (fun lam _ => (hΓd lam d l).fun_mul (hMd s lam)) c]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd s d lam) (hMd lam l) c
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hΓd lam d l) (hMd s lam) c
  have hM_comm : pderiv5 μ (pderiv5 α (fun z => M z σ b)) x =
      pderiv5 α (pderiv5 μ (fun z => M z σ b)) x :=
    pderiv5_comm_of_contDiffOn hOpen (hM σ b) hx μ α
  have hΓ_sym : ∀ lam : Fin 5, christoffel5 g x lam μ α = christoffel5 g x lam α μ :=
    fun lam => christoffel5_symm hOpen hSymm hx lam μ α
  unfold covDeriv2_11_5 covDeriv12_5
  rw [hp_cov11 μ α σ b, hp_cov11 α μ σ b, hM_comm]
  simp_rw [hΓ_sym]
  unfold covDeriv11_5 riemann5 Coordinate.riemann
  generalize christoffel5 g = Γ
  simp only [Fin.sum_univ_five]
  ring

/-- **First Covariant Leibniz Rule for `endomorphAct13_5`**:
`∇_α (M ⊙ T) = (∇_α M) ⊙ T + M ⊙ (∇_α T)`. -/
theorem covDeriv13_endomorphAct13_eq
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {M : Vec5 → Fin 5 → Fin 5 → ℝ}
    {T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hM : ∀ s l : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hT : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    {x : Vec5} (hx : x ∈ U) (α σ ρ μ ν : Fin 5) :
    covDeriv13_5 g (endomorphAct13_5 M T) x α σ ρ μ ν =
      endomorphAct13_5 (fun z s l => covDeriv11_5 g M z α s l) T x σ ρ μ ν +
      endomorphAct13_5 M (fun z s r m n => covDeriv13_5 g T z α s r m n) x σ ρ μ ν := by
  have hMd (s l : Fin 5) := differentiableComponent5 hOpen hx (hM s l)
  have hTd (s r m n : Fin 5) := differentiableComponent5 hOpen hx (hT s r m n)
  have hp_act :
      pderiv5 α (fun z => endomorphAct13_5 M T z σ ρ μ ν) x =
        (∑ lam : Fin 5, (pderiv5 α (fun z => M z σ lam) x * T x lam ρ μ ν +
          M x σ lam * pderiv5 α (fun z => T z lam ρ μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 α (fun z => M z lam ρ) x * T x σ lam μ ν +
          M x lam ρ * pderiv5 α (fun z => T z σ lam μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 α (fun z => M z lam μ) x * T x σ ρ lam ν +
          M x lam μ * pderiv5 α (fun z => T z σ ρ lam ν) x)) -
        (∑ lam : Fin 5, (pderiv5 α (fun z => M z lam ν) x * T x σ ρ μ lam +
          M x lam ν * pderiv5 α (fun z => T z σ ρ μ lam) x)) := by
    unfold endomorphAct13_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z σ lam * T z lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd σ lam).fun_mul (hTd lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z lam ρ * T z σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ρ).fun_mul (hTd σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z lam μ * T z σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam μ).fun_mul (hTd σ ρ lam ν)
    have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z lam ν * T z σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ν).fun_mul (hTd σ ρ μ lam)
    rw [pderiv5_sub ((hs1.fun_sub hs2).fun_sub hs3) hs5 α,
        pderiv5_sub (hs1.fun_sub hs2) hs3 α,
        pderiv5_sub hs1 hs2 α,
        pderiv5_sum univ (f := fun lam z => M z σ lam * T z lam ρ μ ν)
          (fun lam _ => (hMd σ lam).fun_mul (hTd lam ρ μ ν)) α,
        pderiv5_sum univ (f := fun lam z => M z lam ρ * T z σ lam μ ν)
          (fun lam _ => (hMd lam ρ).fun_mul (hTd σ lam μ ν)) α,
        pderiv5_sum univ (f := fun lam z => M z lam μ * T z σ ρ lam ν)
          (fun lam _ => (hMd lam μ).fun_mul (hTd σ ρ lam ν)) α,
        pderiv5_sum univ (f := fun lam z => M z lam ν * T z σ ρ μ lam)
          (fun lam _ => (hMd lam ν).fun_mul (hTd σ ρ μ lam)) α]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd σ lam) (hTd lam ρ μ ν) α
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd lam ρ) (hTd σ lam μ ν) α
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd lam μ) (hTd σ ρ lam ν) α
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd lam ν) (hTd σ ρ μ lam) α
  unfold covDeriv13_5
  rw [hp_act]
  unfold endomorphAct13_5 covDeriv11_5
  generalize christoffel5 g = Γ
  simp only [Fin.sum_univ_five]
  ring

private lemma covDeriv14_endomorphAct13_right_eq
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {M : Vec5 → Fin 5 → Fin 5 → ℝ}
    {S : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hM : ∀ s l : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hS : ∀ a s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S z a s r m n) U)
    {x : Vec5} (hx : x ∈ U) (β α σ ρ μ ν : Fin 5) :
    covDeriv14_5 g (fun z a s r m n =>
        endomorphAct13_5 M (fun w s' r' m' n' => S w a s' r' m' n') z s r m n) x β α σ ρ μ ν =
      endomorphAct13_5 (fun z s l => covDeriv11_5 g M z β s l)
        (fun w s' r' m' n' => S w α s' r' m' n') x σ ρ μ ν +
      endomorphAct13_5 M (fun w s' r' m' n' => covDeriv14_5 g S w β α s' r' m' n') x σ ρ μ ν := by
  have hMd (s l : Fin 5) := differentiableComponent5 hOpen hx (hM s l)
  have hSd (a s r m n : Fin 5) := differentiableComponent5 hOpen hx (hS a s r m n)
  have hp_act :
      pderiv5 β (fun z => endomorphAct13_5 M (fun w s' r' m' n' => S w α s' r' m' n') z σ ρ μ ν) x =
        (∑ lam : Fin 5, (pderiv5 β (fun z => M z σ lam) x * S x α lam ρ μ ν +
          M x σ lam * pderiv5 β (fun z => S z α lam ρ μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 β (fun z => M z lam ρ) x * S x α σ lam μ ν +
          M x lam ρ * pderiv5 β (fun z => S z α σ lam μ ν) x)) -
        (∑ lam : Fin 5, (pderiv5 β (fun z => M z lam μ) x * S x α σ ρ lam ν +
          M x lam μ * pderiv5 β (fun z => S z α σ ρ lam ν) x)) -
        (∑ lam : Fin 5, (pderiv5 β (fun z => M z lam ν) x * S x α σ ρ μ lam +
          M x lam ν * pderiv5 β (fun z => S z α σ ρ μ lam) x)) := by
    unfold endomorphAct13_5
    have hs1 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z σ lam * S z α lam ρ μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd σ lam).fun_mul (hSd α lam ρ μ ν)
    have hs2 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z lam ρ * S z α σ lam μ ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ρ).fun_mul (hSd α σ lam μ ν)
    have hs3 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z lam μ * S z α σ ρ lam ν) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam μ).fun_mul (hSd α σ ρ lam ν)
    have hs5 : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5, M z lam ν * S z α σ ρ μ lam) x :=
      DifferentiableAt.fun_sum fun lam _ => (hMd lam ν).fun_mul (hSd α σ ρ μ lam)
    rw [pderiv5_sub ((hs1.fun_sub hs2).fun_sub hs3) hs5 β,
        pderiv5_sub (hs1.fun_sub hs2) hs3 β,
        pderiv5_sub hs1 hs2 β,
        pderiv5_sum univ (f := fun lam z => M z σ lam * S z α lam ρ μ ν)
          (fun lam _ => (hMd σ lam).fun_mul (hSd α lam ρ μ ν)) β,
        pderiv5_sum univ (f := fun lam z => M z lam ρ * S z α σ lam μ ν)
          (fun lam _ => (hMd lam ρ).fun_mul (hSd α σ lam μ ν)) β,
        pderiv5_sum univ (f := fun lam z => M z lam μ * S z α σ ρ lam ν)
          (fun lam _ => (hMd lam μ).fun_mul (hSd α σ ρ lam ν)) β,
        pderiv5_sum univ (f := fun lam z => M z lam ν * S z α σ ρ μ lam)
          (fun lam _ => (hMd lam ν).fun_mul (hSd α σ ρ μ lam)) β]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd σ lam) (hSd α lam ρ μ ν) β
        · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd lam ρ) (hSd α σ lam μ ν) β
      · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd lam μ) (hSd α σ ρ lam ν) β
    · refine Finset.sum_congr rfl fun lam _ => pderiv5_mul (hMd lam ν) (hSd α σ ρ μ lam) β
  unfold covDeriv14_5
  rw [hp_act]
  unfold endomorphAct13_5 covDeriv11_5
  generalize christoffel5 g = Γ
  simp only [Fin.sum_univ_five]
  ring

/-- **Second Covariant Leibniz Rule for `endomorphAct13_5`**:
`∇_β ∇_α (M ⊙ T) = (∇_β ∇_α M) ⊙ T + (∇_α M) ⊙ (∇_β T) + (∇_β M) ⊙ (∇_α T) + M ⊙ (∇_β ∇_α T)`. -/
theorem covDeriv14_covDeriv13_endomorphAct13_eq
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5}
    {M : Vec5 → Fin 5 → Fin 5 → ℝ}
    {T : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ}
    (hg : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U)
    (hM : ∀ s l : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => M z s l) U)
    (hT : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => T z s r m n) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (β α σ ρ μ ν : Fin 5) :
    covDeriv14_5 g (covDeriv13_5 g (endomorphAct13_5 M T)) x β α σ ρ μ ν =
      endomorphAct13_5 (fun z s l => covDeriv2_11_5 g M z β α s l) T x σ ρ μ ν +
      endomorphAct13_5 (fun z s l => covDeriv11_5 g M z α s l)
        (fun z s r m n => covDeriv13_5 g T z β s r m n) x σ ρ μ ν +
      endomorphAct13_5 (fun z s l => covDeriv11_5 g M z β s l)
        (fun z s r m n => covDeriv13_5 g T z α s r m n) x σ ρ μ ν +
      endomorphAct13_5 M
        (fun z s r m n => covDeriv14_5 g (covDeriv13_5 g T) z β α s r m n) x σ ρ μ ν := by
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hcovM_sm : ∀ s a l : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_5 g M z a s l) U := by
    intro s a l; unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hM s l) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hM lam l))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a l).mul (hM s lam))
  have hcovT_sm : ∀ a s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_5 g T z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_5
    exact ((((contDiffOn_pderiv5_of_isOpen hOpen (hT s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hT lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hT s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hT s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hT s r m lam))
  let S₁ : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    christoffelAct13_5 (fun z s a l => covDeriv11_5 g M z a s l) T
  let S₂ : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
    fun z a s r m n => endomorphAct13_5 M (fun w s' r' m' n' => covDeriv13_5 g T w a s' r' m' n') z s r m n
  have hS₁_sm : ∀ a s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₁ z a s r m n) U := by
    intro a s r m n; dsimp only [S₁]; unfold christoffelAct13_5
    exact (((ContDiffOn.sum fun lam _ => (hcovM_sm s a lam).mul (hT lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a r).mul (hT s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a m).mul (hT s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hcovM_sm lam a n).mul (hT s r m lam))
  have hS₂_sm : ∀ a s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => S₂ z a s r m n) U := by
    intro a s r m n; dsimp only [S₂]; unfold endomorphAct13_5
    exact (((ContDiffOn.sum fun lam _ => (hM s lam).mul (hcovT_sm a lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hM lam r).mul (hcovT_sm a s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hM lam m).mul (hcovT_sm a s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hM lam n).mul (hcovT_sm a s r m lam))
  have hev : (fun z => covDeriv13_5 g (endomorphAct13_5 M T) z α σ ρ μ ν) =ᶠ[nhds x]
      fun z => S₁ z α σ ρ μ ν + S₂ z α σ ρ μ ν := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact covDeriv13_endomorphAct13_eq hOpen hM hT hz α σ ρ μ ν
  have hpt : ∀ a s r m n : Fin 5,
      covDeriv13_5 g (endomorphAct13_5 M T) x a s r m n = S₁ x a s r m n + S₂ x a s r m n :=
    fun a s r m n => covDeriv13_endomorphAct13_eq hOpen hM hT hx a s r m n
  have hS₁_d : DifferentiableAt ℝ (fun z => S₁ z α σ ρ μ ν) x :=
    ((hS₁_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hS₂_d : DifferentiableAt ℝ (fun z => S₂ z α σ ρ μ ν) x :=
    ((hS₂_sm α σ ρ μ ν).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hsplit :
      covDeriv14_5 g (covDeriv13_5 g (endomorphAct13_5 M T)) x β α σ ρ μ ν =
        covDeriv14_5 g S₁ x β α σ ρ μ ν + covDeriv14_5 g S₂ x β α σ ρ μ ν := by
    unfold covDeriv14_5
    rw [pderiv5_congr_nhds hev β, pderiv5_add hS₁_d hS₂_d β]
    simp_rw [hpt]
    simp only [Fin.sum_univ_five]; ring
  rw [hsplit]
  have h1 := covDeriv14_christoffelAct13_eq hOpen (g := g) hcovM_sm hT hx β α σ ρ μ ν
  have h2 := covDeriv14_endomorphAct13_right_eq hOpen (g := g) hM hcovT_sm hx β α σ ρ μ ν
  dsimp only [S₁, S₂]
  rw [h1, h2]
  unfold christoffelAct13_5 endomorphAct13_5 covDeriv2_11_5
  ring

/-- **Metric Lie Derivative Reconstruction from `ikDeformB5`**:
Whenever `A_aux` is antisymmetric at `x` (`∀ p q, A_aux x p q + A_aux x q p = 0`), the metric Lie
derivative `π_{pq} = (ℒ_Z g)_{pq}` is recovered purely algebraically from `B_IK = ikDeformB5`:
`π_{pq} = ∑_σ g_{pσ} B_IK^σ_q + ∑_σ g_{qσ} B_IK^σ_p`, and its raised contraction satisfies
`∑_{p, q} g^{βp} π_{pq} g^{qα} = ∑_q B_IK^β_q g^{qα} + ∑_p g^{βp} B_IK^α_p`. -/
theorem lieDerivMetric5_eq_symm_ikDeformB5
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5} {A_aux : Sym2Field5}
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U)
    (hA_skew : ∀ p q : Fin 5, A_aux x p q + A_aux x q p = 0) :
    (∀ p q : Fin 5,
      lieDerivMetric5 Z g x p q =
        (∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q) +
        (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p)) ∧
    (∀ β α : Fin 5,
      ∑ p : Fin 5, ∑ q : Fin 5, (g x)⁻¹ β p * lieDerivMetric5 Z g x p q * (g x)⁻¹ q α =
        (∑ q : Fin 5, ikDeformB5 g Z A_aux x β q * (g x)⁻¹ q α) +
        (∑ p : Fin 5, (g x)⁻¹ β p * ikDeformB5 g Z A_aux x α p)) := by
  have hgs : ∀ a b : Fin 5, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hinv_r : g x * (g x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hinv_l : (g x)⁻¹ * g x = 1 :=
    Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr (hdet x hx))
  have hlow : ∀ p q : Fin 5,
      ∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q =
        (1 / 2 : ℝ) * (lieDerivMetric5 Z g x q p + A_aux x q p) := by
    intro p q
    unfold ikDeformB5
    calc ∑ σ : Fin 5, g x p σ * ((1 / 2 : ℝ) * ∑ τ : Fin 5, (g x)⁻¹ σ τ *
            (lieDerivMetric5 Z g x q τ + A_aux x q τ))
        = (1 / 2 : ℝ) * ∑ τ : Fin 5, ((g x * (g x)⁻¹) p τ) *
            (lieDerivMetric5 Z g x q τ + A_aux x q τ) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
      _ = (1 / 2 : ℝ) * (lieDerivMetric5 Z g x q p + A_aux x q p) := by
            rw [hinv_r]; simp [Matrix.one_apply]
  have h1 : ∀ p q : Fin 5,
      lieDerivMetric5 Z g x p q =
        (∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q) +
        (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p) := by
    intro p q
    rw [hlow p q, hlow q p, lieDerivMetric5_symm hOpen hSymm hx q p]
    linarith [hA_skew p q]
  refine ⟨h1, ?_⟩
  intro β α
  simp_rw [h1]
  have hraise1 :
      ∑ p : Fin 5, ∑ q : Fin 5,
          (g x)⁻¹ β p * (∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q) * (g x)⁻¹ q α =
        ∑ q : Fin 5, ikDeformB5 g Z A_aux x β q * (g x)⁻¹ q α := by
    calc ∑ p : Fin 5, ∑ q : Fin 5,
            (g x)⁻¹ β p * (∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q) * (g x)⁻¹ q α
        = ∑ q : Fin 5, (∑ σ : Fin 5, ((g x)⁻¹ * g x) β σ * ikDeformB5 g Z A_aux x σ q) * (g x)⁻¹ q α := by
            simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
      _ = ∑ q : Fin 5, ikDeformB5 g Z A_aux x β q * (g x)⁻¹ q α := by
            rw [hinv_l]; simp [Matrix.one_apply]
  have hraise2 :
      ∑ p : Fin 5, ∑ q : Fin 5,
          (g x)⁻¹ β p * (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p) * (g x)⁻¹ q α =
        ∑ p : Fin 5, (g x)⁻¹ β p * ikDeformB5 g Z A_aux x α p := by
    have hinv_symm : ((g x)⁻¹).IsSymm := by
      change ((g x)⁻¹)ᵀ = (g x)⁻¹
      rw [Matrix.transpose_nonsing_inv, (hSymm x hx).eq]
    have hgis : ∀ a b : Fin 5, (g x)⁻¹ a b = (g x)⁻¹ b a := fun a b => by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinv_symm b) a
    calc ∑ p : Fin 5, ∑ q : Fin 5,
            (g x)⁻¹ β p * (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p) * (g x)⁻¹ q α
        = ∑ p : Fin 5, ∑ q : Fin 5,
            (g x)⁻¹ β p * (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p) * (g x)⁻¹ α q := by
            refine Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun q _ => by rw [hgis q α]
      _ = ∑ p : Fin 5, (g x)⁻¹ β p * (∑ σ : Fin 5, ((g x)⁻¹ * g x) α σ * ikDeformB5 g Z A_aux x σ p) := by
            simp only [Matrix.mul_apply, Fin.sum_univ_five]; ring
      _ = ∑ p : Fin 5, (g x)⁻¹ β p * ikDeformB5 g Z A_aux x α p := by
            rw [hinv_l]; simp [Matrix.one_apply]
  have hsplit :
      ∑ p : Fin 5, ∑ q : Fin 5,
          (g x)⁻¹ β p * ((∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q) +
            (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p)) * (g x)⁻¹ q α =
        (∑ p : Fin 5, ∑ q : Fin 5,
          (g x)⁻¹ β p * (∑ σ : Fin 5, g x p σ * ikDeformB5 g Z A_aux x σ q) * (g x)⁻¹ q α) +
        (∑ p : Fin 5, ∑ q : Fin 5,
          (g x)⁻¹ β p * (∑ σ : Fin 5, g x q σ * ikDeformB5 g Z A_aux x σ p) * (g x)⁻¹ q α) := by
    simp only [Fin.sum_univ_five]; ring
  rw [hsplit, hraise1, hraise2]

/-- **Covariant Derivative of the Ionescu–Klainerman Palatini Cancellation**:
`(∇_β (ℒ_Z Γ))^σ_{α b} - (∇_β ∇_α B_IK)^σ_b = (1 / 2) (∇_β P_IK)^σ_{b α}`. -/
theorem covDeriv12_palatini_cancellation
    {U : Set Vec5} (hOpen : IsOpen U) {g : Sym2Field5} {Z : VecField5} {A_aux : Sym2Field5}
    (hg : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z μ ν) U)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hSymm : ∀ z ∈ U, (g z).IsSymm)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0)
    {x : Vec5} (hx : x ∈ U) (β σ α b : Fin 5) :
    covDeriv12_5 g (lieDerivChristoffel5 Z g) x β σ α b -
      covDeriv2_11_5 g (ikDeformB5 g Z A_aux) x β α σ b =
    (1 / 2 : ℝ) * covDeriv12_5 g (ikCurlP5 g Z A_aux) x β σ b α := by
  have hZ_coord := smoothComponent5 hZ
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hginv_sm : ∀ s c : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix5_inv hg hdet s c
  have hpi_sm : ∀ p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z p q) U := by
    intro p q; unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB5 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB5
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hcovB_sm : ∀ a s c : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_5 g (ikDeformB5 g Z A_aux) z a s c) U := by
    intro a s c; unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hB_sm s c) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam c))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a c).mul (hB_sm s lam))
  have hlieΓ_sm : ∀ s a c : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel5 Z g z s a c) U := by
    intro s a c; unfold lieDerivChristoffel5
    exact ((((ContDiffOn.sum fun d _ => (hZ_coord d).mul
      (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s a c) d)).sub
      (ContDiffOn.sum fun d _ => (hΓ_sm d a c).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) d))).add
      (ContDiffOn.sum fun d _ => (hΓ_sm s d c).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord d) a))).add
      (ContDiffOn.sum fun d _ => (hΓ_sm s a d).mul
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord d) c))).add
      (contDiffOn_pderiv5_of_isOpen hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) c) a)
  have hlieΓ_d : DifferentiableAt ℝ (fun z => lieDerivChristoffel5 Z g z σ α b) x :=
    ((hlieΓ_sm σ α b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcovB_d : DifferentiableAt ℝ (fun z => covDeriv11_5 g (ikDeformB5 g Z A_aux) z α σ b) x :=
    ((hcovB_sm α σ b).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hP_d : DifferentiableAt ℝ (fun z => ikCurlP5 g Z A_aux z σ b α) x := by
    have hev : (fun z => ikCurlP5 g Z A_aux z σ b α) =ᶠ[nhds x]
        fun z => 2 * (lieDerivChristoffel5 Z g z σ α b -
          covDeriv11_5 g (ikDeformB5 g Z A_aux) z α σ b) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      linarith [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hz σ α b]
    exact ((differentiableAt_const (2 : ℝ)).fun_mul (hlieΓ_d.fun_sub hcovB_d)).congr_of_eventuallyEq
      hev
  have hev_pal : (fun z => lieDerivChristoffel5 Z g z σ α b -
      covDeriv11_5 g (ikDeformB5 g Z A_aux) z α σ b) =ᶠ[nhds x]
      fun z => (1 / 2 : ℝ) * ikCurlP5 g Z A_aux z σ b α := by
    filter_upwards [hOpen.mem_nhds hx] with z hz
    exact ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hz σ α b
  have hp_diff :
      pderiv5 β (fun z => lieDerivChristoffel5 Z g z σ α b) x -
        pderiv5 β (fun z => covDeriv11_5 g (ikDeformB5 g Z A_aux) z α σ b) x =
      (1 / 2 : ℝ) * pderiv5 β (fun z => ikCurlP5 g Z A_aux z σ b α) x := by
    rw [← pderiv5_sub hlieΓ_d hcovB_d β, pderiv5_congr_nhds hev_pal β,
        pderiv5_const_mul (1 / 2 : ℝ) hP_d β]
  have hpt : ∀ s a c : Fin 5,
      lieDerivChristoffel5 Z g x s a c =
        covDeriv11_5 g (ikDeformB5 g Z A_aux) x a s c +
        (1 / 2 : ℝ) * ikCurlP5 g Z A_aux x s c a := fun s a c => by
    linarith [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx s a c]
  unfold covDeriv2_11_5 covDeriv12_5
  have hsub_p :
      pderiv5 β (fun z => lieDerivChristoffel5 Z g z σ α b) x =
        pderiv5 β (fun z => covDeriv11_5 g (ikDeformB5 g Z A_aux) z α σ b) x +
        (1 / 2 : ℝ) * pderiv5 β (fun z => ikCurlP5 g Z A_aux z σ b α) x := by
    linarith [hp_diff]
  rw [hsub_p]
  simp_rw [hpt]
  generalize christoffel5 g = Γ
  simp only [Fin.sum_univ_five]
  ring

/-- **Exact Closed Derivative-Loss-Free Ionescu–Klainerman Modified Curvature Wave Equation**
(`arXiv:1108.3575`, §2.1, Lemma 2.8 & Proposition 2.9):
In any smooth 5D pure-vacuum spacetime (`SatisfiesEinsteinVacuum5 g Ω`, `Ric(g) = 0`), for any
smooth vector field `Z` and smooth antisymmetric `(0, 2)` tensor `A_aux` on an open set `U ⊆ Ω`,
`(□_g W_IK)^σ_{ρμν}` equals an explicit closed-form linear combination of
`(B_IK, ∇B_IK, P_IK, ∇P_IK, W_IK)` with background curvature coefficients `(g⁻¹, Riem, ∇Riem, ∇²Riem)`
and **zero** second derivatives of `(ℒ_Z g, A_aux)`. -/
theorem ionescu_klainerman_modified_curvature_wave_equation
    {g : Sym2Field5} {Z : VecField5} {A_aux : Sym2Field5} {Ω U : Set Vec5}
    (hVac : SatisfiesEinsteinVacuum5 g Ω)
    (hOpenU : IsOpen U) (hU_Ω : U ⊆ Ω)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z U)
    (hA : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => A_aux z μ ν) U)
    (hA_skew : ∀ z ∈ U, ∀ p q : Fin 5, A_aux z p q + A_aux z q p = 0)
    {x : Vec5} (hx : x ∈ U) (σ ρ μ ν : Fin 5) :
    let B_IK := ikDeformB5 g Z A_aux
    let P_IK := ikCurlP5 g Z A_aux
    let W_IK := ikModifiedCurvature5 g Z A_aux
    let Γ_eff : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
      fun z s a c => covDeriv11_5 g B_IK z a s c + (1 / 2 : ℝ) * P_IK z s c a
    let dR_eff : Vec5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ :=
      fun z s r m n => W_IK z s r m n - endomorphAct13_5 B_IK (riemann5 g) z s r m n
    ∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g W_IK) x β α σ ρ μ ν =
      (∑ α : Fin 5, ∑ β : Fin 5,
        ((∑ q : Fin 5, B_IK x β q * (g x)⁻¹ q α) +
         (∑ p : Fin 5, (g x)⁻¹ β p * B_IK x α p)) *
          (covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
           penroseQuadForm5 (riemann5 g) (riemann5 g) x β α σ ρ μ ν)) +
      (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
        (endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z β s l)
           (fun z s r m n => covDeriv13_5 g (riemann5 g) z α s r m n) x σ ρ μ ν +
         endomorphAct13_5 B_IK
           (fun z s r m n => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) x σ ρ μ ν -
         christoffelAct14_5 Γ_eff (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν -
         endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * covDeriv12_5 g P_IK z β s l α)
           (riemann5 g) x σ ρ μ ν -
         endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
           (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν -
         penroseQuadForm5 dR_eff (riemann5 g) x β α σ ρ μ ν -
         penroseQuadForm5 (riemann5 g) dR_eff x β α σ ρ μ ν)) := by
  intro B_IK P_IK W_IK Γ_eff dR_eff
  have hgU : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => g z a b) U :=
    fun a b => (hVac.smooth a b).mono hU_Ω
  have hSymmU : ∀ z ∈ U, (g z).IsSymm := fun z hz => (hVac.lorentzian z (hU_Ω hz)).isSymm
  have hdetU : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hVac.lorentzian z (hU_Ω hz)).det_neg.ne
  have hZ_coord := smoothComponent5 hZ
  have hginv_sm : ∀ s c : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => (g z)⁻¹ s c) U :=
    fun s c => contDiffOn_matrix5_inv hgU hdetU s c
  have hΓ_sm := contDiffOn_christoffel5 hOpenU hgU hdetU
  have hR_sm : ∀ s r m n : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => riemann5 g z s r m n) U := by
    intro s r m n; unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen hOpenU (hΓ_sm s n r) m).sub
      (contDiffOn_pderiv5_of_isOpen hOpenU (hΓ_sm s m r) n)).add
      (ContDiffOn.sum fun lam _ =>
        ((hΓ_sm s m lam).mul (hΓ_sm lam n r)).sub ((hΓ_sm s n lam).mul (hΓ_sm lam m r)))
  have hpi_sm : ∀ p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z p q) U := by
    intro p q; unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv5_of_isOpen hOpenU (hgU p q) s)).add
      (ContDiffOn.sum fun s _ => (hgU s q).mul (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hgU p s).mul (contDiffOn_pderiv5_of_isOpen hOpenU (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => B_IK z s c) U := by
    intro s c; dsimp only [B_IK]; unfold ikDeformB5
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (hginv_sm s τ).mul ((hpi_sm c τ).add (hA c τ)))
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
  have hBR_sm : ∀ s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => endomorphAct13_5 B_IK (riemann5 g) z s r m n) U := by
    intro s r m n; unfold endomorphAct13_5
    exact (((ContDiffOn.sum fun lam _ => (hB_sm s lam).mul (hR_sm lam r m n)).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam r).mul (hR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam m).mul (hR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hB_sm lam n).mul (hR_sm s r m lam))
  have hcov_lieR_sm : ∀ a s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv13_5 g (lieDerivRiemann5 Z g) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_5
    exact ((((contDiffOn_pderiv5_of_isOpen hOpenU (hlieR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hlieR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hlieR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hlieR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hlieR_sm s r m lam))
  have hcov_BR_sm : ∀ a s r m n : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z => covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g)) z a s r m n) U := by
    intro a s r m n; unfold covDeriv13_5
    exact ((((contDiffOn_pderiv5_of_isOpen hOpenU (hBR_sm s r m n) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hBR_sm lam r m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a r).mul (hBR_sm s lam m n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a m).mul (hBR_sm s r lam n))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a n).mul (hBR_sm s r m lam))
  -- Split ∇_β ∇_α W_IK = ∇_β ∇_α (ℒ_Z Riem) + ∇_β ∇_α (B_IK ⊙ Riem)
  have hW_cov13 : ∀ z ∈ U, ∀ a s r m n : Fin 5,
      covDeriv13_5 g W_IK z a s r m n =
        covDeriv13_5 g (lieDerivRiemann5 Z g) z a s r m n +
        covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g)) z a s r m n := by
    intro z hz a s r m n
    have hd1 : DifferentiableAt ℝ (fun w => lieDerivRiemann5 Z g w s r m n) z :=
      ((hlieR_sm s r m n).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun w => endomorphAct13_5 B_IK (riemann5 g) w s r m n) z :=
      ((hBR_sm s r m n).contDiffAt (hOpenU.mem_nhds hz)).differentiableAt (by simp)
    have hw_def : W_IK = fun w s' r' m' n' =>
        lieDerivRiemann5 Z g w s' r' m' n' + endomorphAct13_5 B_IK (riemann5 g) w s' r' m' n' := rfl
    rw [hw_def]
    unfold covDeriv13_5
    rw [pderiv5_add hd1 hd2 a]
    simp only [Fin.sum_univ_five]; ring
  have hW_cov14 : ∀ β α : Fin 5,
      covDeriv14_5 g (covDeriv13_5 g W_IK) x β α σ ρ μ ν =
        covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν +
        covDeriv14_5 g (covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g))) x β α σ ρ μ ν := by
    intro β α
    have hev : (fun z => covDeriv13_5 g W_IK z α σ ρ μ ν) =ᶠ[nhds x]
        fun z => covDeriv13_5 g (lieDerivRiemann5 Z g) z α σ ρ μ ν +
          covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g)) z α σ ρ μ ν := by
      filter_upwards [hOpenU.mem_nhds hx] with z hz
      exact hW_cov13 z hz α σ ρ μ ν
    have hd1 : DifferentiableAt ℝ (fun z => covDeriv13_5 g (lieDerivRiemann5 Z g) z α σ ρ μ ν) x :=
      ((hcov_lieR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ
        (fun z => covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g)) z α σ ρ μ ν) x :=
      ((hcov_BR_sm α σ ρ μ ν).contDiffAt (hOpenU.mem_nhds hx)).differentiableAt (by simp)
    unfold covDeriv14_5
    rw [pderiv5_congr_nhds hev β, pderiv5_add hd1 hd2 β]
    simp_rw [hW_cov13 x hx]
    simp only [Fin.sum_univ_five]; ring
  simp_rw [hW_cov14]
  have hbox_split :
      (∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * (covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν +
          covDeriv14_5 g (covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g))) x β α σ ρ μ ν)) =
      (∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (lieDerivRiemann5 Z g)) x β α σ ρ μ ν) +
      (∑ α : Fin 5, ∑ β : Fin 5,
        (g x)⁻¹ β α * covDeriv14_5 g (covDeriv13_5 g (endomorphAct13_5 B_IK (riemann5 g))) x β α σ ρ μ ν) := by
    simp only [Fin.sum_univ_five]; ring
  rw [hbox_split,
      linearized_penrose_wave_equation_lieDerivRiemann5 hVac hOpenU hU_Ω hZ hx σ ρ μ ν]
  simp_rw [covDeriv14_covDeriv13_endomorphAct13_eq hOpenU hgU hB_sm hR_sm hdetU hx _ _ σ ρ μ ν]
  have hpi_B := (lieDerivMetric5_eq_symm_ikDeformB5 (Z := Z) hOpenU hSymmU hdetU hx (hA_skew x hx)).2
  simp_rw [hpi_B]
  have hpal_pt : ∀ s a c : Fin 5,
      lieDerivChristoffel5 Z g x s a c = Γ_eff x s a c := fun s a c => by
    dsimp only [Γ_eff, B_IK, P_IK]
    linarith [ionescu_klainerman_palatini_cancellation hOpenU hgU hZ hA hSymmU hdetU hx s a c]
  have hpal_cov : ∀ β s a c : Fin 5,
      covDeriv12_5 g (lieDerivChristoffel5 Z g) x β s a c -
        covDeriv2_11_5 g B_IK x β a s c =
      (1 / 2 : ℝ) * covDeriv12_5 g P_IK x β s c a :=
    fun β s a c => covDeriv12_palatini_cancellation hOpenU hgU hZ hA hSymmU hdetU hx β s a c
  have hdR_pt : ∀ s r m n : Fin 5,
      lieDerivRiemann5 Z g x s r m n = dR_eff x s r m n := fun s r m n => by
    dsimp only [dR_eff, W_IK, B_IK]
    rw [ikModifiedCurvature5_eq_add_endomorphAct13]
    ring
  have hact14_eq : ∀ β α : Fin 5,
      christoffelAct14_5 (lieDerivChristoffel5 Z g) (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν =
        christoffelAct14_5 Γ_eff (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν := by
    intro β α
    unfold christoffelAct14_5
    simp_rw [hpal_pt]
  have hquad1_eq : ∀ β α : Fin 5,
      penroseQuadForm5 (lieDerivRiemann5 Z g) (riemann5 g) x β α σ ρ μ ν =
        penroseQuadForm5 dR_eff (riemann5 g) x β α σ ρ μ ν := by
    intro β α; unfold penroseQuadForm5; simp_rw [hdR_pt]
  have hquad2_eq : ∀ β α : Fin 5,
      penroseQuadForm5 (riemann5 g) (lieDerivRiemann5 Z g) x β α σ ρ μ ν =
        penroseQuadForm5 (riemann5 g) dR_eff x β α σ ρ μ ν := by
    intro β α; unfold penroseQuadForm5; simp_rw [hdR_pt]
  have hcancel_2nd : ∀ β α : Fin 5,
      endomorphAct13_5 (fun z s l => covDeriv2_11_5 g B_IK z β α s l) (riemann5 g) x σ ρ μ ν -
        christoffelAct13_5 (fun z s a l => covDeriv12_5 g (lieDerivChristoffel5 Z g) z β s a l)
          (riemann5 g) x α σ ρ μ ν =
      - endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * covDeriv12_5 g P_IK z β s l α)
          (riemann5 g) x σ ρ μ ν := by
    intro β α
    have hsub_s : ∀ s l : Fin 5,
        covDeriv2_11_5 g B_IK x β α s l - covDeriv12_5 g (lieDerivChristoffel5 Z g) x β s α l =
          - ((1 / 2 : ℝ) * covDeriv12_5 g P_IK x β s l α) :=
      fun s l => by linarith [hpal_cov β s α l]
    unfold endomorphAct13_5 christoffelAct13_5
    have hrew : ∀ (T : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℝ),
        ((∑ lam : Fin 5, covDeriv2_11_5 g B_IK x β α σ lam * T lam ρ μ ν) -
         (∑ lam : Fin 5, covDeriv2_11_5 g B_IK x β α lam ρ * T σ lam μ ν) -
         (∑ lam : Fin 5, covDeriv2_11_5 g B_IK x β α lam μ * T σ ρ lam ν) -
         (∑ lam : Fin 5, covDeriv2_11_5 g B_IK x β α lam ν * T σ ρ μ lam)) -
        ((∑ lam : Fin 5, covDeriv12_5 g (lieDerivChristoffel5 Z g) x β σ α lam * T lam ρ μ ν) -
         (∑ lam : Fin 5, covDeriv12_5 g (lieDerivChristoffel5 Z g) x β lam α ρ * T σ lam μ ν) -
         (∑ lam : Fin 5, covDeriv12_5 g (lieDerivChristoffel5 Z g) x β lam α μ * T σ ρ lam ν) -
         (∑ lam : Fin 5, covDeriv12_5 g (lieDerivChristoffel5 Z g) x β lam α ν * T σ ρ μ lam)) =
        (∑ lam : Fin 5, (covDeriv2_11_5 g B_IK x β α σ lam -
            covDeriv12_5 g (lieDerivChristoffel5 Z g) x β σ α lam) * T lam ρ μ ν) -
        (∑ lam : Fin 5, (covDeriv2_11_5 g B_IK x β α lam ρ -
            covDeriv12_5 g (lieDerivChristoffel5 Z g) x β lam α ρ) * T σ lam μ ν) -
        (∑ lam : Fin 5, (covDeriv2_11_5 g B_IK x β α lam μ -
            covDeriv12_5 g (lieDerivChristoffel5 Z g) x β lam α μ) * T σ ρ lam ν) -
        (∑ lam : Fin 5, (covDeriv2_11_5 g B_IK x β α lam ν -
            covDeriv12_5 g (lieDerivChristoffel5 Z g) x β lam α ν) * T σ ρ μ lam) := by
      intro T; simp only [Fin.sum_univ_five]; ring
    rw [hrew (riemann5 g x)]
    simp_rw [hsub_s]
    generalize riemann5 g x = R_x
    simp only [Fin.sum_univ_five]; ring
  have hcancel_1st : ∀ β α : Fin 5,
      endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z α s l)
          (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν -
        christoffelAct13_5 (lieDerivChristoffel5 Z g)
          (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x α σ ρ μ ν =
      - endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
          (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν := by
    intro β α
    unfold endomorphAct13_5 christoffelAct13_5
    simp_rw [hpal_pt]
    dsimp only [Γ_eff]
    generalize covDeriv13_5 g (riemann5 g) x β = dR_x
    simp only [Fin.sum_univ_five]; ring
  simp_rw [hact14_eq, hquad1_eq, hquad2_eq]
  have hcomb_inner : ∀ β α : Fin 5,
      (endomorphAct13_5 (fun z s l => covDeriv2_11_5 g B_IK z β α s l) (riemann5 g) x σ ρ μ ν +
       endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z α s l)
         (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν +
       endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z β s l)
         (fun z s r m n => covDeriv13_5 g (riemann5 g) z α s r m n) x σ ρ μ ν +
       endomorphAct13_5 B_IK
         (fun z s r m n => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) x σ ρ μ ν) -
      (christoffelAct14_5 Γ_eff (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
       christoffelAct13_5 (fun z s a l => covDeriv12_5 g (lieDerivChristoffel5 Z g) z β s a l)
         (riemann5 g) x α σ ρ μ ν +
       christoffelAct13_5 (lieDerivChristoffel5 Z g)
         (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x α σ ρ μ ν +
       penroseQuadForm5 dR_eff (riemann5 g) x β α σ ρ μ ν +
       penroseQuadForm5 (riemann5 g) dR_eff x β α σ ρ μ ν) =
      endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z β s l)
         (fun z s r m n => covDeriv13_5 g (riemann5 g) z α s r m n) x σ ρ μ ν +
       endomorphAct13_5 B_IK
         (fun z s r m n => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) x σ ρ μ ν -
       christoffelAct14_5 Γ_eff (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν -
       endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * covDeriv12_5 g P_IK z β s l α)
         (riemann5 g) x σ ρ μ ν -
       endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
         (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν -
       penroseQuadForm5 dR_eff (riemann5 g) x β α σ ρ μ ν -
       penroseQuadForm5 (riemann5 g) dR_eff x β α σ ρ μ ν :=
    fun β α => by linarith [hcancel_2nd β α, hcancel_1st β α]
  have hfinal_sum :
      -(∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
          (christoffelAct14_5 Γ_eff (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν +
           christoffelAct13_5 (fun z s a l => covDeriv12_5 g (lieDerivChristoffel5 Z g) z β s a l)
             (riemann5 g) x α σ ρ μ ν +
           christoffelAct13_5 (lieDerivChristoffel5 Z g)
             (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x α σ ρ μ ν +
           penroseQuadForm5 dR_eff (riemann5 g) x β α σ ρ μ ν +
           penroseQuadForm5 (riemann5 g) dR_eff x β α σ ρ μ ν)) +
       (∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
          (endomorphAct13_5 (fun z s l => covDeriv2_11_5 g B_IK z β α s l) (riemann5 g) x σ ρ μ ν +
           endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z α s l)
             (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν +
           endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z β s l)
             (fun z s r m n => covDeriv13_5 g (riemann5 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_5 B_IK
             (fun z s r m n => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) x σ ρ μ ν)) =
       ∑ α : Fin 5, ∑ β : Fin 5, (g x)⁻¹ β α *
          (endomorphAct13_5 (fun z s l => covDeriv11_5 g B_IK z β s l)
             (fun z s r m n => covDeriv13_5 g (riemann5 g) z α s r m n) x σ ρ μ ν +
           endomorphAct13_5 B_IK
             (fun z s r m n => covDeriv14_5 g (covDeriv13_5 g (riemann5 g)) z β α s r m n) x σ ρ μ ν -
           christoffelAct14_5 Γ_eff (covDeriv13_5 g (riemann5 g)) x β α σ ρ μ ν -
           endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * covDeriv12_5 g P_IK z β s l α)
             (riemann5 g) x σ ρ μ ν -
           endomorphAct13_5 (fun z s l => (1 / 2 : ℝ) * P_IK z s l α)
             (fun z s r m n => covDeriv13_5 g (riemann5 g) z β s r m n) x σ ρ μ ν -
           penroseQuadForm5 dR_eff (riemann5 g) x β α σ ρ μ ν -
           penroseQuadForm5 (riemann5 g) dR_eff x β α σ ρ μ ν) := by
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
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ z ν μ * lieDerivMetric5 Z g z τ μ)) :
    (∀ x ∈ U, ∀ σ b : Fin 5, ∑ α : Fin 5, L₀ x α * ikCurlP5 g Z A_aux x σ b α = 0) ∧
    (∀ x ∈ U, ∀ σ b : Fin 5,
      ikDeformBdot5 g Z L₀ A_aux x σ b = transverseChristoffelDef5 Z L₀ g x σ b) ∧
    (∀ x ∈ U, ∀ σ ν : Fin 5,
      (∑ μ : Fin 5, L₀ x μ * covDeriv11_5 g (ikDeformBdot5 g Z L₀ A_aux) x μ σ ν) +
      2 * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * ikDeformBdot5 g Z L₀ A_aux x σ μ) =
      ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
        (ikModifiedCurvature5 g Z A_aux x σ ρ μ ν -
         endomorphAct13_5 (ikDeformB5 g Z A_aux) (riemann5 g) x σ ρ μ ν)) ∧
    (∀ x ∈ U, ∀ σ b α : Fin 5,
      (1 / 2 : ℝ) * (∑ μ : Fin 5, L₀ x μ * covDeriv12_5 g (ikCurlP5 g Z A_aux) x μ σ b α) +
      (1 / 2 : ℝ) * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * ikCurlP5 g Z A_aux x σ b μ) =
      (∑ μ : Fin 5, L₀ x μ * ikModifiedCurvature5 g Z A_aux x σ b μ α) +
      (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ x μ *
        (ikDeformB5 g Z A_aux x lam μ * riemann5 g x σ b lam α +
         ikDeformB5 g Z A_aux x lam α * riemann5 g x σ b μ lam))) := by
  have hZ_coord := smoothComponent5 hZ
  have hL₀_coord := smoothComponent5 hL₀
  have hpi_sm : ∀ p q : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z p q) U := by
    intro p q; unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun s _ => (hZ_coord s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hg p q) s)).add
      (ContDiffOn.sum fun s _ => (hg s q).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) p))).add
      (ContDiffOn.sum fun s _ => (hg p s).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) q))
  have hB_sm : ∀ s c : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => ikDeformB5 g Z A_aux z s c) U := by
    intro s c; unfold ikDeformB5
    exact contDiffOn_const.mul (ContDiffOn.sum fun τ _ =>
      (contDiffOn_matrix5_inv hg hdet s τ).mul ((hpi_sm c τ).add (hA c τ)))
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hcovB_sm : ∀ a s c : Fin 5,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z => covDeriv11_5 g (ikDeformB5 g Z A_aux) z a s c) U := by
    intro a s c; unfold covDeriv11_5
    exact ((contDiffOn_pderiv5_of_isOpen hOpen (hB_sm s c) a).add
      (ContDiffOn.sum fun lam _ => (hΓ_sm s a lam).mul (hB_sm lam c))).sub
      (ContDiffOn.sum fun lam _ => (hΓ_sm lam a c).mul (hB_sm s lam))
  -- Differentiate L₀^α π_{τα} = 0 covariantly in direction c
  have hgauge_cov : ∀ x ∈ U, ∀ c τ : Fin 5,
      ∑ α : Fin 5, L₀ x α * covDerivSym2_5 g (lieDerivMetric5 Z g) x c τ α =
        - ∑ α : Fin 5, covDerivVec10_5 g L₀ x c α * lieDerivMetric5 Z g x τ α := by
    intro x hx c τ
    have hL₀d (α : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord α)
    have hpid (α : Fin 5) := differentiableComponent5 hOpen hx (hpi_sm τ α)
    have hev : (fun z => ∑ α : Fin 5, L₀ z α * lieDerivMetric5 Z g z τ α) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      have hs : ∑ α : Fin 5, L₀ z α * lieDerivMetric5 Z g z τ α =
          ∑ α : Fin 5, L₀ z α * lieDerivMetric5 Z g z α τ :=
        Finset.sum_congr rfl fun α _ => by rw [lieDerivMetric5_symm hOpen hSymm hz τ α]
      rw [hs, hL₀_gauge z hz τ]
    have hd0 : pderiv5 c (fun z => ∑ α : Fin 5, L₀ z α * lieDerivMetric5 Z g z τ α) x = 0 := by
      rw [pderiv5_congr_nhds hev c]; unfold pderiv5; simp
    rw [pderiv5_sum univ (f := fun α z => L₀ z α * lieDerivMetric5 Z g z τ α)
      (fun α _ => (hL₀d α).fun_mul (hpid α)) c] at hd0
    have hprod : (∑ α : Fin 5, pderiv5 c (fun z => L₀ z α * lieDerivMetric5 Z g z τ α) x) =
        (∑ α : Fin 5, pderiv5 c (fun z => L₀ z α) x * lieDerivMetric5 Z g x τ α) +
        (∑ α : Fin 5, L₀ x α * pderiv5 c (fun z => lieDerivMetric5 Z g z τ α) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => pderiv5_mul (hL₀d α) (hpid α) c
    rw [hprod] at hd0
    have hmid_zero :
        ∑ α : Fin 5, L₀ x α *
          (∑ lam : Fin 5, christoffel5 g x lam c τ * lieDerivMetric5 Z g x lam α) = 0 := by
      have hex : ∑ α : Fin 5, L₀ x α *
            (∑ lam : Fin 5, christoffel5 g x lam c τ * lieDerivMetric5 Z g x lam α) =
          ∑ lam : Fin 5, christoffel5 g x lam c τ *
            (∑ α : Fin 5, L₀ x α * lieDerivMetric5 Z g x lam α) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun lam _ => ?_
      have hs : ∑ α : Fin 5, L₀ x α * lieDerivMetric5 Z g x lam α =
          ∑ α : Fin 5, L₀ x α * lieDerivMetric5 Z g x α lam :=
        Finset.sum_congr rfl fun α _ => by rw [lieDerivMetric5_symm hOpen hSymm hx lam α]
      rw [hs, hL₀_gauge x hx lam, mul_zero]
    unfold covDerivSym2_5 covDerivVec10_5 Coordinate.covariant
    have hre :
        (∑ α : Fin 5, L₀ x α *
          (pderiv5 c (fun z => lieDerivMetric5 Z g z τ α) x -
           (∑ lam : Fin 5, christoffel5 g x lam c τ * lieDerivMetric5 Z g x lam α) -
           (∑ lam : Fin 5, christoffel5 g x lam c α * lieDerivMetric5 Z g x τ lam))) +
        (∑ α : Fin 5, (pderiv5 c (fun z => L₀ z α) x +
          ∑ lam : Fin 5, christoffel5 g x α c lam * L₀ x lam) * lieDerivMetric5 Z g x τ α) =
        ((∑ α : Fin 5, pderiv5 c (fun z => L₀ z α) x * lieDerivMetric5 Z g x τ α) +
         (∑ α : Fin 5, L₀ x α * pderiv5 c (fun z => lieDerivMetric5 Z g z τ α) x)) -
        (∑ α : Fin 5, L₀ x α *
          (∑ lam : Fin 5, christoffel5 g x lam c τ * lieDerivMetric5 Z g x lam α)) := by
      simp only [Fin.sum_univ_five]; ring
    linarith [hd0, hmid_zero, hre]
  -- 1. L₀^α P_IK^σ_{b α} = 0
  have hP_trans_zero : ∀ x ∈ U, ∀ σ b : Fin 5,
      ∑ α : Fin 5, L₀ x α * ikCurlP5 g Z A_aux x σ b α = 0 := by
    intro x hx σ b
    unfold ikCurlP5
    have hex :
        ∑ α : Fin 5, L₀ x α * (∑ τ : Fin 5, (g x)⁻¹ σ τ *
          (covDerivSym2_5 g (lieDerivMetric5 Z g) x b τ α -
           covDerivSym2_5 g (lieDerivMetric5 Z g) x τ b α -
           covDerivSym2_5 g A_aux x α b τ)) =
        ∑ τ : Fin 5, (g x)⁻¹ σ τ *
          ((∑ α : Fin 5, L₀ x α * covDerivSym2_5 g (lieDerivMetric5 Z g) x b τ α) -
           (∑ α : Fin 5, L₀ x α * covDerivSym2_5 g (lieDerivMetric5 Z g) x τ b α) -
           (∑ α : Fin 5, L₀ x α * covDerivSym2_5 g A_aux x α b τ)) := by
      simp only [Fin.sum_univ_five]; ring
    rw [hex]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [hgauge_cov x hx b τ, hgauge_cov x hx τ b, hA_ode x hx b τ]
    ring
  -- 2. Ḃ_IK = b = transverseChristoffelDef5
  have hBdot_eq_b : ∀ x ∈ U, ∀ σ b : Fin 5,
      ikDeformBdot5 g Z L₀ A_aux x σ b = transverseChristoffelDef5 Z L₀ g x σ b := by
    intro x hx σ b
    have hsum_pal :
        (∑ α : Fin 5, L₀ x α * lieDerivChristoffel5 Z g x σ α b) -
        (∑ α : Fin 5, L₀ x α * covDeriv11_5 g (ikDeformB5 g Z A_aux) x α σ b) =
        (1 / 2 : ℝ) * (∑ α : Fin 5, L₀ x α * ikCurlP5 g Z A_aux x σ b α) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hp := ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx σ α b
      linear_combination (L₀ x α) * hp
    rw [hP_trans_zero x hx σ b, mul_zero] at hsum_pal
    have hb_sym : transverseChristoffelDef5 Z L₀ g x σ b =
        ∑ α : Fin 5, L₀ x α * lieDerivChristoffel5 Z g x σ α b := by
      unfold transverseChristoffelDef5
      refine Finset.sum_congr rfl fun α _ => by
        rw [lieDerivChristoffel5_symm hOpen hg hZ hSymm hdet hx σ b α]
    unfold ikDeformBdot5
    linarith [hsum_pal, hb_sym]
  -- Helper: covDeriv11_5 agrees on Ḃ_IK and b on U
  have hcov_Bdot_eq_b : ∀ x ∈ U, ∀ c σ b : Fin 5,
      covDeriv11_5 g (ikDeformBdot5 g Z L₀ A_aux) x c σ b =
        covDeriv11_5 g (transverseChristoffelDef5 Z L₀ g) x c σ b := by
    intro x hx c σ b
    have hev : (fun z => ikDeformBdot5 g Z L₀ A_aux z σ b) =ᶠ[nhds x]
        fun z => transverseChristoffelDef5 Z L₀ g z σ b := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hBdot_eq_b z hz σ b
    unfold covDeriv11_5
    rw [pderiv5_congr_nhds hev c]
    simp_rw [hBdot_eq_b x hx]
  -- 3. Geodesic transport ODE for Ḃ_IK
  have htrans_M := transverse_geodesic_transport_lieDerivMetric5 hOpen hg hZ hL₀ hSymm hdet
    hL₀_geod hL₀_gauge
  have htrans_b := transverse_geodesic_transport_lieDerivChristoffel5 hOpen hg hZ hL₀ hSymm hdet
    hL₀_geod htrans_M.2
  have hBdot_ode : ∀ x ∈ U, ∀ σ ν : Fin 5,
      (∑ μ : Fin 5, L₀ x μ * covDeriv11_5 g (ikDeformBdot5 g Z L₀ A_aux) x μ σ ν) +
      2 * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * ikDeformBdot5 g Z L₀ A_aux x σ μ) =
      ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
        (ikModifiedCurvature5 g Z A_aux x σ ρ μ ν -
         endomorphAct13_5 (ikDeformB5 g Z A_aux) (riemann5 g) x σ ρ μ ν) := by
    intro x hx σ ν
    simp_rw [hcov_Bdot_eq_b x hx _ σ ν, hBdot_eq_b x hx σ _]
    rw [htrans_b x hx σ ν]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ => ?_
    rw [ikModifiedCurvature5_eq_add_endomorphAct13]
    ring
  -- 4. Geodesic transport ODE for P_IK
  refine ⟨hP_trans_zero, hBdot_eq_b, hBdot_ode, ?_⟩
  intro x hx σ b α
  have hL₀d (μ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord μ)
  have hcovBd : ∀ μ s c : Fin 5,
      DifferentiableAt ℝ (fun z => covDeriv11_5 g (ikDeformB5 g Z A_aux) z μ s c) x :=
    fun μ s c => ((hcovB_sm μ s c).contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hcov11_Bdot_expand :
      covDeriv11_5 g (ikDeformBdot5 g Z L₀ A_aux) x α σ b =
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * covDeriv11_5 g (ikDeformB5 g Z A_aux) x μ σ b) +
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g (ikDeformB5 g Z A_aux) x α μ σ b) := by
    let dB : Vec5 → Fin 5 → Fin 5 → Fin 5 → ℝ := covDeriv11_5 g (ikDeformB5 g Z A_aux)
    have hp_Bdot :
        pderiv5 α (fun z => ikDeformBdot5 g Z L₀ A_aux z σ b) x =
          ∑ μ : Fin 5, (pderiv5 α (fun z => L₀ z μ) x * dB x μ σ b +
            L₀ x μ * pderiv5 α (fun z => dB z μ σ b) x) := by
      change pderiv5 α (fun z => ∑ μ : Fin 5, L₀ z μ * dB z μ σ b) x = _
      rw [pderiv5_sum univ (f := fun μ z => L₀ z μ * dB z μ σ b)
        (fun μ _ => (hL₀d μ).fun_mul (hcovBd μ σ b)) α]
      refine Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hcovBd μ σ b) α
    unfold covDeriv11_5
    rw [hp_Bdot]
    change (∑ μ : Fin 5, (pderiv5 α (fun z => L₀ z μ) x * dB x μ σ b +
              L₀ x μ * pderiv5 α (fun z => dB z μ σ b) x)) +
           (∑ lam : Fin 5, christoffel5 g x σ α lam * (∑ μ : Fin 5, L₀ x μ * dB x μ lam b)) -
           (∑ lam : Fin 5, christoffel5 g x lam α b * (∑ μ : Fin 5, L₀ x μ * dB x μ σ lam)) =
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * dB x μ σ b) +
      (∑ μ : Fin 5, L₀ x μ * covDeriv12_5 g (fun z s a l => dB z a s l) x α σ μ b)
    unfold covDerivVec10_5 Coordinate.covariant covDeriv12_5
    generalize christoffel5 g x = Γx
    simp only [Fin.sum_univ_five]
    ring
  have hsum_pal_cov :
      (1 / 2 : ℝ) * (∑ μ : Fin 5, L₀ x μ * covDeriv12_5 g (ikCurlP5 g Z A_aux) x μ σ b α) =
        (∑ μ : Fin 5, L₀ x μ * covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ α b) -
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g (ikDeformB5 g Z A_aux) x μ α σ b) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hc := covDeriv12_palatini_cancellation hOpen hg hZ hA hSymm hdet hx μ σ α b
    linear_combination - (L₀ x μ) * hc
  have hfull := transverse_geodesic_transport_full_lieDerivChristoffel5 hOpen hg hZ hL₀ hSymm hdet
    hx σ α b
  have hcomm_sum :
      ∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g (ikDeformB5 g Z A_aux) x μ α σ b =
        (∑ μ : Fin 5, L₀ x μ * covDeriv2_11_5 g (ikDeformB5 g Z A_aux) x α μ σ b) +
        (∑ μ : Fin 5, L₀ x μ *
          ((∑ lam : Fin 5, riemann5 g x σ lam μ α * ikDeformB5 g Z A_aux x lam b) -
           (∑ lam : Fin 5, riemann5 g x lam b μ α * ikDeformB5 g Z A_aux x σ lam))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hrc := covDeriv2_11_ricci_comm hOpen hg hB_sm hSymm hdet hx μ α σ b
    linear_combination (L₀ x μ) * hrc
  have hdL_pal :
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * covDeriv11_5 g (ikDeformB5 g Z A_aux) x μ σ b) -
      (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * lieDerivChristoffel5 Z g x σ μ b) =
      - (1 / 2 : ℝ) * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * ikCurlP5 g Z A_aux x σ b μ) := by
    have h1 :
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * covDeriv11_5 g (ikDeformB5 g Z A_aux) x μ σ b) -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * lieDerivChristoffel5 Z g x σ μ b) =
        - ∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ *
          (lieDerivChristoffel5 Z g x σ μ b - covDeriv11_5 g (ikDeformB5 g Z A_aux) x μ σ b) := by
      simp only [Fin.sum_univ_five]; ring
    rw [h1]
    simp_rw [ionescu_klainerman_palatini_cancellation hOpen hg hZ hA hSymm hdet hx σ _ b]
    simp only [Fin.sum_univ_five]; ring
  have hcurv_cancel :
      (∑ μ : Fin 5, L₀ x μ * lieDerivRiemann5 Z g x σ b μ α) -
      (∑ μ : Fin 5, L₀ x μ *
        ((∑ lam : Fin 5, riemann5 g x σ lam μ α * ikDeformB5 g Z A_aux x lam b) -
         (∑ lam : Fin 5, riemann5 g x lam b μ α * ikDeformB5 g Z A_aux x σ lam))) =
      (∑ μ : Fin 5, L₀ x μ * ikModifiedCurvature5 g Z A_aux x σ b μ α) +
      (∑ μ : Fin 5, ∑ lam : Fin 5, L₀ x μ *
        (ikDeformB5 g Z A_aux x lam μ * riemann5 g x σ b lam α +
         ikDeformB5 g Z A_aux x lam α * riemann5 g x σ b μ lam)) := by
    have hlieR_eq : ∀ μ : Fin 5,
        lieDerivRiemann5 Z g x σ b μ α =
          ikModifiedCurvature5 g Z A_aux x σ b μ α -
          endomorphAct13_5 (ikDeformB5 g Z A_aux) (riemann5 g) x σ b μ α := fun μ => by
      rw [ikModifiedCurvature5_eq_add_endomorphAct13]; ring
    simp_rw [hlieR_eq]
    unfold endomorphAct13_5
    generalize ikModifiedCurvature5 g Z A_aux x = Wx
    generalize ikDeformB5 g Z A_aux x = Bx
    generalize riemann5 g x = Rx
    simp only [Fin.sum_univ_five]; ring
  have hb_cov_match := hcov_Bdot_eq_b x hx α σ b
  linarith [hsum_pal_cov, hfull, hcomm_sum, hcov11_Bdot_expand, hb_cov_match, hdL_pal, hcurv_cancel]


end TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
