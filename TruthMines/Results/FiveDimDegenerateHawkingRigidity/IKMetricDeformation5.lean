/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.HorizonJetInduction5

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
lemma pderiv5_sum {ι : Type*} (s : Finset ι) {f : ι → Vec5 → ℝ} {x : Vec5}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) (α : Fin 5) :
    pderiv5 α (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, pderiv5 α (f i) x := by
  unfold pderiv5
  have h : HasFDerivAt (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, fderiv ℝ (f i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  rw [h.fderiv, _root_.sum_apply]

lemma pderiv5_mul {f₁ f₂ : Vec5 → ℝ} {x : Vec5}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 5) :
    pderiv5 α (fun z => f₁ z * f₂ z) x =
      pderiv5 α f₁ x * f₂ x + f₁ x * pderiv5 α f₂ x := by
  unfold pderiv5
  have hm : HasFDerivAt (fun z => f₁ z * f₂ z)
      (f₁ x • fderiv ℝ f₂ x + f₂ x • fderiv ℝ f₁ x) x :=
    hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  rw [hm.fderiv]
  simp
  ring
lemma pderiv5_sub {f₁ f₂ : Vec5 → ℝ} {x : Vec5}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (α : Fin 5) :
    pderiv5 α (fun z => f₁ z - f₂ z) x = pderiv5 α f₁ x - pderiv5 α f₂ x := by
  unfold pderiv5
  have hs : HasFDerivAt (fun z => f₁ z - f₂ z) (fderiv ℝ f₁ x - fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.sub hf₂.hasFDerivAt
  rw [hs.fderiv]
  simp

lemma pderiv5_const_mul (c : ℝ) {f : Vec5 → ℝ} {x : Vec5}
    (hf : DifferentiableAt ℝ f x) (α : Fin 5) :
    pderiv5 α (fun z => c * f z) x = c * pderiv5 α f x := by
  unfold pderiv5
  rw [(hf.hasFDerivAt.const_mul c).fderiv]
  simp


/-- Covariant derivative `(∇_α P)_{μν}(x)` of a `(0, 2)` tensor field `P` with respect to `g`. -/
def covDerivSym2_5 (g : Sym2Field5) (P : Sym2Field5) (x : Vec5) (α μ ν : Fin 5) : ℝ :=
  pderiv5 α (fun z => P z μ ν) x -
  (∑ lam : Fin 5, christoffel5 g x lam α μ * P x lam ν) -
  (∑ lam : Fin 5, christoffel5 g x lam α ν * P x μ lam)

/-- `(1, 2)` tensor Lie derivative `(ℒ_Z Γ)^σ_{μν}(x)` of the Levi-Civita connection `christoffel5 g`
along a vector field `Z` (Yano 1957, Ch. III, eq. (4.4)). -/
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

lemma pderiv5_add {f₁ f₂ : Vec5 → ℝ} {x : Vec5}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (μ : Fin 5) :
    pderiv5 μ (fun z => f₁ z + f₂ z) x = pderiv5 μ f₁ x + pderiv5 μ f₂ x := by
  unfold pderiv5
  have ha : HasFDerivAt (fun z => f₁ z + f₂ z) (fderiv ℝ f₁ x + fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.add hf₂.hasFDerivAt
  rw [ha.fderiv]
  simp

lemma pderiv5_congr_nhds {f₁ f₂ : Vec5 → ℝ} {x : Vec5}
    (h : f₁ =ᶠ[nhds x] f₂) (α : Fin 5) :
    pderiv5 α f₁ x = pderiv5 α f₂ x := by
  unfold pderiv5
  rw [h.fderiv_eq]

lemma contDiffOn_matrix5_det {U : Set Vec5} {M : Vec5 → Matrix (Fin 5) (Fin 5) ℝ}
    (hM : ∀ μ ν : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => M x μ ν) U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (M x).det) U := by
  exact Coordinate.smooth_det hM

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
  have hgs : ∀ a b : Fin 5, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  unfold lieDerivMetric5
  have h1 : (∑ σ : Fin 5, Z x σ * pderiv5 σ (fun z => g z μ ν) x) =
      ∑ σ : Fin 5, Z x σ * pderiv5 σ (fun z => g z ν μ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [pderiv5_metric_symm hOpen hSymm hx σ μ ν]
  have h2 : (∑ σ : Fin 5, g x σ ν * pderiv5 μ (fun z => Z z σ) x) =
      ∑ σ : Fin 5, g x ν σ * pderiv5 μ (fun z => Z z σ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [hgs σ ν]
  have h3 : (∑ σ : Fin 5, g x μ σ * pderiv5 ν (fun z => Z z σ) x) =
      ∑ σ : Fin 5, g x σ μ * pderiv5 ν (fun z => Z z σ) x := by
    refine Finset.sum_congr rfl fun σ _ => by rw [hgs μ σ]
  linarith

lemma sum_metric_mul_christoffel5 {U : Set Vec5} {g : Sym2Field5}
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) {x : Vec5} (hx : x ∈ U) (τ μ ν : Fin 5) :
    ∑ σ : Fin 5, g x τ σ * christoffel5 g x σ μ ν =
      (1 / 2 : ℝ) * (pderiv5 μ (fun z => g z ν τ) x +
        pderiv5 ν (fun z => g z μ τ) x - pderiv5 τ (fun z => g z μ ν) x) := by
  exact Coordinate.lower_christoffel pderiv5 (g := g) (x := x) (hdet x hx) τ μ ν

/-- **Exact 5D Yano–Palatini Christoffel Lie-Derivative Identity**
(Yano 1957, Ch. III, eq. (4.6); Ionescu–Klainerman `arXiv:1108.3575`, §2):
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
  have hZ_coord := smoothComponent5 hZ
  have hgs : ∀ a b : Fin 5, g x a b = g x b a := fun a b => by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun (hSymm x hx) b) a
  have hgd (a b : Fin 5) := differentiableComponent5 hOpen hx (hg a b)
  have hpgd (c a b : Fin 5) := differentiablePartial5 hOpen hx (hg a b) c
  have hZd (a : Fin 5) := differentiableComponent5 hOpen hx (hZ_coord a)
  have hpZd (c a : Fin 5) := differentiablePartial5 hOpen hx (hZ_coord a) c
  have hΓd (s a b : Fin 5) := differentiableComponent5 hOpen hx (contDiffOn_christoffel5 hOpen hg hdet s a b)
  have hlow : ∀ τ : Fin 5,
      ∑ ρ : Fin 5, g x τ ρ * lieDerivChristoffel5 Z g x ρ μ ν =
        (1 / 2 : ℝ) *
          (covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ +
           covDerivSym2_5 g (lieDerivMetric5 Z g) x ν μ τ -
           covDerivSym2_5 g (lieDerivMetric5 Z g) x τ μ ν) := by
    intro τ
    have hd_low : ∀ α : Fin 5,
        ∑ ρ : Fin 5, g x τ ρ * pderiv5 α (fun z => christoffel5 g z ρ μ ν) x =
          (1 / 2 : ℝ) * (pderiv5 α (pderiv5 μ (fun z => g z ν τ)) x +
            pderiv5 α (pderiv5 ν (fun z => g z μ τ)) x -
            pderiv5 α (pderiv5 τ (fun z => g z μ ν)) x) -
          ∑ ρ : Fin 5, pderiv5 α (fun z => g z τ ρ) x * christoffel5 g x ρ μ ν := by
      intro α
      have hev : (fun z => ∑ ρ : Fin 5, g z τ ρ * christoffel5 g z ρ μ ν) =ᶠ[nhds x]
          fun z => (1 / 2 : ℝ) * (pderiv5 μ (fun w => g w ν τ) z +
            pderiv5 ν (fun w => g w μ τ) z - pderiv5 τ (fun w => g w μ ν) z) := by
        filter_upwards [hOpen.mem_nhds hx] with z hz
        exact sum_metric_mul_christoffel5 hdet hz τ μ ν
      have h1 := pderiv5_congr_nhds hev α
      rw [pderiv5_sum univ (f := fun ρ z => g z τ ρ * christoffel5 g z ρ μ ν)
        (fun ρ _ => (hgd τ ρ).fun_mul (hΓd ρ μ ν)) α] at h1
      have h1L : (∑ ρ : Fin 5, pderiv5 α (fun z => g z τ ρ * christoffel5 g z ρ μ ν) x) =
          (∑ ρ : Fin 5, pderiv5 α (fun z => g z τ ρ) x * christoffel5 g x ρ μ ν) +
          (∑ ρ : Fin 5, g x τ ρ * pderiv5 α (fun z => christoffel5 g z ρ μ ν) x) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ρ _ => pderiv5_mul (hgd τ ρ) (hΓd ρ μ ν) α
      have h1R : pderiv5 α (fun z => (1 / 2 : ℝ) * (pderiv5 μ (fun w => g w ν τ) z +
            pderiv5 ν (fun w => g w μ τ) z - pderiv5 τ (fun w => g w μ ν) z)) x =
          (1 / 2 : ℝ) * (pderiv5 α (pderiv5 μ (fun z => g z ν τ)) x +
            pderiv5 α (pderiv5 ν (fun z => g z μ τ)) x -
            pderiv5 α (pderiv5 τ (fun z => g z μ ν)) x) := by
        rw [pderiv5_const_mul (1 / 2 : ℝ) (((hpgd μ ν τ).fun_add (hpgd ν μ τ)).fun_sub (hpgd τ μ ν)) α,
            pderiv5_sub ((hpgd μ ν τ).fun_add (hpgd ν μ τ)) (hpgd τ μ ν) α,
            pderiv5_add (hpgd μ ν τ) (hpgd ν μ τ) α]
      linarith
    have hd_pi : ∀ c a b : Fin 5,
        pderiv5 c (fun z => lieDerivMetric5 Z g z a b) x =
          (∑ α : Fin 5, (pderiv5 c (fun z => Z z α) x * pderiv5 α (fun z => g z a b) x +
            Z x α * pderiv5 c (pderiv5 α (fun z => g z a b)) x)) +
          (∑ α : Fin 5, (pderiv5 c (fun z => g z α b) x * pderiv5 a (fun z => Z z α) x +
            g x α b * pderiv5 c (pderiv5 a (fun z => Z z α)) x)) +
          (∑ α : Fin 5, (pderiv5 c (fun z => g z a α) x * pderiv5 b (fun z => Z z α) x +
            g x a α * pderiv5 c (pderiv5 b (fun z => Z z α)) x)) := by
      intro c a b
      unfold lieDerivMetric5
      have hs1 : DifferentiableAt ℝ (fun z => ∑ σ : Fin 5, Z z σ * pderiv5 σ (fun w => g w a b) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hZd σ).fun_mul (hpgd σ a b)
      have hs2 : DifferentiableAt ℝ (fun z => ∑ σ : Fin 5, g z σ b * pderiv5 a (fun w => Z w σ) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hgd σ b).fun_mul (hpZd a σ)
      have hs3 : DifferentiableAt ℝ (fun z => ∑ σ : Fin 5, g z a σ * pderiv5 b (fun w => Z w σ) z) x :=
        DifferentiableAt.fun_sum fun σ _ => (hgd a σ).fun_mul (hpZd b σ)
      rw [pderiv5_add (hs1.fun_add hs2) hs3 c, pderiv5_add hs1 hs2 c,
          pderiv5_sum univ (f := fun σ z => Z z σ * pderiv5 σ (fun w => g w a b) z)
            (fun σ _ => (hZd σ).fun_mul (hpgd σ a b)) c,
          pderiv5_sum univ (f := fun σ z => g z σ b * pderiv5 a (fun w => Z w σ) z)
            (fun σ _ => (hgd σ b).fun_mul (hpZd a σ)) c,
          pderiv5_sum univ (f := fun σ z => g z a σ * pderiv5 b (fun w => Z w σ) z)
            (fun σ _ => (hgd a σ).fun_mul (hpZd b σ)) c]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun σ _ => pderiv5_mul (hZd σ) (hpgd σ a b) c
        · refine Finset.sum_congr rfl fun σ _ => pderiv5_mul (hgd σ b) (hpZd a σ) c
      · refine Finset.sum_congr rfl fun σ _ => pderiv5_mul (hgd a σ) (hpZd b σ) c
    have hΓpi_cancel :
        (∑ lam : Fin 5, christoffel5 g x lam μ ν * lieDerivMetric5 Z g x lam τ) +
        (∑ lam : Fin 5, christoffel5 g x lam μ τ * lieDerivMetric5 Z g x ν lam) +
        (∑ lam : Fin 5, christoffel5 g x lam ν μ * lieDerivMetric5 Z g x lam τ) +
        (∑ lam : Fin 5, christoffel5 g x lam ν τ * lieDerivMetric5 Z g x μ lam) -
        (∑ lam : Fin 5, christoffel5 g x lam τ μ * lieDerivMetric5 Z g x lam ν) -
        (∑ lam : Fin 5, christoffel5 g x lam τ ν * lieDerivMetric5 Z g x μ lam) =
        2 * ∑ ρ : Fin 5, christoffel5 g x ρ μ ν * lieDerivMetric5 Z g x τ ρ := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [christoffel5_symm hOpen hSymm hx lam ν μ,
          christoffel5_symm hOpen hSymm hx lam τ μ,
          christoffel5_symm hOpen hSymm hx lam τ ν,
          lieDerivMetric5_symm hOpen hSymm hx lam τ,
          lieDerivMetric5_symm hOpen hSymm hx ν lam]
      ring
    have hLHS :
        ∑ ρ : Fin 5, g x τ ρ * lieDerivChristoffel5 Z g x ρ μ ν =
          (∑ α : Fin 5, Z x α * ((1 / 2 : ℝ) * (pderiv5 α (pderiv5 μ (fun z => g z ν τ)) x +
            pderiv5 α (pderiv5 ν (fun z => g z μ τ)) x -
            pderiv5 α (pderiv5 τ (fun z => g z μ ν)) x))) -
          (∑ α : Fin 5, ∑ ρ : Fin 5, Z x α * pderiv5 α (fun z => g z τ ρ) x * christoffel5 g x ρ μ ν) -
          (∑ ρ : Fin 5, ∑ α : Fin 5, g x τ ρ * christoffel5 g x α μ ν * pderiv5 α (fun z => Z z ρ) x) +
          (∑ α : Fin 5, ((1 / 2 : ℝ) * (pderiv5 α (fun z => g z ν τ) x +
            pderiv5 ν (fun z => g z α τ) x - pderiv5 τ (fun z => g z α ν) x)) *
            pderiv5 μ (fun z => Z z α) x) +
          (∑ α : Fin 5, ((1 / 2 : ℝ) * (pderiv5 μ (fun z => g z α τ) x +
            pderiv5 α (fun z => g z μ τ) x - pderiv5 τ (fun z => g z μ α) x)) *
            pderiv5 ν (fun z => Z z α) x) +
          (∑ α : Fin 5, g x τ α * pderiv5 μ (pderiv5 ν (fun z => Z z α)) x) := by
      unfold lieDerivChristoffel5
      have hdist : ∑ ρ : Fin 5, g x τ ρ *
            ((∑ α : Fin 5, Z x α * pderiv5 α (fun z => christoffel5 g z ρ μ ν) x) -
             (∑ α : Fin 5, christoffel5 g x α μ ν * pderiv5 α (fun z => Z z ρ) x) +
             (∑ α : Fin 5, christoffel5 g x ρ α ν * pderiv5 μ (fun z => Z z α) x) +
             (∑ α : Fin 5, christoffel5 g x ρ μ α * pderiv5 ν (fun z => Z z α) x) +
             pderiv5 μ (pderiv5 ν (fun z => Z z ρ)) x) =
          (∑ α : Fin 5, Z x α * (∑ ρ : Fin 5, g x τ ρ * pderiv5 α (fun z => christoffel5 g z ρ μ ν) x)) -
          (∑ ρ : Fin 5, ∑ α : Fin 5, g x τ ρ * christoffel5 g x α μ ν * pderiv5 α (fun z => Z z ρ) x) +
          (∑ α : Fin 5, (∑ ρ : Fin 5, g x τ ρ * christoffel5 g x ρ α ν) * pderiv5 μ (fun z => Z z α) x) +
          (∑ α : Fin 5, (∑ ρ : Fin 5, g x τ ρ * christoffel5 g x ρ μ α) * pderiv5 ν (fun z => Z z α) x) +
          (∑ α : Fin 5, g x τ α * pderiv5 μ (pderiv5 ν (fun z => Z z α)) x) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hdist]
      simp_rw [hd_low, sum_metric_mul_christoffel5 hdet hx]
      simp only [Fin.sum_univ_five]; ring
    have hRHS :
        (1 / 2 : ℝ) *
          (covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ +
           covDerivSym2_5 g (lieDerivMetric5 Z g) x ν μ τ -
           covDerivSym2_5 g (lieDerivMetric5 Z g) x τ μ ν) =
        (1 / 2 : ℝ) * (pderiv5 μ (fun z => lieDerivMetric5 Z g z ν τ) x +
          pderiv5 ν (fun z => lieDerivMetric5 Z g z μ τ) x -
          pderiv5 τ (fun z => lieDerivMetric5 Z g z μ ν) x) -
        ∑ ρ : Fin 5, christoffel5 g x ρ μ ν * lieDerivMetric5 Z g x τ ρ := by
      unfold covDerivSym2_5
      linarith [hΓpi_cancel]
    have hΓpi_expand :
        ∑ ρ : Fin 5, christoffel5 g x ρ μ ν * lieDerivMetric5 Z g x τ ρ =
          (∑ α : Fin 5, ∑ ρ : Fin 5, Z x α * pderiv5 α (fun z => g z τ ρ) x * christoffel5 g x ρ μ ν) +
          (∑ α : Fin 5, ((1 / 2 : ℝ) * (pderiv5 μ (fun z => g z ν α) x +
            pderiv5 ν (fun z => g z μ α) x - pderiv5 α (fun z => g z μ ν) x)) *
            pderiv5 τ (fun z => Z z α) x) +
          (∑ ρ : Fin 5, ∑ α : Fin 5, g x τ ρ * christoffel5 g x α μ ν * pderiv5 α (fun z => Z z ρ) x) := by
      unfold lieDerivMetric5
      have h1 : ∑ ρ : Fin 5, christoffel5 g x ρ μ ν *
            ((∑ α : Fin 5, Z x α * pderiv5 α (fun z => g z τ ρ) x) +
             (∑ α : Fin 5, g x α ρ * pderiv5 τ (fun z => Z z α) x) +
             (∑ α : Fin 5, g x τ α * pderiv5 ρ (fun z => Z z α) x)) =
          (∑ α : Fin 5, ∑ ρ : Fin 5, Z x α * pderiv5 α (fun z => g z τ ρ) x * christoffel5 g x ρ μ ν) +
          (∑ α : Fin 5, (∑ ρ : Fin 5, g x α ρ * christoffel5 g x ρ μ ν) * pderiv5 τ (fun z => Z z α) x) +
          (∑ ρ : Fin 5, ∑ α : Fin 5, g x τ ρ * christoffel5 g x α μ ν * pderiv5 α (fun z => Z z ρ) x) := by
        simp only [Fin.sum_univ_five]; ring
      rw [h1]
      simp_rw [sum_metric_mul_christoffel5 hdet hx]
    rw [hLHS, hRHS, hΓpi_expand, hd_pi μ ν τ, hd_pi ν μ τ, hd_pi τ μ ν]
    have hdiff_zero :
        ((∑ α : Fin 5, Z x α * ((1 / 2 : ℝ) * (pderiv5 α (pderiv5 μ (fun z => g z ν τ)) x +
            pderiv5 α (pderiv5 ν (fun z => g z μ τ)) x -
            pderiv5 α (pderiv5 τ (fun z => g z μ ν)) x))) +
         (∑ α : Fin 5, ((1 / 2 : ℝ) * (pderiv5 α (fun z => g z ν τ) x +
            pderiv5 ν (fun z => g z α τ) x - pderiv5 τ (fun z => g z α ν) x)) *
            pderiv5 μ (fun z => Z z α) x) +
         (∑ α : Fin 5, ((1 / 2 : ℝ) * (pderiv5 μ (fun z => g z α τ) x +
            pderiv5 α (fun z => g z μ τ) x - pderiv5 τ (fun z => g z μ α) x)) *
            pderiv5 ν (fun z => Z z α) x) +
         (∑ α : Fin 5, g x τ α * pderiv5 μ (pderiv5 ν (fun z => Z z α)) x) +
         (∑ α : Fin 5, ((1 / 2 : ℝ) * (pderiv5 μ (fun z => g z ν α) x +
            pderiv5 ν (fun z => g z μ α) x - pderiv5 α (fun z => g z μ ν) x)) *
            pderiv5 τ (fun z => Z z α) x)) -
        ((1 / 2 : ℝ) * (
          ((∑ α : Fin 5, (pderiv5 μ (fun z => Z z α) x * pderiv5 α (fun z => g z ν τ) x +
            Z x α * pderiv5 μ (pderiv5 α (fun z => g z ν τ)) x)) +
           (∑ α : Fin 5, (pderiv5 μ (fun z => g z α τ) x * pderiv5 ν (fun z => Z z α) x +
            g x α τ * pderiv5 μ (pderiv5 ν (fun z => Z z α)) x)) +
           (∑ α : Fin 5, (pderiv5 μ (fun z => g z ν α) x * pderiv5 τ (fun z => Z z α) x +
            g x ν α * pderiv5 μ (pderiv5 τ (fun z => Z z α)) x))) +
          ((∑ α : Fin 5, (pderiv5 ν (fun z => Z z α) x * pderiv5 α (fun z => g z μ τ) x +
            Z x α * pderiv5 ν (pderiv5 α (fun z => g z μ τ)) x)) +
           (∑ α : Fin 5, (pderiv5 ν (fun z => g z α τ) x * pderiv5 μ (fun z => Z z α) x +
            g x α τ * pderiv5 ν (pderiv5 μ (fun z => Z z α)) x)) +
           (∑ α : Fin 5, (pderiv5 ν (fun z => g z μ α) x * pderiv5 τ (fun z => Z z α) x +
            g x μ α * pderiv5 ν (pderiv5 τ (fun z => Z z α)) x))) -
          ((∑ α : Fin 5, (pderiv5 τ (fun z => Z z α) x * pderiv5 α (fun z => g z μ ν) x +
            Z x α * pderiv5 τ (pderiv5 α (fun z => g z μ ν)) x)) +
           (∑ α : Fin 5, (pderiv5 τ (fun z => g z α ν) x * pderiv5 μ (fun z => Z z α) x +
            g x α ν * pderiv5 τ (pderiv5 μ (fun z => Z z α)) x)) +
           (∑ α : Fin 5, (pderiv5 τ (fun z => g z μ α) x * pderiv5 ν (fun z => Z z α) x +
            g x μ α * pderiv5 τ (pderiv5 ν (fun z => Z z α)) x))))) = 0 := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      convert Finset.sum_const_zero with α _
      rw [pderiv5_comm_of_contDiffOn hOpen (hg ν τ) hx μ α,
          pderiv5_comm_of_contDiffOn hOpen (hg μ τ) hx ν α,
          pderiv5_comm_of_contDiffOn hOpen (hg μ ν) hx τ α,
          pderiv5_comm_of_contDiffOn hOpen (hZ_coord α) hx ν μ,
          pderiv5_comm_of_contDiffOn hOpen (hZ_coord α) hx τ μ,
          pderiv5_comm_of_contDiffOn hOpen (hZ_coord α) hx τ ν,
          hgs α τ, hgs α ν, hgs μ α,
          pderiv5_metric_symm hOpen hSymm hx τ α ν,
          pderiv5_metric_symm hOpen hSymm hx τ μ α,
          pderiv5_metric_symm hOpen hSymm hx μ ν α,
          pderiv5_metric_symm hOpen hSymm hx ν μ α]
      ring
    linarith [hdiff_zero]
  rw [raise_lower (hdet x hx) (fun ρ => lieDerivChristoffel5 Z g x ρ μ ν) σ]
  simp_rw [hlow]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ => by ring

/-- **Exact 5D Yano Curvature Lie-Derivative Identity**
(Yano 1957, Ch. III, eq. (4.9); Ionescu–Klainerman `arXiv:1108.3575`, §2, eq. (2.9)):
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
  have hZ_coord := smoothComponent5 hZ
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hZd (a : Fin 5) := differentiableComponent5 hOpen hx (hZ_coord a)
  have hpZd (c a : Fin 5) := differentiablePartial5 hOpen hx (hZ_coord a) c
  have hppZd : ∀ d c a : Fin 5, DifferentiableAt ℝ (pderiv5 d (pderiv5 c (fun z => Z z a))) x :=
    fun d c a =>
      ((contDiffOn_pderiv5_of_isOpen hOpen
        (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord a) c) d).contDiffAt
          (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hΓd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hΓ_sm s a b)
  have hpΓd : ∀ c s a b : Fin 5, DifferentiableAt ℝ (pderiv5 c (fun z => christoffel5 g z s a b)) x :=
    fun c s a b =>
      ((contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s a b) c).contDiffAt
        (hOpen.mem_nhds hx)).differentiableAt (by simp)
  have hd_riem : ∀ α : Fin 5,
      pderiv5 α (fun z => riemann5 g z σ ρ μ ν) x =
        pderiv5 α (pderiv5 μ (fun z => christoffel5 g z σ ν ρ)) x -
        pderiv5 α (pderiv5 ν (fun z => christoffel5 g z σ μ ρ)) x +
        ∑ lam : Fin 5,
          ((pderiv5 α (fun z => christoffel5 g z σ μ lam) x * christoffel5 g x lam ν ρ +
            christoffel5 g x σ μ lam * pderiv5 α (fun z => christoffel5 g z lam ν ρ) x) -
           (pderiv5 α (fun z => christoffel5 g z σ ν lam) x * christoffel5 g x lam μ ρ +
            christoffel5 g x σ ν lam * pderiv5 α (fun z => christoffel5 g z lam μ ρ) x)) := by
    intro α
    unfold riemann5 Coordinate.riemann
    have hq : DifferentiableAt ℝ (fun z => ∑ lam : Fin 5,
        (christoffel5 g z σ μ lam * christoffel5 g z lam ν ρ -
         christoffel5 g z σ ν lam * christoffel5 g z lam μ ρ)) x :=
      DifferentiableAt.fun_sum fun lam _ =>
        ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)).fun_sub ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ))
    rw [pderiv5_add ((hpΓd μ σ ν ρ).fun_sub (hpΓd ν σ μ ρ)) hq α,
        pderiv5_sub (hpΓd μ σ ν ρ) (hpΓd ν σ μ ρ) α,
        pderiv5_sum univ (f := fun lam z =>
          christoffel5 g z σ μ lam * christoffel5 g z lam ν ρ -
          christoffel5 g z σ ν lam * christoffel5 g z lam μ ρ)
          (fun lam _ => ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)).fun_sub
            ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ))) α]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [pderiv5_sub ((hΓd σ μ lam).fun_mul (hΓd lam ν ρ)) ((hΓd σ ν lam).fun_mul (hΓd lam μ ρ)) α,
        pderiv5_mul (hΓd σ μ lam) (hΓd lam ν ρ) α,
        pderiv5_mul (hΓd σ ν lam) (hΓd lam μ ρ) α]
  have hd_B : ∀ c a b : Fin 5,
      pderiv5 c (fun z => lieDerivChristoffel5 Z g z σ a b) x =
        (∑ α : Fin 5, (pderiv5 c (fun z => Z z α) x * pderiv5 α (fun z => christoffel5 g z σ a b) x +
          Z x α * pderiv5 c (pderiv5 α (fun z => christoffel5 g z σ a b)) x)) -
        (∑ α : Fin 5, (pderiv5 c (fun z => christoffel5 g z α a b) x * pderiv5 α (fun z => Z z σ) x +
          christoffel5 g x α a b * pderiv5 c (pderiv5 α (fun z => Z z σ)) x)) +
        (∑ α : Fin 5, (pderiv5 c (fun z => christoffel5 g z σ α b) x * pderiv5 a (fun z => Z z α) x +
          christoffel5 g x σ α b * pderiv5 c (pderiv5 a (fun z => Z z α)) x)) +
        (∑ α : Fin 5, (pderiv5 c (fun z => christoffel5 g z σ a α) x * pderiv5 b (fun z => Z z α) x +
          christoffel5 g x σ a α * pderiv5 c (pderiv5 b (fun z => Z z α)) x)) +
        pderiv5 c (pderiv5 a (pderiv5 b (fun z => Z z σ))) x := by
    intro c a b
    unfold lieDerivChristoffel5
    have ht1 : DifferentiableAt ℝ (fun z => ∑ α : Fin 5, Z z α * pderiv5 α (fun w => christoffel5 g w σ a b) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hZd α).fun_mul (hpΓd α σ a b)
    have ht2 : DifferentiableAt ℝ (fun z => ∑ α : Fin 5, christoffel5 g z α a b * pderiv5 α (fun w => Z w σ) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd α a b).fun_mul (hpZd α σ)
    have ht3 : DifferentiableAt ℝ (fun z => ∑ α : Fin 5, christoffel5 g z σ α b * pderiv5 a (fun w => Z w α) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd σ α b).fun_mul (hpZd a α)
    have ht5 : DifferentiableAt ℝ (fun z => ∑ α : Fin 5, christoffel5 g z σ a α * pderiv5 b (fun w => Z w α) z) x :=
      DifferentiableAt.fun_sum fun α _ => (hΓd σ a α).fun_mul (hpZd b α)
    rw [pderiv5_add (((ht1.fun_sub ht2).fun_add ht3).fun_add ht5) (hppZd a b σ) c,
        pderiv5_add ((ht1.fun_sub ht2).fun_add ht3) ht5 c,
        pderiv5_add (ht1.fun_sub ht2) ht3 c,
        pderiv5_sub ht1 ht2 c,
        pderiv5_sum univ (f := fun α z => Z z α * pderiv5 α (fun w => christoffel5 g w σ a b) z)
          (fun α _ => (hZd α).fun_mul (hpΓd α σ a b)) c,
        pderiv5_sum univ (f := fun α z => christoffel5 g z α a b * pderiv5 α (fun w => Z w σ) z)
          (fun α _ => (hΓd α a b).fun_mul (hpZd α σ)) c,
        pderiv5_sum univ (f := fun α z => christoffel5 g z σ α b * pderiv5 a (fun w => Z w α) z)
          (fun α _ => (hΓd σ α b).fun_mul (hpZd a α)) c,
        pderiv5_sum univ (f := fun α z => christoffel5 g z σ a α * pderiv5 b (fun w => Z w α) z)
          (fun α _ => (hΓd σ a α).fun_mul (hpZd b α)) c]
    congr 1
    congr 1
    · congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun α _ => pderiv5_mul (hZd α) (hpΓd α σ a b) c
        · refine Finset.sum_congr rfl fun α _ => pderiv5_mul (hΓd α a b) (hpZd α σ) c
      · refine Finset.sum_congr rfl fun α _ => pderiv5_mul (hΓd σ α b) (hpZd a α) c
    · refine Finset.sum_congr rfl fun α _ => pderiv5_mul (hΓd σ a α) (hpZd b α) c
  unfold covDeriv12_5
  have htor :
      (∑ lam : Fin 5, christoffel5 g x lam μ ν * lieDerivChristoffel5 Z g x σ lam ρ) =
      (∑ lam : Fin 5, christoffel5 g x lam ν μ * lieDerivChristoffel5 Z g x σ lam ρ) := by
    refine Finset.sum_congr rfl fun lam _ => by
      rw [christoffel5_symm hOpen hSymm hx lam μ ν]
  rw [htor, hd_B μ ν ρ, hd_B ν μ ρ]
  unfold lieDerivRiemann5
  simp_rw [hd_riem]
  unfold lieDerivChristoffel5 riemann5 Coordinate.riemann
  have h3rd :
      pderiv5 μ (pderiv5 ν (pderiv5 ρ (fun z => Z z σ))) x =
      pderiv5 ν (pderiv5 μ (pderiv5 ρ (fun z => Z z σ))) x :=
    pderiv5_comm_of_contDiffOn hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord σ) ρ) hx μ ν
  rw [h3rd]
  have hΓ_comm_μ : ∀ α : Fin 5,
      pderiv5 μ (pderiv5 α (fun z => christoffel5 g z σ ν ρ)) x =
      pderiv5 α (pderiv5 μ (fun z => christoffel5 g z σ ν ρ)) x :=
    fun α => pderiv5_comm_of_contDiffOn hOpen (hΓ_sm σ ν ρ) hx μ α
  have hΓ_comm_ν : ∀ α : Fin 5,
      pderiv5 ν (pderiv5 α (fun z => christoffel5 g z σ μ ρ)) x =
      pderiv5 α (pderiv5 ν (fun z => christoffel5 g z σ μ ρ)) x :=
    fun α => pderiv5_comm_of_contDiffOn hOpen (hΓ_sm σ μ ρ) hx ν α
  have hZ_comm_νμ : ∀ α : Fin 5,
      pderiv5 ν (pderiv5 μ (fun z => Z z α)) x =
      pderiv5 μ (pderiv5 ν (fun z => Z z α)) x :=
    fun α => pderiv5_comm_of_contDiffOn hOpen (hZ_coord α) hx ν μ
  simp_rw [hΓ_comm_μ, hΓ_comm_ν, hZ_comm_νμ]
  simp only [Fin.sum_univ_five]
  ring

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
  rw [lieDerivChristoffel5_eq_palatini hOpen hg hZ hSymm hdet hx σ μ ν,
      lieDerivChristoffel5_eq_palatini hOpen hg hZ hSymm hdet hx σ ν μ]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hsym_cov : covDerivSym2_5 g (lieDerivMetric5 Z g) x τ μ ν =
      covDerivSym2_5 g (lieDerivMetric5 Z g) x τ ν μ := by
    unfold covDerivSym2_5
    have hev : (fun z => lieDerivMetric5 Z g z μ ν) =ᶠ[nhds x]
        fun z => lieDerivMetric5 Z g z ν μ := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact lieDerivMetric5_symm hOpen hSymm hz μ ν
    rw [pderiv5_congr_nhds hev τ]
    have h1 : (∑ lam : Fin 5, christoffel5 g x lam τ μ * lieDerivMetric5 Z g x lam ν) =
        ∑ lam : Fin 5, christoffel5 g x lam τ μ * lieDerivMetric5 Z g x ν lam := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric5_symm hOpen hSymm hx lam ν]
    have h2 : (∑ lam : Fin 5, christoffel5 g x lam τ ν * lieDerivMetric5 Z g x μ lam) =
        ∑ lam : Fin 5, christoffel5 g x lam τ ν * lieDerivMetric5 Z g x lam μ := by
      refine Finset.sum_congr rfl fun lam _ => by rw [lieDerivMetric5_symm hOpen hSymm hx μ lam]
    linarith
  rw [hsym_cov]
  ring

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
    pderiv5_comm_of_contDiffOn hOpen (hΓ_sm σ ν ρ) hx μ α
  have hc2 : pderiv5 ν (pderiv5 α (fun z => christoffel5 g z σ μ ρ)) x =
      pderiv5 α (pderiv5 ν (fun z => christoffel5 g z σ μ ρ)) x :=
    pderiv5_comm_of_contDiffOn hOpen (hΓ_sm σ μ ρ) hx ν α
  have hc3 : pderiv5 ν (pderiv5 μ (fun z => christoffel5 g z σ α ρ)) x =
      pderiv5 μ (pderiv5 ν (fun z => christoffel5 g z σ α ρ)) x :=
    pderiv5_comm_of_contDiffOn hOpen (hΓ_sm σ α ρ) hx ν μ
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
  have hZ_coord := smoothComponent5 hZ
  have hL₀_coord := smoothComponent5 hL₀
  have hpi_sm : ∀ a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivMetric5 Z g z a b) U := by
    intro a b
    unfold lieDerivMetric5
    exact ((ContDiffOn.sum fun σ _ => (hZ_coord σ).mul (contDiffOn_pderiv5_of_isOpen hOpen (hg a b) σ)).add
      (ContDiffOn.sum fun σ _ => (hg σ b).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord σ) a))).add
      (ContDiffOn.sum fun σ _ => (hg a σ).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord σ) b))
  have hgauge_cov : ∀ x ∈ U, ∀ α β : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x α μ β =
        - ∑ μ : Fin 5, covDerivVec10_5 g L₀ x α μ * lieDerivMetric5 Z g x μ β := by
    intro x hx α β
    have hL₀d (μ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord μ)
    have hpid (μ : Fin 5) := differentiableComponent5 hOpen hx (hpi_sm μ β)
    have hev : (fun z => ∑ μ : Fin 5, L₀ z μ * lieDerivMetric5 Z g z μ β) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hL₀_gauge z hz β
    have hd0 : pderiv5 α (fun z => ∑ μ : Fin 5, L₀ z μ * lieDerivMetric5 Z g z μ β) x = 0 := by
      rw [pderiv5_congr_nhds hev α]; unfold pderiv5; simp
    rw [pderiv5_sum univ (f := fun μ z => L₀ z μ * lieDerivMetric5 Z g z μ β)
      (fun μ _ => (hL₀d μ).fun_mul (hpid μ)) α] at hd0
    have hprod : (∑ μ : Fin 5, pderiv5 α (fun z => L₀ z μ * lieDerivMetric5 Z g z μ β) x) =
        (∑ μ : Fin 5, pderiv5 α (fun z => L₀ z μ) x * lieDerivMetric5 Z g x μ β) +
        (∑ μ : Fin 5, L₀ x μ * pderiv5 α (fun z => lieDerivMetric5 Z g z μ β) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hpid μ) α
    rw [hprod] at hd0
    have hlast_zero :
        ∑ μ : Fin 5, L₀ x μ *
          (∑ lam : Fin 5, christoffel5 g x lam α β * lieDerivMetric5 Z g x μ lam) = 0 := by
      have hswap :
          ∑ μ : Fin 5, L₀ x μ *
            (∑ lam : Fin 5, christoffel5 g x lam α β * lieDerivMetric5 Z g x μ lam) =
          ∑ lam : Fin 5, christoffel5 g x lam α β *
            (∑ μ : Fin 5, L₀ x μ * lieDerivMetric5 Z g x μ lam) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hswap]
      refine Finset.sum_eq_zero fun lam _ => by rw [hL₀_gauge x hx lam, mul_zero]
    unfold covDerivSym2_5 covDerivVec10_5 Coordinate.covariant
    have hreindex :
        ∑ μ : Fin 5, (pderiv5 α (fun z => L₀ z μ) x +
          ∑ lam : Fin 5, christoffel5 g x μ α lam * L₀ x lam) * lieDerivMetric5 Z g x μ β +
        ∑ μ : Fin 5, L₀ x μ * (pderiv5 α (fun z => lieDerivMetric5 Z g z μ β) x -
          (∑ lam : Fin 5, christoffel5 g x lam α μ * lieDerivMetric5 Z g x lam β) -
          (∑ lam : Fin 5, christoffel5 g x lam α β * lieDerivMetric5 Z g x μ lam)) =
        ((∑ μ : Fin 5, pderiv5 α (fun z => L₀ z μ) x * lieDerivMetric5 Z g x μ β) +
         (∑ μ : Fin 5, L₀ x μ * pderiv5 α (fun z => lieDerivMetric5 Z g z μ β) x)) -
        ∑ μ : Fin 5, L₀ x μ *
          (∑ lam : Fin 5, christoffel5 g x lam α β * lieDerivMetric5 Z g x μ lam) := by
      simp only [Fin.sum_univ_five]; ring
    linarith [hd0, hlast_zero, hreindex]
  have hode : ∀ x ∈ U, ∀ ν τ : Fin 5,
      ∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ =
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivMetric5 Z g x μ τ) -
        (∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * lieDerivMetric5 Z g x μ ν) +
        2 * ∑ σ : Fin 5, g x τ σ * transverseChristoffelDef5 Z L₀ g x σ ν := by
    intro x hx ν τ
    have hpal_low : ∀ μ : Fin 5,
        2 * ∑ σ : Fin 5, g x τ σ * lieDerivChristoffel5 Z g x σ μ ν =
          covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ +
          covDerivSym2_5 g (lieDerivMetric5 Z g) x ν μ τ -
          covDerivSym2_5 g (lieDerivMetric5 Z g) x τ μ ν := by
      intro μ
      simp_rw [lieDerivChristoffel5_eq_palatini hOpen hg hZ hSymm hdet hx _ μ ν]
      rw [Coordinate.contract_half_inverse (g x) (hdet x hx) (fun ρ =>
        covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν ρ +
        covDerivSym2_5 g (lieDerivMetric5 Z g) x ν μ ρ -
        covDerivSym2_5 g (lieDerivMetric5 Z g) x ρ μ ν) τ]
      ring
    have hsum_pal :
        2 * ∑ σ : Fin 5, g x τ σ * transverseChristoffelDef5 Z L₀ g x σ ν =
          (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ) +
          (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x ν μ τ) -
          (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x τ μ ν) := by
      unfold transverseChristoffelDef5
      have hsymB : ∀ σ μ : Fin 5,
          lieDerivChristoffel5 Z g x σ ν μ = lieDerivChristoffel5 Z g x σ μ ν :=
        fun σ μ => lieDerivChristoffel5_symm hOpen hg hZ hSymm hdet hx σ ν μ
      simp_rw [hsymB]
      have hexch :
          2 * ∑ σ : Fin 5, g x τ σ * (∑ μ : Fin 5, L₀ x μ * lieDerivChristoffel5 Z g x σ μ ν) =
          ∑ μ : Fin 5, L₀ x μ * (2 * ∑ σ : Fin 5, g x τ σ * lieDerivChristoffel5 Z g x σ μ ν) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hexch]
      simp_rw [hpal_low]
      simp only [Fin.sum_univ_five]; ring
    rw [hgauge_cov x hx ν τ, hgauge_cov x hx τ ν] at hsum_pal
    linarith [hsum_pal]
  refine ⟨hode, ?_⟩
  intro x hx σ
  have hlow_zero : ∀ τ : Fin 5,
      ∑ ρ : Fin 5, g x τ ρ * (∑ μ : Fin 5, L₀ x μ * transverseChristoffelDef5 Z L₀ g x ρ μ) = 0 := by
    intro τ
    have hmul2 :
        2 * ∑ ρ : Fin 5, g x τ ρ * (∑ μ : Fin 5, L₀ x μ * transverseChristoffelDef5 Z L₀ g x ρ μ) =
        ∑ ν : Fin 5, L₀ x ν * (2 * ∑ ρ : Fin 5, g x τ ρ * transverseChristoffelDef5 Z L₀ g x ρ ν) := by
      simp only [Fin.sum_univ_five]; ring
    have hode' : ∀ ν : Fin 5,
        2 * ∑ ρ : Fin 5, g x τ ρ * transverseChristoffelDef5 Z L₀ g x ρ ν =
          (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ) -
          (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivMetric5 Z g x μ τ) +
          (∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * lieDerivMetric5 Z g x μ ν) :=
      fun ν => by linarith [hode x hx ν τ]
    have h2 : ∑ ν : Fin 5, L₀ x ν * (2 * ∑ ρ : Fin 5, g x τ ρ * transverseChristoffelDef5 Z L₀ g x ρ ν) =
        (∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ)) -
        (∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivMetric5 Z g x μ τ)) +
        (∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * lieDerivMetric5 Z g x μ ν)) := by
      simp_rw [hode']
      simp only [Fin.sum_univ_five]; ring
    have ht1 : ∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ) = 0 := by
      have hex : ∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, L₀ x μ * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ) =
          ∑ μ : Fin 5, L₀ x μ * (∑ ν : Fin 5, L₀ x ν * covDerivSym2_5 g (lieDerivMetric5 Z g) x μ ν τ) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      simp_rw [hgauge_cov x hx _ τ]
      have hex2 : ∑ μ : Fin 5, L₀ x μ * (- ∑ ν : Fin 5, covDerivVec10_5 g L₀ x μ ν * lieDerivMetric5 Z g x ν τ) =
          - ∑ ν : Fin 5, (∑ μ : Fin 5, L₀ x μ * covDerivVec10_5 g L₀ x μ ν) * lieDerivMetric5 Z g x ν τ := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex2]
      simp_rw [covDerivVec5_zero_iff_covDerivVec10_5 (hL₀_geod x hx)]
      simp
    have ht2 : ∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivMetric5 Z g x μ τ) = 0 := by
      have hex : ∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * lieDerivMetric5 Z g x μ τ) =
          ∑ μ : Fin 5, (∑ ν : Fin 5, L₀ x ν * covDerivVec10_5 g L₀ x ν μ) * lieDerivMetric5 Z g x μ τ := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      simp_rw [covDerivVec5_zero_iff_covDerivVec10_5 (hL₀_geod x hx)]
      simp
    have ht3 : ∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * lieDerivMetric5 Z g x μ ν) = 0 := by
      have hex : ∑ ν : Fin 5, L₀ x ν * (∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * lieDerivMetric5 Z g x μ ν) =
          ∑ μ : Fin 5, covDerivVec10_5 g L₀ x τ μ * (∑ ν : Fin 5, L₀ x ν * lieDerivMetric5 Z g x μ ν) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun μ _ => ?_
      have hsym_pi : ∑ ν : Fin 5, L₀ x ν * lieDerivMetric5 Z g x μ ν =
          ∑ ν : Fin 5, L₀ x ν * lieDerivMetric5 Z g x ν μ := by
        refine Finset.sum_congr rfl fun ν _ => by rw [lieDerivMetric5_symm hOpen hSymm hx μ ν]
      rw [hsym_pi, hL₀_gauge x hx μ, mul_zero]
    linarith [hmul2, h2, ht1, ht2, ht3]
  exact (raise_lower (hdet x hx)
    (fun ρ => ∑ μ : Fin 5, L₀ x μ * transverseChristoffelDef5 Z L₀ g x ρ μ) σ).trans
    (Finset.sum_eq_zero fun τ _ => by rw [hlow_zero τ, mul_zero])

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
  have hZ_coord := smoothComponent5 hZ
  have hL₀_coord := smoothComponent5 hL₀
  have hΓ_sm := contDiffOn_christoffel5 hOpen hg hdet
  have hB_sm : ∀ s a b : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => lieDerivChristoffel5 Z g z s a b) U := by
    intro s a b
    unfold lieDerivChristoffel5
    exact ((((ContDiffOn.sum fun α _ => (hZ_coord α).mul (contDiffOn_pderiv5_of_isOpen hOpen (hΓ_sm s a b) α)).sub
      (ContDiffOn.sum fun α _ => (hΓ_sm α a b).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) α))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s α b).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord α) a))).add
      (ContDiffOn.sum fun α _ => (hΓ_sm s a α).mul (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord α) b))).add
      (contDiffOn_pderiv5_of_isOpen hOpen (contDiffOn_pderiv5_of_isOpen hOpen (hZ_coord s) b) a)
  have hb_sm : ∀ s a : Fin 5, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => transverseChristoffelDef5 Z L₀ g z s a) U :=
    fun s a => ContDiffOn.sum fun ρ _ => (hL₀_coord ρ).mul (hB_sm s a ρ)
  intro x hx σ ν
  have hL₀d (ρ : Fin 5) := differentiableComponent5 hOpen hx (hL₀_coord ρ)
  have hBd (s a b : Fin 5) := differentiableComponent5 hOpen hx (hB_sm s a b)
  have hbd (s a : Fin 5) := differentiableComponent5 hOpen hx (hb_sm s a)
  have hleib : ∀ α β : Fin 5,
      covDeriv11_5 g (transverseChristoffelDef5 Z L₀ g) x α σ β =
        (∑ ρ : Fin 5, covDerivVec10_5 g L₀ x α ρ * lieDerivChristoffel5 Z g x σ β ρ) +
        (∑ ρ : Fin 5, L₀ x ρ * covDeriv12_5 g (lieDerivChristoffel5 Z g) x α σ β ρ) := by
    intro α β
    unfold covDeriv11_5 covDerivVec10_5 Coordinate.covariant covDeriv12_5
    have hp_b : pderiv5 α (fun z => transverseChristoffelDef5 Z L₀ g z σ β) x =
        ∑ ρ : Fin 5, (pderiv5 α (fun z => L₀ z ρ) x * lieDerivChristoffel5 Z g x σ β ρ +
          L₀ x ρ * pderiv5 α (fun z => lieDerivChristoffel5 Z g z σ β ρ) x) := by
      unfold transverseChristoffelDef5
      rw [pderiv5_sum univ (f := fun ρ z => L₀ z ρ * lieDerivChristoffel5 Z g z σ β ρ)
        (fun ρ _ => (hL₀d ρ).fun_mul (hBd σ β ρ)) α]
      refine Finset.sum_congr rfl fun ρ _ => pderiv5_mul (hL₀d ρ) (hBd σ β ρ) α
    rw [hp_b]
    unfold transverseChristoffelDef5
    simp only [Fin.sum_univ_five]
    ring
  have hb_orth_cov :
      ∑ μ : Fin 5, L₀ x μ * covDeriv11_5 g (transverseChristoffelDef5 Z L₀ g) x ν σ μ =
        - ∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * transverseChristoffelDef5 Z L₀ g x σ μ := by
    have hev : (fun z => ∑ μ : Fin 5, L₀ z μ * transverseChristoffelDef5 Z L₀ g z σ μ) =ᶠ[nhds x]
        fun _ => (0 : ℝ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact hL₀_b_zero z hz σ
    have hd0 : pderiv5 ν (fun z => ∑ μ : Fin 5, L₀ z μ * transverseChristoffelDef5 Z L₀ g z σ μ) x = 0 := by
      rw [pderiv5_congr_nhds hev ν]; unfold pderiv5; simp
    rw [pderiv5_sum univ (f := fun μ z => L₀ z μ * transverseChristoffelDef5 Z L₀ g z σ μ)
      (fun μ _ => (hL₀d μ).fun_mul (hbd σ μ)) ν] at hd0
    have hprod : (∑ μ : Fin 5, pderiv5 ν (fun z => L₀ z μ * transverseChristoffelDef5 Z L₀ g z σ μ) x) =
        (∑ μ : Fin 5, pderiv5 ν (fun z => L₀ z μ) x * transverseChristoffelDef5 Z L₀ g x σ μ) +
        (∑ μ : Fin 5, L₀ x μ * pderiv5 ν (fun z => transverseChristoffelDef5 Z L₀ g z σ μ) x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => pderiv5_mul (hL₀d μ) (hbd σ μ) ν
    rw [hprod] at hd0
    have hup_zero :
        ∑ μ : Fin 5, L₀ x μ *
          (∑ lam : Fin 5, christoffel5 g x σ ν lam * transverseChristoffelDef5 Z L₀ g x lam μ) = 0 := by
      have hex : ∑ μ : Fin 5, L₀ x μ *
            (∑ lam : Fin 5, christoffel5 g x σ ν lam * transverseChristoffelDef5 Z L₀ g x lam μ) =
          ∑ lam : Fin 5, christoffel5 g x σ ν lam *
            (∑ μ : Fin 5, L₀ x μ * transverseChristoffelDef5 Z L₀ g x lam μ) := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      refine Finset.sum_eq_zero fun lam _ => by rw [hL₀_b_zero x hx lam, mul_zero]
    unfold covDeriv11_5 covDerivVec10_5 Coordinate.covariant
    have hreindex :
        ∑ μ : Fin 5, (pderiv5 ν (fun z => L₀ z μ) x +
          ∑ lam : Fin 5, christoffel5 g x μ ν lam * L₀ x lam) * transverseChristoffelDef5 Z L₀ g x σ μ +
        ∑ μ : Fin 5, L₀ x μ * (pderiv5 ν (fun z => transverseChristoffelDef5 Z L₀ g z σ μ) x +
          (∑ lam : Fin 5, christoffel5 g x σ ν lam * transverseChristoffelDef5 Z L₀ g x lam μ) -
          (∑ lam : Fin 5, christoffel5 g x lam ν μ * transverseChristoffelDef5 Z L₀ g x σ lam)) =
        ((∑ μ : Fin 5, pderiv5 ν (fun z => L₀ z μ) x * transverseChristoffelDef5 Z L₀ g x σ μ) +
         (∑ μ : Fin 5, L₀ x μ * pderiv5 ν (fun z => transverseChristoffelDef5 Z L₀ g z σ μ) x)) +
        ∑ μ : Fin 5, L₀ x μ *
          (∑ lam : Fin 5, christoffel5 g x σ ν lam * transverseChristoffelDef5 Z L₀ g x lam μ) := by
      simp only [Fin.sum_univ_five]; ring
    linarith [hd0, hup_zero, hreindex]
  have hL₀_db :
      ∑ μ : Fin 5, L₀ x μ * covDeriv11_5 g (transverseChristoffelDef5 Z L₀ g) x μ σ ν =
        ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ * covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ := by
    simp_rw [hleib _ ν]
    have hgeod_term :
        ∑ μ : Fin 5, L₀ x μ *
          (∑ ρ : Fin 5, covDerivVec10_5 g L₀ x μ ρ * lieDerivChristoffel5 Z g x σ ν ρ) = 0 := by
      have hex : ∑ μ : Fin 5, L₀ x μ *
            (∑ ρ : Fin 5, covDerivVec10_5 g L₀ x μ ρ * lieDerivChristoffel5 Z g x σ ν ρ) =
          ∑ ρ : Fin 5, (∑ μ : Fin 5, L₀ x μ * covDerivVec10_5 g L₀ x μ ρ) *
            lieDerivChristoffel5 Z g x σ ν ρ := by
        simp only [Fin.sum_univ_five]; ring
      rw [hex]
      simp_rw [covDerivVec5_zero_iff_covDerivVec10_5 (hL₀_geod x hx)]
      simp
    have hsplit :
        ∑ μ : Fin 5, L₀ x μ *
          ((∑ ρ : Fin 5, covDerivVec10_5 g L₀ x μ ρ * lieDerivChristoffel5 Z g x σ ν ρ) +
           (∑ ρ : Fin 5, L₀ x ρ * covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ)) =
        (∑ μ : Fin 5, L₀ x μ *
          (∑ ρ : Fin 5, covDerivVec10_5 g L₀ x μ ρ * lieDerivChristoffel5 Z g x σ ν ρ)) +
        (∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
          covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ) := by
      simp only [Fin.sum_univ_five]; ring
    linarith [hsplit, hgeod_term]
  have hν_dB :
      ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
        covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ =
        -2 * ∑ μ : Fin 5, covDerivVec10_5 g L₀ x ν μ * transverseChristoffelDef5 Z L₀ g x σ μ := by
    have h1 := hb_orth_cov
    simp_rw [hleib ν _] at h1
    have hfirst :
        ∑ μ : Fin 5, L₀ x μ *
          (∑ ρ : Fin 5, covDerivVec10_5 g L₀ x ν ρ * lieDerivChristoffel5 Z g x σ μ ρ) =
        ∑ ρ : Fin 5, covDerivVec10_5 g L₀ x ν ρ * transverseChristoffelDef5 Z L₀ g x σ ρ := by
      have hsymB : ∀ μ ρ : Fin 5,
          lieDerivChristoffel5 Z g x σ μ ρ = lieDerivChristoffel5 Z g x σ ρ μ :=
        fun μ ρ => lieDerivChristoffel5_symm hOpen hg hZ hSymm hdet hx σ μ ρ
      unfold transverseChristoffelDef5
      simp only [Fin.sum_univ_five, hsymB]
      ring
    have hsplit :
        ∑ μ : Fin 5, L₀ x μ *
          ((∑ ρ : Fin 5, covDerivVec10_5 g L₀ x ν ρ * lieDerivChristoffel5 Z g x σ μ ρ) +
           (∑ ρ : Fin 5, L₀ x ρ * covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ)) =
        (∑ μ : Fin 5, L₀ x μ *
          (∑ ρ : Fin 5, covDerivVec10_5 g L₀ x ν ρ * lieDerivChristoffel5 Z g x σ μ ρ)) +
        (∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
          covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ) := by
      simp only [Fin.sum_univ_five]; ring
    linarith [h1, hfirst, hsplit]
  have hYano :
      ∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
        covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ =
      (∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ *
        covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ) +
      (∑ μ : Fin 5, ∑ ρ : Fin 5, L₀ x μ * L₀ x ρ * lieDerivRiemann5 Z g x σ ρ μ ν) := by
    have hpt : ∀ μ ρ : Fin 5,
        covDeriv12_5 g (lieDerivChristoffel5 Z g) x μ σ ν ρ =
          covDeriv12_5 g (lieDerivChristoffel5 Z g) x ν σ μ ρ +
          lieDerivRiemann5 Z g x σ ρ μ ν := by
      intro μ ρ
      linarith [lieDerivRiemann5_eq_covDeriv_lieDerivChristoffel5
        hOpen hg hZ hSymm hdet hx σ ρ μ ν]
    simp_rw [hpt]
    simp only [Fin.sum_univ_five]; ring
  linarith [hL₀_db, hν_dB, hYano]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKFive
