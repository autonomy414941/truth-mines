module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace

/-!
# Dimension-Free Empirical Operator Concentration for Quantum PCP Hamiltonian Sampling

Establishes the two non-commuting empirical concentration bounds underlying witness-preserving
strong error reduction for general imperfect-completeness quantum PCPs:

1. **`L²` Top-Eigenvector Variance Cancellation (`expected_empirical_eigenvector_l2_sq_le`)**:
   For any probability distribution `p` on a finite index set `Ω`, local PSD effects `0 ≼ E_ω ≼ I`,
   mean Hamiltonian `H_V = ∑_ω p(ω) E_ω`, and unit eigenvector `H_V |ψ*⟩ = λ* |ψ*⟩`, the empirical
   average `Ĥ(S) = R⁻¹ ∑_{r=1}^R E_{S_r}` over `R` i.i.d. samples `S_1, …, S_R ~ p` satisfies
   `𝔼[‖(Ĥ(S) - H_V) |ψ*⟩‖₂²] ≤ 1 / (4 R)` without any commutativity or support-disjointness
   assumptions, controlling the low-energy spectral weight `⟨ψ*| Π_{≤ c₀ - δ}(H̃) |ψ*⟩`.
2. **Non-Commuting `2k`-th Moment Singleton Factorization (`opNormLe_expected_empirical_pow`)**:
   Whenever `0 ≼ H_V ≼ s₀ I`, expanding `𝔼[Ĥ(S)^{2k}]` over `f : Fin (2k) → Fin R`, factoring out
   `𝔼[E_S] = H_V` independently at every singleton position of `f`, and encoding the `b`
   non-singleton positions via their `≤ b / 2` first occurrences yields the dimension-free moment
   bound `‖𝔼[Ĥ(S)^{2k}]‖_op ≤ (s₀ + √(4 k / R))^{2k}` for all `k ≤ R`, giving exponential
   soundness decay `𝔼[Tr(Π_{≥ s₀ + δ}(Ĥ(S)) ξ)] ≤ exp(-δ k)` uniformly across all mixed states `ξ`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.StrongErrorReductionQPCP

open scoped BigOperators Matrix MatrixOrder ComplexOrder
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.InformationTheory.Quantum

/-! ## 1. `ℓ²` Vector Norm and Spectral Operator-Norm Predicate -/

section L2Basic

variable {ι : Type*} [Fintype ι]

/-- Cast a raw vector `v : ι → ℂ` to `EuclideanSpace ℂ ι`. -/
abbrev toEucl (v : ι → ℂ) : EuclideanSpace ℂ ι :=
  (WithLp.equiv 2 (ι → ℂ)).symm v

/-- Euclidean `ℓ²` norm `(∑ i, ‖v i‖²)^{1/2}` of `v : ι → ℂ`. -/
def l2Norm (v : ι → ℂ) : ℝ :=
  ‖toEucl v‖

theorem l2Norm_nonneg (v : ι → ℂ) : 0 ≤ l2Norm v :=
  norm_nonneg _

theorem l2Norm_sq (v : ι → ℂ) : l2Norm v ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  simpa [l2Norm, toEucl] using PiLp.norm_sq_eq_of_L2 (β := fun _ : ι => ℂ) (toEucl v)

@[simp]
theorem l2Norm_zero : l2Norm (0 : ι → ℂ) = 0 := by
  change ‖(0 : EuclideanSpace ℂ ι)‖ = 0
  exact norm_zero

theorem l2Norm_smul (c : ℂ) (v : ι → ℂ) : l2Norm (c • v) = ‖c‖ * l2Norm v := by
  change ‖c • toEucl v‖ = ‖c‖ * ‖toEucl v‖
  exact norm_smul c (toEucl v)

theorem l2Norm_add_le (u v : ι → ℂ) : l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  change ‖toEucl u + toEucl v‖ ≤ ‖toEucl u‖ + ‖toEucl v‖
  exact norm_add_le (toEucl u) (toEucl v)

theorem l2Norm_sub_sq_le_two (a b c : ι → ℂ) :
    l2Norm (a - c) ^ 2 ≤ 2 * l2Norm (a - b) ^ 2 + 2 * l2Norm (b - c) ^ 2 := by
  have htri : l2Norm (a - c) ≤ l2Norm (a - b) + l2Norm (b - c) := by
    have hEq : a - c = (a - b) + (b - c) := by abel
    rw [hEq]
    exact l2Norm_add_le _ _
  have hnn : 0 ≤ l2Norm (a - c) := l2Norm_nonneg _
  have hsq : l2Norm (a - c) ^ 2 ≤ (l2Norm (a - b) + l2Norm (b - c)) ^ 2 :=
    pow_le_pow_left₀ hnn htri 2
  nlinarith [sq_nonneg (l2Norm (a - b) - l2Norm (b - c))]

theorem l2Norm_sum_le {α : Type*} (s : Finset α) (f : α → ι → ℂ) :
    l2Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l2Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (l2Norm_add_le _ _) (add_le_add_right ih _)

theorem dotProduct_self_eq_l2Norm_sq (v : ι → ℂ) :
    star v ⬝ᵥ v = ((l2Norm v ^ 2 : ℝ) : ℂ) := by
  rw [l2Norm_sq, Complex.ofReal_sum]
  change (∑ i : ι, star (v i) * v i) = ∑ i : ι, ((‖v i‖ ^ 2 : ℝ) : ℂ)
  refine Finset.sum_congr rfl fun i _ => complex_star_mul_eq_norm_sq (v i)

theorem re_dotProduct_le_l2Norm_mul (u v : ι → ℂ) :
    (star u ⬝ᵥ v).re ≤ l2Norm u * l2Norm v := by
  have hinner : @inner ℂ (EuclideanSpace ℂ ι) _ (toEucl u) (toEucl v) = star u ⬝ᵥ v := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, mul_comm]
    rfl
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (toEucl u) (toEucl v)
  rw [hinner] at hcs
  exact le_trans (Complex.re_le_norm _) hcs

/-- Predicate asserting that `A : Matrix ι ι ℂ` has `ℓ² → ℓ²` operator norm at most `B`. -/
def OpNormLe (A : Matrix ι ι ℂ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : ι → ℂ, l2Norm (A *ᵥ v) ≤ B * l2Norm v

theorem opNormLe_zero (B : ℝ) (hB : 0 ≤ B) : OpNormLe (0 : Matrix ι ι ℂ) B := by
  refine ⟨hB, fun v => ?_⟩
  simp only [Matrix.zero_mulVec, l2Norm_zero]
  exact mul_nonneg hB (l2Norm_nonneg v)

theorem opNormLe_mono {A : Matrix ι ι ℂ} {B₁ B₂ : ℝ}
    (hA : OpNormLe A B₁) (h12 : B₁ ≤ B₂) : OpNormLe A B₂ :=
  ⟨le_trans hA.1 h12, fun v =>
    le_trans (hA.2 v) (mul_le_mul_of_nonneg_right h12 (l2Norm_nonneg v))⟩

theorem opNormLe_mul {A₁ A₂ : Matrix ι ι ℂ} {B₁ B₂ : ℝ}
    (h₁ : OpNormLe A₁ B₁) (h₂ : OpNormLe A₂ B₂) :
    OpNormLe (A₁ * A₂) (B₁ * B₂) := by
  refine ⟨mul_nonneg h₁.1 h₂.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc l2Norm (A₁ *ᵥ (A₂ *ᵥ v))
      ≤ B₁ * l2Norm (A₂ *ᵥ v) := h₁.2 (A₂ *ᵥ v)
    _ ≤ B₁ * (B₂ * l2Norm v) := mul_le_mul_of_nonneg_left (h₂.2 v) h₁.1
    _ = (B₁ * B₂) * l2Norm v := by ring

theorem opNormLe_smul {A : Matrix ι ι ℂ} {B : ℝ} (c : ℂ) (hA : OpNormLe A B) :
    OpNormLe (c • A) (‖c‖ * B) := by
  refine ⟨mul_nonneg (norm_nonneg c) hA.1, fun v => ?_⟩
  rw [Matrix.smul_mulVec, l2Norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA.2 v) (norm_nonneg c)

theorem opNormLe_sum {α : Type*} (s : Finset α) (A : α → Matrix ι ι ℂ) (B : α → ℝ)
    (hAll : ∀ a ∈ s, OpNormLe (A a) (B a)) :
    OpNormLe (∑ a ∈ s, A a) (∑ a ∈ s, B a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using opNormLe_zero 0 le_rfl
  | insert a s ha ih =>
      have haB := hAll a (Finset.mem_insert_self a s)
      have hsB := ih fun x hx => hAll x (Finset.mem_insert_of_mem hx)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨add_nonneg haB.1 hsB.1, fun v => ?_⟩
      rw [Matrix.add_mulVec, add_mul]
      exact le_trans (l2Norm_add_le _ _) (add_le_add (haB.2 v) (hsB.2 v))

theorem trace_mul_pureVec_eq_dotProduct {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1)
    (A : Matrix ι ι ℂ) :
    (A * (DensityMatrix.pureVec hψ).mat).trace = star ψ ⬝ᵥ (A *ᵥ ψ) := by
  simp only [DensityMatrix.pureVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

end L2Basic

section L2Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem opNormLe_one : OpNormLe (1 : Matrix ι ι ℂ) 1 := by
  refine ⟨zero_le_one, fun v => ?_⟩
  simp [Matrix.one_mulVec]

theorem opNormLe_ofFn_prod {m : ℕ} (F : Fin m → Matrix ι ι ℂ) (B : Fin m → ℝ)
    (hAll : ∀ i : Fin m, OpNormLe (F i) (B i)) :
    OpNormLe (List.ofFn F).prod (∏ i : Fin m, B i) := by
  induction m with
  | zero => simpa using opNormLe_one
  | succ m ih =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      exact opNormLe_mul (hAll 0) (ih (fun i => F i.succ) (fun i => B i.succ) fun i => hAll i.succ)

theorem conjTranspose_mem_unitaryGroup {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

theorem unitary_preserve_l2Norm {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (v : ι → ℂ) : l2Norm (U *ᵥ v) = l2Norm v := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : l2Norm (U *ᵥ v) ^ 2 = l2Norm v ^ 2 := by
    have h1 : ((l2Norm (U *ᵥ v) ^ 2 : ℝ) : ℂ) = ((l2Norm v ^ 2 : ℝ) : ℂ) := by
      have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ ((Uᴴ * U) *ᵥ v) := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      rw [← dotProduct_self_eq_l2Norm_sq, ← dotProduct_self_eq_l2Norm_sq, hdot, hUU,
        Matrix.one_mulVec]
    exact Complex.ofReal_injective h1
  nlinarith [l2Norm_nonneg (U *ᵥ v), l2Norm_nonneg v]

theorem opNormLe_of_isHermitian_eigenvalues {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {B : ℝ} (hB : 0 ≤ B) (hev : ∀ i : ι, |hH.eigenvalues i| ≤ B) :
    OpNormLe H B := by
  refine ⟨hB, fun v => ?_⟩
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := conjTranspose_mem_unitaryGroup hU
  let d : ι → ℂ := fun i => ((hH.eigenvalues i : ℝ) : ℂ)
  have hspec : H = U * Matrix.diagonal d * Uᴴ := hH.spectral_theorem
  rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, unitary_preserve_l2Norm hU]
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hw_norm : l2Norm w = l2Norm v := unitary_preserve_l2Norm hUstar v
  rw [← hw_norm, ← Matrix.mulVec_mulVec]
  change l2Norm (Matrix.diagonal d *ᵥ w) ≤ B * l2Norm w
  have hsq : l2Norm (Matrix.diagonal d *ᵥ w) ^ 2 ≤ (B * l2Norm w) ^ 2 := by
    rw [l2Norm_sq, mul_pow, l2Norm_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Matrix.mulVec_diagonal, norm_mul]
    have hdi : ‖d i‖ ≤ B := by
      simpa [d, Complex.norm_real, Real.norm_eq_abs] using hev i
    have hmul := mul_le_mul hdi (le_refl ‖w i‖) (norm_nonneg _) hB
    have hpow := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hmul 2
    simpa [mul_pow] using hpow
  have hnn1 : 0 ≤ l2Norm (Matrix.diagonal d *ᵥ w) := l2Norm_nonneg _
  have hnn2 : 0 ≤ B * l2Norm w := mul_nonneg hB (l2Norm_nonneg _)
  nlinarith

theorem eigenvalues_le_one_of_one_sub_posSemidef {E : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) (i : ι) :
    hE.isHermitian.eigenvalues i ≤ 1 := by
  let u : ι → ℂ := (hE.isHermitian.eigenvectorBasis i).ofLp
  have hu_l2 : l2Norm u = 1 := by
    simp [l2Norm, toEucl, u]
  have hu_norm : star u ⬝ᵥ u = 1 := by
    rw [dotProduct_self_eq_l2Norm_sq, hu_l2]
    simp
  have hEu : E *ᵥ u = ((hE.isHermitian.eigenvalues i : ℝ) : ℂ) • u :=
    hE.isHermitian.mulVec_eigenvectorBasis i
  have hpos := hE1.dotProduct_mulVec_nonneg u
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hEu, dotProduct_sub, dotProduct_smul, hu_norm,
    smul_eq_mul, mul_one] at hpos
  have hre : 0 ≤ (1 - ((hE.isHermitian.eigenvalues i : ℝ) : ℂ)).re :=
    (Complex.nonneg_iff.mp hpos).1
  simpa using hre

theorem opNormLe_one_of_posSemidef_le_one {E : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) :
    OpNormLe E 1 := by
  refine opNormLe_of_isHermitian_eigenvalues hE.isHermitian zero_le_one fun i => ?_
  rw [abs_of_nonneg (hE.eigenvalues_nonneg i)]
  exact eigenvalues_le_one_of_one_sub_posSemidef hE hE1 i

theorem l2Norm_sq_posSemidef_le_re_dotProduct {E : Matrix ι ι ℂ}
    (hE : E.PosSemidef) (hE1 : (1 - E).PosSemidef) (v : ι → ℂ) :
    l2Norm (E *ᵥ v) ^ 2 ≤ (star v ⬝ᵥ (E *ᵥ v)).re := by
  let U : Matrix ι ι ℂ := (hE.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hE.isHermitian.eigenvectorUnitary.2
  let d : ι → ℂ := fun i => ((hE.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hspec : E = U * Matrix.diagonal d * Uᴴ := hE.isHermitian.spectral_theorem
  let w : ι → ℂ := Uᴴ *ᵥ v
  have hEv : E *ᵥ v = U *ᵥ (Matrix.diagonal d *ᵥ w) := by
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [hEv, unitary_preserve_l2Norm hU, l2Norm_sq]
  have hU_adj : star v ⬝ᵥ (U *ᵥ (Matrix.diagonal d *ᵥ w)) =
      star w ⬝ᵥ (Matrix.diagonal d *ᵥ w) := by
    have hsw : star w = star v ᵥ* U := by
      dsimp [w]
      rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hsw, Matrix.dotProduct_mulVec]
  rw [hU_adj]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hlam0 : 0 ≤ hE.isHermitian.eigenvalues i := hE.eigenvalues_nonneg i
  have hlam1 : hE.isHermitian.eigenvalues i ≤ 1 :=
    eigenvalues_le_one_of_one_sub_posSemidef hE hE1 i
  rw [norm_mul, mul_pow]
  have hdi : ‖d i‖ = hE.isHermitian.eigenvalues i := by
    simpa [d, Complex.norm_real, Real.norm_eq_abs] using abs_of_nonneg hlam0
  rw [hdi]
  have hre : (star (w i) * (d i * w i)).re = hE.isHermitian.eigenvalues i * ‖w i‖ ^ 2 := by
    have hc : star (w i) * (d i * w i) = d i * (star (w i) * w i) := by ring
    rw [hc, complex_star_mul_eq_norm_sq]
    dsimp [d]
    norm_cast
  rw [hre]
  have hsq_le : hE.isHermitian.eigenvalues i ^ 2 ≤ hE.isHermitian.eigenvalues i := by
    nlinarith
  exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)

theorem trace_mul_hermitian_decomp (A : Matrix ι ι ℂ) (ξ : DensityMatrix ι) :
    (A * ξ.mat).trace =
      ∑ m : ι, ((ξ.isHermitian.eigenvalues m : ℝ) : ℂ) *
        (star (ξ.isHermitian.eigenvectorBasis m).ofLp ⬝ᵥ
          (A *ᵥ (ξ.isHermitian.eigenvectorBasis m).ofLp)) := by
  let U : Matrix ι ι ℂ := (ξ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let d : ι → ℂ := fun m => ((ξ.isHermitian.eigenvalues m : ℝ) : ℂ)
  have hspec : ξ.mat = U * Matrix.diagonal d * Uᴴ := ξ.isHermitian.spectral_theorem
  have hcyc : (A * ξ.mat).trace = (Matrix.diagonal d * (Uᴴ * A * U)).trace := by
    rw [hspec]
    calc (A * (U * Matrix.diagonal d * Uᴴ)).trace
        = ((A * U) * (Matrix.diagonal d * Uᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((Matrix.diagonal d * Uᴴ) * (A * U)).trace := Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal d * (Uᴴ * A * U)).trace := by simp [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
  have hUcol : ∀ i k : ι, U i k = (ξ.isHermitian.eigenvectorBasis k).ofLp i := fun _ _ => rfl
  simp_rw [hUcol, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem trace_mul_density_re_le_of_opNormLe {A : Matrix ι ι ℂ} {B : ℝ}
    (hA : OpNormLe A B) (ξ : DensityMatrix ι) :
    (A * ξ.mat).trace.re ≤ B := by
  rw [trace_mul_hermitian_decomp, Complex.re_sum]
  calc (∑ m : ι, (((ξ.isHermitian.eigenvalues m : ℝ) : ℂ) *
          (star (ξ.isHermitian.eigenvectorBasis m).ofLp ⬝ᵥ
            (A *ᵥ (ξ.isHermitian.eigenvectorBasis m).ofLp))).re)
      ≤ ∑ m : ι, ξ.isHermitian.eigenvalues m * B := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hev : 0 ≤ ξ.isHermitian.eigenvalues m := ξ.eigenvalues_nonneg m
          let um : ι → ℂ := (ξ.isHermitian.eigenvectorBasis m).ofLp
          have hum : l2Norm um = 1 := by
            simp [l2Norm, toEucl, um]
          have hre_mul : (((ξ.isHermitian.eigenvalues m : ℝ) : ℂ) *
              (star um ⬝ᵥ (A *ᵥ um))).re =
              ξ.isHermitian.eigenvalues m * (star um ⬝ᵥ (A *ᵥ um)).re := by
            simp [Complex.mul_re]
          rw [hre_mul]
          refine mul_le_mul_of_nonneg_left ?_ hev
          have h1 := re_dotProduct_le_l2Norm_mul um (A *ᵥ um)
          have h2 := hA.2 um
          rw [hum] at h1 h2
          linarith
    _ = (∑ m : ι, ξ.isHermitian.eigenvalues m) * B := (Finset.sum_mul ..).symm
    _ = B := by rw [ξ.sum_eigenvalues_eq_one, one_mul]

/-- Extract a top unit eigenvector `ψ` achieving `(H * |ψ⟩⟨ψ|).trace.re ≥ c₀` from any mixed
witness `ξ` with `(H * ξ.mat).trace.re ≥ c₀`. -/
theorem exists_top_unit_eigenvector {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {c₀ : ℝ} (hEx : ∃ ξ : DensityMatrix ι, c₀ ≤ (H * ξ.mat).trace.re) :
    ∃ (ψ : ι → ℂ) (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) (lam : ℝ),
      c₀ ≤ lam ∧
      H *ᵥ ψ = (lam : ℂ) • ψ ∧
      (H * (DensityMatrix.pureVec hψ).mat).trace.re = lam := by
  rcases hEx with ⟨ξ, hξ⟩
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have htr0 : ξ.mat.trace = 0 := by simp [Matrix.trace, hempty]
    rw [ξ.trace_one] at htr0
    exact one_ne_zero htr0
  obtain ⟨m₀, _, hm₀_max⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne
  let ψ : ι → ℂ := (hH.eigenvectorBasis m₀).ofLp
  have hnorm1 : l2Norm ψ = 1 := by
    simp [l2Norm, toEucl, ψ]
  have hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1 := by
    rw [← l2Norm_sq, hnorm1, one_pow]
  let lam : ℝ := hH.eigenvalues m₀
  have hEig : H *ᵥ ψ = (lam : ℂ) • ψ := hH.mulVec_eigenvectorBasis m₀
  have hPureTr : (H * (DensityMatrix.pureVec hψ).mat).trace.re = lam := by
    rw [trace_mul_pureVec_eq_dotProduct hψ H, hEig, dotProduct_smul,
      dotProduct_self_eq_l2Norm_sq, hnorm1, one_pow]
    simp
  have hUpper : (H * ξ.mat).trace.re ≤ lam := by
    let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
    let d : ι → ℂ := fun i => ((hH.eigenvalues i : ℝ) : ℂ)
    have hspec : H = U * Matrix.diagonal d * Uᴴ := hH.spectral_theorem
    have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
      conjTranspose_mem_unitaryGroup hH.eigenvectorUnitary.2
    let σ : DensityMatrix ι := ξ.conjUnitary Uᴴ hUstar
    have hcyc : (H * ξ.mat).trace = (Matrix.diagonal d * σ.mat).trace := by
      dsimp [σ, DensityMatrix.conjUnitary]
      rw [hspec, Matrix.conjTranspose_conjTranspose]
      calc (U * Matrix.diagonal d * Uᴴ * ξ.mat).trace
          = (U * (Matrix.diagonal d * Uᴴ * ξ.mat)).trace := by simp [Matrix.mul_assoc]
        _ = ((Matrix.diagonal d * Uᴴ * ξ.mat) * U).trace := Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal d * (Uᴴ * ξ.mat * U)).trace := by simp [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    have hdiag_nonneg : ∀ i : ι, 0 ≤ (σ.mat i i).re := by
      intro i
      let ei : ι → ℂ := fun j => if j = i then 1 else 0
      have hpos := σ.posSemidef.dotProduct_mulVec_nonneg ei
      have hval : star ei ⬝ᵥ (σ.mat *ᵥ ei) = σ.mat i i := by
        simp [ei, dotProduct, Matrix.mulVec]
      rw [hval] at hpos
      exact (Complex.nonneg_iff.mp hpos).1
    have hdiag_sum : (∑ i : ι, (σ.mat i i).re) = 1 := by
      have h1 := congrArg Complex.re σ.trace_one
      simpa [Matrix.trace, Complex.re_sum] using h1
    calc (∑ i : ι, ((Matrix.diagonal d * σ.mat).diag i).re)
        = ∑ i : ι, hH.eigenvalues i * (σ.mat i i).re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Matrix.diag_apply, Matrix.diagonal_mul]
            dsimp [d]
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      _ ≤ ∑ i : ι, lam * (σ.mat i i).re := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right (hm₀_max i (Finset.mem_univ i)) (hdiag_nonneg i)
      _ = lam * (∑ i : ι, (σ.mat i i).re) := (Finset.mul_sum ..).symm
      _ = lam := by rw [hdiag_sum, mul_one]
  exact ⟨ψ, hψ, lam, le_trans hξ hUpper, hEig, hPureTr⟩

/-- If `H` is positive semidefinite and `(H * ξ.mat).trace.re ≤ s₀` for every density matrix `ξ`,
then `OpNormLe H s₀`. -/
theorem opNormLe_of_forall_density_le {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hAll : ∀ ξ : DensityMatrix ι, (H * ξ.mat).trace.re ≤ s₀) :
    OpNormLe H s₀ := by
  refine opNormLe_of_isHermitian_eigenvalues hH.isHermitian hs₀ fun i => ?_
  rw [abs_of_nonneg (hH.eigenvalues_nonneg i)]
  let ui : ι → ℂ := (hH.isHermitian.eigenvectorBasis i).ofLp
  have hui_norm : l2Norm ui = 1 := by
    simp [l2Norm, toEucl, ui]
  have hui : ∑ j : ι, ‖ui j‖ ^ 2 = 1 := by
    rw [← l2Norm_sq, hui_norm, one_pow]
  have hBound := hAll (DensityMatrix.pureVec hui)
  rw [trace_mul_pureVec_eq_dotProduct hui H, hH.isHermitian.mulVec_eigenvectorBasis i,
    dotProduct_smul, dotProduct_self_eq_l2Norm_sq, hui_norm, one_pow] at hBound
  simpa using hBound

/-- Spectral weight of `ψ` on eigenvalues `≤ τ` of a Hermitian matrix `H̃`. -/
def spectralLowWeight {Htilde : Matrix ι ι ℂ} (hHt : Htilde.IsHermitian)
    (τ : ℝ) (ψ : ι → ℂ) : ℝ :=
  let U : Matrix ι ι ℂ := (hHt.eigenvectorUnitary : Matrix ι ι ℂ)
  ∑ m ∈ Finset.univ.filter (fun m : ι => hHt.eigenvalues m ≤ τ),
    ‖(Uᴴ *ᵥ ψ) m‖ ^ 2

/-- Chebyshev spectral-projector inequality: if `H *ᵥ ψ = lam • ψ` with `c₀ ≤ lam` and `0 < δ`,
then the weight of `ψ` on eigenvalues `≤ c₀ - δ` of `H̃` is at most
`‖(H̃ - H) *ᵥ ψ‖₂² / δ²`. -/
theorem spectralLowWeight_le_norm_sq_div {H Htilde : Matrix ι ι ℂ}
    (hHt : Htilde.IsHermitian) {ψ : ι → ℂ} {lam c₀ δ : ℝ}
    (hEig : H *ᵥ ψ = (lam : ℂ) • ψ) (hc : c₀ ≤ lam) (hδ : 0 < δ) :
    spectralLowWeight hHt (c₀ - δ) ψ ≤ l2Norm ((Htilde - H) *ᵥ ψ) ^ 2 / δ ^ 2 := by
  let U : Matrix ι ι ℂ := (hHt.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hHt.eigenvectorUnitary.2
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := conjTranspose_mem_unitaryGroup hU
  let d : ι → ℂ := fun m => ((hHt.eigenvalues m : ℝ) : ℂ)
  have hspec : Htilde = U * Matrix.diagonal d * Uᴴ := hHt.spectral_theorem
  let w : ι → ℂ := Uᴴ *ᵥ ψ
  have hdiff : Uᴴ *ᵥ ((Htilde - H) *ᵥ ψ) = Matrix.diagonal d *ᵥ w - (lam : ℂ) • w := by
    have hUU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.sub_mulVec, hEig, Matrix.mulVec_sub, Matrix.mulVec_smul]
    congr 1
    rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  have hnorm_eq : l2Norm ((Htilde - H) *ᵥ ψ) ^ 2 =
      ∑ m : ι, (hHt.eigenvalues m - lam) ^ 2 * ‖w m‖ ^ 2 := by
    rw [← unitary_preserve_l2Norm hUstar ((Htilde - H) *ᵥ ψ), hdiff, l2Norm_sq]
    refine Finset.sum_congr rfl fun m _ => ?_
    change ‖(Matrix.diagonal d *ᵥ w) m - ((lam : ℂ) • w) m‖ ^ 2 = _
    rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul, mul_pow]
    congr 1
    have hsub : d m - (lam : ℂ) = (((hHt.eigenvalues m - lam : ℝ) : ℂ)) := by
      dsimp [d]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [le_div_iff₀ (sq_pos_of_pos hδ), hnorm_eq]
  unfold spectralLowWeight
  change (∑ m ∈ Finset.univ.filter (fun m : ι => hHt.eigenvalues m ≤ c₀ - δ), ‖w m‖ ^ 2) * δ ^ 2 ≤ _
  rw [Finset.sum_mul]
  calc ∑ m ∈ Finset.univ.filter (fun m : ι => hHt.eigenvalues m ≤ c₀ - δ), ‖w m‖ ^ 2 * δ ^ 2
      ≤ ∑ m ∈ Finset.univ.filter (fun m : ι => hHt.eigenvalues m ≤ c₀ - δ),
          (hHt.eigenvalues m - lam) ^ 2 * ‖w m‖ ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hle : hHt.eigenvalues m ≤ c₀ - δ := (Finset.mem_filter.mp hm).2
            have hgap : δ ≤ lam - hHt.eigenvalues m := by linarith
            have hsq : δ ^ 2 ≤ (hHt.eigenvalues m - lam) ^ 2 := by
              nlinarith
            nlinarith [sq_nonneg ‖w m‖]
    _ ≤ ∑ m : ι, (hHt.eigenvalues m - lam) ^ 2 * ‖w m‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun m => mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Spectral weight of a mixed state `ξ` on eigenvalues `≥ τ` of a Hermitian matrix `H`. -/
def spectralHighTrace {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (τ : ℝ) (ξ : DensityMatrix ι) : ℝ :=
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  ∑ m ∈ Finset.univ.filter (fun m : ι => τ ≤ hH.eigenvalues m),
    ((Uᴴ * ξ.mat * U) m m).re

private theorem diagonal_pow_apply {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (n : ℕ) :
    (Matrix.diagonal d) ^ n = Matrix.diagonal (fun i => d i ^ n) := by
  induction n with
  | zero => ext i j; by_cases h : i = j <;> simp [Matrix.diagonal, h]
  | succ n ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; simp [pow_succ]

private theorem conj_unitary_pow {U D : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (n : ℕ) :
    (U * D * Uᴴ) ^ n = U * (D ^ n) * Uᴴ := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  induction n with
  | zero => simp [hUU']
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      calc (U * D ^ n * Uᴴ) * (U * D * Uᴴ)
          = U * D ^ n * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D ^ n * D) * Uᴴ := by simp [hUU, Matrix.mul_assoc]

/-- Markov spectral-moment inequality: for positive-semidefinite `H`, `0 < τ`, and any `m : ℕ`,
`Tr(Π_{≥ τ}(H) ξ) ≤ Tr(H^m ξ) / τ^m`. -/
theorem spectralHighTrace_le_pow_moment {H : Matrix ι ι ℂ} (hH : H.PosSemidef)
    {τ : ℝ} (hτ : 0 < τ) (m : ℕ) (ξ : DensityMatrix ι) :
    spectralHighTrace hH.isHermitian τ ξ ≤ ((H ^ m) * ξ.mat).trace.re / τ ^ m := by
  let U : Matrix ι ι ℂ := (hH.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hH.isHermitian.eigenvectorUnitary.2
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup ι ℂ := conjTranspose_mem_unitaryGroup hU
  let d : ι → ℂ := fun i => ((hH.isHermitian.eigenvalues i : ℝ) : ℂ)
  have hspec : H = U * Matrix.diagonal d * Uᴴ := hH.isHermitian.spectral_theorem
  let σ : DensityMatrix ι := ξ.conjUnitary Uᴴ hUstar
  have hσ_nonneg : ∀ i : ι, 0 ≤ (σ.mat i i).re := by
    intro i
    let ei : ι → ℂ := fun j => if j = i then 1 else 0
    have hpos := σ.posSemidef.dotProduct_mulVec_nonneg ei
    have hval : star ei ⬝ᵥ (σ.mat *ᵥ ei) = σ.mat i i := by
      simp [ei, dotProduct, Matrix.mulVec]
    rw [hval] at hpos
    exact (Complex.nonneg_iff.mp hpos).1
  have hpow_tr : ((H ^ m) * ξ.mat).trace.re =
      ∑ i : ι, (hH.isHermitian.eigenvalues i) ^ m * (σ.mat i i).re := by
    have hHm : H ^ m = U * Matrix.diagonal (fun i => d i ^ m) * Uᴴ := by
      rw [hspec, conj_unitary_pow hU m, diagonal_pow_apply]
    have hcyc : ((H ^ m) * ξ.mat).trace =
        (Matrix.diagonal (fun i => d i ^ m) * σ.mat).trace := by
      dsimp [σ, DensityMatrix.conjUnitary]
      rw [hHm, Matrix.conjTranspose_conjTranspose]
      calc (U * Matrix.diagonal (fun i => d i ^ m) * Uᴴ * ξ.mat).trace
          = (U * (Matrix.diagonal (fun i => d i ^ m) * Uᴴ * ξ.mat)).trace := by
              simp [Matrix.mul_assoc]
        _ = ((Matrix.diagonal (fun i => d i ^ m) * Uᴴ * ξ.mat) * U).trace :=
              Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i => d i ^ m) * (Uᴴ * ξ.mat * U)).trace := by
              simp [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]
    have hdm : d i ^ m = (((hH.isHermitian.eigenvalues i) ^ m : ℝ) : ℂ) := by
      dsimp [d]; norm_cast
    rw [hdm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [le_div_iff₀ (pow_pos hτ m), hpow_tr]
  have hlhs : spectralHighTrace hH.isHermitian τ ξ =
      ∑ i ∈ Finset.univ.filter (fun i : ι => τ ≤ hH.isHermitian.eigenvalues i),
        (σ.mat i i).re := by
    unfold spectralHighTrace
    dsimp [σ, DensityMatrix.conjUnitary, U]
    simp [Matrix.conjTranspose_conjTranspose]
  rw [hlhs, Finset.sum_mul]
  calc ∑ i ∈ Finset.univ.filter (fun i : ι => τ ≤ hH.isHermitian.eigenvalues i),
          (σ.mat i i).re * τ ^ m
      ≤ ∑ i ∈ Finset.univ.filter (fun i : ι => τ ≤ hH.isHermitian.eigenvalues i),
          (hH.isHermitian.eigenvalues i) ^ m * (σ.mat i i).re := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hge : τ ≤ hH.isHermitian.eigenvalues i := (Finset.mem_filter.mp hi).2
            have hp : τ ^ m ≤ (hH.isHermitian.eigenvalues i) ^ m :=
              pow_le_pow_left₀ (le_of_lt hτ) hge m
            nlinarith [hσ_nonneg i]
    _ ≤ ∑ i : ι, (hH.isHermitian.eigenvalues i) ^ m * (σ.mat i i).re :=
          Finset.sum_le_univ_sum_of_nonneg fun i =>
            mul_nonneg (pow_nonneg (hH.eigenvalues_nonneg i) m) (hσ_nonneg i)

end L2Spectral

/-! ## 2. i.i.d. Product Weights and `L²` Top-Eigenvector Variance Cancellation -/

section EmpiricalVariance

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Product probability weight `∏_{r < R} p(S_r)` of `R` i.i.d. draws from `p : Ω → ℝ`. -/
def iidWeight (R : ℕ) (p : Ω → ℝ) (S : Fin R → Ω) : ℝ :=
  ∏ r : Fin R, p (S r)

/-- Population mean Hamiltonian `H_V = ∑_{ω} p(ω) E(ω)`. -/
def meanHam (p : Ω → ℝ) (E : Ω → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ ω : Ω, ((p ω : ℝ) : ℂ) • E ω

/-- Empirical `R`-sample Hamiltonian `Ĥ(S) = R⁻¹ ∑_{r < R} E(S_r)`. -/
def empHam (R : ℕ) (E : Ω → Matrix ι ι ℂ) (S : Fin R → Ω) : Matrix ι ι ℂ :=
  ((R : ℂ)⁻¹) • ∑ r : Fin R, E (S r)

omit [Fintype ι] [DecidableEq ι] [Fintype Ω] in
theorem iidWeight_nonneg {R : ℕ} {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (S : Fin R → Ω) :
    0 ≤ iidWeight R p S :=
  Finset.prod_nonneg fun r _ => hp0 (S r)

omit [Fintype ι] [DecidableEq ι] in
theorem sum_iidWeight_eq_one {R : ℕ} {p : Ω → ℝ} (hp1 : ∑ ω : Ω, p ω = 1) :
    (∑ S : Fin R → Ω, iidWeight R p S) = 1 := by
  unfold iidWeight
  rw [← Fintype.prod_sum]
  simp [hp1]

omit [Fintype ι] [DecidableEq ι] in
theorem meanHam_posSemidef {p : Ω → ℝ} {E : Ω → Matrix ι ι ℂ}
    (hp0 : ∀ ω, 0 ≤ p ω) (hE : ∀ ω, (E ω).PosSemidef) :
    (meanHam p E).PosSemidef := by
  classical
  unfold meanHam
  suffices h : ∀ s : Finset Ω, (∑ ω ∈ s, ((p ω : ℝ) : ℂ) • E ω).PosSemidef from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert ω s hω ih =>
      rw [Finset.sum_insert hω]
      have hterm : (((p ω : ℝ) : ℂ) • E ω).PosSemidef := by
        simpa [Complex.real_smul] using (hE ω).smul (hp0 ω)
      exact hterm.add ih

omit [Fintype ι] [DecidableEq ι] [Fintype Ω] in
theorem empHam_posSemidef {R : ℕ} {E : Ω → Matrix ι ι ℂ}
    (hE : ∀ ω, (E ω).PosSemidef) (S : Fin R → Ω) :
    (empHam R E S).PosSemidef := by
  unfold empHam
  have hsum : (∑ r : Fin R, E (S r)).PosSemidef := by
    suffices h : ∀ s : Finset (Fin R), (∑ r ∈ s, E (S r)).PosSemidef from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Matrix.PosSemidef.zero
    | insert r s hr ih => rw [Finset.sum_insert hr]; exact (hE (S r)).add ih
  have hcast : ((R : ℂ)⁻¹) • (∑ r : Fin R, E (S r)) = ((R : ℝ)⁻¹) • (∑ r : Fin R, E (S r)) := by
    ext i j; simp [Complex.real_smul]
  rw [hcast]
  exact hsum.smul (by positivity)

omit [Fintype ι] [DecidableEq ι] in
/-- Splitting `Fin R → Ω` at coordinate `r₀ : Fin R` factors `iidWeight`. -/
theorem sum_iidWeight_splitAt {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {R : ℕ} (p : Ω → ℝ) (r₀ : Fin R) (F : (Fin R → Ω) → M) :
    (∑ S : Fin R → Ω, iidWeight R p S • F S) =
      ∑ ω : Ω, ∑ rest : {r : Fin R // r ≠ r₀} → Ω,
        (p ω * ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)) •
          F ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest)) := by
  rw [← Equiv.sum_comp (Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun rest _ => ?_
  congr 1
  unfold iidWeight
  let S := (Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest)
  rw [← Finset.mul_prod_erase Finset.univ (fun r => p (S r)) (Finset.mem_univ r₀)]
  have h0 : S r₀ = ω :=
    congrArg Prod.fst ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))
  rw [h0]
  congr 1
  have hrest : ∀ r : {r : Fin R // r ≠ r₀}, S r.1 = rest r := fun r => by
    have h2 := congrArg Prod.snd
      ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))
    exact congrFun h2 r
  simp_rw [← hrest]
  let eSub : (Finset.univ.erase r₀) ≃ {r : Fin R // r ≠ r₀} :=
    { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      invFun := fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Finset.prod_attach (Finset.univ.erase r₀) (fun r => p (S r))]
  exact Equiv.prod_comp eSub (fun r : {r : Fin R // r ≠ r₀} => p (S r.1))

omit [Fintype ι] [DecidableEq ι] in
theorem sum_iidWeight_single_real {R : ℕ} {p : Ω → ℝ} (hp1 : ∑ ω : Ω, p ω = 1)
    (r₀ : Fin R) (g : Ω → ℝ) :
    (∑ S : Fin R → Ω, iidWeight R p S * g (S r₀)) = ∑ ω : Ω, p ω * g ω := by
  have h1 := sum_iidWeight_splitAt (M := ℝ) p r₀ (fun S => g (S r₀))
  simp only [smul_eq_mul] at h1
  rw [h1]
  have hprod1 : (∑ rest : {r : Fin R // r ≠ r₀} → Ω,
      ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hp1]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h0 : ∀ rest, (Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) r₀ = ω := fun rest =>
    congrArg Prod.fst ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))
  simp_rw [h0]
  calc (∑ rest : {r : Fin R // r ≠ r₀} → Ω,
          (p ω * ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)) * g ω)
      = (p ω * g ω) * (∑ rest : {r : Fin R // r ≠ r₀} → Ω,
          ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun rest _ => by ring
    _ = p ω * g ω := by rw [hprod1, mul_one]

omit [Fintype ι] [DecidableEq ι] in
theorem sum_iidWeight_pair_ne_complex {R : ℕ} {p : Ω → ℝ} (hp1 : ∑ ω : Ω, p ω = 1)
    {r₁ r₂ : Fin R} (hne : r₁ ≠ r₂) (f g : Ω → ℂ) :
    (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) * (f (S r₁) * g (S r₂))) =
      (∑ ω : Ω, ((p ω : ℝ) : ℂ) * f ω) * (∑ ω : Ω, ((p ω : ℝ) : ℂ) * g ω) := by
  have h1 := sum_iidWeight_splitAt (M := ℂ) p r₁ (fun S => f (S r₁) * g (S r₂))
  have h1' : (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) * (f (S r₁) * g (S r₂))) =
      ∑ ω : Ω, ∑ rest : {r : Fin R // r ≠ r₁} → Ω,
        (((p ω * ∏ r : {r : Fin R // r ≠ r₁}, p (rest r) : ℝ) : ℂ)) *
          (f ((Equiv.piSplitAt r₁ (fun _ : Fin R => Ω)).symm (ω, rest) r₁) *
           g ((Equiv.piSplitAt r₁ (fun _ : Fin R => Ω)).symm (ω, rest) r₂)) := by
    simpa only [Complex.real_smul] using h1
  rw [h1']
  let r₂' : {r : Fin R // r ≠ r₁} := ⟨r₂, hne.symm⟩
  have hinner :
      (∑ rest : {r : Fin R // r ≠ r₁} → Ω,
        (((∏ r : {r : Fin R // r ≠ r₁}, p (rest r) : ℝ) : ℂ)) * g (rest r₂')) =
        ∑ ω₂ : Ω, ((p ω₂ : ℝ) : ℂ) * g ω₂ := by
    let e₂ := Equiv.piSplitAt r₂' (fun _ : {r : Fin R // r ≠ r₁} => Ω)
    rw [← Equiv.sum_comp e₂.symm, Fintype.sum_prod_type]
    have hprod2 : (∑ tail : {r // r ≠ r₂'} → Ω,
        ∏ r : {r // r ≠ r₂'}, p (tail r)) = 1 := by
      rw [← Fintype.prod_sum]
      simp [hp1]
    refine Finset.sum_congr rfl fun ω₂ _ => ?_
    have h_at : ∀ tail, e₂.symm (ω₂, tail) r₂' = ω₂ := fun tail =>
      congrArg Prod.fst (e₂.apply_symm_apply (ω₂, tail))
    have h_pr : ∀ tail, (∏ r : {r : Fin R // r ≠ r₁}, p (e₂.symm (ω₂, tail) r)) =
        p ω₂ * ∏ r : {r // r ≠ r₂'}, p (tail r) := fun tail => by
      rw [← Finset.mul_prod_erase Finset.univ (fun r => p (e₂.symm (ω₂, tail) r))
        (Finset.mem_univ r₂'), h_at]
      congr 1
      have hrest2 : ∀ r : {r // r ≠ r₂'}, e₂.symm (ω₂, tail) r.1 = tail r := fun r =>
        congrFun (congrArg Prod.snd (e₂.apply_symm_apply (ω₂, tail))) r
      simp_rw [← hrest2]
      let eSub2 : (Finset.univ.erase r₂') ≃ {r // r ≠ r₂'} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ y.1⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Finset.prod_attach (Finset.univ.erase r₂') (fun r => p (e₂.symm (ω₂, tail) r))]
      exact Equiv.prod_comp eSub2 (fun r : {r // r ≠ r₂'} => p (e₂.symm (ω₂, tail) r.1))
    simp_rw [h_at, h_pr, Complex.ofReal_mul]
    calc (∑ tail : {r // r ≠ r₂'} → Ω,
            (((p ω₂ : ℝ) : ℂ) * ((∏ r : {r // r ≠ r₂'}, p (tail r) : ℝ) : ℂ)) * g ω₂)
        = (((p ω₂ : ℝ) : ℂ) * g ω₂) *
            (((∑ tail : {r // r ≠ r₂'} → Ω, ∏ r : {r // r ≠ r₂'}, p (tail r) : ℝ) : ℂ)) := by
              rw [Complex.ofReal_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun tail _ => by ring
      _ = ((p ω₂ : ℝ) : ℂ) * g ω₂ := by rw [hprod2]; simp
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have h0 : ∀ rest, (Equiv.piSplitAt r₁ (fun _ : Fin R => Ω)).symm (ω, rest) r₁ = ω := fun rest =>
    congrArg Prod.fst ((Equiv.piSplitAt r₁ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))
  have h2 : ∀ rest, (Equiv.piSplitAt r₁ (fun _ : Fin R => Ω)).symm (ω, rest) r₂ = rest r₂' :=
    fun rest => congrFun (congrArg Prod.snd
      ((Equiv.piSplitAt r₁ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))) r₂'
  simp_rw [h0, h2, Complex.ofReal_mul, ← hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rest _ => by ring

/-- **`L²` Top-Eigenvector Variance Cancellation**: for any unit eigenvector `ψ` of `H_V = meanHam p E`
(`H_V *ᵥ ψ = lam • ψ`), the expected squared `ℓ²` deviation of `(empHam R E S - meanHam p E) *ᵥ ψ`
over `R ≥ 1` i.i.d. draws is at most `1 / (4 R)`. -/
theorem expected_empirical_eigenvector_l2_sq_le
    {R : ℕ} (hR : 1 ≤ R) {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {E : Ω → Matrix ι ι ℂ} (hE0 : ∀ ω, (E ω).PosSemidef) (hE1 : ∀ ω, (1 - E ω).PosSemidef)
    {ψ : ι → ℂ} (hψ : ∑ i : ι, ‖ψ i‖ ^ 2 = 1) {lam : ℝ}
    (hEig : meanHam p E *ᵥ ψ = (lam : ℂ) • ψ) :
    (∑ S : Fin R → Ω, iidWeight R p S * l2Norm ((empHam R E S - meanHam p E) *ᵥ ψ) ^ 2) ≤
      min lam (1 / 4) / (R : ℝ) := by
  let X : Ω → ι → ℂ := fun ω => E ω *ᵥ ψ - (lam : ℂ) • ψ
  have hMeanX : ∀ i : ι, (∑ ω : Ω, ((p ω : ℝ) : ℂ) * X ω i) = 0 := by
    intro i
    have hHi : (meanHam p E *ᵥ ψ) i = ((lam : ℂ) • ψ) i := congrFun hEig i
    have hExp : (meanHam p E *ᵥ ψ) i = ∑ ω : Ω, ((p ω : ℝ) : ℂ) * (E ω *ᵥ ψ) i := by
      unfold meanHam
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have h1c : (∑ ω : Ω, ((p ω : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]
    have hX : ∀ ω : Ω, X ω i = (E ω *ᵥ ψ) i - (lam : ℂ) * ψ i := fun _ => rfl
    simp_rw [hX, mul_sub]
    rw [Finset.sum_sub_distrib, ← hExp, hHi, Pi.smul_apply, smul_eq_mul, ← Finset.sum_mul, h1c,
      one_mul, sub_self]
  have hDiff : ∀ S : Fin R → Ω,
      (empHam R E S - meanHam p E) *ᵥ ψ = ((R : ℂ)⁻¹) • ∑ r : Fin R, X (S r) := by
    intro S
    have hR0 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Matrix.sub_mulVec, hEig]
    unfold empHam
    rw [Matrix.smul_mulVec]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, X]
    have hsumE : ((∑ r : Fin R, E (S r)) *ᵥ ψ) i = ∑ r : Fin R, (E (S r) *ᵥ ψ) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsumE, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hR0, one_mul]
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hNormExpand : ∀ S : Fin R → Ω,
      l2Norm ((empHam R E S - meanHam p E) *ᵥ ψ) ^ 2 =
        ((R : ℝ) ^ 2)⁻¹ *
          ((∑ r : Fin R, l2Norm (X (S r)) ^ 2) +
            ∑ r₁ : Fin R, ∑ r₂ ∈ Finset.univ.erase r₁,
              (star (X (S r₁)) ⬝ᵥ X (S r₂)).re) := by
    intro S
    rw [hDiff S, l2Norm_smul, mul_pow]
    have hinv_norm : ‖((R : ℂ)⁻¹)‖ ^ 2 = ((R : ℝ) ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_natCast, inv_pow]
    rw [hinv_norm]
    congr 1
    have hc : ((l2Norm (∑ r : Fin R, X (S r)) ^ 2 : ℝ) : ℂ) =
        ∑ r₁ : Fin R, ∑ r₂ : Fin R, star (X (S r₁)) ⬝ᵥ X (S r₂) := by
      rw [← dotProduct_self_eq_l2Norm_sq]
      simp only [dotProduct, Pi.star_apply, Finset.sum_apply]
      calc (∑ i : ι, star (∑ r₁ : Fin R, X (S r₁) i) * (∑ r₂ : Fin R, X (S r₂) i))
          = ∑ i : ι, ∑ r₁ : Fin R, ∑ r₂ : Fin R, star (X (S r₁) i) * X (S r₂) i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r₁ _ => Finset.mul_sum ..
        _ = ∑ r₁ : Fin R, ∑ i : ι, ∑ r₂ : Fin R, star (X (S r₁) i) * X (S r₂) i :=
              Finset.sum_comm
        _ = ∑ r₁ : Fin R, ∑ r₂ : Fin R, ∑ i : ι, star (X (S r₁) i) * X (S r₂) i :=
              Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    have hre := congrArg Complex.re hc
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    have hsplit : ∀ r₁ : Fin R,
        (∑ r₂ : Fin R, (star (X (S r₁)) ⬝ᵥ X (S r₂)).re) =
          l2Norm (X (S r₁)) ^ 2 +
            ∑ r₂ ∈ Finset.univ.erase r₁, (star (X (S r₁)) ⬝ᵥ X (S r₂)).re := by
      intro r₁
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
      congr 1
      rw [dotProduct_self_eq_l2Norm_sq, Complex.ofReal_re]
    simp_rw [hsplit, Finset.sum_add_distrib]
  simp_rw [hNormExpand]
  have hCrossZero :
      (∑ S : Fin R → Ω, iidWeight R p S *
        (∑ r₁ : Fin R, ∑ r₂ ∈ Finset.univ.erase r₁,
          (star (X (S r₁)) ⬝ᵥ X (S r₂)).re)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r₂ hr₂ => ?_
    have hne : r₁ ≠ r₂ := (Finset.mem_erase.mp hr₂).1.symm
    have hzc : (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) *
        (star (X (S r₁)) ⬝ᵥ X (S r₂))) = 0 := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hpair := sum_iidWeight_pair_ne_complex hp1 hne
        (fun ω => star (X ω i)) (fun ω => X ω i)
      rw [hpair, hMeanX i, mul_zero]
    have hre0 := congrArg Complex.re hzc
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.zero_re] using hre0
  have hVarOne : ∀ ω : Ω,
      l2Norm (X ω) ^ 2 ≤ (star ψ ⬝ᵥ (E ω *ᵥ ψ)).re -
        2 * lam * (star ψ ⬝ᵥ (E ω *ᵥ ψ)).re + lam ^ 2 := by
    intro ω
    have hψ_norm : l2Norm ψ ^ 2 = 1 := by rw [l2Norm_sq, hψ]
    have h1 : ((l2Norm (X ω) ^ 2 : ℝ) : ℂ) =
        star (E ω *ᵥ ψ - (lam : ℂ) • ψ) ⬝ᵥ (E ω *ᵥ ψ - (lam : ℂ) • ψ) :=
      (dotProduct_self_eq_l2Norm_sq (X ω)).symm
    have hre : l2Norm (X ω) ^ 2 =
        (star (E ω *ᵥ ψ) ⬝ᵥ (E ω *ᵥ ψ)).re -
          ((star ((lam : ℂ) • ψ) ⬝ᵥ (E ω *ᵥ ψ)).re + (star (E ω *ᵥ ψ) ⬝ᵥ ((lam : ℂ) • ψ)).re) +
          (star ((lam : ℂ) • ψ) ⬝ᵥ ((lam : ℂ) • ψ)).re := by
      have hr := congrArg Complex.re h1
      rw [Complex.ofReal_re, star_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct] at hr
      simp only [Complex.sub_re] at hr
      linarith
    have h_a : (star (E ω *ᵥ ψ) ⬝ᵥ (E ω *ᵥ ψ)).re = l2Norm (E ω *ᵥ ψ) ^ 2 := by
      rw [dotProduct_self_eq_l2Norm_sq, Complex.ofReal_re]
    have h_d : (star ((lam : ℂ) • ψ) ⬝ᵥ ((lam : ℂ) • ψ)).re = lam ^ 2 := by
      rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_self_eq_l2Norm_sq,
        hψ_norm]
      simp [sq]
    have h_bc : (star ((lam : ℂ) • ψ) ⬝ᵥ (E ω *ᵥ ψ)).re +
        (star (E ω *ᵥ ψ) ⬝ᵥ ((lam : ℂ) • ψ)).re =
        2 * lam * (star ψ ⬝ᵥ (E ω *ᵥ ψ)).re := by
      have hconj : star (E ω *ᵥ ψ) ⬝ᵥ ((lam : ℂ) • ψ) =
          star (star ((lam : ℂ) • ψ) ⬝ᵥ (E ω *ᵥ ψ)) := by
        simp [dotProduct, star_sum, mul_comm]
      rw [hconj, Complex.star_def, Complex.conj_re, star_smul, smul_dotProduct]
      simp [Complex.mul_re]
      ring
    have h_le := l2Norm_sq_posSemidef_le_re_dotProduct (hE0 ω) (hE1 ω) ψ
    linarith
  have hMeanDot : (∑ ω : Ω, p ω * (star ψ ⬝ᵥ (E ω *ᵥ ψ)).re) = lam := by
    have hψ_norm : l2Norm ψ ^ 2 = 1 := by rw [l2Norm_sq, hψ]
    have hc : star ψ ⬝ᵥ (meanHam p E *ᵥ ψ) = ((lam : ℝ) : ℂ) := by
      rw [hEig, dotProduct_smul, dotProduct_self_eq_l2Norm_sq, hψ_norm]
      simp
    have hre := congrArg Complex.re hc
    rw [Complex.ofReal_re] at hre
    rw [← hre]
    unfold meanHam
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.star_apply, Complex.re_sum]
    calc (∑ ω : Ω, p ω * ∑ i : ι, (star (ψ i) * ∑ j : ι, E ω i j * ψ j).re)
        = ∑ ω : Ω, ∑ i : ι, p ω * (star (ψ i) * ∑ j : ι, E ω i j * ψ j).re := by
            refine Finset.sum_congr rfl fun ω _ => Finset.mul_sum ..
      _ = ∑ i : ι, ∑ ω : Ω, p ω * (star (ψ i) * ∑ j : ι, E ω i j * ψ j).re := Finset.sum_comm
      _ = ∑ i : ι, (star (ψ i) * ∑ j : ι, (∑ ω : Ω, (p ω : ℂ) * E ω i j) * ψ j).re := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hEqC : (star (ψ i) * ∑ j : ι, (∑ ω : Ω, (p ω : ℂ) * E ω i j) * ψ j) =
                ∑ ω : Ω, ((p ω : ℝ) : ℂ) * (star (ψ i) * ∑ j : ι, E ω i j * ψ j) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hEqC, Complex.re_sum]
            refine Finset.sum_congr rfl fun ω _ => by
              simp [Complex.mul_re]
  have hSingleAvg : (∑ ω : Ω, p ω * l2Norm (X ω) ^ 2) ≤ min lam (1 / 4) := by
    calc (∑ ω : Ω, p ω * l2Norm (X ω) ^ 2)
        ≤ ∑ ω : Ω, p ω * ((star ψ ⬝ᵥ (E ω *ᵥ ψ)).re -
            2 * lam * (star ψ ⬝ᵥ (E ω *ᵥ ψ)).re + lam ^ 2) := by
              refine Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hVarOne ω) (hp0 ω)
      _ = (1 - 2 * lam) * (∑ ω : Ω, p ω * (star ψ ⬝ᵥ (E ω *ᵥ ψ)).re) +
            lam ^ 2 * (∑ ω : Ω, p ω) := by
              simp_rw [Finset.mul_sum]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun ω _ => by ring
      _ = lam - lam ^ 2 := by rw [hMeanDot, hp1]; ring
      _ ≤ min lam (1 / 4) := by
          refine le_min ?_ ?_
          · nlinarith [sq_nonneg lam]
          · nlinarith [sq_nonneg (lam - 1 / 2)]
  have hTotalSplit :
      (∑ S : Fin R → Ω, iidWeight R p S *
        (((R : ℝ) ^ 2)⁻¹ *
          ((∑ r : Fin R, l2Norm (X (S r)) ^ 2) +
            ∑ r₁ : Fin R, ∑ r₂ ∈ Finset.univ.erase r₁,
              (star (X (S r₁)) ⬝ᵥ X (S r₂)).re))) =
      ((R : ℝ) ^ 2)⁻¹ *
        (∑ r : Fin R, ∑ S : Fin R → Ω, iidWeight R p S * l2Norm (X (S r)) ^ 2) := by
    have h1 : (∑ S : Fin R → Ω, iidWeight R p S *
        (((R : ℝ) ^ 2)⁻¹ *
          ((∑ r : Fin R, l2Norm (X (S r)) ^ 2) +
            ∑ r₁ : Fin R, ∑ r₂ ∈ Finset.univ.erase r₁,
              (star (X (S r₁)) ⬝ᵥ X (S r₂)).re))) =
        ((R : ℝ) ^ 2)⁻¹ *
          ((∑ S : Fin R → Ω, iidWeight R p S * ∑ r : Fin R, l2Norm (X (S r)) ^ 2) +
            (∑ S : Fin R → Ω, iidWeight R p S *
              ∑ r₁ : Fin R, ∑ r₂ ∈ Finset.univ.erase r₁,
                (star (X (S r₁)) ⬝ᵥ X (S r₂)).re)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [h1, hCrossZero, add_zero]
    congr 1
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hTotalSplit]
  simp_rw [sum_iidWeight_single_real hp1 _ (fun ω => l2Norm (X ω) ^ 2)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * ∑ ω : Ω, p ω * l2Norm (X ω) ^ 2)
      ≤ ((R : ℝ) ^ 2)⁻¹ * ((R : ℝ) * min lam (1 / 4)) := by
          gcongr
    _ = min lam (1 / 4) / (R : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
          field_simp [hRne]

end EmpiricalVariance

/-! ## 3. Non-Commuting Moment Singleton Factorization and Exponential Soundness Decay -/

section EmpiricalMoments

/-- Set of non-singleton positions `{i | ∃ j ≠ i, f j = f i}` of a tuple `f : Fin m → Fin R`. -/
def nonSingletons {m R : ℕ} (f : Fin m → Fin R) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∃ j : Fin m, j ≠ i ∧ f j = f i

/-- First occurrences inside `B` of values attained by `f` on `B`. -/
def firstOcc {m R : ℕ} (B : Finset (Fin m)) (f : Fin m → Fin R) : Finset (Fin m) :=
  B.filter fun i => ∀ j ∈ B, j < i → f j ≠ f i

lemma mem_nonSingletons_partner {m R : ℕ} {f : Fin m → Fin R} {i : Fin m}
    (hi : i ∈ nonSingletons f) :
    ∃ j ∈ nonSingletons f, j ≠ i ∧ f j = f i := by
  obtain ⟨j, hne, hfj⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hne.symm, hfj.symm⟩⟩, hne, hfj⟩

lemma min_fiber_mem_firstOcc {m R : ℕ} {B : Finset (Fin m)} {f : Fin m → Fin R}
    {k : Fin m} (hk : k ∈ B) :
    let fib := B.filter (fun j => f j = f k)
    have hne : fib.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    fib.min' hne ∈ firstOcc B f ∧ f (fib.min' hne) = f k := by
  intro fib hne
  have hmem := Finset.min'_mem fib hne
  obtain ⟨hB, hfk⟩ := Finset.mem_filter.mp hmem
  refine ⟨Finset.mem_filter.mpr ⟨hB, fun j hjB hlt hfj => ?_⟩, hfk⟩
  have hj_fib : j ∈ fib := Finset.mem_filter.mpr ⟨hjB, hfj.trans hfk⟩
  exact not_le_of_gt hlt (Finset.min'_le fib j hj_fib)

/-- Every value attained on `B = nonSingletons f` occurs at least twice in `B`, so
`2 * (firstOcc B f).card ≤ B.card`. -/
theorem two_mul_card_firstOcc_le {m R : ℕ} (B : Finset (Fin m)) (f : Fin m → Fin R)
    (hB : nonSingletons f = B) :
    2 * (firstOcc B f).card ≤ B.card := by
  let fib : Fin m → Finset (Fin m) := fun i => B.filter (fun k => f k = f i)
  have hsub : (firstOcc B f).biUnion fib ⊆ B := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨i, _, hki⟩
    exact (Finset.mem_filter.mp hki).1
  have hdisj : Set.PairwiseDisjoint (firstOcc B f : Set (Fin m)) fib := by
    intro i₁ hi₁ i₂ hi₂ hne
    change Disjoint (fib i₁) (fib i₂)
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    have heq : f i₁ = f i₂ :=
      (Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact (Finset.mem_filter.mp hi₂).2 i₁ (Finset.mem_filter.mp hi₁).1 hlt heq
    · exact hne rfl
    · exact (Finset.mem_filter.mp hi₁).2 i₂ (Finset.mem_filter.mp hi₂).1 hgt heq.symm
  have htwo : ∀ i ∈ firstOcc B f, 2 ≤ (fib i).card := by
    intro i hi
    have hiB : i ∈ B := (Finset.mem_filter.mp hi).1
    have hiNS : i ∈ nonSingletons f := hB ▸ hiB
    obtain ⟨j, hjNS, hji, hfj⟩ := mem_nonSingletons_partner hiNS
    have hjB : j ∈ B := hB ▸ hjNS
    have hpair : ({i, j} : Finset (Fin m)) ⊆ fib i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxj
      · exact Finset.mem_filter.mpr ⟨hiB, rfl⟩
      · rw [Finset.mem_singleton.mp hxj]
        exact Finset.mem_filter.mpr ⟨hjB, hfj⟩
    have hc2 : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hji.symm
    exact hc2 ▸ Finset.card_le_card hpair
  calc 2 * (firstOcc B f).card
      = ∑ _i ∈ firstOcc B f, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ firstOcc B f, (fib i).card := Finset.sum_le_sum htwo
    _ = ((firstOcc B f).biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ B.card := Finset.card_le_card hsub

/-- Number of tuples `f : Fin m → Fin R` with `nonSingletons f = B` and `firstOcc B f = F`
is at most `R ^ (m - B.card + F.card) * F.card ^ (B.card - F.card)`. -/
theorem card_nonSingletons_firstOcc_le {m R : ℕ} (B F : Finset (Fin m))
    (hFB : F ⊆ B) :
    (Finset.univ.filter (fun f : Fin m → Fin R =>
      nonSingletons f = B ∧ firstOcc B f = F)).card ≤
      R ^ (m - B.card + F.card) * F.card ^ (B.card - F.card) := by
  let S_set := Finset.univ.filter (fun f : Fin m → Fin R =>
    nonSingletons f = B ∧ firstOcc B f = F)
  let D : Finset (Fin m) := B \ F
  let Dc : Finset (Fin m) := Finset.univ \ D
  have hD_sub : D ⊆ B := Finset.sdiff_subset
  have hD_card : D.card = B.card - F.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hFB]
  have hB_le : B.card ≤ m := by
    simpa using Finset.card_le_univ B
  have hDc_card : Dc.card = m - B.card + F.card := by
    have hF_le : F.card ≤ B.card := Finset.card_le_card hFB
    have hDu : D ⊆ Finset.univ := Finset.subset_univ D
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hDu, Finset.card_univ, Fintype.card_fin, hD_card]
    omega
  let eF : F ≃ Fin F.card := F.equivFin
  let encode : S_set → (Dc → Fin R) × (D → Fin F.card) := fun ⟨f, hf⟩ =>
    let hfF : firstOcc B f = F := (Finset.mem_filter.mp hf).2.2
    (fun x => f x.1,
     fun y =>
       have hyB : y.1 ∈ B := hD_sub y.2
       have hminF : (B.filter (fun j => f j = f y.1)).min'
           ⟨y.1, Finset.mem_filter.mpr ⟨hyB, rfl⟩⟩ ∈ F := by
         rw [← hfF]
         exact (min_fiber_mem_firstOcc hyB).1
       eF ⟨_, hminF⟩)
  have hinj : Function.Injective encode := by
    rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ heq
    apply Subtype.ext
    funext i
    by_cases hiD : i ∈ D
    · have hiB : i ∈ B := hD_sub hiD
      have h2 := congrFun (congrArg Prod.snd heq) ⟨i, hiD⟩
      have heF_inj := eF.injective h2
      have hm_eq :
          (B.filter (fun j => f₁ j = f₁ i)).min' ⟨i, Finset.mem_filter.mpr ⟨hiB, rfl⟩⟩ =
          (B.filter (fun j => f₂ j = f₂ i)).min' ⟨i, Finset.mem_filter.mpr ⟨hiB, rfl⟩⟩ :=
        congrArg Subtype.val heF_inj
      let u := (B.filter (fun j => f₁ j = f₁ i)).min' ⟨i, Finset.mem_filter.mpr ⟨hiB, rfl⟩⟩
      have huF : u ∈ F := by
        rw [← (Finset.mem_filter.mp hf₁).2.2]
        exact (min_fiber_mem_firstOcc hiB).1
      have huDc : u ∈ Dc := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huD => ?_⟩
        exact (Finset.mem_sdiff.mp huD).2 huF
      have hf1u : f₁ u = f₁ i := (min_fiber_mem_firstOcc (f := f₁) hiB).2
      have hf2u : f₂ u = f₂ i := by
        rw [show u = (B.filter (fun j => f₂ j = f₂ i)).min'
          ⟨i, Finset.mem_filter.mpr ⟨hiB, rfl⟩⟩ from hm_eq]
        exact (min_fiber_mem_firstOcc (f := f₂) hiB).2
      have h1 : f₁ u = f₂ u := congrFun (congrArg Prod.fst heq) ⟨u, huDc⟩
      exact hf1u.symm.trans (h1.trans hf2u)
    · have hiDc : i ∈ Dc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiD⟩
      exact congrFun (congrArg Prod.fst heq) ⟨i, hiDc⟩
  have hcard := Fintype.card_le_of_injective encode hinj
  rw [Fintype.card_coe] at hcard
  simpa [S_set, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    hDc_card, hD_card] using hcard

/-- Real-valued bound on the number of tuples `f : Fin m → Fin R` having `nonSingletons f = B`:
for `1 ≤ R` and `m ≤ 2 * R`, at most `R^m * (√(2 m / R))^{B.card}`. -/
theorem card_nonSingletons_real_le {m R : ℕ} (hR : 1 ≤ R) (hmR : m ≤ 2 * R)
    (B : Finset (Fin m)) :
    ((Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)).card : ℝ) ≤
      (R : ℝ) ^ m * (Real.sqrt (2 * (m : ℝ) / (R : ℝ))) ^ B.card := by
  let P := B.powerset.filter (fun F => 2 * F.card ≤ B.card)
  have hpart :
      (Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)) ⊆
        P.biUnion (fun F => Finset.univ.filter (fun f : Fin m → Fin R =>
          nonSingletons f = B ∧ firstOcc B f = F)) := by
    intro f hf
    have hB : nonSingletons f = B := (Finset.mem_filter.mp hf).2
    refine Finset.mem_biUnion.mpr ⟨firstOcc B f, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hB, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ B),
      two_mul_card_firstOcc_le B f hB⟩
  have hnat :
      (Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)).card ≤
        ∑ F ∈ P, R ^ (m - B.card + F.card) * F.card ^ (B.card - F.card) := by
    calc (Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)).card
        ≤ (P.biUnion _).card := Finset.card_le_card hpart
      _ ≤ ∑ F ∈ P, (Finset.univ.filter (fun f : Fin m → Fin R =>
            nonSingletons f = B ∧ firstOcc B f = F)).card := Finset.card_biUnion_le
      _ ≤ ∑ F ∈ P, R ^ (m - B.card + F.card) * F.card ^ (B.card - F.card) := by
            refine Finset.sum_le_sum fun F hF =>
              card_nonSingletons_firstOcc_le B F (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
  have hB_le : B.card ≤ m := by simpa using Finset.card_le_univ B
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  let b := B.card
  let x : ℝ := Real.sqrt ((m : ℝ) / (2 * (R : ℝ)))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x ≤ 1 := by
    rw [Real.sqrt_le_one]
    have hm2R : (m : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hmR
    exact (div_le_one (by positivity)).mpr hm2R
  have hx_sq : x ^ 2 = (m : ℝ) / (2 * (R : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hterm : ∀ F ∈ P,
      ((R ^ (m - b + F.card) * F.card ^ (b - F.card) : ℕ) : ℝ) ≤
        (R : ℝ) ^ m * x ^ b := by
    intro F hF
    have h2r : 2 * F.card ≤ b := (Finset.mem_filter.mp hF).2
    let r := F.card
    by_cases hb0 : b = 0
    · have hr0 : r = 0 := by omega
      simp [b, r] at hb0 hr0 ⊢
      simp [hb0, hr0]
    · by_cases hr0 : r = 0
      · have hpos_b : 0 < b - r := by omega
        have hzero : r ^ (b - r) = 0 := by rw [hr0, zero_pow (by omega)]
        change (((R ^ (m - b + r) * r ^ (b - r) : ℕ) : ℝ)) ≤ _
        rw [hzero, mul_zero, Nat.cast_zero]
        exact mul_nonneg (pow_nonneg (le_of_lt hRpos) m) (pow_nonneg hx0 b)
      · let q_exp := b - r
        have hbm : m - b + r = m - q_exp := by omega
        have hqm : q_exp ≤ m := by omega
        have hb_le_2q : b ≤ 2 * q_exp := by omega
        change (((R ^ (m - b + r) * r ^ q_exp : ℕ) : ℝ)) ≤ (R : ℝ) ^ m * x ^ b
        rw [hbm, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
        have hRsplit : (R : ℝ) ^ m = (R : ℝ) ^ (m - q_exp) * (R : ℝ) ^ q_exp := by
          rw [← pow_add, Nat.sub_add_cancel hqm]
        have hr_le : (r : ℝ) ≤ (m : ℝ) / 2 := by
          have h2rm : 2 * r ≤ m := le_trans h2r hB_le
          have h2rmR : (2 : ℝ) * (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2rm
          linarith
        have hrat : (r : ℝ) / (R : ℝ) ≤ x ^ 2 := by
          rw [hx_sq]
          calc (r : ℝ) / (R : ℝ)
              ≤ ((m : ℝ) / 2) / (R : ℝ) := div_le_div_of_nonneg_right hr_le (le_of_lt hRpos)
            _ = (m : ℝ) / (2 * (R : ℝ)) := by ring
        calc (R : ℝ) ^ (m - q_exp) * (r : ℝ) ^ q_exp
            = (R : ℝ) ^ m * ((r : ℝ) / (R : ℝ)) ^ q_exp := by
                rw [hRsplit, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (ne_of_gt hRpos))]
          _ ≤ (R : ℝ) ^ m * ((x ^ 2) ^ q_exp) := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hRpos) m)
                exact pow_le_pow_left₀ (by positivity) hrat q_exp
          _ = (R : ℝ) ^ m * x ^ (2 * q_exp) := by rw [← pow_mul]
          _ ≤ (R : ℝ) ^ m * x ^ b := by
                refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hRpos) m)
                exact pow_le_pow_of_le_one hx0 hx1 hb_le_2q
  have hP_card : (P.card : ℝ) ≤ (2 : ℝ) ^ b := by
    have hc : P.card ≤ 2 ^ b := by
      calc P.card ≤ B.powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ b := Finset.card_powerset B
    exact_mod_cast hc
  have h2x : 2 * x = Real.sqrt (2 * (m : ℝ) / (R : ℝ)) := by
    have hEq : (4 : ℝ) * ((m : ℝ) / (2 * (R : ℝ))) = 2 * (m : ℝ) / (R : ℝ) := by
      have hRne : (R : ℝ) ≠ 0 := ne_of_gt hRpos
      field_simp [hRne]
      ring
    calc 2 * x
        = Real.sqrt 4 * Real.sqrt ((m : ℝ) / (2 * (R : ℝ))) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * ((m : ℝ) / (2 * (R : ℝ)))) := (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 * (m : ℝ) / (R : ℝ)) := by rw [hEq]
  calc ((Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)).card : ℝ)
      ≤ ((∑ F ∈ P, R ^ (m - b + F.card) * F.card ^ (b - F.card) : ℕ) : ℝ) := by
          exact_mod_cast hnat
    _ = ∑ F ∈ P, ((R ^ (m - b + F.card) * F.card ^ (b - F.card) : ℕ) : ℝ) := by
          push_cast; rfl
    _ ≤ ∑ _F ∈ P, (R : ℝ) ^ m * x ^ b := Finset.sum_le_sum hterm
    _ = (P.card : ℝ) * ((R : ℝ) ^ m * x ^ b) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ b * ((R : ℝ) ^ m * x ^ b) :=
          mul_le_mul_of_nonneg_right hP_card
            (mul_nonneg (pow_nonneg (le_of_lt hRpos) m) (pow_nonneg hx0 b))
    _ = (R : ℝ) ^ m * (2 * x) ^ b := by rw [mul_pow]; ring
    _ = (R : ℝ) ^ m * (Real.sqrt (2 * (m : ℝ) / (R : ℝ))) ^ b := by rw [h2x]

section MatrixMoments

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]

/-- Expand `(∑ r : Fin R, A r)^m` into `∑ f : Fin m → Fin R, (List.ofFn (fun i => A (f i))).prod`. -/
theorem sum_pow_eq_sum_pi_ofFn_prod {R : ℕ} (A : Fin R → Matrix ι ι ℂ) :
    ∀ m : ℕ, (∑ r : Fin R, A r) ^ m =
      ∑ f : Fin m → Fin R, (List.ofFn fun i : Fin m => A (f i)).prod
  | 0 => by
      have huniq : (Finset.univ : Finset (Fin 0 → Fin R)) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact Fin.elim0 i
      rw [pow_zero, huniq, Finset.sum_singleton]
      simp
  | m + 1 => by
      rw [pow_succ', sum_pow_eq_sum_pi_ofFn_prod A m, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type',
        ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => Fin R)).symm]
      refine Finset.sum_congr rfl fun f _ => ?_
      let p := (Fin.consEquiv (fun _ : Fin (m + 1) => Fin R)).symm f
      have hf : Fin.cons p.1 p.2 = f :=
        (Fin.consEquiv (fun _ : Fin (m + 1) => Fin R)).apply_symm_apply f
      conv_rhs => rw [← hf, List.ofFn_succ, List.prod_cons]
      rfl

/-- Prefix product `M_fn 0 * ⋯ * M_fn (i₀ - 1)` before index `i₀ : Fin m`. -/
def prefProd {m : ℕ} (i₀ : Fin m) (M_fn : Fin m → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (List.ofFn fun j : Fin i₀.val => M_fn ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩).prod

/-- Suffix product `M_fn (i₀ + 1) * ⋯ * M_fn (m - 1)` after index `i₀ : Fin m`. -/
def suffProd {m : ℕ} (i₀ : Fin m) (M_fn : Fin m → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (List.ofFn fun j : Fin (m - 1 - i₀.val) =>
    M_fn ⟨i₀.val + 1 + j.val, by omega⟩).prod

omit [Fintype Ω] in
theorem list_ofFn_prod_eq_pref_mul_suff :
    ∀ {m : ℕ} (i₀ : Fin m) (M_fn : Fin m → Matrix ι ι ℂ),
      (List.ofFn M_fn).prod = prefProd i₀ M_fn * M_fn i₀ * suffProd i₀ M_fn
  | 0, i₀, _ => Fin.elim0 i₀
  | m + 1, i₀, M_fn => by
      refine Fin.cases ?_ ?_ i₀
      · unfold prefProd suffProd
        rw [List.ofFn_succ, List.prod_cons]
        have hp : (List.ofFn fun j : Fin (0 : Fin (m + 1)).val =>
            M_fn ⟨j.val, Nat.lt_trans j.isLt (0 : Fin (m + 1)).isLt⟩) = [] := by simp
        rw [hp, List.prod_nil, one_mul]
        congr 2
        apply List.ext_getElem
        · simp
        · intro k hk1 hk2
          simp only [List.getElem_ofFn]
          congr 1
          ext
          simp [Nat.add_comm]
      · intro i'
        have ih := list_ofFn_prod_eq_pref_mul_suff i' (fun j : Fin m => M_fn j.succ)
        rw [List.ofFn_succ, List.prod_cons, ih]
        have hp : prefProd i'.succ M_fn = M_fn 0 * prefProd i' (fun j => M_fn j.succ) := by
          unfold prefProd
          have hlist :
              (List.ofFn fun j : Fin (i'.succ).val =>
                M_fn ⟨j.val, Nat.lt_trans j.isLt (i'.succ).isLt⟩) =
              M_fn 0 :: (List.ofFn fun j : Fin i'.val =>
                M_fn ⟨j.val + 1, Nat.succ_lt_succ (Nat.lt_trans j.isLt i'.isLt)⟩) := by
            apply List.ext_getElem
            · simp
            · intro k hk1 hk2
              cases k with
              | zero => simp
              | succ k' => simp
          rw [hlist, List.prod_cons]
          rfl
        have hs : suffProd i'.succ M_fn = suffProd i' (fun j => M_fn j.succ) := by
          unfold suffProd
          congr 1
          apply List.ext_getElem
          · simp; omega
          · intro k hk1 hk2
            simp only [List.getElem_ofFn]
            congr 1
            ext
            simp [Nat.add_comm, Nat.add_left_comm]
        rw [hp, hs]
        simp [Matrix.mul_assoc]

omit [Fintype Ω] in
theorem prefProd_congr {m : ℕ} (i₀ : Fin m) {M₁ M₂ : Fin m → Matrix ι ι ℂ}
    (h : ∀ j : Fin m, j ≠ i₀ → M₁ j = M₂ j) :
    prefProd i₀ M₁ = prefProd i₀ M₂ := by
  unfold prefProd
  congr 1
  apply congrArg List.ofFn
  funext j
  exact h ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩ (fun heq => Nat.ne_of_lt j.isLt (congrArg Fin.val heq))

omit [Fintype Ω] in
theorem suffProd_congr {m : ℕ} (i₀ : Fin m) {M₁ M₂ : Fin m → Matrix ι ι ℂ}
    (h : ∀ j : Fin m, j ≠ i₀ → M₁ j = M₂ j) :
    suffProd i₀ M₁ = suffProd i₀ M₂ := by
  unfold suffProd
  congr 1
  apply congrArg List.ofFn
  funext j
  exact h ⟨i₀.val + 1 + j.val, by omega⟩ (fun heq => by
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega)

/-- Factoring out all singleton positions of `f : Fin m → Fin R` replaces `E (S (f i))` at every
`i ∈ A` (`A` disjoint from `nonSingletons f`) by `meanHam p E`. -/
theorem expected_word_replace_singletons
    {m R : ℕ} {p : Ω → ℝ} (hp1 : ∑ ω : Ω, p ω = 1)
    (E : Ω → Matrix ι ι ℂ) (f : Fin m → Fin R)
    (A : Finset (Fin m)) (hA : ∀ i ∈ A, i ∉ nonSingletons f) :
    (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) •
      (List.ofFn fun i : Fin m => E (S (f i))).prod) =
    ∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) •
      (List.ofFn fun i : Fin m => if i ∈ A then meanHam p E else E (S (f i))).prod := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert i₀ A hi₀A ih =>
      have hi₀_single : i₀ ∉ nonSingletons f := hA i₀ (Finset.mem_insert_self i₀ A)
      have hA_sub : ∀ i ∈ A, i ∉ nonSingletons f :=
        fun i hi => hA i (Finset.mem_insert_of_mem hi)
      rw [ih hA_sub]
      have hne_r : ∀ j : Fin m, j ≠ i₀ → f j ≠ f i₀ := by
        intro j hji hfeq
        apply hi₀_single
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨j, hji, hfeq⟩⟩
      have hΩ_ne : Nonempty Ω := by
        by_contra hempty
        rw [not_nonempty_iff] at hempty
        have h0 : (∑ ω : Ω, p ω) = 0 := by simp
        linarith
      let ω₀ : Ω := Classical.choice hΩ_ne
      let r₀ : Fin R := f i₀
      let F₁ : (Fin R → Ω) → Matrix ι ι ℂ := fun S =>
        (List.ofFn fun i : Fin m => if i ∈ A then meanHam p E else E (S (f i))).prod
      let F₂ : (Fin R → Ω) → Matrix ι ι ℂ := fun S =>
        (List.ofFn fun i : Fin m => if i ∈ insert i₀ A then meanHam p E else E (S (f i))).prod
      have hL := sum_iidWeight_splitAt (M := Matrix ι ι ℂ) p r₀ F₁
      have hR_eq := sum_iidWeight_splitAt (M := Matrix ι ι ℂ) p r₀ F₂
      have hcastL :
          (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • F₁ S) =
            ∑ S : Fin R → Ω, iidWeight R p S • F₁ S := by
        refine Finset.sum_congr rfl fun S _ => by ext a b; simp [Complex.real_smul]
      have hcastR :
          (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • F₂ S) =
            ∑ S : Fin R → Ω, iidWeight R p S • F₂ S := by
        refine Finset.sum_congr rfl fun S _ => by ext a b; simp [Complex.real_smul]
      change (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • F₁ S) =
        ∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • F₂ S
      rw [hcastL, hcastR, hL, hR_eq, Finset.sum_comm,
        show (∑ ω : Ω, ∑ rest : {r : Fin R // r ≠ r₀} → Ω,
          (p ω * ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)) •
            F₂ ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest))) =
          ∑ rest : {r : Fin R // r ≠ r₀} → Ω, ∑ ω : Ω,
            (p ω * ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)) •
              F₂ ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest)) from Finset.sum_comm]
      refine Finset.sum_congr rfl fun rest _ => ?_
      let S_base := (Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω₀, rest)
      let M_base : Fin m → Matrix ι ι ℂ := fun j =>
        if j ∈ A then meanHam p E else E (S_base (f j))
      let P := prefProd i₀ M_base
      let Q := suffProd i₀ M_base
      let w_rest : ℝ := ∏ r : {r : Fin R // r ≠ r₀}, p (rest r)
      have hSω_other : ∀ (ω : Ω) (j : Fin m), j ≠ i₀ →
          (Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f j) = S_base (f j) := by
        intro ω j hji
        let rj : {r : Fin R // r ≠ r₀} := ⟨f j, hne_r j hji⟩
        have h1 := congrFun (congrArg Prod.snd
          ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))) rj
        have h2 := congrFun (congrArg Prod.snd
          ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).apply_symm_apply (ω₀, rest))) rj
        exact h1.trans h2.symm
      have hF1 : ∀ ω : Ω,
          F₁ ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest)) = P * E ω * Q := by
        intro ω
        dsimp [F₁]
        rw [list_ofFn_prod_eq_pref_mul_suff i₀]
        have hmid : (if i₀ ∈ A then meanHam p E else
            E ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f i₀))) = E ω := by
          simp only [hi₀A, ↓reduceIte]
          congr 1
          exact congrArg Prod.fst
            ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).apply_symm_apply (ω, rest))
        have hpref : prefProd i₀ (fun i => if i ∈ A then meanHam p E else
            E ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f i))) = P :=
          prefProd_congr i₀ fun j hji => by dsimp [M_base]; rw [hSω_other ω j hji]
        have hsuff : suffProd i₀ (fun i => if i ∈ A then meanHam p E else
            E ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f i))) = Q :=
          suffProd_congr i₀ fun j hji => by dsimp [M_base]; rw [hSω_other ω j hji]
        rw [hpref, hmid, hsuff]
      have hF2 : ∀ ω : Ω,
          F₂ ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest)) =
            P * meanHam p E * Q := by
        intro ω
        dsimp [F₂]
        rw [list_ofFn_prod_eq_pref_mul_suff i₀]
        have hmid : (if i₀ ∈ insert i₀ A then meanHam p E else
            E ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f i₀))) =
            meanHam p E := by simp
        have hpref : prefProd i₀ (fun i => if i ∈ insert i₀ A then meanHam p E else
            E ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f i))) = P :=
          prefProd_congr i₀ fun j hji => by
            simp only [Finset.mem_insert, hji, false_or]
            dsimp [M_base]
            rw [hSω_other ω j hji]
        have hsuff : suffProd i₀ (fun i => if i ∈ insert i₀ A then meanHam p E else
            E ((Equiv.piSplitAt r₀ (fun _ : Fin R => Ω)).symm (ω, rest) (f i))) = Q :=
          suffProd_congr i₀ fun j hji => by
            simp only [Finset.mem_insert, hji, false_or]
            dsimp [M_base]
            rw [hSω_other ω j hji]
        rw [hpref, hmid, hsuff]
      simp_rw [hF1, hF2]
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, meanHam, smul_eq_mul,
        Complex.real_smul, Complex.ofReal_mul]
      have h1c : (∑ ω : Ω, ((p ω : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]
      calc (∑ ω : Ω, ((p ω : ℝ) : ℂ) * ((w_rest : ℝ) : ℂ) *
              ∑ k₂ : ι, (∑ k₁ : ι, P a k₁ * E ω k₁ k₂) * Q k₂ b)
          = ∑ ω : Ω, ∑ k₂ : ι, ∑ k₁ : ι,
              ((w_rest : ℝ) : ℂ) * P a k₁ * (((p ω : ℝ) : ℂ) * E ω k₁ k₂) * Q k₂ b := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k₁ _ => by ring
        _ = ∑ k₂ : ι, ∑ k₁ : ι, ∑ ω : Ω,
              ((w_rest : ℝ) : ℂ) * P a k₁ * (((p ω : ℝ) : ℂ) * E ω k₁ k₂) * Q k₂ b := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k₂ _ => Finset.sum_comm
        _ = ((w_rest : ℝ) : ℂ) *
              ∑ k₂ : ι, (∑ k₁ : ι, P a k₁ * (∑ ω : Ω, ((p ω : ℝ) : ℂ) * E ω k₁ k₂)) * Q k₂ b := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k₂ _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k₁ _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω _ => by ring
        _ = (∑ ω : Ω, ((p ω : ℝ) : ℂ)) * (((w_rest : ℝ) : ℂ) *
              ∑ k₂ : ι, (∑ k₁ : ι, P a k₁ * (∑ ω' : Ω, ((p ω' : ℝ) : ℂ) * E ω' k₁ k₂)) *
                Q k₂ b) := by rw [h1c, one_mul]
        _ = ∑ ω : Ω, ((p ω : ℝ) : ℂ) * ((w_rest : ℝ) : ℂ) *
              ∑ k₂ : ι, (∑ k₁ : ι, P a k₁ * (∑ ω' : Ω, ((p ω' : ℝ) : ℂ) * E ω' k₁ k₂)) *
                Q k₂ b := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ω _ => by ring

/-- **Dimension-Free Non-Commuting `m`-th Moment Bound**: if `OpNormLe (meanHam p E) s₀` and each
`E ω` satisfies `OpNormLe (E ω) 1`, then for every `1 ≤ R` and `m ≤ 2 * R`,
`OpNormLe (𝔼[empHam(S)^m]) ((s₀ + √(2 m / R))^m)`. -/
theorem opNormLe_expected_empirical_pow
    {m R : ℕ} (hR : 1 ≤ R) (hmR : m ≤ 2 * R)
    {p : Ω → ℝ} (hp0 : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω : Ω, p ω = 1)
    {E : Ω → Matrix ι ι ℂ} (hE_norm : ∀ ω, OpNormLe (E ω) 1)
    {s₀ : ℝ} (hMean_norm : OpNormLe (meanHam p E) s₀) :
    OpNormLe
      (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • (empHam R E S) ^ m)
      ((s₀ + Real.sqrt (2 * (m : ℝ) / (R : ℝ))) ^ m) := by
  have hs₀ : 0 ≤ s₀ := hMean_norm.1
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hWord : ∀ f : Fin m → Fin R,
      OpNormLe
        (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) •
          (List.ofFn fun i : Fin m => E (S (f i))).prod)
        (s₀ ^ (m - (nonSingletons f).card)) := by
    intro f
    let A := Finset.univ \ nonSingletons f
    have hA_disj : ∀ i ∈ A, i ∉ nonSingletons f :=
      fun i hi => (Finset.mem_sdiff.mp hi).2
    have hA_card : A.card = m - (nonSingletons f).card := by
      have hsub : nonSingletons f ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_univ, Fintype.card_fin]
    rw [expected_word_replace_singletons hp1 E f A hA_disj]
    have hProdBound : ∀ S : Fin R → Ω,
        OpNormLe
          ((List.ofFn fun i : Fin m => if i ∈ A then meanHam p E else E (S (f i))).prod)
          (s₀ ^ (m - (nonSingletons f).card)) := by
      intro S
      have h1 := opNormLe_ofFn_prod
        (fun i : Fin m => if i ∈ A then meanHam p E else E (S (f i)))
        (fun i : Fin m => if i ∈ A then s₀ else 1)
        (fun i => by by_cases hi : i ∈ A <;> simp [hi, hMean_norm, hE_norm])
      have hprod_eq : (∏ i : Fin m, if i ∈ A then s₀ else (1 : ℝ)) =
          s₀ ^ (m - (nonSingletons f).card) := by
        rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.prod_const_one, mul_one, Finset.prod_const, hA_card]
      simpa only [hprod_eq] using h1
    have hAvg := opNormLe_sum Finset.univ
      (fun S : Fin R → Ω => ((iidWeight R p S : ℝ) : ℂ) •
        (List.ofFn fun i : Fin m => if i ∈ A then meanHam p E else E (S (f i))).prod)
      (fun S : Fin R → Ω => iidWeight R p S * s₀ ^ (m - (nonSingletons f).card))
      (fun S _ => by
        have hsm := opNormLe_smul ((iidWeight R p S : ℝ) : ℂ) (hProdBound S)
        have hn : ‖((iidWeight R p S : ℝ) : ℂ)‖ = iidWeight R p S := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (iidWeight_nonneg hp0 S)]
        simpa only [hn] using hsm)
    have hsum_w :
        (∑ S : Fin R → Ω, iidWeight R p S * s₀ ^ (m - (nonSingletons f).card)) =
          s₀ ^ (m - (nonSingletons f).card) := by
      rw [← Finset.sum_mul, sum_iidWeight_eq_one hp1, one_mul]
    simpa only [hsum_w] using hAvg
  have hExpand :
      (∑ S : Fin R → Ω, ((iidWeight R p S : ℝ) : ℂ) • (empHam R E S) ^ m) =
        (((R : ℂ) ^ m)⁻¹) •
          ∑ f : Fin m → Fin R, ∑ S : Fin R → Ω,
            ((iidWeight R p S : ℝ) : ℂ) • (List.ofFn fun i : Fin m => E (S (f i))).prod := by
    have hpow : ∀ S : Fin R → Ω,
        (empHam R E S) ^ m =
          (((R : ℂ) ^ m)⁻¹) • ∑ f : Fin m → Fin R,
            (List.ofFn fun i : Fin m => E (S (f i))).prod := by
      intro S
      unfold empHam
      rw [smul_pow, inv_pow, sum_pow_eq_sum_pi_ofFn_prod]
    simp_rw [hpow]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hExpand]
  have hSumF := opNormLe_sum Finset.univ
    (fun f : Fin m → Fin R => ∑ S : Fin R → Ω,
      ((iidWeight R p S : ℝ) : ℂ) • (List.ofFn fun i : Fin m => E (S (f i))).prod)
    (fun f : Fin m → Fin R => s₀ ^ (m - (nonSingletons f).card))
    (fun f _ => hWord f)
  have hScaled := opNormLe_smul (((R : ℂ) ^ m)⁻¹) hSumF
  refine opNormLe_mono hScaled ?_
  have hinv : ‖(((R : ℂ) ^ m)⁻¹)‖ = ((R : ℝ) ^ m)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_natCast]
  rw [hinv]
  -- Group `f : Fin m → Fin R` by `B = nonSingletons f : Finset (Fin m)` and then by `b = B.card`!
  let γ : ℝ := Real.sqrt (2 * (m : ℝ) / (R : ℝ))
  have hpartB :
      (∑ f : Fin m → Fin R, s₀ ^ (m - (nonSingletons f).card)) =
        ∑ B : Finset (Fin m),
          ((Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)).card : ℝ) *
            s₀ ^ (m - B.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin m → Fin R => nonSingletons f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hcongr :
        (∑ f ∈ Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B),
          s₀ ^ (m - (nonSingletons f).card)) =
        ∑ _f ∈ Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B),
          s₀ ^ (m - B.card) := by
      refine Finset.sum_congr rfl fun f hf => by
        rw [(Finset.mem_filter.mp hf).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hBoundB :
      (∑ f : Fin m → Fin R, s₀ ^ (m - (nonSingletons f).card)) ≤
        (R : ℝ) ^ m * ∑ B : Finset (Fin m), γ ^ B.card * s₀ ^ (m - B.card) := by
    rw [hpartB, Finset.mul_sum]
    refine Finset.sum_le_sum fun B _ => ?_
    have hc := card_nonSingletons_real_le hR hmR B
    calc ((Finset.univ.filter (fun f : Fin m → Fin R => nonSingletons f = B)).card : ℝ) *
            s₀ ^ (m - B.card)
        ≤ ((R : ℝ) ^ m * γ ^ B.card) * s₀ ^ (m - B.card) :=
            mul_le_mul_of_nonneg_right hc (pow_nonneg hs₀ _)
      _ = (R : ℝ) ^ m * (γ ^ B.card * s₀ ^ (m - B.card)) := by ring
  have hBinom :
      (∑ B : Finset (Fin m), γ ^ B.card * s₀ ^ (m - B.card)) = (s₀ + γ) ^ m := by
    rw [add_comm s₀ γ, add_pow]
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Finset (Fin m))))
      (t := Finset.range (m + 1)) (g := Finset.card)
      (fun B _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ B)))]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hcongr :
        (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin m) => B.card = b),
          γ ^ B.card * s₀ ^ (m - B.card)) =
        ∑ _B ∈ (Finset.univ : Finset (Fin m)).powersetCard b,
          γ ^ b * s₀ ^ (m - b) := by
      have hset : Finset.univ.filter (fun B : Finset (Fin m) => B.card = b) =
          (Finset.univ : Finset (Fin m)).powersetCard b := by
        ext B; simp [Finset.mem_powersetCard]
      rw [hset]
      refine Finset.sum_congr rfl fun B hB => by
        rw [(Finset.mem_powersetCard.mp hB).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hBinom] at hBoundB
  calc ((R : ℝ) ^ m)⁻¹ * ∑ f : Fin m → Fin R, s₀ ^ (m - (nonSingletons f).card)
      ≤ ((R : ℝ) ^ m)⁻¹ * ((R : ℝ) ^ m * (s₀ + γ) ^ m) :=
          mul_le_mul_of_nonneg_left hBoundB (inv_nonneg.mpr (pow_nonneg (le_of_lt hRpos) m))
    _ = (s₀ + γ) ^ m := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero m (ne_of_gt hRpos)), one_mul]

end MatrixMoments

/-! ## 4. Truncated First-Hit Bias Inequality and Exponential Binomial Tail Bounds -/

/-- Elementary binomial inequality `p * (1 - p)^T ≤ 1 / (T + 1)` for `p ∈ [0, 1]` and `T : ℕ`. -/
theorem prob_mul_one_sub_pow_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    p * (1 - p) ^ T ≤ 1 / ((T : ℝ) + 1) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hT_pos]
  have hsum : (p + (1 - p)) ^ (T + 1) = (1 : ℝ) := by
    have hp_add : p + (1 - p) = 1 := by ring
    rw [hp_add, one_pow]
  conv_rhs => rw [← hsum, add_pow]
  have hmem : (1 : ℕ) ∈ Finset.range (T + 2) := Finset.mem_range.mpr (by omega)
  have hsingle := Finset.single_le_sum
    (f := fun k => p ^ k * (1 - p) ^ (T + 1 - k) * (Nat.choose (T + 1) k : ℝ))
    (fun k _ => mul_nonneg
      (mul_nonneg (pow_nonneg hp0 k) (pow_nonneg (by linarith) _))
      (Nat.cast_nonneg _))
    hmem
  have hterm1 : p ^ 1 * (1 - p) ^ (T + 1 - 1) * (Nat.choose (T + 1) 1 : ℝ) =
      p * (1 - p) ^ T * ((T : ℝ) + 1) := by
    simp [Nat.choose_one_right, Nat.cast_add]
  rw [hterm1] at hsingle
  exact hsingle

private lemma exp_le_one_add_add_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Real.exp γ ≤ 1 + γ + γ ^ 2 := by
  -- Use `Real.exp_bound` on `|γ| ≤ 1` with `n = 2` (`1 + γ + γ^2/2 + ... ≤ 1 + γ + γ^2`)!
  have habs : |γ| ≤ 1 := by rw [abs_of_nonneg hγ0]; exact hγ1
  have hb := Real.exp_bound habs (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, γ ^ m / (Nat.factorial m : ℝ)) = 1 + γ := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hle := (abs_sub_le_iff.mp hb).1
  rw [abs_of_nonneg hγ0] at hle
  norm_num at hle
  nlinarith

/-- Exponential upper-tail bound on a `Bin(m, μ)` sum (`0 ≤ μ ≤ 1`, `0 < Δ ≤ 1`):
`∑_{k : m(μ + Δ) ≤ k} C(m, k) μ^k (1 - μ)^{m - k} ≤ exp(- m * Δ^2 / 4)`. -/
theorem binomial_upper_tail_exp (m : ℕ) {μ Δ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (m : ℝ) * (μ + Δ) ≤ (k : ℝ)),
      (Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) ≤
      Real.exp (- ((m : ℝ) * Δ ^ 2 / 4)) := by
  let γ : ℝ := Δ / 2
  have hγ0 : 0 ≤ γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith
  let z : ℝ := Real.exp γ
  have hz_pos : 0 < z := Real.exp_pos γ
  have hmgf : ((1 - μ) + z * μ) ^ m ≤ Real.exp ((m : ℝ) * μ * (γ + γ ^ 2)) := by
    have h1 : (1 - μ) + z * μ = 1 + μ * (z - 1) := by ring
    have hz_bound : z - 1 ≤ γ + γ ^ 2 := by
      have he := exp_le_one_add_add_sq hγ0 hγ1
      dsimp [z]; linarith
    have hbase_nn : 0 ≤ (1 - μ) + z * μ := by
      have : 0 ≤ 1 - μ := by linarith
      positivity
    have hstep1 : (1 - μ) + z * μ ≤ Real.exp (μ * (γ + γ ^ 2)) := by
      rw [h1]
      calc 1 + μ * (z - 1)
          ≤ Real.exp (μ * (z - 1)) := by
              simpa [add_comm] using Real.add_one_le_exp (μ * (z - 1))
        _ ≤ Real.exp (μ * (γ + γ ^ 2)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_bound hμ0)
    calc ((1 - μ) + z * μ) ^ m
        ≤ (Real.exp (μ * (γ + γ ^ 2))) ^ m := pow_le_pow_left₀ hbase_nn hstep1 m
      _ = Real.exp ((m : ℝ) * (μ * (γ + γ ^ 2))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp ((m : ℝ) * μ * (γ + γ ^ 2)) := by ring_nf
  have hsum_mgf :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (m : ℝ) * (μ + Δ) ≤ (k : ℝ)),
        Real.exp ((m : ℝ) * (μ + Δ) * γ) *
          ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k))) ≤
        ((1 - μ) + z * μ) ^ m := by
    calc _ ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (m : ℝ) * (μ + Δ) ≤ (k : ℝ)),
              z ^ k * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkle : (m : ℝ) * (μ + Δ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
            have hterm_nn : 0 ≤ (Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ0 k))
                (pow_nonneg (by linarith) _)
            have hexp_le : Real.exp ((m : ℝ) * (μ + Δ) * γ) ≤ z ^ k := by
              dsimp [z]
              rw [← Real.exp_nat_mul]
              exact Real.exp_le_exp.mpr (by
                have hm1 := mul_le_mul_of_nonneg_right hkle hγ0
                linarith)
            exact mul_le_mul_of_nonneg_right hexp_le hterm_nn
      _ ≤ ∑ k ∈ Finset.range (m + 1),
            z ^ k * ((Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ =>
            mul_nonneg (pow_nonneg (le_of_lt hz_pos) k)
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hμ0 k))
                (pow_nonneg (by linarith) _))
      _ = ((1 - μ) + z * μ) ^ m := by
          rw [add_comm (1 - μ) (z * μ), add_pow]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow]
          ring
  rw [← Finset.mul_sum] at hsum_mgf
  have hcomb := le_trans hsum_mgf hmgf
  have hexp_pos : 0 < Real.exp ((m : ℝ) * (μ + Δ) * γ) := Real.exp_pos _
  have hdiv :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (m : ℝ) * (μ + Δ) ≤ (k : ℝ)),
        (Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) ≤
        Real.exp ((m : ℝ) * μ * (γ + γ ^ 2) - (m : ℝ) * (μ + Δ) * γ) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀' hexp_pos).mpr hcomb
  refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
  have hdiff : (m : ℝ) * μ * (γ + γ ^ 2) - (m : ℝ) * (μ + Δ) * γ =
      - ((m : ℝ) * (2 - μ) * (Δ ^ 2 / 4)) := by
    dsimp [γ]; ring
  rw [hdiff]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h2mu : (1 : ℝ) ≤ 2 - μ := by linarith
  have hmd : (0 : ℝ) ≤ (m : ℝ) * (Δ ^ 2 / 4) := by positivity
  have hmul : (m : ℝ) * (Δ ^ 2 / 4) * 1 ≤ (m : ℝ) * (Δ ^ 2 / 4) * (2 - μ) :=
    mul_le_mul_of_nonneg_left h2mu hmd
  linarith

/-- Exponential lower-tail bound on a `Bin(m, μ)` sum (`0 ≤ μ ≤ 1`, `0 < Δ ≤ 1`):
`∑_{k : k ≤ m(μ - Δ)} C(m, k) μ^k (1 - μ)^{m - k} ≤ exp(- m * Δ^2 / 4)`. -/
theorem binomial_lower_tail_exp (m : ℕ) {μ Δ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) :
    (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (m : ℝ) * (μ - Δ)),
      (Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) ≤
      Real.exp (- ((m : ℝ) * Δ ^ 2 / 4)) := by
  have hup := binomial_upper_tail_exp m (μ := 1 - μ) (Δ := Δ)
    (by linarith) (by linarith) hΔ0 hΔ1
  suffices hEq :
      (∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => (k : ℝ) ≤ (m : ℝ) * (μ - Δ)),
        (Nat.choose m k : ℝ) * μ ^ k * (1 - μ) ^ (m - k)) =
      ∑ j ∈ (Finset.range (m + 1)).filter (fun j : ℕ => (m : ℝ) * ((1 - μ) + Δ) ≤ (j : ℝ)),
        (Nat.choose m j : ℝ) * (1 - μ) ^ j * (1 - (1 - μ)) ^ (m - j) by
    rw [hEq]; exact hup
  refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkr, hkle⟩ := Finset.mem_filter.mp hk
    have hk_le_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.cast_sub hk_le_m]
    linarith
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1 : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₁).1)
    have h2 : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₂).1)
    omega
  · intro j hj
    obtain ⟨hjr, hjge⟩ := Finset.mem_filter.mp hj
    have hj_le_m : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjr)
    refine ⟨m - j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
    rw [Nat.cast_sub hj_le_m] at *
    linarith
  · intro k hk
    have hk_le_m : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
    rw [Nat.choose_symm hk_le_m, Nat.sub_sub_self hk_le_m]
    ring

end EmpiricalMoments

end TruthMines.Results.StrongErrorReductionQPCP
end
