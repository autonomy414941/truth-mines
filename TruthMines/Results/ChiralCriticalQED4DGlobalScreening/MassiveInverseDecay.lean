/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.WilsonDeterminantBounds
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.StaggeredDeterminant
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.CompactHaarBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Massive finite-torus column-Frobenius estimates

The ordinary periodic nearest-neighbour distance provides the literal
diagonal exponential weight. The estimates are for the inverse of
the actual Wilson and staggered Dirac matrices, uniformly in the
gauge configuration and the aspect ratios. The Clifford axial norm
uses orthogonal forward/backward spin projections.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Matrix Finset MeasureTheory Set
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker ComplexOrder
open TruthMines.Core.MeasureTheory.GaugeTheory

section Distance

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The length of a shortest cyclic coordinate displacement. -/
def periodicAxisDistance (u v : Site4D L) (μ : Fin 4) : ℕ :=
  min (u μ-v μ).val (L μ-(u μ-v μ).val)

/-- The sum of the four shortest cyclic coordinate displacements. -/
def periodicSiteL1Distance (u v : Site4D L) : ℕ :=
  ∑ μ : Fin 4, periodicAxisDistance u v μ

omit [∀ μ, NeZero (L μ)] in
@[simp] theorem periodicSiteL1Distance_self (v : Site4D L) :
    periodicSiteL1Distance v v = 0 := by simp [periodicSiteL1Distance,periodicAxisDistance]

private theorem cyclicDistance_step (N k : ℕ) (hk : k<N) :
    min ((k+1)%N) (N-((k+1)%N)) ≤ min k (N-k)+1 ∧
      min k (N-k) ≤ min ((k+1)%N) (N-((k+1)%N))+1 := by
  by_cases h : k+1<N
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have he : k+1=N := by omega
    rw [he,Nat.mod_self]
    omega

theorem periodicSiteL1Distance_shift (hL : ∀ μ, 4 ≤ L μ) (u v : Site4D L) (μ : Fin 4) :
    periodicSiteL1Distance (shiftSite u μ) v ≤ periodicSiteL1Distance u v+1 ∧
      periodicSiteL1Distance u v ≤ periodicSiteL1Distance (shiftSite u μ) v+1 := by
  classical
  let k := (u μ-v μ).val
  have hlt : 1<L μ := by have := hL μ; omega
  let _ : Fact (1<L μ) := ⟨hlt⟩
  have hk : k<L μ := ZMod.val_lt _
  have hval : ((shiftSite u μ) μ-v μ).val = (k+1)%L μ := by
    rw [show (shiftSite u μ) μ-v μ = (u μ-v μ)+1 by simp [shiftSite]; ring]
    simp [ZMod.val_add,ZMod.val_one,k]
  have hsame (ν : Fin 4) (hne : ν≠μ) :
      periodicAxisDistance (shiftSite u μ) v ν = periodicAxisDistance u v ν := by
    simp [periodicAxisDistance,shiftSite,hne]
  have hs : (∑ ν ∈ Finset.univ.erase μ, periodicAxisDistance (shiftSite u μ) v ν) =
      ∑ ν ∈ Finset.univ.erase μ, periodicAxisDistance u v ν :=
    Finset.sum_congr rfl fun ν hν => hsame ν (Finset.mem_erase.mp hν).1
  have hh := cyclicDistance_step (L μ) k hk
  unfold periodicSiteL1Distance
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ μ),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ μ), hs]
  unfold periodicAxisDistance at *
  rw [hval]
  change _ ∧ _
  omega

/-- Actual positive exponential weights at a fixed column site. -/
def periodicSiteWeight (b : ℝ) (v u : Site4D L) : ℝ :=
  b ^ periodicSiteL1Distance u v

omit [∀ μ, NeZero (L μ)] in
theorem periodicSiteWeight_pos {b : ℝ} (hb : 0<b) (v u : Site4D L) :
    0<periodicSiteWeight b v u := pow_pos hb _

omit [∀ μ, NeZero (L μ)] in
@[simp] theorem periodicSiteWeight_center (b : ℝ) (v : Site4D L) :
    periodicSiteWeight b v v = 1 := by simp [periodicSiteWeight]

theorem periodicSiteWeight_ratio (hL : ∀ μ, 4 ≤ L μ) {b : ℝ} (hb : 1≤b)
    (v u : Site4D L) (μ : Fin 4) :
    periodicSiteWeight b v u / periodicSiteWeight b v (shiftSite u μ) ≤ b ∧
      periodicSiteWeight b v (shiftSite u μ) / periodicSiteWeight b v u ≤ b := by
  have hp := periodicSiteWeight_pos (lt_of_lt_of_le zero_lt_one hb) v
  have hd := periodicSiteL1Distance_shift hL u v μ
  constructor
  · rw [div_le_iff₀ (hp _)]
    unfold periodicSiteWeight
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ hb hd.2
  · rw [div_le_iff₀ (hp _)]
    unfold periodicSiteWeight
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ hb hd.1

private theorem bernoulli_distance (b : ℝ) (hb : 1<b) (n : ℕ) :
    (n:ℝ)+1 ≤ (b/(b-1))*b^n := by
  have hpow := one_add_mul_sub_le_pow (show -1≤b by linarith) n
  have ho : 1≤b^n := one_le_pow₀ hb.le
  have hbn : 0<b-1 := sub_pos.mpr hb
  rw [div_mul_eq_mul_div, le_div_iff₀ hbn]
  nlinarith [mul_nonneg hbn.le (sub_nonneg.mpr ho)]


/-- Reversing a cyclic displacement preserves its shortest length. -/
theorem periodicAxisDistance_symm (u v : Site4D L) (μ : Fin 4) :
    periodicAxisDistance u v μ = periodicAxisDistance v u μ := by
  let z := u μ-v μ
  have h : v μ-u μ=-z := by dsimp [z]; ring
  unfold periodicAxisDistance
  change min z.val (L μ-z.val) = min (v μ-u μ).val (L μ-(v μ-u μ).val)
  rw [h]
  by_cases hz : z=0
  · simp [hz]
  · let _ : NeZero z := ⟨hz⟩
    rw [ZMod.val_neg_of_ne_zero]
    have hk := ZMod.val_lt z
    omega

theorem periodicSiteL1Distance_symm (u v : Site4D L) :
    periodicSiteL1Distance u v = periodicSiteL1Distance v u := by
  unfold periodicSiteL1Distance
  exact Finset.sum_congr rfl fun μ _ => periodicAxisDistance_symm u v μ

private theorem cyclicDistance_add (N a b : ℕ) (ha : a<N) (hb : b<N) :
    min ((a+b)%N) (N-((a+b)%N)) ≤ min a (N-a)+min b (N-b) := by
  by_cases h : a+b<N
  · rw [Nat.mod_eq_of_lt h]
    omega
  · have hle : N≤a+b := by omega
    have hsub : a+b-N<N := by omega
    rw [Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt hsub]
    omega

theorem periodicAxisDistance_triangle (u v z : Site4D L) (μ : Fin 4) :
    periodicAxisDistance u z μ ≤ periodicAxisDistance u v μ + periodicAxisDistance v z μ := by
  unfold periodicAxisDistance
  rw [show u μ-z μ = (u μ-v μ)+(v μ-z μ) by ring,ZMod.val_add]
  exact cyclicDistance_add _ _ _ (ZMod.val_lt _) (ZMod.val_lt _)

theorem periodicSiteL1Distance_triangle (u v z : Site4D L) :
    periodicSiteL1Distance u z ≤ periodicSiteL1Distance u v + periodicSiteL1Distance v z := by
  unfold periodicSiteL1Distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => periodicAxisDistance_triangle u v z μ

theorem periodicAxisDistance_le_half (u v : Site4D L) (μ : Fin 4) :
    periodicAxisDistance u v μ ≤ L μ/2 := by
  unfold periodicAxisDistance
  have hk := ZMod.val_lt (u μ-v μ)
  omega

theorem periodicSiteL1Distance_eq_zero_iff (u v : Site4D L) :
    periodicSiteL1Distance u v=0 ↔ u=v := by
  constructor
  · intro h
    funext μ
    have hμ := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ => Nat.zero_le (periodicAxisDistance u v ν))).mp h μ
      (Finset.mem_univ μ)
    unfold periodicAxisDistance at hμ
    have hv := ZMod.val_lt (u μ-v μ)
    have hz : (u μ-v μ).val=0 := by omega
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hz)
  · rintro rfl; exact periodicSiteL1Distance_self _

omit [∀ μ, NeZero (L μ)] in
theorem periodicSiteL1Distance_ge_half_of_axis (u v : Site4D L) (μ : Fin 4)
    (h : (u μ-v μ).val = L μ/2) :
    L μ/2≤periodicSiteL1Distance u v := by
  refine (show L μ/2≤periodicAxisDistance u v μ by
    unfold periodicAxisDistance; rw [h]; omega).trans ?_
  exact Finset.single_le_sum (f := periodicAxisDistance u v) (fun ν _ => Nat.zero_le _) (Finset.mem_univ μ)

theorem periodicSiteL1Distance_unshift (hL : ∀ μ,4≤L μ) (u v : Site4D L) (μ : Fin 4) :
    periodicSiteL1Distance (unshiftSite u μ) v ≤ periodicSiteL1Distance u v+1 ∧
      periodicSiteL1Distance u v ≤ periodicSiteL1Distance (unshiftSite u μ) v+1 := by
  have h := periodicSiteL1Distance_shift hL (unshiftSite u μ) v μ
  rw [shift_unshiftSite] at h
  exact h.symm

end Distance

section WeightedMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Conjugation by the actual real diagonal weight, acting on complex matrices. -/
def diagonalWeightConj (w : n → ℝ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.diagonal (fun i => (w i : ℂ)) * A * Matrix.diagonal (fun i => (((w i)⁻¹ : ℝ) : ℂ))

theorem diagonalWeightConj_apply (w : n → ℝ) (A : Matrix n n ℂ) (i j : n) :
    diagonalWeightConj w A i j = (w i : ℂ) * A i j * ((w j)⁻¹ : ℝ) := by
  simp [diagonalWeightConj,Matrix.diagonal_mul,Matrix.mul_diagonal]

theorem diagonalWeightConj_one (w : n → ℝ) (hw : ∀ i, 0<w i) :
    diagonalWeightConj w (1:Matrix n n ℂ) = 1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    rw [diagonalWeightConj_apply]
    simp [Complex.ofReal_inv,ne_of_gt (hw i)]
  · simp [diagonalWeightConj_apply,h]

theorem diagonalWeightConj_add (w : n → ℝ) (A B : Matrix n n ℂ) :
    diagonalWeightConj w (A+B) = diagonalWeightConj w A + diagonalWeightConj w B := by
  simp [diagonalWeightConj,Matrix.mul_add,Matrix.add_mul]

theorem diagonalWeightConj_sub (w : n → ℝ) (A B : Matrix n n ℂ) :
    diagonalWeightConj w (A-B) = diagonalWeightConj w A - diagonalWeightConj w B := by
  simp [diagonalWeightConj,Matrix.mul_sub,Matrix.sub_mul]

theorem diagonalWeightConj_smul (w : n → ℝ) (c : ℂ) (A : Matrix n n ℂ) :
    diagonalWeightConj w (c • A) = c • diagonalWeightConj w A := by
  simp [diagonalWeightConj]

theorem diagonalWeightConj_sum {ι : Type*} (s : Finset ι) (w : n → ℝ) (A : ι → Matrix n n ℂ) :
    diagonalWeightConj w (∑ i ∈ s, A i) = ∑ i ∈ s, diagonalWeightConj w (A i) := by
  simp [diagonalWeightConj,Matrix.mul_sum,Matrix.sum_mul]

theorem diagonalWeightConj_mul (w : n → ℝ) (hw : ∀ i, 0<w i) (A B : Matrix n n ℂ) :
    diagonalWeightConj w (A*B) = diagonalWeightConj w A * diagonalWeightConj w B := by
  let W : Matrix n n ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  let Wi : Matrix n n ℂ := Matrix.diagonal (fun i => (((w i)⁻¹ : ℝ) : ℂ))
  have hWi : Wi*W=1 := by
    rw [show Wi*W=Matrix.diagonal (fun i => ((w i)⁻¹ : ℝ)*(w i : ℂ)) by
      rw [Matrix.diagonal_mul_diagonal]]
    ext i j
    by_cases h : i=j
    · subst j; simp [Complex.ofReal_inv,ne_of_gt (hw i)]
    · simp [h]
  change W*(A*B)*Wi = (W*A*Wi)*(W*B*Wi)
  calc
    _ = W*A*(Wi*W)*B*Wi := by rw [hWi,Matrix.mul_one]; noncomm_ring
    _ = _ := by noncomm_ring

theorem diagonalWeightConj_inv (w : n → ℝ) (hw : ∀ i, 0<w i) (A : Matrix n n ℂ)
    (hA : IsUnit A) :
    (diagonalWeightConj w A)⁻¹ = diagonalWeightConj w A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← diagonalWeightConj_mul w hw, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    diagonalWeightConj_one w hw]

private theorem one_sub_inverse_norm (A : Matrix n n ℂ) (hA : ‖A‖<1) [Nonempty n] :
    IsUnit (1-A) ∧ ‖(1-A)⁻¹‖ ≤ (1-‖A‖)⁻¹ := by
  refine ⟨isUnit_one_sub_of_norm_lt_one hA,?_⟩
  have h := tsum_geometric_le_of_norm_lt_one A hA
  rw [geom_series_eq_inverse A hA,norm_one,sub_self,zero_add] at h
  rw [Matrix.nonsing_inv_eq_ringInverse]
  exact h

/-- Squared Euclidean norm of a genuine column is bounded by the
squared spectral operator norm. -/
theorem matrix_column_energy_le (A : Matrix n n ℂ) (j : n) :
    (∑ i : n, ‖A i j‖^2) ≤ ‖A‖^2 := by
  classical
  let x : EuclideanSpace ℂ n := PiLp.single 2 j 1
  have hx : ‖x‖=1 := by simp [x]
  have h := A.l2_opNorm_mulVec x
  rw [hx,mul_one] at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h
  rw [PiLp.norm_sq_eq_of_L2] at hs
  have hentry (i : n) : (A *ᵥ x) i = A i j := by
    simp [Matrix.mulVec,dotProduct,x,PiLp.single_apply,Finset.sum_ite_eq']
  simpa [hentry] using hs

theorem matrix_weighted_column_energy_le (w : n → ℝ) (hw : ∀ i, 0<w i)
    (A : Matrix n n ℂ) (j : n) (hj : w j=1) (B : ℝ) (hB : 0≤B)
    (hNorm : ‖diagonalWeightConj w A‖≤B) :
    (∑ i : n, (w i)^2 * ‖A i j‖^2) ≤ B^2 := by
  have hh := (matrix_column_energy_le (diagonalWeightConj w A) j).trans
    ((sq_le_sq₀ (norm_nonneg _) hB).2 hNorm)
  simp_rw [diagonalWeightConj_apply, hj, inv_one, Complex.ofReal_one,mul_one,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_of_lt (hw _)),mul_pow] at hh
  exact hh

end WeightedMatrix


section WeightedShift

variable {n : Type*} [Fintype n] [DecidableEq n]

private def weightedPermutation (σ : Equiv.Perm n) (a : n → ℂ) : Matrix n n ℂ :=
  Matrix.diagonal a * σ.permMatrix ℂ

private theorem weightedPermutation_apply (σ : Equiv.Perm n) (a : n → ℂ) (i j : n) :
    weightedPermutation σ a i j = if j=σ i then a i else 0 := by
  rw [weightedPermutation,Matrix.diagonal_mul]
  by_cases h : j=σ i
  · subst j; simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply]
  · simp [PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,h,Ne.symm h]

private theorem weightedPermutation_norm_le (σ : Equiv.Perm n) (a : n → ℂ) (b : ℝ)
    (hb : 0≤b) (ha : ∀ i, ‖a i‖≤b) :
    ‖weightedPermutation σ a‖≤b := by
  have hdiag : ‖Matrix.diagonal a‖≤b := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hb).mpr ha
  calc
    _ ≤ ‖Matrix.diagonal a‖*‖σ.permMatrix ℂ‖ := norm_mul_le _ _
    _ ≤ b*1 := mul_le_mul hdiag (Matrix.permMatrix_l2_opNorm_le σ) (norm_nonneg _) hb
    _ = b := mul_one _

private theorem diagonalWeightConj_weightedPermutation (w : n→ℝ)
    (σ : Equiv.Perm n) (a : n→ℂ) :
    diagonalWeightConj w (weightedPermutation σ a) =
      weightedPermutation σ (fun i => ((w i/w (σ i):ℝ):ℂ) * a i) := by
  apply Matrix.ext
  intro i j
  rw [diagonalWeightConj_apply,weightedPermutation_apply,weightedPermutation_apply]
  by_cases h : j=σ i
  · subst j
    push_cast
    simp [div_eq_mul_inv]
    ring
  · simp [h]

private theorem weightedPermutation_sub (σ : Equiv.Perm n) (a c : n→ℂ) :
    weightedPermutation σ a-weightedPermutation σ c = weightedPermutation σ (a-c) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply,weightedPermutation_apply,Pi.sub_apply]
  split <;> simp_all

private theorem weightedConj_norm_le (w : n→ℝ) (hw : ∀ i, 0<w i)
    (σ : Equiv.Perm n) (a : n→ℂ) (ha : ∀ i, ‖a i‖=1)
    (b : ℝ) (hb : 1≤b) (hr : ∀ i, w i/w (σ i)≤b) :
    ‖diagonalWeightConj w (weightedPermutation σ a)‖≤b := by
  rw [diagonalWeightConj_weightedPermutation]
  apply weightedPermutation_norm_le σ _ b (by linarith)
  intro i
  simp only [norm_mul,ha,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (hw i).le (hw (σ i)).le),mul_one]
  exact hr i

private theorem weightedConj_sub_norm_le (w : n→ℝ) (hw : ∀ i, 0<w i)
    (σ : Equiv.Perm n) (a : n→ℂ) (ha : ∀ i, ‖a i‖=1)
    (b : ℝ) (hb : 1≤b) (hr : ∀ i, w i/w (σ i)≤b)
    (hr' : ∀ i, w (σ i)/w i≤b) :
    ‖diagonalWeightConj w (weightedPermutation σ a)-weightedPermutation σ a‖≤b-1 := by
  rw [diagonalWeightConj_weightedPermutation,weightedPermutation_sub]
  apply weightedPermutation_norm_le σ _ (b-1) (by linarith)
  intro i
  change ‖((w i/w (σ i):ℝ):ℂ)*a i-a i‖≤b-1
  rw [show ((w i/w (σ i):ℝ):ℂ)*a i-a i =
    ((w i/w (σ i)-1:ℝ):ℂ)*a i by push_cast; ring]
  rw [norm_mul,ha,Complex.norm_real,Real.norm_eq_abs,mul_one]
  apply abs_le.mpr
  constructor
  · have hmul : 1≤b*(w i/w (σ i)) := by
      rw [← mul_div_assoc,le_div_iff₀ (hw (σ i)),one_mul]
      exact (div_le_iff₀ (hw i)).1 (hr' i)
    have hbpos : 0<b := by linarith
    by_contra hn
    have hh : b*(w i/w (σ i)) < b*(2-b) :=
      mul_lt_mul_of_pos_left (by linarith) hbpos
    nlinarith [sq_nonneg (b-1)]
  · linarith [hr i]

private theorem complex_unit_norm (z : ℂ) (hz : star z*z=1) : ‖z‖=1 := by
  have h := congrArg norm hz
  rw [norm_mul,norm_star,norm_one] at h
  nlinarith [norm_nonneg z]

end WeightedShift

section Axial

variable {S : Type*} [Fintype S] [DecidableEq S]

private theorem matrix_algebraMap_real_eq (r : ℝ) :
    algebraMap ℝ (Matrix S S ℂ) r = (r:ℂ) • 1 := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

private theorem gram_complement_posSemidef (F : Matrix S S ℂ) (b : ℝ) (hb : 0≤b) (hF : ‖F‖≤b) :
    (algebraMap ℝ (Matrix S S ℂ) (b^2)-Fᴴ*F).PosSemidef := by
  apply Matrix.le_iff.mp
  apply (CStarAlgebra.norm_le_iff_le_algebraMap (Fᴴ*F) (sq_nonneg b)
    (Matrix.posSemidef_conjTranspose_mul_self F).nonneg).mp
  rw [Matrix.l2_opNorm_conjTranspose_mul_self]
  nlinarith [norm_nonneg F]

omit [Fintype S] [DecidableEq S] in
private theorem sub_kronecker_local (A B : Matrix S S ℂ) (P : Matrix (Fin 4) (Fin 4) ℂ) :
    (A-B) ⊗ₖ P = A ⊗ₖ P-B ⊗ₖ P := by
  apply Matrix.ext
  intro i j
  simp [Matrix.sub_apply,sub_mul]

/-- Orthogonal Clifford projections bound a weighted axial hopping
by twice the maximum of the two site-shift norms. -/
private theorem clifford_weighted_axial_norm_le (F B : Matrix S S ℂ) (μ : Fin 4)
    (b : ℝ) (hb : 0≤b) (hF : ‖F‖≤b) (hB : ‖B‖≤b) :
    ‖F ⊗ₖ (1+euclideanGamma μ)+B ⊗ₖ (1-euclideanGamma μ)‖ ≤ 2*b := by
  let γ := euclideanGamma μ
  let P : Matrix (Fin 4) (Fin 4) ℂ := 1+γ
  let Q : Matrix (Fin 4) (Fin 4) ℂ := 1-γ
  let H := F ⊗ₖ P+B ⊗ₖ Q
  have hγ : γᴴ=γ := euclideanGamma_conjTranspose μ
  have hγ₂ : γ*γ=1 := euclideanGamma_square μ
  have hP : Pᴴ=P := by simp [P,hγ]
  have hQ : Qᴴ=Q := by simp [Q,hγ]
  have hPQ : P*Q=0 := by unfold P Q; calc _ = 1-γ*γ := by noncomm_ring
                                            _ = 0 := by rw [hγ₂,sub_self]
  have hQP : Q*P=0 := by unfold P Q; calc _ = 1-γ*γ := by noncomm_ring
                                            _ = 0 := by rw [hγ₂,sub_self]
  have hsum : P*P+Q*Q=4 := by
    unfold P Q
    calc
      _ = (1+1)+(γ*γ+γ*γ) := by noncomm_ring
      _ = 4 := by rw [hγ₂]; norm_num
  have hgram : Hᴴ*H=(Fᴴ*F)⊗ₖ(P*P)+(Bᴴ*B)⊗ₖ(Q*Q) := by
    unfold H
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_kronecker,hP,hQ]
    calc
      _ = (Fᴴ⊗ₖP)*(F⊗ₖP)+(Fᴴ⊗ₖP)*(B⊗ₖQ)+
          (Bᴴ⊗ₖQ)*(F⊗ₖP)+(Bᴴ⊗ₖQ)*(B⊗ₖQ) := by noncomm_ring
      _ = _ := by simp only [← Matrix.mul_kronecker_mul,hPQ,hQP,Matrix.kronecker_zero,add_zero]
  have hPpos : (P*P).PosSemidef := by
    simpa only [hP] using Matrix.posSemidef_conjTranspose_mul_self P
  have hQpos : (Q*Q).PosSemidef := by
    simpa only [hQ] using Matrix.posSemidef_conjTranspose_mul_self Q
  have hpos := ((gram_complement_posSemidef F b hb hF).kronecker hPpos).add
    ((gram_complement_posSemidef B b hb hB).kronecker hQpos)
  have hscalar :
      (algebraMap ℝ (Matrix S S ℂ) (b^2)) ⊗ₖ (P*P) +
      (algebraMap ℝ (Matrix S S ℂ) (b^2)) ⊗ₖ (Q*Q) =
      algebraMap ℝ (Matrix (S × Fin 4) (S × Fin 4) ℂ) (4*b^2) := by
    rw [← Matrix.kronecker_add,hsum,matrix_algebraMap_real_eq,matrix_algebraMap_real_eq,Matrix.smul_kronecker]
    rw [show (1 : Matrix S S ℂ) ⊗ₖ (4 : Matrix (Fin 4) (Fin 4) ℂ) = 4 by
      simpa using Matrix.natCast_kronecker_natCast (α := ℂ) (m := S) (n := Fin 4) 1 4]
    rw [show (4 : Matrix (S × Fin 4) (S × Fin 4) ℂ) = (4:ℂ) • 1 by
      rw [Algebra.smul_def,mul_one,map_ofNat]]
    rw [smul_smul]
    push_cast
    ring
  have hpos' : (algebraMap ℝ (Matrix (S × Fin 4) (S × Fin 4) ℂ) (4*b^2)-Hᴴ*H).PosSemidef := by
    rw [hgram,← hscalar]
    rw [sub_kronecker_local,sub_kronecker_local] at hpos
    convert hpos using 1; noncomm_ring
  have hn := (CStarAlgebra.norm_le_iff_le_algebraMap (Hᴴ*H)
    (show 0≤4*b^2 by positivity) (Matrix.posSemidef_conjTranspose_mul_self H).nonneg).2
    (Matrix.le_iff.mpr hpos')
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  change ‖H‖≤2*b
  nlinarith [norm_nonneg H]

end Axial

section ActualWeightedHops

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem forwardSite_weightedPermutation (U : Link4D L→ℂ) (μ : Fin 4) :
    weightedForwardSite U μ =
      weightedPermutation (noncompactShiftEquiv (L := L) μ) (fun x => U (x,μ)) := rfl

private theorem backwardSite_weightedPermutation (U : Link4D L→ℂ) (μ : Fin 4) :
    (weightedForwardSite U μ)ᴴ =
      weightedPermutation (noncompactShiftEquiv (L := L) μ).symm
        (fun x => star (U ((noncompactShiftEquiv μ).symm x,μ))) := by
  apply Matrix.ext
  intro x y
  rw [Matrix.conjTranspose_apply,weightedForwardSite_apply,weightedPermutation_apply]
  have he : x=shiftSite y μ ↔ y=(noncompactShiftEquiv μ).symm x := by
    change x=noncompactShiftEquiv μ y ↔ _
    rw [eq_comm]
    exact ((noncompactShiftEquiv μ).eq_symm_apply).symm
  by_cases h : x=shiftSite y μ
  · have hh := he.mp h
    rw [ite_eq_left h,ite_eq_left hh,hh]
  · have hh : y ≠ (noncompactShiftEquiv μ).symm x := fun h' => h (he.mpr h')
    rw [ite_eq_right h,ite_eq_right hh,star_zero]

private theorem actual_weighted_forward_norm (hL : ∀ μ, 4≤L μ) (U : Link4D L→ℂ)
    (hU : ∀ p,star (U p)*U p=1) (b : ℝ) (hb : 1≤b) (v : Site4D L) (μ : Fin 4) :
    ‖diagonalWeightConj (periodicSiteWeight b v) (weightedForwardSite U μ)‖≤b := by
  rw [forwardSite_weightedPermutation]
  exact weightedConj_norm_le _ (periodicSiteWeight_pos (lt_of_lt_of_le zero_lt_one hb) v)
    _ _ (fun i => complex_unit_norm _ (hU (i,μ))) b hb
    (fun i => (periodicSiteWeight_ratio hL hb v i μ).1)

private theorem actual_weighted_backward_norm (hL : ∀ μ, 4≤L μ) (U : Link4D L→ℂ)
    (hU : ∀ p,star (U p)*U p=1) (b : ℝ) (hb : 1≤b) (v : Site4D L) (μ : Fin 4) :
    ‖diagonalWeightConj (periodicSiteWeight b v) (weightedForwardSite U μ)ᴴ‖≤b := by
  rw [backwardSite_weightedPermutation]
  apply weightedConj_norm_le _ (periodicSiteWeight_pos (lt_of_lt_of_le zero_lt_one hb) v) _ _
    (by intro i; rw [norm_star]; exact complex_unit_norm _ (hU _)) b hb
  intro i
  have h := (periodicSiteWeight_ratio hL hb v ((noncompactShiftEquiv μ).symm i) μ).2
  change periodicSiteWeight b v (noncompactShiftEquiv μ ((noncompactShiftEquiv μ).symm i)) / _≤b at h
  simpa using h

private theorem actual_weighted_forward_sub_norm (hL : ∀ μ, 4≤L μ) (U : Link4D L→ℂ)
    (hU : ∀ p,star (U p)*U p=1) (b : ℝ) (hb : 1≤b) (v : Site4D L) (μ : Fin 4) :
    ‖diagonalWeightConj (periodicSiteWeight b v) (weightedForwardSite U μ)-weightedForwardSite U μ‖≤b-1 := by
  rw [forwardSite_weightedPermutation]
  exact weightedConj_sub_norm_le _ (periodicSiteWeight_pos (lt_of_lt_of_le zero_lt_one hb) v)
    _ _ (fun i => complex_unit_norm _ (hU (i,μ))) b hb
    (fun i => (periodicSiteWeight_ratio hL hb v i μ).1)
    (fun i => (periodicSiteWeight_ratio hL hb v i μ).2)

private theorem actual_weighted_backward_sub_norm (hL : ∀ μ, 4≤L μ) (U : Link4D L→ℂ)
    (hU : ∀ p,star (U p)*U p=1) (b : ℝ) (hb : 1≤b) (v : Site4D L) (μ : Fin 4) :
    ‖diagonalWeightConj (periodicSiteWeight b v) (weightedForwardSite U μ)ᴴ-(weightedForwardSite U μ)ᴴ‖≤b-1 := by
  rw [backwardSite_weightedPermutation]
  apply weightedConj_sub_norm_le _ (periodicSiteWeight_pos (lt_of_lt_of_le zero_lt_one hb) v) _ _
    (by intro i; rw [norm_star]; exact complex_unit_norm _ (hU _)) b hb
  · intro i
    have h := (periodicSiteWeight_ratio hL hb v ((noncompactShiftEquiv μ).symm i) μ).2
    change periodicSiteWeight b v (noncompactShiftEquiv μ ((noncompactShiftEquiv μ).symm i)) / _≤b at h
    simpa using h
  · intro i
    have h := (periodicSiteWeight_ratio hL hb v ((noncompactShiftEquiv μ).symm i) μ).1
    change _ / periodicSiteWeight b v (noncompactShiftEquiv μ ((noncompactShiftEquiv μ).symm i))≤b at h
    simpa using h

private theorem diagonalWeightConj_kronecker (w : Site4D L→ℝ) (A : Matrix (Site4D L) (Site4D L) ℂ)
    (B : Matrix (Fin 4) (Fin 4) ℂ) :
    diagonalWeightConj (fun p : Site4D L × Fin 4 => w p.1) (A⊗ₖB) =
      (diagonalWeightConj w A)⊗ₖB := by
  apply Matrix.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp [diagonalWeightConj_apply]
  ring

theorem weightedWilsonHopping_norm_le (hL : ∀ μ, 4≤L μ) (U : Link4D L→ℂ)
    (hU : ∀ p,star (U p)*U p=1) (b : ℝ) (hb : 1≤b) (v : Site4D L) :
    ‖diagonalWeightConj (fun p : Site4D L × Fin 4 => periodicSiteWeight b v p.1)
      (wilsonHopping U)‖≤8*b := by
  rw [wilsonHopping,diagonalWeightConj_sum]
  calc
    _ ≤ ∑ μ : Fin 4, ‖diagonalWeightConj (fun p : Site4D L × Fin 4 => periodicSiteWeight b v p.1)
        (wilsonAxialHopping U μ)‖ := norm_sum_le _ _
    _ ≤ ∑ _μ : Fin 4, 2*b := by
      apply Finset.sum_le_sum
      intro μ _
      rw [wilsonAxialHopping,diagonalWeightConj_add,diagonalWeightConj_kronecker,diagonalWeightConj_kronecker]
      exact clifford_weighted_axial_norm_le _ _ μ b (by linarith)
        (actual_weighted_forward_norm hL U hU b hb v μ)
        (actual_weighted_backward_norm hL U hU b hb v μ)
    _ = 8*b := by simp; ring

end ActualWeightedHops

section StaggeredPerturbation

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

private theorem diagonalWeightConj_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    (w : n→ℝ) (hw : ∀ i,0<w i) (a : n→ℂ) :
    diagonalWeightConj w (Matrix.diagonal a) = Matrix.diagonal a := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    rw [diagonalWeightConj_apply,Matrix.diagonal_apply_eq]
    push_cast
    have hn : (w i : ℂ) ≠ 0 := by exact_mod_cast (hw i).ne'
    field_simp [hn]
  · simp [diagonalWeightConj_apply,h]

private theorem staggeredEtaDiagonal_norm_le (μ : Fin 4) :
    ‖Matrix.diagonal (fun x : Site4D L => (staggeredEta x μ : ℂ))‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro x
  simp [staggeredEta]

private theorem staggeredHopping_eq_axial (θ : NoncompactGaugeConfig L) :
    staggeredHopping L 1 θ =
      (1/2 : ℂ) • ∑ μ : Fin 4,
        Matrix.diagonal (fun x => (staggeredEta x μ : ℂ)) *
          (weightedForwardSite (antiperiodicLinks 1 θ) μ -
            (weightedForwardSite (antiperiodicLinks 1 θ) μ)ᴴ) := by
  rw [staggeredHopping, staggeredDiracMatrix_eq_linkMatrix]
  apply Matrix.ext
  intro x y
  simp [staggeredLinkMatrix,Matrix.smul_apply,Matrix.sum_apply,Matrix.diagonal_mul,
    Matrix.sub_apply,Matrix.conjTranspose_apply,weightedForwardSite_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro μ _
  by_cases h : x=shiftSite y μ
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    simp

theorem weightedStaggeredHopping_sub_norm_le (hL : ∀ μ, 4≤L μ) (θ : NoncompactGaugeConfig L)
    (b : ℝ) (hb : 1≤b) (v : Site4D L) :
    ‖diagonalWeightConj (periodicSiteWeight b v) (staggeredHopping L 1 θ)-
      staggeredHopping L 1 θ‖ ≤ 4*(b-1) := by
  let U := antiperiodicLinks 1 θ
  have hU : ∀ p,star (U p)*U p=1 := compactHaar_antiperiodic_unit 1 θ
  let w := periodicSiteWeight b v
  have hw : ∀ x,0<w x := periodicSiteWeight_pos (by linarith) v
  let K := fun μ : Fin 4 => Matrix.diagonal (fun x => (staggeredEta x μ : ℂ)) *
    (weightedForwardSite U μ-(weightedForwardSite U μ)ᴴ)
  have hK : staggeredHopping L 1 θ = (1/2:ℂ) • ∑ μ, K μ := staggeredHopping_eq_axial θ
  rw [hK,diagonalWeightConj_smul,diagonalWeightConj_sum,← smul_sub,← Finset.sum_sub_distrib,norm_smul]
  have hcoef : ‖(1/2:ℂ)‖=1/2 := by norm_num [norm_div]
  rw [hcoef]
  have hμ (μ : Fin 4) : ‖diagonalWeightConj w (K μ)-K μ‖≤2*(b-1) := by
    unfold K
    rw [diagonalWeightConj_mul w hw,diagonalWeightConj_diagonal w hw,diagonalWeightConj_sub,← Matrix.mul_sub]
    rw [show diagonalWeightConj w (weightedForwardSite U μ) -
        diagonalWeightConj w (weightedForwardSite U μ)ᴴ -
        (weightedForwardSite U μ-(weightedForwardSite U μ)ᴴ) =
      (diagonalWeightConj w (weightedForwardSite U μ)-weightedForwardSite U μ) -
      (diagonalWeightConj w (weightedForwardSite U μ)ᴴ-(weightedForwardSite U μ)ᴴ) by noncomm_ring]
    calc
      _ ≤ ‖Matrix.diagonal (fun x => (staggeredEta x μ : ℂ))‖ *
          ‖(diagonalWeightConj w (weightedForwardSite U μ)-weightedForwardSite U μ) -
          (diagonalWeightConj w (weightedForwardSite U μ)ᴴ-(weightedForwardSite U μ)ᴴ)‖ := norm_mul_le _ _
      _ ≤ 1*(‖diagonalWeightConj w (weightedForwardSite U μ)-weightedForwardSite U μ‖ +
          ‖diagonalWeightConj w (weightedForwardSite U μ)ᴴ-(weightedForwardSite U μ)ᴴ‖) :=
        mul_le_mul (staggeredEtaDiagonal_norm_le μ) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ _ := by linarith [actual_weighted_forward_sub_norm hL U hU b hb v μ,
        actual_weighted_backward_sub_norm hL U hU b hb v μ]
  change (1/2:ℝ)*‖∑ μ, (diagonalWeightConj w (K μ)-K μ)‖≤_
  have hh := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum (fun μ _ => hμ μ))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  rw [← Finset.sum_sub_distrib] at hh
  linarith

theorem staggeredDirac_isUnit (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m)
    (θ : NoncompactGaugeConfig L) : IsUnit (staggeredDiracMatrix L m 1 θ) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hp := staggeredDet_pos hEven m 1 hm θ
  rw [h,Complex.zero_re] at hp
  exact lt_irrefl 0 hp

theorem staggeredDirac_inverse_norm_le (hEven : ∀ μ, 2∣L μ) (m : ℝ) (hm : 0<m)
    (θ : NoncompactGaugeConfig L) : ‖(staggeredDiracMatrix L m 1 θ)⁻¹‖≤m⁻¹ := by
  let D := staggeredDiracMatrix L m 1 θ
  let K := staggeredHopping L 1 θ
  let B := D⁻¹
  have hD : D=(m:ℂ) • 1+K := staggered_mass_add m 1 θ
  have hK : Kᴴ=-K := staggeredHopping_skew 1 θ
  have hu := staggeredDirac_isUnit hEven m hm θ
  have hDB : D*B=1 := Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu)
  have hgram : Dᴴ*D=((m:ℂ)^2) • 1+Kᴴ*K := by
    rw [hD,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      Complex.star_def,Complex.conj_ofReal,hK]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one]
    rw [pow_two]
    simp only [smul_add,smul_smul,smul_neg,neg_mul]
    abel
  let F := (m:ℂ) • B
  let G := K*B
  have hFG : Fᴴ*F+Gᴴ*G=1 := by
    have hh : Bᴴ*(Dᴴ*D)*B=1 := by
      calc
        _ = (D*B)ᴴ*(D*B) := by rw [Matrix.conjTranspose_mul]; noncomm_ring
        _ = 1 := by simp [hDB]
    rw [hgram] at hh
    unfold F G
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.conjTranspose_mul]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at *
    convert hh using 1; simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.smul_mul,pow_two]; noncomm_ring
  have hn : ‖Fᴴ*F‖≤1 := by
    apply (CStarAlgebra.norm_le_iff_le_algebraMap (Fᴴ*F) zero_le_one
      (Matrix.posSemidef_conjTranspose_mul_self F).nonneg).2
    rw [map_one,Matrix.le_iff,← hFG,add_sub_cancel_left]
    exact Matrix.posSemidef_conjTranspose_mul_self G
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at hn
  have hF : ‖F‖≤1 := by nlinarith [norm_nonneg F]
  unfold F at hF
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at hF
  change ‖B‖≤m⁻¹
  rw [← one_div]
  apply (le_div_iff₀ hm).2
  simpa only [mul_comm (‖B‖) m] using hF

theorem weightedStaggered_inverse_norm_le (hL : ∀ μ, 4≤L μ) (hEven : ∀ μ,2∣L μ)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m) (θ : NoncompactGaugeConfig L) (v : Site4D L) :
    ‖diagonalWeightConj (periodicSiteWeight (1+mmin/8) v) (staggeredDiracMatrix L m 1 θ)⁻¹‖ ≤ 2/mmin := by
  let b : ℝ := 1+mmin/8
  let w := periodicSiteWeight b v
  let D := staggeredDiracMatrix L m 1 θ
  let K := staggeredHopping L 1 θ
  let B := D⁻¹
  let E := diagonalWeightConj w K-K
  let T := -(B*E)
  have hb : 1≤b := by unfold b; linarith
  have hw : ∀ x,0<w x := periodicSiteWeight_pos (by linarith) v
  have hmpos := hmmin.trans_le hm
  have hD : IsUnit D := staggeredDirac_isUnit hEven m hmpos θ
  have hDB : D*B=1 := Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hD)
  have hB : ‖B‖≤mmin⁻¹ :=
    (staggeredDirac_inverse_norm_le hEven m hmpos θ).trans ((inv_le_inv₀ hmpos hmmin).2 hm)
  have hE : ‖E‖≤mmin/2 := by
    have h := weightedStaggeredHopping_sub_norm_le hL θ b hb v
    change ‖E‖≤4*(b-1) at h
    unfold b at h
    linarith
  have hT : ‖T‖≤1/2 := by
    unfold T
    rw [norm_neg]
    refine (norm_mul_le _ _).trans ((mul_le_mul hB hE (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
  have hTl : ‖T‖<1 := by linarith
  have hInv := (one_sub_inverse_norm T hTl).2
  have hInv' : ‖(1-T)⁻¹‖≤2 := hInv.trans (by
    rw [← one_div,div_le_iff₀ (sub_pos.mpr hTl)]
    nlinarith)
  have hDform : D=(m:ℂ) • 1+K := staggered_mass_add m 1 θ
  have hEq : diagonalWeightConj w D=D*(1-T) := by
    calc
      _ = (m:ℂ) • 1+diagonalWeightConj w K := by
        rw [hDform,diagonalWeightConj_add,diagonalWeightConj_smul,diagonalWeightConj_one w hw]
      _ = D+E := by rw [hDform]; unfold E; noncomm_ring
      _ = _ := by
        unfold T
        rw [Matrix.mul_sub,Matrix.mul_neg,Matrix.mul_one,← Matrix.mul_assoc,hDB,Matrix.one_mul]
        noncomm_ring
  change ‖diagonalWeightConj w D⁻¹‖≤2/mmin
  rw [← diagonalWeightConj_inv w hw D hD,hEq,Matrix.mul_inv_rev]
  exact (norm_mul_le _ _).trans ((mul_le_mul hInv' hB (norm_nonneg _) (by norm_num)).trans_eq (by ring))

end StaggeredPerturbation


section WilsonMassive

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The actual Wilson operator is a unit throughout the subcritical range. -/
theorem wilsonDirac_isUnit (κ : ℝ) (hκ : |κ|<1/8) (θ : NoncompactGaugeConfig L) :
    IsUnit (wilsonDiracMatrix L κ 1 θ) := by
  rw [wilsonDiracMatrix_eq_linkMatrix,wilsonLinkMatrix_eq_hopping]
  apply isUnit_one_sub_of_norm_lt_one
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  nlinarith [mul_le_mul_of_nonneg_left
    (wilsonHopping_norm_le (antiperiodicLinks 1 θ) (compactHaar_antiperiodic_unit 1 θ)) (abs_nonneg κ)]

theorem weightedWilson_inverse_norm_le (hL : ∀ μ,4≤L μ) (κ κmax : ℝ)
    (hκ : |κ|≤κmax) (hκmax : κmax<1/8) (θ : NoncompactGaugeConfig L) (v : Site4D L) :
    ‖diagonalWeightConj (fun p : Site4D L × Fin 4 =>
      periodicSiteWeight (2/(1+8*κmax)) v p.1) (wilsonDiracMatrix L κ 1 θ)⁻¹‖ ≤
      (1+8*κmax)/(1-8*κmax) := by
  let r : ℝ := 8*κmax
  let b := 2/(1+r)
  let w := fun p : Site4D L × Fin 4 => periodicSiteWeight b v p.1
  let U := antiperiodicLinks 1 θ
  let D := wilsonDiracMatrix L κ 1 θ
  let T := (κ:ℂ) • diagonalWeightConj w (wilsonHopping U)
  have hr0 : 0≤r := by unfold r; linarith [abs_nonneg κ]
  have hr1 : r<1 := by unfold r; linarith
  have hb : 1<b := by
    unfold b
    rw [lt_div_iff₀ (by linarith : 0<1+r)]
    linarith
  have hw : ∀ p,0<w p := fun p => periodicSiteWeight_pos (by linarith) v p.1
  have hU : ∀ p,star (U p)*U p=1 := compactHaar_antiperiodic_unit 1 θ
  have hD : IsUnit D := wilsonDirac_isUnit κ (hκ.trans_lt hκmax) θ
  have hT : ‖T‖≤r*b := by
    unfold T
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have h := weightedWilsonHopping_norm_le hL U hU b hb.le v
    change ‖diagonalWeightConj w (wilsonHopping U)‖≤8*b at h
    calc
      _ ≤ |κ| * (8*b) := mul_le_mul_of_nonneg_left h (abs_nonneg κ)
      _ ≤ κmax*(8*b) := mul_le_mul_of_nonneg_right hκ (by positivity)
      _ = r*b := by unfold r; ring
  have htb : r*b<1 := by
    unfold b
    rw [← mul_div_assoc,div_lt_iff₀ (by linarith : 0<1+r)]
    linarith
  have hEq : diagonalWeightConj w D=1-T := by
    rw [show D=wilsonLinkMatrix κ U from wilsonDiracMatrix_eq_linkMatrix κ 1 θ,
      wilsonLinkMatrix_eq_hopping,diagonalWeightConj_sub,diagonalWeightConj_one w hw,diagonalWeightConj_smul]
  change ‖diagonalWeightConj w D⁻¹‖≤(1+r)/(1-r)
  rw [← diagonalWeightConj_inv w hw D hD,hEq]
  have hh := (one_sub_inverse_norm T (hT.trans_lt htb)).2
  refine hh.trans ?_
  calc
    _ ≤ (1-r*b)⁻¹ := (inv_le_inv₀ (sub_pos.mpr (hT.trans_lt htb)) (sub_pos.mpr htb)).2 (by linarith)
    _ = (1+r)/(1-r) := by
      have hR : 1-r*b=(1-r)/(1+r) := by
        unfold b
        field_simp [show (1+r:ℝ)≠0 by linarith]
        ring
      rw [hR,inv_div]

/-- The actual weighted column Frobenius sum has exactly four spin
columns; no volume-dependent dimension factor is used. -/
theorem wilsonColumnExponential_le (hL : ∀ μ,4≤L μ) (κ κmax : ℝ)
    (hκ : |κ|≤κmax) (hκmax : κmax<1/8) (θ : NoncompactGaugeConfig L) (v : Site4D L) :
    (∑ u : Site4D L, (periodicSiteWeight (2/(1+8*κmax)) v u)^2 *
      ∑ i : Fin 4, ∑ j : Fin 4, ‖(wilsonDiracMatrix L κ 1 θ)⁻¹ (u,i) (v,j)‖^2)
      ≤ 4*((1+8*κmax)/(1-8*κmax))^2 := by
  classical
  let b : ℝ := 2/(1+8*κmax)
  let w := fun p : Site4D L × Fin 4 => periodicSiteWeight b v p.1
  let A := (wilsonDiracMatrix L κ 1 θ)⁻¹
  let C := (1+8*κmax)/(1-8*κmax)
  have hκ0 : 0≤κmax := (abs_nonneg κ).trans hκ
  have hb : 0<b := by unfold b; positivity
  have hden : 0<1-8*κmax := by linarith
  have hC : 0≤C := by unfold C; positivity
  have hw : ∀ p,0<w p := fun p => periodicSiteWeight_pos hb v p.1
  have hN := weightedWilson_inverse_norm_le hL κ κmax hκ hκmax θ v
  have hcol (j : Fin 4) : (∑ p : Site4D L × Fin 4, (w p)^2 * ‖A p (v,j)‖^2) ≤ C^2 :=
    matrix_weighted_column_energy_le w hw A (v,j) (periodicSiteWeight_center b v) C hC hN
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun j _ => hcol j)
  change (∑ u : Site4D L, periodicSiteWeight b v u ^ 2 *
    ∑ i : Fin 4, ∑ j : Fin 4, ‖A (u,i) (v,j)‖^2) ≤ 4*C^2
  rw [show (∑ u : Site4D L, periodicSiteWeight b v u ^ 2 *
      ∑ i : Fin 4, ∑ j : Fin 4, ‖A (u,i) (v,j)‖^2) =
      ∑ j : Fin 4, ∑ p : Site4D L × Fin 4, (w p)^2 * ‖A p (v,j)‖^2 by
    simp only [Fintype.sum_prod_type,w,Finset.mul_sum]
    calc
      _ = ∑ u : Site4D L, ∑ j : Fin 4, ∑ i : Fin 4,
           periodicSiteWeight b v u ^ 2 * ‖A (u,i) (v,j)‖^2 := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm]
  simpa using hsum

end WilsonMassive

section ColumnMoments

variable {S : Type*} [Fintype S]

private theorem weightedMoment_of_exp (b : ℝ) (hb : 1<b) (d : S→ℕ) (f : S→ℝ)
    (hf : ∀ i,0≤f i) (C : ℝ) (h : ∑ i : S, (b^d i)^2*f i ≤ C) :
    ∑ i : S, (1+(d i:ℝ))^2*f i ≤ (b/(b-1))^2*C := by
  calc
    _ ≤ ∑ i : S, ((b/(b-1))*b^d i)^2*f i := Finset.sum_le_sum fun i _ => by
      apply mul_le_mul_of_nonneg_right _ (hf i)
      apply (sq_le_sq₀ (by positivity) (by positivity)).2
      simpa [add_comm] using bernoulli_distance b hb (d i)
    _ = (b/(b-1))^2*∑ i : S, (b^d i)^2*f i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

end ColumnMoments

section MassiveStatements

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

theorem wilsonColumnWeightedMoment_le (hL : ∀ μ,4≤L μ) (_hEven : ∀ μ,2∣L μ)
    (κ κmax : ℝ) (hκ : |κ|≤κmax) (hκmax : κmax<1/8) (θ : NoncompactGaugeConfig L) (v : Site4D L) :
    (∑ u : Site4D L, (1+(periodicSiteL1Distance u v:ℝ))^2 *
      ∑ i : Fin 4, ∑ j : Fin 4, ‖(wilsonDiracMatrix L κ 1 θ)⁻¹ (u,i) (v,j)‖^2)
      ≤ 16*(1+8*κmax)^2/(1-8*κmax)^4 := by
  have hκ0 : 0≤κmax := (abs_nonneg κ).trans hκ
  let b : ℝ := 2/(1+8*κmax)
  have hb : 1<b := by unfold b; rw [lt_div_iff₀ (by positivity)]; linarith
  have h := wilsonColumnExponential_le hL κ κmax hκ hκmax θ v
  have hm := weightedMoment_of_exp b hb (fun u : Site4D L => periodicSiteL1Distance u v)
    (fun u => ∑ i : Fin 4, ∑ j : Fin 4, ‖(wilsonDiracMatrix L κ 1 θ)⁻¹ (u,i) (v,j)‖^2)
    (fun u => by positivity) (4*((1+8*κmax)/(1-8*κmax))^2) h
  have he : b/(b-1)=2/(1-8*κmax) := by
    unfold b
    field_simp
    ring
  rw [he] at hm
  refine hm.trans_eq ?_
  field_simp [show (1-8*κmax:ℝ)≠0 by linarith]
  ring

theorem staggeredColumnExponential_le (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m) (θ : NoncompactGaugeConfig L) (v : Site4D L) :
    (∑ u : Site4D L, (periodicSiteWeight (1+mmin/8) v u)^2 *
      ‖(staggeredDiracMatrix L m 1 θ)⁻¹ u v‖^2) ≤ 4/mmin^2 := by
  let w := periodicSiteWeight (1+mmin/8) v
  have hw : ∀ u,0<w u := periodicSiteWeight_pos (by positivity) v
  have hn := weightedStaggered_inverse_norm_le hL hEven m mmin hmmin hm θ v
  have h := matrix_weighted_column_energy_le w hw (staggeredDiracMatrix L m 1 θ)⁻¹ v
    (periodicSiteWeight_center _ _) (2/mmin) (by positivity) hn
  exact h.trans_eq (by ring)

theorem staggeredColumnWeightedMoment_le (hL : ∀ μ,4≤L μ) (hEven : ∀ μ,2∣L μ)
    (m mmin : ℝ) (hmmin : 0<mmin) (hm : mmin≤m) (θ : NoncompactGaugeConfig L) (v : Site4D L) :
    (∑ u : Site4D L, (1+(periodicSiteL1Distance u v:ℝ))^2 *
      ‖(staggeredDiracMatrix L m 1 θ)⁻¹ u v‖^2) ≤ 4*(mmin+8)^2/mmin^4 := by
  let b : ℝ := 1+mmin/8
  have hb : 1<b := by unfold b; linarith
  have h := staggeredColumnExponential_le hL hEven m mmin hmmin hm θ v
  have hh := weightedMoment_of_exp b hb (fun u : Site4D L => periodicSiteL1Distance u v)
    (fun u => ‖(staggeredDiracMatrix L m 1 θ)⁻¹ u v‖^2)
    (fun _ => sq_nonneg _) (4/mmin^2) h
  have he : b/(b-1)=(mmin+8)/mmin := by unfold b; field_simp [hmmin.ne']; ring
  rw [he] at hh
  refine hh.trans_eq ?_
  field_simp [hmmin.ne']

end MassiveStatements

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
