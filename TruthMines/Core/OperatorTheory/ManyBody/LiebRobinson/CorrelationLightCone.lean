module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate
public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
public import Mathlib.Tactic.NoncommRing
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Kernel
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Localization
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone.Balance

@[expose] public section

set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

noncomputable def covariance (ρ : DensityMatrix (SpinWord d)) (A B : SpinOp d) : ℂ :=
  Matrix.trace (ρ.mat * (A * B)) - Matrix.trace (ρ.mat * A) * Matrix.trace (ρ.mat * B)

theorem covariance_conjUnitary (ρ : DensityMatrix (SpinWord d)) (U : SpinOp d)
    (hU : U ∈ Matrix.unitaryGroup (SpinWord d) ℂ) (A B : SpinOp d) :
    covariance (ρ.conjUnitary U hU) A B =
      covariance ρ (star U * A * U) (star U * B * U) := by
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have htrace (M : SpinOp d) :
      Matrix.trace (U * ρ.mat * star U * M) =
        Matrix.trace (ρ.mat * (star U * M * U)) := by
    calc
      _ = Matrix.trace (U * (ρ.mat * (star U * M))) := by simp only [mul_assoc]
      _ = Matrix.trace ((ρ.mat * (star U * M)) * U) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  have hprod : (star U * A * U) * (star U * B * U) = star U * (A * B) * U := by
    calc
      _ = star U * A * (U * star U) * B * U := by noncomm_ring
      _ = _ := by rw [hUU, mul_one]; noncomm_ring
  change Matrix.trace (U * ρ.mat * star U * (A * B)) -
    Matrix.trace (U * ρ.mat * star U * A) * Matrix.trace (U * ρ.mat * star U * B) = _
  rw [htrace, htrace, htrace, covariance, hprod]

noncomputable def Clusters [MetricSpace ι] (ρ : DensityMatrix (SpinWord d))
    (χ q₀ : ℝ) : Prop :=
  0 < χ ∧ 0 ≤ q₀ ∧ ∀ (X Y : Finset ι) (R : ℝ), 0 ≤ R → Disjoint X Y →
    (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
    ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
      ‖covariance ρ A B‖ ≤ q₀ * ‖A‖ * ‖B‖ * Real.exp (-R / χ)


end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}

private theorem diagonal_entry_norm_le {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (i : n) : ‖M i i‖ ≤ ‖M‖ := by
  let e : EuclideanSpace ℂ n := EuclideanSpace.basisFun n ℂ i
  have he : e.ofLp = Pi.single i 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have hen : ‖e‖ = 1 := (EuclideanSpace.basisFun n ℂ).orthonormal.1 i
  have hv : ((((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) M)) e).ofLp i = M i i := by
    simp only [Matrix.ofLp_toEuclideanCLM, he, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hv]
  calc
    _ ≤ ‖(((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) M)) e‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) M)‖ * ‖e‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hen, mul_one, Matrix.cstar_norm_def]

theorem density_expectation_le {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityMatrix n) (A : Matrix n n ℂ) :
    ‖Matrix.trace (ρ.mat * A)‖ ≤ ‖A‖ := by
  let U := ρ.isHermitian.eigenvectorUnitary
  let p := ρ.isHermitian.eigenvalues
  let E : Matrix n n ℂ := Matrix.diagonal (fun i => (p i : ℂ))
  let B : Matrix n n ℂ := (↑(star U) : Matrix n n ℂ) * A * (↑U : Matrix n n ℂ)
  have hB : ‖B‖ = ‖A‖ := by
    dsimp only [B]
    rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hdiag : ρ.mat = (↑U : Matrix n n ℂ) * E * (↑(star U) : Matrix n n ℂ) :=
    ρ.isHermitian.spectral_theorem
  have ht : Matrix.trace (ρ.mat * A) = Matrix.trace (E * B) := by
    rw [hdiag]
    calc
      _ = Matrix.trace ((↑U : Matrix n n ℂ) * (E * ((↑(star U) : Matrix n n ℂ) * A))) := by
        simp only [mul_assoc]
      _ = Matrix.trace ((E * ((↑(star U) : Matrix n n ℂ) * A)) * (↑U : Matrix n n ℂ)) :=
        Matrix.trace_mul_comm _ _
      _ = _ := by simp only [B, mul_assoc]
  have htrace : Matrix.trace (E * B) = ∑ i, (p i : ℂ) * B i i := by
    simp [E, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [ht, htrace]
  calc
    _ ≤ ∑ i, ‖(p i : ℂ) * B i i‖ := norm_sum_le _ _
    _ ≤ ∑ i, p i * ‖A‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ρ.eigenvalues_nonneg i)]
      exact mul_le_mul_of_nonneg_left
        ((diagonal_entry_norm_le B i).trans_eq hB) (ρ.eigenvalues_nonneg i)
    _ = _ := by rw [← Finset.sum_mul, ρ.sum_eigenvalues_eq_one, one_mul]

theorem covariance_norm_le (ρ : DensityMatrix (SpinWord d)) (A B : SpinOp d) :
    ‖covariance ρ A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  unfold covariance
  refine (norm_sub_le _ _).trans ?_
  have h₁ := (density_expectation_le ρ (A * B)).trans (norm_mul_le A B)
  have h₂ : ‖Matrix.trace (ρ.mat * A) * Matrix.trace (ρ.mat * B)‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (density_expectation_le ρ A) (density_expectation_le ρ B)
      (norm_nonneg _) (norm_nonneg _)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem covariance_perturbation (ρ : DensityMatrix (SpinWord d)) (A A' B B' : SpinOp d) :
    ‖covariance ρ A B - covariance ρ A' B'‖ ≤
      2 * ‖A - A'‖ * ‖B‖ + 2 * ‖A'‖ * ‖B - B'‖ := by
  have h : covariance ρ A B - covariance ρ A' B' =
      covariance ρ (A - A') B + covariance ρ A' (B - B') := by
    simp only [covariance, sub_mul, mul_sub, Matrix.trace_sub]
    ring
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add (covariance_norm_le _ _ _) (covariance_norm_le _ _ _))

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MetricSpace ι]
  {d : ι → ℕ} {a b : ℝ}

/-- Sites at distance strictly less than the specified radius from the support. -/
noncomputable def radiusBuffer (X : Finset ι) (r : ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun z => ∃ x ∈ X, dist x z < r

omit [DecidableEq ι] in
private theorem mem_radiusBuffer {X : Finset ι} {r : ℝ} {z : ι} :
    z ∈ radiusBuffer X r ↔ ∃ x ∈ X, dist x z < r := by
  classical
  simp [radiusBuffer]

omit [DecidableEq ι] in
private theorem subset_radiusBuffer (X : Finset ι) {r : ℝ} (hr : 0 < r) :
    X ⊆ radiusBuffer X r := by
  intro x hx
  exact mem_radiusBuffer.2 ⟨x, hx, by simpa only [dist_self] using hr⟩

omit [DecidableEq ι] in
private theorem radiusBuffer_separated {X Y : Finset ι} {R r : ℝ}
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) :
    ∀ x ∈ radiusBuffer X r, ∀ y ∈ radiusBuffer Y r, R - 2 * r ≤ dist x y := by
  intro x hx y hy
  obtain ⟨x₀, hx₀, hx'⟩ := mem_radiusBuffer.1 hx
  obtain ⟨y₀, hy₀, hy'⟩ := mem_radiusBuffer.1 hy
  rw [dist_comm y₀ y] at hy'
  linarith [hsep x₀ hx₀ y₀ hy₀, dist_triangle x₀ x y₀, dist_triangle x y y₀]

omit [DecidableEq ι] in
private theorem radiusBuffer_disjoint {X Y : Finset ι} {R r : ℝ}
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) (hr : 2 * r < R) :
    Disjoint (radiusBuffer X r) (radiusBuffer Y r) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h := radiusBuffer_separated hsep x hx x hy
  rw [dist_self] at h
  linarith

private theorem boundary_weight_le (Φ : Interaction d a b) (K₀ : ι → ι → ℝ)
    {η M : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ M) (hK₀ : ∀ i j, 0 ≤ K₀ i j)
    (hRow : ∀ i, ∑ j, K₀ i j ≤ M) (X : Finset ι) (r : ℝ) :
    pairWeight (fun x y => Real.exp (-η * dist x y) * K₀ x y)
      (Φ.boundary X) (radiusBuffer X r)ᶜ ≤ Real.exp (-η * r) * ((X.card : ℝ) * M) := by
  let Y := (radiusBuffer X r)ᶜ
  have hrow (x : ι) (hx : x ∈ Φ.boundary X) :
      (∑ y ∈ Y, Real.exp (-η * dist x y) * K₀ x y) ≤ Real.exp (-η * r) * M := by
    have hx' := Φ.boundary_subset X hx
    calc
      _ ≤ ∑ y ∈ Y, Real.exp (-η * r) * K₀ x y := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hdist : r ≤ dist x y := le_of_not_gt fun h =>
          (Finset.mem_compl.mp hy) (mem_radiusBuffer.2 ⟨x, hx', h⟩)
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hdist (neg_nonpos.mpr hη))) (hK₀ x y)
      _ = Real.exp (-η * r) * ∑ y ∈ Y, K₀ x y := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y)
          (fun y _ _ => hK₀ x y)).trans (hRow x)) (Real.exp_pos _).le
  have hcard : ((Φ.boundary X).card : ℝ) ≤ (X.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Φ.boundary_subset X)
  calc
    _ ≤ ∑ _x ∈ Φ.boundary X, Real.exp (-η * r) * M := Finset.sum_le_sum hrow
    _ = ((Φ.boundary X).card : ℝ) * (Real.exp (-η * r) * M) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X.card : ℝ) * (Real.exp (-η * r) * M) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.exp_pos _).le hM)
    _ = _ := by ring

omit [MetricSpace ι] in
private theorem finiteRateIntegral_nonneg (Φ : Interaction d a b) (K : ι → ι → ℝ)
    (hK : ∀ x y, 0 < K x y) (s t : ℝ) :
    0 ≤ ∫ r in (min s t)..(max s t), Φ.finiteRate K r :=
  intervalIntegral.integral_nonneg (min_le_max (a := s) (b := t))
    (fun r _ => (Φ.finiteRate_spec K hK r).1)

private theorem localized_error (Φ : Interaction d a b) (K₀ : ι → ι → ℝ)
    (hd : ∀ i, 0 < d i) {η C M : ℝ} (hη : 0 < η) (hC : 0 < C) (hM : 0 ≤ M)
    (hK₀ : ∀ i j, 0 < K₀ i j) (hRow : ∀ i, ∑ j, K₀ i j ≤ M)
    (U : ℝ → ℝ → SpinOp d) (t s : ℝ) (X : Finset ι) (A : SpinOp d) (r : ℝ) (hr : 0 < r)
    (hLR :
      let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
      ∀ Y : Finset ι, Disjoint X Y → ∀ B : SpinOp d, SupportedOn Y B →
        ‖⁅heisenberg U t s A, B⁆‖ ≤
          2 * ‖A‖ * ‖B‖ / C * (growth C (Φ.finiteRate K) (min s t) (max s t) - 1) *
            min (pairWeight K (Φ.boundary X) Y) (pairWeight K X (Φ.boundary Y))) :
    let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
    let q := (2 * C / η) * (∫ v in (min s t)..(max s t), Φ.finiteRate K v)
    ‖heisenberg U t s A - retainedExpectation (radiusBuffer X r) (heisenberg U t s A)‖ ≤
      (2 * M / C) * (X.card : ℝ) * ‖A‖ * Real.exp (-η * (r - q)) := by
  let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
  let q := (2 * C / η) * (∫ v in (min s t)..(max s t), Φ.finiteRate K v)
  change _ ≤ (2 * M / C) * (X.card : ℝ) * ‖A‖ * Real.exp (-η * (r - q))
  apply retainedExpectation_error hd
  intro V hV hVunit
  let W : unitary (SpinOp d) := ⟨V, hVunit⟩
  let _ : Nonempty (SpinWord d) := ⟨fun i => ⟨0, hd i⟩⟩
  have hVnorm : ‖V‖ = 1 := CStarRing.norm_coe_unitary W
  let Y := (radiusBuffer X r)ᶜ
  have hdisj : Disjoint X Y := Finset.disjoint_left.2 fun _ hx hy =>
    (Finset.mem_compl.mp hy) (subset_radiusBuffer X hr hx)
  have hK (i j : ι) : 0 < K i j := mul_pos (Real.exp_pos _) (hK₀ i j)
  let E := growth C (Φ.finiteRate K) (min s t) (max s t)
  have hE : 1 ≤ E :=
    one_le_growth C hC.le (min_le_max (a := s) (b := t))
      (fun v _ => (Φ.finiteRate_spec K hK v).1)
  have hEq : E = Real.exp (η * q) := by
    change Real.exp (2 * C * _) = Real.exp (η * q)
    congr 1
    dsimp only [q]
    field_simp
  have hS : 0 ≤ 2 * ‖A‖ / C := by positivity
  let L := Real.exp (-η * r) * ((X.card : ℝ) * M)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hw : min (pairWeight K (Φ.boundary X) Y) (pairWeight K X (Φ.boundary Y)) ≤ L :=
    (min_le_left _ _).trans (boundary_weight_le Φ K₀ hη.le hM
      (fun i j => (hK₀ i j).le) hRow X r)
  have hb := hLR Y hdisj V hV
  rw [hVnorm, mul_one] at hb
  calc
    _ ≤ 2 * ‖A‖ / C * (E - 1) *
        min (pairWeight K (Φ.boundary X) Y) (pairWeight K X (Φ.boundary Y)) := hb
    _ ≤ 2 * ‖A‖ / C * (E - 1) * L :=
      mul_le_mul_of_nonneg_left hw (mul_nonneg hS (sub_nonneg.mpr hE))
    _ ≤ 2 * ‖A‖ / C * E * L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) hS) hL
    _ = _ := by
      rw [hEq, show -η * (r - q) = η * q + (-η * r) by ring, Real.exp_add]
      dsimp [L]
      ring


/-- The Bravyi–Hastings–Verstraete localization estimate (equation (2)):
the evolved observable differs from its normalized complementary partial trace
by at most an exponential in the distance beyond the interaction light cone. -/
theorem exists_propagator_localization
    (Φ : Interaction d a b) (K₀ : ι → ι → ℝ) (η C M : ℝ)
    (hab : a ≤ b) (hd : ∀ i, 0 < d i) (hη : 0 < η) (hC : 0 < C) (hM : 0 ≤ M)
    (hK₀ : ∀ x y, 0 < K₀ x y ∧ K₀ x y = K₀ y x)
    (hRow : ∀ x, ∑ y, K₀ x y ≤ M)
    (hConv :
      let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
      ∀ x y, ∑ z, K x z * K z y ≤ C * K x y) :
    let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
    ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
      ∀ t s, t ∈ Icc a b → s ∈ Icc a b →
        ∀ (X : Finset ι) (A : SpinOp d), SupportedOn X A → ∀ r, 0 < r →
          let q := (2 * C / η) * (∫ v in (min s t)..(max s t), Φ.finiteRate K v)
          ‖heisenberg U t s A - retainedExpectation (radiusBuffer X r) (heisenberg U t s A)‖ ≤
            (2 * M / C) * (X.card : ℝ) * ‖A‖ * Real.exp (-η * (r - q)) := by
  let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
  have hK (x y : ι) : 0 < K x y ∧ K x y = K y x := by
    refine ⟨mul_pos (Real.exp_pos _) (hK₀ x y).1, ?_⟩
    dsimp only [K]
    rw [dist_comm x y, (hK₀ x y).2]
  obtain ⟨U, hU, hLR⟩ := Φ.finite_volume_lieb_robinson hab hd K C hC hK hConv
  refine ⟨U, hU, ?_⟩
  intro t s ht hs X A hA r hr
  exact localized_error Φ K₀ hd hη hC hM (fun i j => (hK₀ i j).1) hRow U t s X A r hr
    (fun Z hZ B hB => hLR t s ht hs X Z hZ A B hA hB)

/-- Bravyi–Hastings–Verstraete propagation of connected correlations for a
finite-volume, time-dependent spin interaction with a summable decay kernel. -/
theorem finite_volume_correlation_light_cone
    (Φ : Interaction d a b) (K₀ : ι → ι → ℝ) (η C M : ℝ) :
      let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
    a ≤ b → (∀ i, 0 < d i) → 0 < η → 0 < C → 0 ≤ M →
    (∀ x y, 0 < K₀ x y ∧ K₀ x y = K₀ y x) →
    (∀ x, ∑ y, K₀ x y ≤ M) →
    (∀ x y, ∑ z, K x z * K z y ≤ C * K x y) →
    ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
      ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b →
        ∀ (ρ : DensityMatrix (SpinWord d)) (χ q₀ : ℝ), Clusters ρ χ q₀ →
        ∀ (X Y : Finset ι) (R : ℝ), 0 < R →
          (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
          ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
            let q := (2 * C / η) * (∫ r in (min s t)..(max s t), Φ.finiteRate K r)
            ‖covariance ρ (heisenberg U t s A) (heisenberg U t s B)‖ ≤
              max 2 (q₀ + (4 * M / C) * ((X.card : ℝ) + (Y.card : ℝ))) *
                ‖A‖ * ‖B‖ * Real.exp (-(R - 2 * q) / (χ + 2 / η)) := by
  dsimp only
  intro hab hd hη hC hM hK₀ hRow hConv
  let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
  have hK (x y : ι) : 0 < K x y := mul_pos (Real.exp_pos _) (hK₀ x y).1
  obtain ⟨U, hU, hLocal⟩ :=
    exists_propagator_localization Φ K₀ η C M hab hd hη hC hM hK₀ hRow hConv
  refine ⟨U, hU, ?_⟩
  intro t s ht hs ρ χ q₀ hCl X Y R hR hsep A B hA hB
  rcases hCl with ⟨hχ, hq₀, hInit⟩
  let q := (2 * C / η) * (∫ v in (min s t)..(max s t), Φ.finiteRate K v)
  let A₁ := heisenberg U t s A
  let B₁ := heisenberg U t s B
  let N := ‖A‖ * ‖B‖
  let P := (4 * M / C) * ((X.card : ℝ) + (Y.card : ℝ))
  change ‖covariance ρ A₁ B₁‖ ≤ max 2 (q₀ + P) * ‖A‖ * ‖B‖ *
    Real.exp (-(R - 2 * q) / (χ + 2 / η))
  have hq : 0 ≤ q := mul_nonneg (by positivity)
    (finiteRateIntegral_nonneg Φ K hK s t)
  have hN : 0 ≤ N := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hnA : ‖A₁‖ = ‖A‖ := norm_unitary_conjugate (hU.unitary t ht s hs) A
  have hnB : ‖B₁‖ = ‖B‖ := norm_unitary_conjugate (hU.unitary t ht s hs) B
  have hsmall : ‖covariance ρ A₁ B₁‖ ≤ 2 * N := by
    change ‖covariance ρ (star (U t s) * A * U t s) (star (U t s) * B * U t s)‖ ≤ _
    rw [← covariance_conjUnitary ρ _ (hU.unitary t ht s hs) A B]
    exact (covariance_norm_le _ A B).trans_eq (by dsimp only [N]; ring)
  have hsplit (r : ℝ) (hr : 0 < r) (hrR : 2 * r < R) :
      ‖covariance ρ A₁ B₁‖ ≤ N *
        (P * Real.exp (-η * (r - q)) + q₀ * Real.exp (-(R - 2 * r) / χ)) := by
    let X' := radiusBuffer X r
    let Y' := radiusBuffer Y r
    let A' := retainedExpectation X' A₁
    let B' := retainedExpectation Y' B₁
    let E := Real.exp (-η * (r - q))
    let εA := (2 * M / C) * (X.card : ℝ) * ‖A‖ * E
    let εB := (2 * M / C) * (Y.card : ℝ) * ‖B‖ * E
    have hεA : ‖A₁ - A'‖ ≤ εA := hLocal t s ht hs X A hA r hr
    have hεB : ‖B₁ - B'‖ ≤ εB := hLocal t s ht hs Y B hB r hr
    have hnA' : ‖A'‖ ≤ ‖A‖ := (retainedExpectation_norm_le hd X' A₁).trans_eq hnA
    have hnB' : ‖B'‖ ≤ ‖B‖ := (retainedExpectation_norm_le hd Y' B₁).trans_eq hnB
    have hc : ‖covariance ρ A' B'‖ ≤ q₀ * ‖A‖ * ‖B‖ * Real.exp (-(R - 2 * r) / χ) := by
      refine (hInit X' Y' (R - 2 * r) (sub_nonneg.mpr hrR.le)
        (radiusBuffer_disjoint hsep hrR) (radiusBuffer_separated hsep) A' B'
        (retainedExpectation_supported X' A₁) (retainedExpectation_supported Y' B₁)).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hnA' hq₀) hnB' (norm_nonneg _)
          (mul_nonneg hq₀ (norm_nonneg _))) (Real.exp_pos _).le
    have hd₁ : 2 * ‖A₁ - A'‖ * ‖B₁‖ ≤ 2 * εA * ‖B‖ := by
      rw [hnB]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεA (by norm_num))
        (norm_nonneg _)
    have hd₂ : 2 * ‖A'‖ * ‖B₁ - B'‖ ≤ 2 * ‖A‖ * εB := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hnA' (by norm_num)) hεB
        (norm_nonneg _) (by positivity)
    calc
      _ ≤ ‖covariance ρ A₁ B₁ - covariance ρ A' B'‖ + ‖covariance ρ A' B'‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (covariance ρ A₁ B₁ - covariance ρ A' B') (covariance ρ A' B')
      _ ≤ (2 * εA * ‖B‖ + 2 * ‖A‖ * εB) +
          q₀ * ‖A‖ * ‖B‖ * Real.exp (-(R - 2 * r) / χ) :=
        add_le_add ((covariance_perturbation ρ A₁ A' B₁ B').trans (add_le_add hd₁ hd₂)) hc
      _ = _ := by dsimp only [εA, εB, E, N, P]; ring
  refine (balance_light_cone hη hχ hR hq hN hsmall hsplit).trans_eq ?_
  rw [add_comm P q₀]
  dsimp only [N]
  ring

/-- Nearest-neighbor Bravyi–Hastings–Verstraete bound with constants
independent of the volume, for bounded degree and per-site interaction budget. -/
theorem volume_uniform_nearest_neighbor_correlation_light_cone [Nonempty ι]
    (Φ : Interaction d a b) (G : SimpleGraph ι) [DecidableRel G.Adj] (D J₀ : ℝ) :
      let v := 24 * J₀ * D * Real.exp 1
    a ≤ b → (∀ i, 0 < d i) → 1 ≤ D → 0 ≤ J₀ →
    (∀ i, ((Finset.univ.filter (G.Adj i)).card : ℝ) ≤ D) →
    (∀ i j, G.Adj i j → dist i j ≤ 1) →
    (∀ r ∈ Icc a b, ∀ i, Φ.pairStrength i i r ≤ J₀) →
    (∀ r ∈ Icc a b, ∀ (Z : Finset ι) (i j : ι), i ∈ Z → j ∈ Z → i ≠ j →
        ¬G.Adj i j → Φ.term Z r = 0) →
    ∃ U : ℝ → ℝ → SpinOp d, IsPropagator Φ U ∧
      ∀ (t s : ℝ), t ∈ Icc a b → s ∈ Icc a b →
        ∀ (ρ : DensityMatrix (SpinWord d)) (χ q₀ : ℝ), Clusters ρ χ q₀ →
        ∀ (X Y : Finset ι) (R : ℝ), 0 < R →
          (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
          ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
            ‖covariance ρ (heisenberg U t s A) (heisenberg U t s B)‖ ≤
              max 2 (q₀ + 2 * ((X.card : ℝ) + (Y.card : ℝ))) * ‖A‖ * ‖B‖ *
                Real.exp (-(R - 2 * v * |t - s|) / (χ + 2)) := by
  dsimp only
  intro hab hd hD hJ hDeg hDist hBudget hLocal
  obtain ⟨K₀, hK₀, hRow, hK, hConv, hRate⟩ :=
    nearest_neighbor_rate G Φ D 1 J₀ hD (by norm_num) hJ hDeg hDist hBudget hLocal
  obtain ⟨U, hU, hCorr⟩ := finite_volume_correlation_light_cone Φ K₀ 1 12 6
    hab hd (by norm_num) (by norm_num) (by norm_num) hK₀ hRow hConv
  refine ⟨U, hU, ?_⟩
  intro t s ht hs ρ χ q₀ hCl X Y R hR hsep A B hA hB
  let K := fun x y => Real.exp (-(1 : ℝ) * dist x y) * K₀ x y
  let I := ∫ r in (min s t)..(max s t), Φ.finiteRate K r
  let v := 24 * J₀ * D * Real.exp 1
  have hst : min s t ≤ max s t := min_le_max
  have hsub : Icc (min s t) (max s t) ⊆ Icc a b := by
    intro r hr
    exact ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans (max_le hs.2 ht.2)⟩
  have hCont : ContinuousOn (Φ.finiteRate K) (Icc (min s t) (max s t)) :=
    (Φ.finiteRate_continuousOn K hK).mono hsub
  have hInt : I ≤ (∫ _r in (min s t)..(max s t), J₀ * D * Real.exp 1) :=
    intervalIntegral.integral_mono_on hst (hCont.intervalIntegrable_of_Icc hst)
      intervalIntegrable_const (fun r hr => hRate r (hsub hr))
  have hlen : max s t - min s t = |t - s| := by
    rcases le_total s t with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [intervalIntegral.integral_const, smul_eq_mul, hlen] at hInt
  have hqv : 24 * I ≤ v * |t - s| :=
    (mul_le_mul_of_nonneg_left hInt (by norm_num : (0 : ℝ) ≤ 24)).trans_eq
      (by dsimp only [v]; ring)
  have hnum : -(R - 2 * (24 * I)) ≤ -(R - 2 * v * |t - s|) := by
    rw [mul_assoc 2 v |t - s|]
    linarith only [hqv]
  have hdenom : 0 ≤ χ + 2 := by linarith only [hCl.1]
  have hExp : Real.exp (-(R - 2 * (24 * I)) / (χ + 2)) ≤
      Real.exp (-(R - 2 * v * |t - s|) / (χ + 2)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hnum hdenom)
  let P := max 2 (q₀ + 2 * ((X.card : ℝ) + (Y.card : ℝ)))
  have hPN : 0 ≤ P * ‖A‖ * ‖B‖ := mul_nonneg (mul_nonneg
    ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _)) (norm_nonneg _)) (norm_nonneg _)
  have hfirst : ‖covariance ρ (heisenberg U t s A) (heisenberg U t s B)‖ ≤
      P * ‖A‖ * ‖B‖ * Real.exp (-(R - 2 * (24 * I)) / (χ + 2)) := by
    simpa only [P, I, K, div_one, show (2 * 12 : ℝ) = 24 by norm_num,
      show (4 * 6 / 12 : ℝ) = 2 by norm_num] using
        hCorr t s ht hs ρ χ q₀ hCl X Y R hR hsep A B hA hB
  exact hfirst.trans (mul_le_mul_of_nonneg_left hExp hPN)

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.CorrelationLightCone
