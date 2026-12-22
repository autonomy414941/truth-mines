module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.FiniteRate
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime.GaussianFilter
public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime.Spectral

/-!
# Finite-volume exponential clustering at positive imaginary time
-/

@[expose] public section

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime

open GaussianFilter Spectral

private theorem balanced_clustering_parameters {a C J γ R b : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hJ : 0 ≤ J) (hγ : 0 < γ) (hR : 0 < R)
    (hb : b * γ ≤ 2 * (a * γ / (4 * C * J + γ)) * R) :
    let μ := a * γ / (4 * C * J + γ)
    let T := 2 * μ * R / γ
    let α := γ / (2 * T)
    0 < μ ∧ 0 < T ∧ 0 < α ∧ 2 * α * b ≤ γ ∧
      α * T ^ 2 = μ * R ∧ γ ^ 2 / (4 * α) = μ * R ∧
      a * R = μ * R + (2 * C * J) * T ∧ α = γ ^ 2 / (4 * μ * R) := by
  let μ : ℝ := a * γ / (4 * C * J + γ)
  let T : ℝ := 2 * μ * R / γ
  let α : ℝ := γ / (2 * T)
  have hd : 0 < 4 * C * J + γ := by positivity
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hT : 0 < T := by dsimp [T]; positivity
  have hα : 0 < α := by dsimp [α]; positivity
  have hbT : b ≤ T := (le_div_iff₀ hγ).2 hb
  have hcut : 2 * α * b ≤ γ := calc
    _ ≤ 2 * α * T := mul_le_mul_of_nonneg_left hbT (by positivity)
    _ = _ := by dsimp [α]; field_simp
  have hξ : γ * T / 2 = μ * R := by
    dsimp [T]
    field_simp

  have hαT : α * T ^ 2 = γ * T / 2 := by dsimp [α]; field_simp
  have hγα : γ ^ 2 / (4 * α) = γ * T / 2 := by dsimp [α]; field_simp; ring_nf
  have hbalance : a * R = μ * R + (2 * C * J) * T := by
    dsimp [μ, T]
    field_simp
    ring_nf
  have hαdef : α = γ ^ 2 / (4 * μ * R) := by
    dsimp [α, T]
    field_simp
    ring_nf
  exact ⟨hμ, hT, hα, hcut, hαT.trans hξ, hγα.trans hξ, hbalance, hαdef⟩

private theorem clustering_tail_factor {α T μ R : ℝ} (hα : 0 < α) (hT : 0 < T)
    (hμ : 0 < μ) (hR : 0 < R) (hbal : α * T ^ 2 = μ * R) :
    Real.sqrt (Real.pi / α) / (Real.pi * T) = (Real.sqrt (Real.pi * (μ * R)))⁻¹ := by
  have hprod : (Real.pi / α) * (Real.pi * α) = Real.pi ^ 2 := by field_simp
  have hpre : Real.sqrt (Real.pi / α) * Real.sqrt (Real.pi * α) = Real.pi := by
    rw [← Real.sqrt_mul (by positivity), hprod, Real.sqrt_sq Real.pi_pos.le]
  have hpost : Real.sqrt (Real.pi * α) * T = Real.sqrt (Real.pi * (μ * R)) := by
    calc
      _ = Real.sqrt (Real.pi * α) * Real.sqrt (T ^ 2) := by rw [Real.sqrt_sq hT.le]
      _ = Real.sqrt ((Real.pi * α) * T ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = _ := by rw [mul_assoc, hbal]
  rw [inv_eq_one_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).2
  rw [← hpost, ← mul_assoc, hpre, one_mul]

private theorem exact_clustering_constants {a C α b γ T κ μ R D₀ N : ℝ}
    (hC : 0 < C) (hα : 0 < α) (hT : 0 < T) (hμ : 0 < μ) (hR : 0 < R)
    (hD₀ : 0 ≤ D₀) (hN : 0 ≤ N) (hαT : α * T ^ 2 = μ * R)
    (hγα : γ ^ 2 / (4 * α) = μ * R) (hbalance : a * R = μ * R + κ * T) :
    let P := Real.exp (-α * b ^ 2) / (2 * Real.pi)
    let D := 2 * N / C * (D₀ * Real.exp (-a * R))
    N * Real.exp (-γ ^ 2 / (4 * α) - α * b ^ 2) +
      P * (2 * D * (Real.exp (κ * T) - 1) +
        (2 * N / T) * (Real.sqrt (Real.pi / α) * Real.exp (-α * T ^ 2))) ≤
      N * (1 + 2 * D₀ / (Real.pi * C) + 1 / Real.sqrt (Real.pi * (μ * R))) *
        Real.exp (-(μ * R) - α * b ^ 2) := by
  let P : ℝ := Real.exp (-α * b ^ 2) / (2 * Real.pi)
  let D : ℝ := 2 * N / C * (D₀ * Real.exp (-a * R))
  let e : ℝ := Real.exp (-(μ * R) - α * b ^ 2)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have heNear : Real.exp (-α * b ^ 2) * Real.exp (-a * R) * Real.exp (κ * T) = e := by
    rw [← Real.exp_add, ← Real.exp_add]
    dsimp [e]
    congr 1
    nlinarith only [hbalance]
  have hnegT : -α * T ^ 2 = -(μ * R) := by rw [neg_mul, hαT]
  have heFar : Real.exp (-α * b ^ 2) * Real.exp (-α * T ^ 2) = e := by
    rw [← Real.exp_add, hnegT]
    dsimp [e]
    congr 1
    ring_nf
  have hnear : P * (2 * D * (Real.exp (κ * T) - 1)) ≤
      N * (2 * D₀ / (Real.pi * C)) * e := by
    calc
      _ ≤ P * (2 * D * Real.exp (κ * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (sub_le_self _ zero_le_one) (by positivity)) hP
      _ = N * (2 * D₀ / (Real.pi * C)) *
          (Real.exp (-α * b ^ 2) * Real.exp (-a * R) * Real.exp (κ * T)) := by
        dsimp [P, D]
        field_simp

      _ = _ := by rw [heNear]
  have hfar : P * ((2 * N / T) * (Real.sqrt (Real.pi / α) * Real.exp (-α * T ^ 2))) =
      N * ((Real.sqrt (Real.pi * (μ * R)))⁻¹) * e := by
    calc
      _ = N * (Real.sqrt (Real.pi / α) / (Real.pi * T)) *
          (Real.exp (-α * b ^ 2) * Real.exp (-α * T ^ 2)) := by
        dsimp [P]
        field_simp

      _ = _ := by rw [clustering_tail_factor hα hT hμ hR hαT, heFar]
  change N * Real.exp (-γ ^ 2 / (4 * α) - α * b ^ 2) + P * _ ≤ _ * e
  have hnegγ : -γ ^ 2 / (4 * α) = -(μ * R) := by rw [neg_div, hγα]
  rw [hnegγ, ← show e = Real.exp (-(μ * R) - α * b ^ 2) from rfl, mul_add, hfar]
  calc
    _ ≤ N * e + (N * (2 * D₀ / (Real.pi * C)) * e +
          N * (Real.sqrt (Real.pi * (μ * R)))⁻¹ * e) :=
      add_le_add le_rfl (add_le_add hnear le_rfl)
    _ = _ := by rw [one_div]; ring_nf

section PhysicalAssembly
open Matrix NormedSpace Set MeasureTheory
open scoped BigOperators InnerProductSpace Matrix ComplexConjugate Matrix.Norms.L2Operator

local notation "ℒ" => Matrix.toEuclideanCLM (𝕜 := ℂ)

variable {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}

private theorem ground_expectation_le (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1)
    (A : Matrix n n ℂ) : ‖⟪x, ℒ A x⟫_ℂ‖ ≤ ‖A‖ := by
  have hno := (ℒ A).le_opNorm x
  rw [Matrix.l2_opNorm_toEuclideanCLM, hx, mul_one] at hno
  have hin := norm_inner_le_norm (𝕜 := ℂ) x (ℒ A x)
  rw [hx, one_mul] at hin
  exact hin.trans hno

private theorem matrix_positive_imaginary_time_clustering (hH : H.IsHermitian)
    (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) (hx : ‖x‖ = 1) (hxH : ℒ H x = 0)
    (hB : (ℒ H).ker.starProjection (ℒ B x) = 0)
    (hB' : (ℒ H).ker.starProjection (ℒ (star B) x) = 0)
    {a C J γ R D₀ b : ℝ} (ha : 0 < a) (hC : 0 < C) (hJ : 0 ≤ J)
    (hγ : 0 < γ) (hR : 0 < R) (hD₀ : 0 ≤ D₀) (hb : 0 < b)
    (hbmax : b * γ ≤ 2 * (a * γ / (4 * C * J + γ)) * R)
    (hgap : ∀ w ∈ spectrum ℝ H, w = 0 ∨ γ ≤ w)
    (hLR : ∀ t : ℝ, let U := exp ((-Complex.I * (t : ℂ)) • H)
      ‖⁅star U * A * U, B⁆‖ ≤ 2 * (‖A‖ * ‖B‖) / C *
        (D₀ * Real.exp (-a * R)) * (Real.exp ((2 * C * J) * |t|) - 1)) :
    let μ := a * γ / (4 * C * J + γ)
    ‖⟪x, ℒ (A * exp (((-b : ℝ) : ℂ) • H) * B) x⟫_ℂ‖ ≤
      ‖A‖ * ‖B‖ * (1 + 2 * D₀ / (Real.pi * C) + 1 / Real.sqrt (Real.pi * (μ * R))) *
        Real.exp (-(μ * R) - (γ ^ 2 * b ^ 2) / (4 * μ * R)) := by
  let μ : ℝ := a * γ / (4 * C * J + γ)
  let T : ℝ := 2 * μ * R / γ
  let α : ℝ := γ / (2 * T)
  let N : ℝ := ‖A‖ * ‖B‖
  let κ : ℝ := 2 * C * J
  let D : ℝ := 2 * N / C * (D₀ * Real.exp (-a * R))
  let ω : n → ℝ := hH.eigenvalues
  let p : n → ℂ := spectralCoefficient hH A B x
  let q : n → ℂ := spectralCoefficient hH B A x
  let c : ℝ → ℂ := fun t =>
    let U := exp ((-Complex.I * (t : ℂ)) • H)
    ⟪x, ℒ (⁅star U * A * U, B⁆) x⟫_ℂ
  let corr : ℂ := ⟪x, ℒ (A * exp (((-b : ℝ) : ℂ) • H) * B) x⟫_ℂ
  obtain ⟨hμ, hT, hα, hcut, hαT, hγα, hbalance, hαdef⟩ :=
    balanced_clustering_parameters ha hC hJ hγ hR hbmax
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hcEq : c = fun t : ℝ =>
      (∑ j : n, p j * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))) -
        (∑ j : n, q j * Complex.exp (-Complex.I * ((-ω j : ℝ) : ℂ) * (t : ℂ))) :=
    funext (physical_real_frequency_expansion hH A B x hxH)
  have hc : Continuous c := by
    rw [hcEq]
    exact (continuous_finsetSum _ fun j _ => continuous_const.mul (by fun_prop)).sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul (by fun_prop))
  have hpM : ∑ j : n, ‖p j‖ ≤ N := physical_coefficient_mass hH A B x hx
  have hqM : ∑ j : n, ‖q j‖ ≤ N := by
    simpa only [N, mul_comm] using physical_coefficient_mass hH B A x hx
  have hglobal (t : ℝ) : ‖c t‖ ≤ 2 * N := by
    rw [hcEq]
    refine (norm_sub_le _ _).trans ?_
    have hpT : ‖∑ j : n, p j * Complex.exp (-Complex.I * (ω j : ℂ) * (t : ℂ))‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_mul, plane_wave_norm, mul_one] using hpM
    have hqT : ‖∑ j : n, q j * Complex.exp (-Complex.I * ((-ω j : ℝ) : ℂ) * (t : ℂ))‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      simpa only [norm_mul, plane_wave_norm, mul_one] using hqM
    simpa only [two_mul] using add_le_add hpT hqT
  have hlocal (t : ℝ) (_ : |t| ≤ T) : ‖c t‖ ≤ D * (Real.exp (κ * |t|) - 1) :=
    (ground_expectation_le x hx _).trans (hLR t)
  have h0 (j : n) : ω j = 0 → p j = 0 ∧ q j = 0 :=
    physical_ground_coefficients_vanish hH A B x hB hB' j
  have hω (j : n) : ω j = 0 ∨ γ ≤ ω j := hgap _ (hH.eigenvalues_mem_spectrum_real j)
  have he : ‖corr - gaussianExpectation α b c‖ ≤ N * Real.exp (-γ ^ 2 / (4 * α) - α * b ^ 2) := by
    unfold corr
    rw [physical_imaginary_frequency_expansion hH, hcEq]
    exact finite_filter_error hα hb hγ hcut ω p q hω h0 hpM hqM
  have hf := gaussian_filter_near_far hα hb hT hκ hD hN hc hglobal hlocal
  have hbound : ‖corr‖ ≤ _ := calc
    _ = ‖(corr - gaussianExpectation α b c) + gaussianExpectation α b c‖ := by rw [sub_add_cancel]
    _ ≤ ‖corr - gaussianExpectation α b c‖ + ‖gaussianExpectation α b c‖ := norm_add_le _ _
    _ ≤ _ := add_le_add he hf
  have habs := exact_clustering_constants (b := b) (κ := κ) (α := α) (T := T) (μ := μ)
    hC hα hT hμ hR hD₀ hN hαT hγα hbalance
  change ‖corr‖ ≤ N * (1 + 2 * D₀ / (Real.pi * C) + 1 / Real.sqrt (Real.pi * (μ * R))) * _
  have hpw : α * b ^ 2 = (γ ^ 2 * b ^ 2) / (4 * μ * R) := by rw [show α = γ ^ 2 / (4 * μ * R) from hαdef]; ring_nf
  rw [← hpw]
  exact hbound.trans habs



end PhysicalAssembly

section SnapshotAssembly
open TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
open Filter Function Matrix NormedSpace MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator ComplexConjugate Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a₀ b₀ : ℝ}

/-- Freeze the interaction and subtract a scalar energy using only its empty-support term. -/
noncomputable def shiftedSnapshot (Φ : Interaction d a₀ b₀)
    (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E c e : ℝ) : Interaction d c e where
  term Z _ := Φ.term Z θ + if Z = ∅ then (-(E : ℂ)) • (1 : SpinOp d) else 0
  continuousOn_term _ := continuousOn_const
  isHermitian_term Z _ _ := by
    apply (Φ.isHermitian_term Z θ hθ).add
    split
    · apply (Matrix.isHermitian_one : (1 : SpinOp d).IsHermitian).smul
      change star (-(E : ℂ)) = -(E : ℂ)
      simp
    · exact Matrix.isHermitian_zero
  supported_term Z _ _ := by
    apply supportedOn_add (Φ.supported_term Z θ hθ)
    split
    · rename_i hz
      subst Z
      exact supportedOn_smul ⟨1, (spinLift_one (d := d) (∅ : Finset ι)).symm⟩ (-(E : ℂ))
    · exact supportedOn_zero _

private theorem shiftedSnapshot_hamiltonian (Φ : Interaction d a₀ b₀)
    (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E c e t : ℝ) :
    (shiftedSnapshot Φ θ hθ E c e).hamiltonian t =
      Φ.hamiltonian θ - (E : ℂ) • (1 : SpinOp d) := by
  classical
  simp [shiftedSnapshot, Interaction.hamiltonian, Finset.sum_add_distrib, sub_eq_add_neg]

private theorem shiftedSnapshot_pairStrength (Φ : Interaction d a₀ b₀)
    (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E c e t : ℝ) (x y : ι) :
    (shiftedSnapshot Φ θ hθ E c e).pairStrength x y t = Φ.pairStrength x y θ := by
  unfold Interaction.pairStrength
  apply Finset.sum_congr rfl
  intro Z _
  by_cases hz : x ∈ Z ∧ y ∈ Z
  · have hn : Z ≠ ∅ := Finset.ne_empty_of_mem hz.1
    simp [hz, shiftedSnapshot, hn]
  · simp [hz]

private theorem shiftedSnapshot_boundary (Φ : Interaction d a₀ b₀)
    (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E c e : ℝ) (hce : c ≤ e) (X : Finset ι) :
    (shiftedSnapshot Φ θ hθ E c e).boundary X =
      (shiftedSnapshot Φ θ hθ 0 0 0).boundary X := by
  classical
  ext x
  simp only [Interaction.boundary, Finset.mem_filter]
  constructor
  · rintro ⟨hX, Z, hZ, hZX, hZXc, r, _hr, hTerm⟩
    have hn : Z ≠ ∅ := Finset.ne_empty_of_mem hZ
    exact ⟨hX, Z, hZ, hZX, hZXc, 0, by simp, by simpa [shiftedSnapshot, hn] using hTerm⟩
  · rintro ⟨hX, Z, hZ, hZX, hZXc, r, _hr, hTerm⟩
    have hn : Z ≠ ∅ := Finset.ne_empty_of_mem hZ
    exact ⟨hX, Z, hZ, hZX, hZXc, c, ⟨le_rfl, hce⟩, by simpa [shiftedSnapshot, hn] using hTerm⟩

private theorem static_propagator_adjoint_eq_exp (H : SpinOp d) {c e : ℝ}
    (hce : c < e) {U : ℝ → ℝ → SpinOp d}
    (hU : IsMatrixPropagator (fun _ => H) c e U)
    {s t : ℝ} (hs : s ∈ Icc c e) (ht : t ∈ Icc c e) :
    star (U t s) = NormedSpace.exp ((t - s) • (Complex.I • H)) := by
  let D : SpinOp d := Complex.I • H
  let W : ℝ → SpinOp d := fun r => NormedSpace.exp ((r - s) • D)
  let Q : ℝ → SpinOp d := fun r => W r * U r s
  have hW (r : ℝ) : HasDerivAt W (W r * D) r := by
    have hv : HasDerivAt (fun q : ℝ => q - s) 1 r := (hasDerivAt_id r).sub_const s
    have hw := (hasDerivAt_exp_smul_const (𝕂 := ℝ) D (r - s)).scomp r hv
    rw [one_smul] at hw
    exact hw
  have hQ (r : ℝ) (hr : r ∈ Icc c e) : HasDerivWithinAt Q 0 (Icc c e) r := by
    have hmul := ((hW r).hasDerivWithinAt (s := Icc c e)).mul
      (hU.hasDerivWithinAt s hs r hr)
    have hcancel : (W r * D) * U r s +
        W r * ((-Complex.I) • (H * U r s)) = 0 := by
      simp [D, mul_assoc, neg_smul]
    rw [hcancel] at hmul
    exact hmul
  have hQ' (r : ℝ) (hr : r ∈ Icc c e) : fderivWithin ℝ Q (Icc c e) r = 0 := by
    have hd : HasFDerivWithinAt Q (0 : ℝ →L[ℝ] SpinOp d) (Icc c e) r := by
      simpa using (hQ r hr).hasFDerivWithinAt
    exact hd.fderivWithin (uniqueDiffOn_Icc hce r hr)
  have heq : Q t = 1 := by
    calc
      Q t = Q s := (convex_Icc c e).is_const_of_fderivWithin_eq_zero
        (fun r hr => (hQ r hr).differentiableWithinAt) hQ' ht hs
      _ = 1 := by simp [Q, W, hU.identity s hs]
  have hunit : U t s * star (U t s) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (hU.unitary t ht s hs)
  change star (U t s) = W t
  calc
    _ = Q t * star (U t s) := by rw [heq, one_mul]
    _ = W t := by simp [Q, mul_assoc, hunit]


private noncomputable def staticHeisenberg (H : SpinOp d) (t : ℝ) (A : SpinOp d) : SpinOp d :=
  let W := NormedSpace.exp (t • (Complex.I • H))
  W * A * star W

private theorem shiftedSnapshot_global_real_time
    (Φ : Interaction d a₀ b₀) (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E₀ : ℝ)
    (hd : ∀ i, 0 < d i)
    (K : ι → ι → ℝ) (C : ℝ) (hC : 0 < C)
    (hK : ∀ x y, 0 < K x y ∧ K x y = K y x)
    (hConv : ∀ x y, ∑ z, K x z * K z y ≤ C * K x y)
    {X Y : Finset ι} (hXY : Disjoint X Y) {A B : SpinOp d}
    (hA : SupportedOn X A) (hB : SupportedOn Y B) (t : ℝ) :
    let H := Φ.hamiltonian θ - (E₀ : ℂ) • (1 : SpinOp d)
    let J := Φ.finiteRate K θ
    let I := shiftedSnapshot Φ θ hθ 0 0 0
    ‖⁅staticHeisenberg H t A, B⁆‖ ≤
        2 * ‖A‖ * ‖B‖ / C * (Real.exp (2 * C * J * |t|) - 1) *
          min (pairWeight K (I.boundary X) Y) (pairWeight K X (I.boundary Y)) := by
  let T : ℝ := |t| + 1
  have hT : 0 < T := by positivity
  have hce : -T < T := by linarith
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have ht : t ∈ Icc (-T) T := ⟨by dsimp [T]; linarith [neg_abs_le t],
    by dsimp [T]; linarith [le_abs_self t]⟩
  let Ψ := shiftedSnapshot Φ θ hθ E₀ (-T) T
  let H : SpinOp d := Φ.hamiltonian θ - (E₀ : ℂ) • (1 : SpinOp d)
  let J := Φ.finiteRate K θ
  let I := shiftedSnapshot Φ θ hθ 0 0 0
  have hJ := Φ.finiteRate_spec K (fun x y => (hK x y).1) θ
  have hRate (r : ℝ) (_hr : r ∈ Icc (-T) T) : 0 ≤ J ∧
      ∀ x y, Ψ.pairStrength x y r ≤ J * K x y := by
    refine ⟨hJ.1, fun x y => ?_⟩
    simpa only [Ψ, shiftedSnapshot_pairStrength] using hJ.2 x y
  obtain ⟨U, hU, hEst⟩ := timeDependent_commutator_bound Ψ K C (fun _ => J)
    hce.le hd hC (fun x y => ⟨(hK x y).1.le, (hK x y).2⟩) hConv continuousOn_const hRate
  have hHam : Ψ.hamiltonian = fun _ => H :=
    funext fun r => shiftedSnapshot_hamiltonian Φ θ hθ E₀ (-T) T r
  have hU' : IsMatrixPropagator (fun _ => H) (-T) T U := by
    change IsMatrixPropagator Ψ.hamiltonian (-T) T U at hU
    rw [← hHam]
    exact hU
  have hW : star (U t 0) = NormedSpace.exp (t • (Complex.I • H)) := by
    simpa only [sub_zero] using static_propagator_adjoint_eq_exp H hce hU' h0 ht
  have hDyn : heisenberg U t 0 A = staticHeisenberg H t A := by
    unfold heisenberg staticHeisenberg
    rw [← hW]
    simp only [star_star]
  have he := hEst t 0 ht h0 X Y hXY A B hA hB
  change ‖⁅heisenberg U t 0 A, B⁆‖ ≤
    2 * ‖A‖ * ‖B‖ / C *
      (Real.exp (2 * C * (∫ r in (min 0 t)..(max 0 t), J)) - 1) *
        min (pairWeight K (Ψ.boundary X) Y) (pairWeight K X (Ψ.boundary Y)) at he
  have hlength : max 0 t - min 0 t = |t| := by
    by_cases ht' : 0 ≤ t
    · simp [max_eq_right ht', min_eq_left ht', abs_of_nonneg ht']
    · have hh : t ≤ 0 := le_of_not_ge ht'
      simp [max_eq_left hh, min_eq_right hh, abs_of_nonpos hh]
  have hInt : (∫ _r in (min 0 t)..(max 0 t), J) = J * |t| := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hlength, mul_comm]
  have hbX : Ψ.boundary X = I.boundary X :=
    shiftedSnapshot_boundary Φ θ hθ E₀ (-T) T hce.le X
  have hbY : Ψ.boundary Y = I.boundary Y :=
    shiftedSnapshot_boundary Φ θ hθ E₀ (-T) T hce.le Y
  rw [hDyn, hInt, hbX, hbY, ← mul_assoc (2 * C) J |t|] at he
  exact he


private theorem static_matrix_formula (H : SpinOp d) (hH : H.IsHermitian) (t : ℝ)
    (A : SpinOp d) :
    let U := exp ((-Complex.I * (t : ℂ)) • H)
    star U * A * U = staticHeisenberg H t A := by
  let U := exp ((-Complex.I * (t : ℂ)) • H)
  have hScalar : t • (Complex.I • H) = ((Complex.I * (t : ℂ)) • H) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring_nf
  have hZ : star (-Complex.I * (t : ℂ)) = Complex.I * (t : ℂ) := by
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_neg]
    ring_nf
  have hU : star U = exp (t • (Complex.I • H)) := by
    change star (exp ((-Complex.I * (t : ℂ)) • H)) = _
    rw [star_exp_hermitian hH, hZ, hScalar]
  change star U * A * U = _
  unfold staticHeisenberg
  rw [← hU]
  change star U * A * U = star U * A * star (star U)
  rw [star_star]

variable [MetricSpace ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem attenuate_pair_weight (K₀ : ι → ι → ℝ) {η R : ℝ} (hη : 0 ≤ η)
    (hK₀ : ∀ x y, 0 ≤ K₀ x y) (X Y : Finset ι)
    (hsep : ∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) :
    pairWeight (fun x y => Real.exp (-η * dist x y) * K₀ x y) X Y ≤
      Real.exp (-η * R) * pairWeight K₀ X Y := by
  unfold pairWeight
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hsep x hx y hy) (neg_nonpos.mpr hη))) (hK₀ x y)

omit [Fintype ι] [DecidableEq ι] [MetricSpace ι] in
private theorem nonneg_pair_weight (K₀ : ι → ι → ℝ) (hK₀ : ∀ x y, 0 ≤ K₀ x y) (X Y : Finset ι) :
    0 ≤ pairWeight K₀ X Y := by
  unfold pairWeight
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hK₀ x y

/-- Finite-volume positive-imaginary-time exponential clustering; exact physical target. -/
noncomputable def ImaginaryTimeClusteringGoal (Φ : Interaction d a₀ b₀)
    (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E₀ : ℝ) (K₀ : ι → ι → ℝ)
    (η C : ℝ) : Prop :=
  let H := Φ.hamiltonian θ - (E₀ : ℂ) • (1 : SpinOp d)
  let P₀ := (Matrix.toEuclideanCLM (𝕜 := ℂ) H).ker.starProjection
  let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
  let J := Φ.finiteRate K θ
  let I := shiftedSnapshot Φ θ hθ 0 0 0
  (∀ i, 0 < d i) →
  0 < η → 0 < C →
  (∀ x y, 0 < K₀ x y ∧ K₀ x y = K₀ y x) →
  (∀ x y, ∑ z, K x z * K z y ≤ C * K x y) →
  ∀ γ : ℝ, 0 < γ →
    (∀ ev ∈ spectrum ℝ H, ev = 0 ∨ γ ≤ ev) →
    ∀ Ω : EuclideanSpace ℂ (SpinWord d), ‖Ω‖ = 1 →
      Matrix.toEuclideanCLM (𝕜 := ℂ) H Ω = 0 →
      ∀ (X Y : Finset ι) (R : ℝ), 0 < R →
        (∀ x ∈ X, ∀ y ∈ Y, R ≤ dist x y) →
        ∀ (A B : SpinOp d), SupportedOn X A → SupportedOn Y B →
          P₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) B Ω) = 0 →
          P₀ (Matrix.toEuclideanCLM (𝕜 := ℂ) (star B) Ω) = 0 →
          let μ := η * γ / (4 * C * J + γ)
          let D := min (pairWeight K₀ (I.boundary X) Y) (pairWeight K₀ X (I.boundary Y))
          ∀ b : ℝ, 0 ≤ b → γ * b ≤ 2 * μ * R →
            ‖⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ)
              (A * (NormedSpace.exp ((-(b : ℂ)) • H) * B * NormedSpace.exp ((b : ℂ) • H))) Ω⟫_ℂ‖ ≤
              ‖A‖ * ‖B‖ * (1 + 2 * D / (Real.pi * C) + 1 / Real.sqrt (Real.pi * μ * R)) *
                Real.exp (-μ * R - (γ ^ 2 * b ^ 2) / (4 * μ * R))


/-- The finite-volume positive-imaginary-time clustering bound for physical spin systems. -/
theorem finite_volume_positive_imaginary_time_clustering
    (Φ : Interaction d a₀ b₀) (θ : ℝ) (hθ : θ ∈ Icc a₀ b₀) (E₀ : ℝ)
    (K₀ : ι → ι → ℝ) (η C : ℝ) : ImaginaryTimeClusteringGoal Φ θ hθ E₀ K₀ η C := by
  classical
  dsimp only [ImaginaryTimeClusteringGoal]
  intro hd hη hC hK₀ hConv γ hγ hgap Ω hΩ hΩH X Y R hR hsep A B hA hB hP hP' b hb hbmax
  let H := Φ.hamiltonian θ - (E₀ : ℂ) • (1 : SpinOp d)
  let K := fun x y => Real.exp (-η * dist x y) * K₀ x y
  let J := Φ.finiteRate K θ
  let μ := η * γ / (4 * C * J + γ)
  let I := shiftedSnapshot Φ θ hθ 0 0 0
  let D₀ := min (pairWeight K₀ (I.boundary X) Y) (pairWeight K₀ X (I.boundary Y))
  let N := ‖A‖ * ‖B‖
  have hK (x y : ι) : 0 < K x y ∧ K x y = K y x := by
    refine ⟨mul_pos (Real.exp_pos _) (hK₀ x y).1, ?_⟩
    dsimp [K]
    rw [dist_comm x y, (hK₀ x y).2]
  have hH : H.IsHermitian := by
    have h := (shiftedSnapshot Φ θ hθ E₀ 0 0).isHermitian_hamiltonian 0 (by simp)
    rw [shiftedSnapshot_hamiltonian] at h
    exact h
  have hJ : 0 ≤ J := (Φ.finiteRate_spec K (fun x y => (hK x y).1) θ).1
  have hμ : 0 < μ := by dsimp [μ]; positivity
  have hBdX : I.boundary X ⊆ X := Finset.filter_subset _ _
  have hBdY : I.boundary Y ⊆ Y := Finset.filter_subset _ _
  have hXY : Disjoint X Y := by
    refine Finset.disjoint_left.mpr fun i hiX hiY => ?_
    exact hR.not_ge (by simpa only [dist_self] using hsep i hiX i hiY)
  have hnon : ∀ x y, 0 ≤ K₀ x y := fun x y => (hK₀ x y).1.le
  have hD₀ : 0 ≤ D₀ := le_min
    (nonneg_pair_weight K₀ hnon _ _) (nonneg_pair_weight K₀ hnon _ _)
  have hxWt := attenuate_pair_weight K₀ hη.le hnon (I.boundary X) Y
    (fun x hx y hy => hsep x (hBdX hx) y hy)
  have hyWt := attenuate_pair_weight K₀ hη.le hnon X (I.boundary Y)
    (fun x hx y hy => hsep x hx y (hBdY hy))
  have hW : min (pairWeight K (I.boundary X) Y) (pairWeight K X (I.boundary Y)) ≤
      Real.exp (-η * R) * D₀ := by
    dsimp [D₀]
    rcases le_total (pairWeight K₀ (I.boundary X) Y) (pairWeight K₀ X (I.boundary Y)) with ht | ht
    · rw [min_eq_left ht]
      exact (min_le_left _ _).trans hxWt
    · rw [min_eq_right ht]
      exact (min_le_right _ _).trans hyWt
  have hLR (t : ℝ) : let U := exp ((-Complex.I * (t : ℂ)) • H)
      ‖⁅star U * A * U, B⁆‖ ≤ 2 * N / C * (D₀ * Real.exp (-η * R)) *
        (Real.exp ((2 * C * J) * |t|) - 1) := by
    let U := exp ((-Complex.I * (t : ℂ)) • H)
    change ‖⁅star U * A * U, B⁆‖ ≤ _
    rw [show star U * A * U = staticHeisenberg H t A from static_matrix_formula H hH t A]
    have he := shiftedSnapshot_global_real_time Φ θ hθ E₀ hd K C hC hK hConv hXY hA hB t
    have hExp : 0 ≤ Real.exp ((2 * C * J) * |t|) - 1 := by
      exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity))
    calc
      _ ≤ 2 * ‖A‖ * ‖B‖ / C * (Real.exp ((2 * C * J) * |t|) - 1) *
        min (pairWeight K (I.boundary X) Y) (pairWeight K X (I.boundary Y)) := he
      _ ≤ 2 * ‖A‖ * ‖B‖ / C * (Real.exp ((2 * C * J) * |t|) - 1) *
        (Real.exp (-η * R) * D₀) := mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by dsimp [N]; ring_nf
  let lhs : ℝ → ℝ := fun r => ‖⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ)
    (A * exp (((-r : ℝ) : ℂ) • H) * B) Ω⟫_ℂ‖
  let rhs : ℝ → ℝ := fun r => N *
    (1 + 2 * D₀ / (Real.pi * C) + 1 / Real.sqrt (Real.pi * (μ * R))) *
    Real.exp (-(μ * R) - (γ ^ 2 * r ^ 2) / (4 * μ * R))
  have hpositive (r : ℝ) (hr : 0 < r) (hrmax : r * γ ≤ 2 * μ * R) : lhs r ≤ rhs r :=
    matrix_positive_imaginary_time_clustering hH A B Ω hΩ hΩH hP hP'
      hη hC hJ hγ hR hD₀ hr hrmax hgap hLR
  have hcontL : Continuous lhs := by
    have hmat : (fun r : ℝ => ⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A * exp (((-r : ℝ) : ℂ) • H) * B) Ω⟫_ℂ) =
        fun r : ℝ => ∑ j : SpinWord d, spectralCoefficient hH A B Ω j *
          (Real.exp (-r * hH.eigenvalues j) : ℂ) :=
      funext (physical_imaginary_frequency_expansion hH A B Ω)
    have hz : Continuous (fun r : ℝ => ⟪Ω, Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A * exp (((-r : ℝ) : ℂ) • H) * B) Ω⟫_ℂ) := by
      rw [hmat]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (by fun_prop)
    exact hz.norm
  have hcontR : Continuous rhs := by dsimp only [rhs]; fun_prop
  have hresult : lhs b ≤ rhs b := by
    rcases eq_or_lt_of_le hb with rfl | hbpos
    · have hwall : 0 < 2 * μ * R / γ := by positivity
      apply le_of_tendsto_of_tendsto
        (hcontL.continuousAt.continuousWithinAt : ContinuousWithinAt lhs (Ioi (0 : ℝ)) 0)
        (hcontR.continuousAt.continuousWithinAt : ContinuousWithinAt rhs (Ioi (0 : ℝ)) 0)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hwall)]
        with r hr hr'
      have hr'₀ : r < 2 * μ * R / γ := hr'
      exact hpositive r hr ((le_div_iff₀ hγ).1 hr'₀.le)
    · exact hpositive b hbpos (by simpa only [mul_comm b γ] using hbmax)
  rw [imaginary_heisenberg_ground_matrix_element hH A B Ω hΩH b]
  simpa only [lhs, rhs, H, N, D₀, I, μ, J, K, Complex.ofReal_neg, mul_assoc, neg_mul] using hresult



end SnapshotAssembly

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.ImaginaryTime
