module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.AsymptoticKillingSO3_4

/-!
# Outer `SO(3)`-Aligned Bochner Linearization Chart, Unit Rotation Frequency, & Asymptotics

Completes the asymptotic `SO(3)` analysis of `(A.Z, A.Φ)` (`A : GlobalSmoothExteriorAxisymmetry4 S`)
built on `AsymptoticKillingSO3_4.endKillingVec4_asymptotic_so3_limit`:

1. **Skew-Symmetric Matrix Exponential Orthogonality & `SO(3)` Canonical Alignment**:
   For any `3 × 3` skew-symmetric matrix `Ω` (`Ωᵀ = -Ω`), `expMatFin Ω θ` is orthogonal
   (`(expMatFin Ω θ)ᵀ = expMatFin Ω (-θ)`), preserves `euclidNorm3`, and admits an explicit
   orthogonal matrix `R_align` (`R_align * R_alignᵀ = 1`, `R_alignᵀ * R_align = 1`) conjugating `Ω`
   to `ω • skewGen3` and `expMatFin Ω θ` to `rotMat3 (ω * θ)`, where
   `ω = √(Ω_{01}² + Ω_{02}² + Ω_{12}²) ≥ 0`.
2. **Spatial Orbit Trajectory Estimate & Exact `2π`-Periodicity `expMatFin Ω_∞ (2π) = 1`**:
   Using `1 + log r ≤ 2 √r` (`r ≥ 1`), integrates `w(θ) = expMatFin Ω_∞ (-θ) *ᵥ φ_end(θ, y)` over
   `[0, 2π]` to prove `(1/2) ‖y‖ ≤ ‖φ_end(θ, y)‖ ≤ 2 ‖y‖` and
   `‖φ_end(θ, y) - expMatFin Ω_∞ θ *ᵥ y‖ ≤ C_traj (1 + log ‖y‖)`, forcing
   `expMatFin Ω_∞ (2π) = 1` and `ω ∈ ℕ`.
3. **Global Outer Bochner Linearization `Ψ_∞`, Unit Frequency `ω = 1`, & Outer Asymptotics**:
   Constructs `Ψ_∞(y) = (2π)⁻¹ ∫_0^{2π} expMatFin Ω_∞ (-θ) *ᵥ φ_end(θ, y) dθ`, proves `C^∞`
   smoothness, `S¹`-equivariance, `DΨ_∞(y) = I₃ + O(‖y‖⁻¹)`, global injectivity on
   `exteriorBall3 R_inj`, and `ω = 1` (by effective `2π`-periodicity of `A.Φ`). The aligned chart
   `Ψ_align(y) = R_align *ᵥ Ψ_∞(y)` is a `C^∞` `S¹`-equivariant diffeomorphism onto
   `exteriorBall3 R_out` turning the outer axis into the two open `w₃`-axis rays
   `{w₀ = w₁ = 0, |w₂| > R_out}` and yielding uniform outer decay of `X / W - 1` and the axial
   Ernst twist 1-form `twistOneForm4`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Matrix Set
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension

/-! ### 1. Skew-symmetric `expMatFin` orthogonality & explicit `SO(3)` alignment -/

lemma expMatFin_transpose_mul_self_of_skew {m : ℕ}
    (Ω : Matrix (Fin m) (Fin m) ℝ) (hskew : Ω.transpose = -Ω) (θ : ℝ) :
    (expMatFin Ω θ).transpose * expMatFin Ω θ = 1 := by
  ext a b
  let f : ℝ → ℝ := fun t => ((expMatFin Ω t).transpose * expMatFin Ω t) a b
  have hf0 : f 0 = (1 : Matrix (Fin m) (Fin m) ℝ) a b := by
    dsimp [f]; simp [expMatFin_zero]
  have hf_deriv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have hsum : HasDerivAt (fun u : ℝ => ∑ c : Fin m, expMatFin Ω u c a * expMatFin Ω u c b)
        (∑ c : Fin m,
          ((∑ d : Fin m, Ω c d * expMatFin Ω t d a) * expMatFin Ω t c b +
            expMatFin Ω t c a * (∑ d : Fin m, Ω c d * expMatFin Ω t d b))) t :=
      HasDerivAt.fun_sum fun c _ =>
        (hasDerivAt_expMatFin_entry Ω t c a).mul (hasDerivAt_expMatFin_entry Ω t c b)
    have hzero :
        (∑ c : Fin m,
          ((∑ d : Fin m, Ω c d * expMatFin Ω t d a) * expMatFin Ω t c b +
            expMatFin Ω t c a * (∑ d : Fin m, Ω c d * expMatFin Ω t d b))) = 0 := by
      rw [Finset.sum_add_distrib]
      have h1 : (∑ c : Fin m, (∑ d : Fin m, Ω c d * expMatFin Ω t d a) * expMatFin Ω t c b) =
          ∑ c : Fin m, ∑ d : Fin m, Ω c d * expMatFin Ω t d a * expMatFin Ω t c b :=
        Finset.sum_congr rfl fun c _ => Finset.sum_mul _ _ _
      have h2 : (∑ c : Fin m, expMatFin Ω t c a * (∑ d : Fin m, Ω c d * expMatFin Ω t d b)) =
          ∑ c : Fin m, ∑ d : Fin m, Ω d c * expMatFin Ω t d a * expMatFin Ω t c b := by
        have ha : (∑ c : Fin m, expMatFin Ω t c a * (∑ d : Fin m, Ω c d * expMatFin Ω t d b)) =
            ∑ c : Fin m, ∑ d : Fin m, expMatFin Ω t c a * (Ω c d * expMatFin Ω t d b) :=
          Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
        rw [ha, Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun d _ => ?_
      have hsk : Ω d c = -Ω c d := by
        have := congr_fun (congr_fun hskew c) d
        simpa [Matrix.transpose_apply] using this
      rw [hsk]; ring
    rw [hzero] at hsum
    simpa only [f, Matrix.mul_apply, Matrix.transpose_apply] using hsum
  have hconst : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t => (hf_deriv t).differentiableAt)
      (fun t => (hf_deriv t).deriv) θ 0
  change f θ = _
  rw [hconst, hf0]

lemma expMatFin_transpose_of_skew {m : ℕ}
    (Ω : Matrix (Fin m) (Fin m) ℝ) (hskew : Ω.transpose = -Ω) (θ : ℝ) :
    (expMatFin Ω θ).transpose = expMatFin Ω (-θ) := by
  calc (expMatFin Ω θ).transpose
      = (expMatFin Ω θ).transpose * 1 := (Matrix.mul_one _).symm
    _ = (expMatFin Ω θ).transpose * (expMatFin Ω θ * expMatFin Ω (-θ)) := by
        rw [expMatFin_mul_neg]
    _ = ((expMatFin Ω θ).transpose * expMatFin Ω θ) * expMatFin Ω (-θ) :=
        (Matrix.mul_assoc _ _ _).symm
    _ = 1 * expMatFin Ω (-θ) := by rw [expMatFin_transpose_mul_self_of_skew Ω hskew θ]
    _ = expMatFin Ω (-θ) := Matrix.one_mul _

lemma expMatFin_mul_transpose_of_skew {m : ℕ}
    (Ω : Matrix (Fin m) (Fin m) ℝ) (hskew : Ω.transpose = -Ω) (θ : ℝ) :
    expMatFin Ω θ * (expMatFin Ω θ).transpose = 1 := by
  rw [expMatFin_transpose_of_skew Ω hskew θ, expMatFin_mul_neg]

lemma euclidNormSq3_mulVec_of_transpose_mul_self_eq_one
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (v : Vec3) :
    euclidNormSq3 (R.mulVec v) = euclidNormSq3 v := by
  unfold euclidNormSq3 Matrix.mulVec dotProduct
  have h1 : ∀ j k : Fin 3, (∑ i : Fin 3, R i j * R i k) = if j = k then 1 else 0 := by
    intro j k
    have := congr_fun (congr_fun hR j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  calc ∑ i : Fin 3, (∑ j : Fin 3, R i j * v j) ^ 2
      = ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, (R i j * R i k) * (v j * v k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ j : Fin 3, ∑ k : Fin 3, (∑ i : Fin 3, R i j * R i k) * (v j * v k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
    _ = ∑ j : Fin 3, (v j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [h1, pow_two]

lemma euclidNorm3_mulVec_of_transpose_mul_self_eq_one
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R.transpose * R = 1) (v : Vec3) :
    euclidNorm3 (R.mulVec v) = euclidNorm3 v := by
  unfold euclidNorm3
  rw [euclidNormSq3_mulVec_of_transpose_mul_self_eq_one R hR v]

lemma euclidNormSq3_expMatFin_mulVec_of_skew
    (Ω : Matrix (Fin 3) (Fin 3) ℝ) (hskew : Ω.transpose = -Ω) (θ : ℝ) (v : Vec3) :
    euclidNormSq3 ((expMatFin Ω θ).mulVec v) = euclidNormSq3 v :=
  euclidNormSq3_mulVec_of_transpose_mul_self_eq_one _
    (expMatFin_transpose_mul_self_of_skew Ω hskew θ) v

lemma euclidNorm3_expMatFin_mulVec_of_skew
    (Ω : Matrix (Fin 3) (Fin 3) ℝ) (hskew : Ω.transpose = -Ω) (θ : ℝ) (v : Vec3) :
    euclidNorm3 ((expMatFin Ω θ).mulVec v) = euclidNorm3 v :=
  euclidNorm3_mulVec_of_transpose_mul_self_eq_one _
    (expMatFin_transpose_mul_self_of_skew Ω hskew θ) v

/-- Standard planar rotation generator `J₃` around the third coordinate axis in `ℝ³`. -/
def skewGen3 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(0 : ℝ), -1, 0;
     1,        0, 0;
     0,        0, 0]

/-- Standard planar rotation matrix `rotMat3 θ` around the third coordinate axis in `ℝ³`. -/
def rotMat3 (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos θ, -Real.sin θ, 0;
     Real.sin θ,  Real.cos θ, 0;
     0,           0,          1]

@[simp] lemma rotMat3_zero : rotMat3 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat3]

lemma rotMat3_add (α β : ℝ) : rotMat3 (α + β) = rotMat3 α * rotMat3 β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat3, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;>
    ring

lemma rotMat3_transpose (θ : ℝ) : (rotMat3 θ).transpose = rotMat3 (-θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat3, Real.cos_neg, Real.sin_neg]

lemma rotMat3_transpose_mul_self (θ : ℝ) : (rotMat3 θ).transpose * rotMat3 θ = 1 := by
  rw [rotMat3_transpose, ← rotMat3_add, neg_add_cancel, rotMat3_zero]

lemma expMatFin_smul_skewGen3 (ω_f θ : ℝ) :
    expMatFin (ω_f • skewGen3) θ = rotMat3 (ω_f * θ) := by
  ext a b
  let R_int : ℝ := |θ| + 1
  have h0_mem : (0 : ℝ) ∈ Ioo (-R_int) R_int := by
    dsimp [R_int]; constructor <;> linarith [abs_nonneg θ]
  have hθ_mem : θ ∈ Ioo (-R_int) R_int := by
    dsimp [R_int]; constructor <;> linarith [le_abs_self θ, neg_le_abs θ]
  let u : ℝ → Fin 3 → ℝ := fun t c => rotMat3 (ω_f * t) c b
  have hu_deriv : ∀ t ∈ Ioo (-R_int) R_int, ∀ c : Fin 3,
      HasDerivAt (fun τ => u τ c) (∑ d : Fin 3, (ω_f • skewGen3) c d * u t d) t := by
    intro t _ c
    have hmul : HasDerivAt (fun τ : ℝ => ω_f * τ) ω_f t := by
      simpa using (hasDerivAt_id t).const_mul ω_f
    have hcos : HasDerivAt (fun τ : ℝ => Real.cos (ω_f * τ)) (-Real.sin (ω_f * t) * ω_f) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_cos (ω_f * t)).comp t hmul
    have hsin : HasDerivAt (fun τ : ℝ => Real.sin (ω_f * τ)) (Real.cos (ω_f * t) * ω_f) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sin (ω_f * t)).comp t hmul
    fin_cases c <;> fin_cases b
    · exact (hcos.congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]; ring))
    · exact (hsin.neg.congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]; ring))
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]))
    · exact (hsin.congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]; ring))
    · exact (hcos.congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]; ring))
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]))
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]))
    · exact ((hasDerivAt_const t (0 : ℝ)).congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]))
    · exact ((hasDerivAt_const t (1 : ℝ)).congr_deriv (by simp [u, rotMat3, skewGen3, Fin.sum_univ_three]))
  have heq := eq_expMatFin_mul_of_hasDerivAt_Ioo (ω_f • skewGen3) h0_mem hu_deriv θ hθ_mem a
  have hu0 : ∀ c : Fin 3, u 0 c = (1 : Matrix (Fin 3) (Fin 3) ℝ) c b := by
    intro c; dsimp [u]; rw [mul_zero, rotMat3_zero]
  simp only [hu0, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at heq
  exact heq.symm

lemma expMatFin_conj_of_mul_eq_one {m : ℕ}
    (R Ω : Matrix (Fin m) (Fin m) ℝ)
    (hRRt : R * R.transpose = 1) (hRtR : R.transpose * R = 1) (θ : ℝ) :
    R * expMatFin Ω θ * R.transpose = expMatFin (R * Ω * R.transpose) θ := by
  ext a b
  let R_int : ℝ := |θ| + 1
  have h0_mem : (0 : ℝ) ∈ Ioo (-R_int) R_int := by
    dsimp [R_int]; constructor <;> linarith [abs_nonneg θ]
  have hθ_mem : θ ∈ Ioo (-R_int) R_int := by
    dsimp [R_int]; constructor <;> linarith [le_abs_self θ, neg_le_abs θ]
  let u : ℝ → Fin m → ℝ := fun t c => (R * expMatFin Ω t * R.transpose) c b
  have hu_deriv : ∀ t ∈ Ioo (-R_int) R_int, ∀ c : Fin m,
      HasDerivAt (fun τ => u τ c)
        (∑ d : Fin m, (R * Ω * R.transpose) c d * u t d) t := by
    intro t _ c
    have hfn : (fun τ => u τ c) =
        fun τ => ∑ i : Fin m, ∑ j : Fin m, R c i * expMatFin Ω τ i j * R b j := by
      ext τ
      dsimp [u]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hfn]
    have hd : HasDerivAt
        (fun τ => ∑ i : Fin m, ∑ j : Fin m, R c i * expMatFin Ω τ i j * R b j)
        (∑ i : Fin m, ∑ j : Fin m,
          R c i * (∑ k : Fin m, Ω i k * expMatFin Ω t k j) * R b j) t :=
      HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
        ((hasDerivAt_expMatFin_entry Ω t i j).const_mul (R c i)).mul_const (R b j)
    convert hd using 1
    have hM : (R * Ω * R.transpose) * (R * expMatFin Ω t * R.transpose) =
        R * (Ω * expMatFin Ω t) * R.transpose := by
      calc (R * Ω * R.transpose) * (R * expMatFin Ω t * R.transpose)
          = R * Ω * (R.transpose * R) * expMatFin Ω t * R.transpose := by
            simp only [Matrix.mul_assoc]
        _ = R * (Ω * expMatFin Ω t) * R.transpose := by
            rw [hRtR, Matrix.mul_one, Matrix.mul_assoc R Ω (expMatFin Ω t)]
    have hent := congr_fun (congr_fun hM c) b
    dsimp [u]
    have hlhs :
        (∑ d : Fin m, (R * Ω * R.transpose) c d * (R * expMatFin Ω t * R.transpose) d b) =
        ((R * Ω * R.transpose) * (R * expMatFin Ω t * R.transpose)) c b := by
      rw [Matrix.mul_apply]
    rw [hlhs, hent]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
  have heq := eq_expMatFin_mul_of_hasDerivAt_Ioo (R * Ω * R.transpose) h0_mem hu_deriv θ hθ_mem a
  have hu0 : ∀ c : Fin m, u 0 c = (1 : Matrix (Fin m) (Fin m) ℝ) c b := by
    intro c; dsimp [u]; rw [expMatFin_zero, Matrix.mul_one, hRRt]
  simp only [hu0, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at heq
  exact heq

/-- Explicit `SO(3)` canonical alignment of any `3 × 3` skew-symmetric matrix `Ω` (`Ωᵀ = -Ω`):
with `ω = √(Ω_{01}² + Ω_{02}² + Ω_{12}²) ≥ 0`, there exists an orthogonal matrix `R_align`
(`R_align * R_alignᵀ = 1`, `R_alignᵀ * R_align = 1`) such that
`R_align * Ω * R_alignᵀ = ω • skewGen3` and
`R_align * expMatFin Ω θ * R_alignᵀ = rotMat3 (ω * θ)` for all `θ ∈ ℝ`. -/
def skewFreq3 (Ω : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt ((Ω 0 1) ^ 2 + (Ω 0 2) ^ 2 + (Ω 1 2) ^ 2)

lemma exists_so3_align_of_skew3
    (Ω : Matrix (Fin 3) (Fin 3) ℝ) (hskew : Ω.transpose = -Ω) :
    ∃ R_align : Matrix (Fin 3) (Fin 3) ℝ,
      R_align * R_align.transpose = 1 ∧
      R_align.transpose * R_align = 1 ∧
      R_align * Ω * R_align.transpose = skewFreq3 Ω • skewGen3 ∧
      ∀ θ : ℝ, R_align * expMatFin Ω θ * R_align.transpose = rotMat3 (skewFreq3 Ω * θ) := by
  let ω_f : ℝ := skewFreq3 Ω
  change ∃ R_align : Matrix (Fin 3) (Fin 3) ℝ,
    R_align * R_align.transpose = 1 ∧
    R_align.transpose * R_align = 1 ∧
    R_align * Ω * R_align.transpose = ω_f • skewGen3 ∧
    ∀ θ : ℝ, R_align * expMatFin Ω θ * R_align.transpose = rotMat3 (ω_f * θ)
  have h00 : Ω 0 0 = 0 := by
    have := congr_fun (congr_fun hskew 0) 0; simp [Matrix.transpose_apply] at this; linarith
  have h11 : Ω 1 1 = 0 := by
    have := congr_fun (congr_fun hskew 1) 1; simp [Matrix.transpose_apply] at this; linarith
  have h22 : Ω 2 2 = 0 := by
    have := congr_fun (congr_fun hskew 2) 2; simp [Matrix.transpose_apply] at this; linarith
  have h10 : Ω 1 0 = -Ω 0 1 := by
    have := congr_fun (congr_fun hskew 0) 1; simp [Matrix.transpose_apply] at this; linarith
  have h20 : Ω 2 0 = -Ω 0 2 := by
    have := congr_fun (congr_fun hskew 0) 2; simp [Matrix.transpose_apply] at this; linarith
  have h21 : Ω 2 1 = -Ω 1 2 := by
    have := congr_fun (congr_fun hskew 1) 2; simp [Matrix.transpose_apply] at this; linarith
  have hω_nn : 0 ≤ ω_f := Real.sqrt_nonneg _
  have hω_sq : ω_f ^ 2 = (Ω 0 1) ^ 2 + (Ω 0 2) ^ 2 + (Ω 1 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  rcases eq_or_lt_of_le hω_nn with hω0 | hω_pos
  · have hsq0 : (Ω 0 1) ^ 2 + (Ω 0 2) ^ 2 + (Ω 1 2) ^ 2 = 0 := by
      rw [← hω_sq, ← hω0]; ring
    have ha : Ω 0 1 = 0 := by nlinarith [sq_nonneg (Ω 0 1), sq_nonneg (Ω 0 2), sq_nonneg (Ω 1 2)]
    have hb : Ω 0 2 = 0 := by nlinarith [sq_nonneg (Ω 0 1), sq_nonneg (Ω 0 2), sq_nonneg (Ω 1 2)]
    have hc : Ω 1 2 = 0 := by nlinarith [sq_nonneg (Ω 0 1), sq_nonneg (Ω 0 2), sq_nonneg (Ω 1 2)]
    have hΩ_zero : Ω = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11, h22, h10, h20, h21, ha, hb, hc]
    refine ⟨1, by simp, by simp, ?_, ?_⟩
    · rw [← hω0, zero_smul, hΩ_zero, Matrix.mul_zero, Matrix.zero_mul]
    · intro θ
      rw [← hω0, zero_mul, rotMat3_zero, hΩ_zero, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one]
      unfold expMatFin; rw [smul_zero, NormedSpace.exp_zero]
  · let e₃ : Vec3 := ![-Ω 1 2 / ω_f, Ω 0 2 / ω_f, -Ω 0 1 / ω_f]
    have he₃_0 : e₃ 0 = -Ω 1 2 / ω_f := rfl
    have he₃_1 : e₃ 1 = Ω 0 2 / ω_f := rfl
    have he₃_2 : e₃ 2 = -Ω 0 1 / ω_f := rfl
    have he₃_sq : (e₃ 0) ^ 2 + (e₃ 1) ^ 2 + (e₃ 2) ^ 2 = 1 := by
      rw [he₃_0, he₃_1, he₃_2]
      field_simp [ne_of_gt hω_pos]
      linarith [hω_sq]
    have hex_e₁ : ∃ e₁ : Vec3,
        (e₁ 0) ^ 2 + (e₁ 1) ^ 2 + (e₁ 2) ^ 2 = 1 ∧
        e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2 = 0 := by
      by_cases hxy : (e₃ 0) ^ 2 + (e₃ 1) ^ 2 = 0
      · have he30 : e₃ 0 = 0 := by nlinarith [sq_nonneg (e₃ 0), sq_nonneg (e₃ 1)]
        have he31 : e₃ 1 = 0 := by nlinarith [sq_nonneg (e₃ 0), sq_nonneg (e₃ 1)]
        exact ⟨![1, 0, 0], by simp, by simp [he30, he31]⟩
      · have hxy_pos : 0 < (e₃ 0) ^ 2 + (e₃ 1) ^ 2 :=
          lt_of_le_of_ne (by positivity) (Ne.symm hxy)
        let s : ℝ := Real.sqrt ((e₃ 0) ^ 2 + (e₃ 1) ^ 2)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hxy_pos
        have hs_sq : s ^ 2 = (e₃ 0) ^ 2 + (e₃ 1) ^ 2 := Real.sq_sqrt (le_of_lt hxy_pos)
        let v₁ : Vec3 := ![-e₃ 1 / s, e₃ 0 / s, 0]
        have hv10 : v₁ 0 = -e₃ 1 / s := rfl
        have hv11 : v₁ 1 = e₃ 0 / s := rfl
        have hv12 : v₁ 2 = 0 := rfl
        refine ⟨v₁, ?_, ?_⟩
        · rw [hv10, hv11, hv12]; field_simp [ne_of_gt hs_pos]; linarith [hs_sq]
        · rw [hv10, hv11, hv12]; field_simp [ne_of_gt hs_pos]; ring
    obtain ⟨e₁, he₁_sq, hdot31⟩ := hex_e₁
    let e₂0 : ℝ := e₃ 1 * e₁ 2 - e₃ 2 * e₁ 1
    let e₂1 : ℝ := e₃ 2 * e₁ 0 - e₃ 0 * e₁ 2
    let e₂2 : ℝ := e₃ 0 * e₁ 1 - e₃ 1 * e₁ 0
    let R_align : Matrix (Fin 3) (Fin 3) ℝ :=
      !![e₁ 0, e₁ 1, e₁ 2;
         e₂0,  e₂1,  e₂2;
         e₃ 0, e₃ 1, e₃ 2]
    have hRRt : R_align * R_align.transpose = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R_align, e₂0, e₂1, e₂2, Matrix.mul_apply, Fin.sum_univ_three] <;>
        try ring
      · linear_combination he₁_sq
      · linear_combination hdot31
      · linear_combination (e₃ 0 ^ 2 + e₃ 1 ^ 2 + e₃ 2 ^ 2) * he₁_sq + he₃_sq -
          (e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2) * hdot31
      · linear_combination hdot31
      · linear_combination he₃_sq
    have hRtR : R_align.transpose * R_align = 1 :=
      mul_eq_one_comm.mp hRRt
    have hΩ_mat : Ω =
        !![0,            -ω_f * e₃ 2,  ω_f * e₃ 1;
           ω_f * e₃ 2,   0,            -ω_f * e₃ 0;
           -ω_f * e₃ 1,  ω_f * e₃ 0,   0] := by
      have hne : ω_f ≠ 0 := ne_of_gt hω_pos
      have h01' : Ω 0 1 = -ω_f * e₃ 2 := by rw [he₃_2]; field_simp [hne]
      have h02' : Ω 0 2 = ω_f * e₃ 1 := by rw [he₃_1]; field_simp [hne]
      have h12' : Ω 1 2 = -ω_f * e₃ 0 := by rw [he₃_0]; field_simp [hne]
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01'
      · exact h02'
      · change Ω 1 0 = ω_f * e₃ 2; linarith [h10, h01']
      · change Ω 1 1 = 0; exact h11
      · change Ω 1 2 = -ω_f * e₃ 0; exact h12'
      · change Ω 2 0 = -ω_f * e₃ 1; linarith [h20, h02']
      · change Ω 2 1 = ω_f * e₃ 0; linarith [h21, h12']
      · change Ω 2 2 = 0; exact h22
    have hconj_Ω : R_align * Ω * R_align.transpose = ω_f • skewGen3 := by
      conv_lhs => rw [hΩ_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R_align, e₂0, e₂1, e₂2, skewGen3, Matrix.mul_apply, Fin.sum_univ_three] <;>
        try ring
      · linear_combination -ω_f * (e₃ 0 ^ 2 + e₃ 1 ^ 2 + e₃ 2 ^ 2) * he₁_sq -
          ω_f * he₃_sq + ω_f * (e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2) * hdot31
      · linear_combination ω_f * (e₃ 0 ^ 2 + e₃ 1 ^ 2 + e₃ 2 ^ 2) * he₁_sq +
          ω_f * he₃_sq - ω_f * (e₃ 0 * e₁ 0 + e₃ 1 * e₁ 1 + e₃ 2 * e₁ 2) * hdot31
    refine ⟨R_align, hRRt, hRtR, hconj_Ω, fun θ => ?_⟩
    rw [expMatFin_conj_of_mul_eq_one R_align Ω hRRt hRtR θ, hconj_Ω,
      expMatFin_smul_skewGen3]

/-! ### 2. Outer spatial flow `endSpatialFlow3`, trajectory bound, & `expMatFin Ω_∞ (2π) = 1` -/

/-- Elementary bound `1 + Real.log r ≤ 2 * Real.sqrt r` for all `r ≥ 1`. -/
lemma one_add_log_le_two_sqrt {r : ℝ} (hr : (1 : ℝ) ≤ r) :
    1 + Real.log r ≤ 2 * Real.sqrt r := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hlog_eq : Real.log r = 2 * Real.log (Real.sqrt r) := by
    conv_lhs => rw [← Real.sq_sqrt (le_of_lt hr_pos)]
    rw [Real.log_pow]; norm_num
  have hle : Real.log (Real.sqrt r) ≤ Real.sqrt r - 1 :=
    Real.log_le_sub_one_of_pos hs_pos
  linarith

private lemma abs_sub_le_of_deriv_le_on_Icc
    {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hbnd : ∀ t ∈ Icc a b, |f' t| ≤ g' t) :
    |f b - f a| ≤ g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope (fun t => f t - g t)
      (fun t => f' t - g' t) hlt
      (fun t ht => ((hf t ht).sub (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).sub (hg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hc₁_le : f' c₁ - g' c₁ ≤ 0 := by
      linarith [(abs_le.mp (hbnd c₁ ⟨le_of_lt hc₁_mem.1, le_of_lt hc₁_mem.2⟩)).2]
    rw [hc₁_eq, div_le_iff₀ (sub_pos.mpr hlt), zero_mul] at hc₁_le
    obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (fun t => f t + g t)
      (fun t => f' t + g' t) hlt
      (fun t ht => ((hf t ht).add (hg t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hf t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).add (hg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩))
    have hc₂_ge : 0 ≤ f' c₂ + g' c₂ := by
      linarith [(abs_le.mp (hbnd c₂ ⟨le_of_lt hc₂_mem.1, le_of_lt hc₂_mem.2⟩)).1]
    rw [hc₂_eq, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hc₂_ge
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Spatial `S¹`-flow `φ_end(θ, y) = S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y))`
represented inside the outer end coordinates `Vec3`. -/
def endSpatialFlow3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S) (θ : ℝ) (y : Vec3) : Vec3 :=
  S.Φ_end_inv (exteriorSpatialFlow3 S A θ (S.Φ_end y))

lemma endSpatialFlow3_zero
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) :
    endSpatialFlow3 S A 0 y = y := by
  unfold endSpatialFlow3
  rw [exteriorSpatialFlow3_zero S A (S.Q_end_sub_Q (S.Φ_end_maps hy)),
      S.Φ_end_left_inv y hy]

lemma endSpatialFlow3_period
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) :
    endSpatialFlow3 S A (2 * Real.pi) y = y := by
  unfold endSpatialFlow3
  rw [exteriorSpatialFlow3_period S A (S.Q_end_sub_Q (S.Φ_end_maps hy)),
      S.Φ_end_left_inv y hy]

lemma endSpatialFlow3_add
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (θ₁ θ₂ : ℝ) {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end)
    (hstay : exteriorSpatialFlow3 S A θ₂ (S.Φ_end y) ∈ S.Q_end) :
    endSpatialFlow3 S A (θ₁ + θ₂) y =
      endSpatialFlow3 S A θ₁ (endSpatialFlow3 S A θ₂ y) := by
  unfold endSpatialFlow3
  rw [exteriorSpatialFlow3_add S A θ₁ θ₂ (S.Q_end_sub_Q (S.Φ_end_maps hy)),
      S.Φ_end_right_inv _ hstay]

lemma endSpatialFlow3_eq_spatialProj4_endKillingFlow4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (θ : ℝ) {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end) :
    endSpatialFlow3 S A θ y =
      spatialProj4 (endKillingFlow4 S A θ (spacetimePoint4 0 y)) := by
  unfold endSpatialFlow3 endKillingFlow4 stationaryEndInv4 stationaryEndMap4
  have hxE : spacetimePoint4 (0 + S.τ_end y) (S.Φ_end y) ∈ S.toExterior.exteriorDomain :=
    (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q _ _).mpr
      (S.Q_end_sub_Q (S.Φ_end_maps hy))
  have h0 : spacetimePoint4 0 y 0 = 0 := rfl
  rw [spatialProj4_spacetimePoint4, spatialProj4_spacetimePoint4, h0,
      spatialProj4_flow_eq_exteriorSpatialFlow3 S A θ hxE,
      spatialProj4_spacetimePoint4]

lemma hasDerivAt_endSpatialFlow3_coord
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (θ₀ : ℝ) {y : Vec3} (hy : y ∈ exteriorBall3 S.R_end)
    (hstay : exteriorSpatialFlow3 S A θ₀ (S.Φ_end y) ∈ S.Q_end) (i : Fin 3) :
    HasDerivAt (fun θ : ℝ => endSpatialFlow3 S A θ y i)
      (endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A θ₀ y)) i.succ) θ₀ := by
  have hx : spacetimePoint4 0 y ∈ stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (spacetimePoint4 0 y) ∈ exteriorBall3 S.R_end
    rwa [spatialProj4_spacetimePoint4]
  have hd4 := hasDerivAt_endKillingFlow4_at S A θ₀ hx
    (by simpa only [spatialProj4_spacetimePoint4] using hstay)
  have hd_i := (coordCLM4 i.succ).hasFDerivAt.comp_hasDerivAt θ₀ hd4
  have hfn : ((coordCLM4 i.succ : Vec4 → ℝ) ∘
      fun θ : ℝ => endKillingFlow4 S A θ (spacetimePoint4 0 y)) =
      fun θ : ℝ => endSpatialFlow3 S A θ y i := by
    ext θ
    change (spatialProj4 (endKillingFlow4 S A θ (spacetimePoint4 0 y))) i = _
    rw [← endSpatialFlow3_eq_spatialProj4_endKillingFlow4 S A θ hy]
  rw [hfn] at hd_i
  have hflow_mem : endKillingFlow4 S A θ₀ (spacetimePoint4 0 y) ∈
      stationaryCylinder4 (exteriorBall3 S.R_end) := by
    change spatialProj4 (endKillingFlow4 S A θ₀ (spacetimePoint4 0 y)) ∈ exteriorBall3 S.R_end
    rw [← endSpatialFlow3_eq_spatialProj4_endKillingFlow4 S A θ₀ hy]
    exact S.Φ_end_inv_maps hstay
  have hvec : (coordCLM4 i.succ) (endKillingVec4 S A
      (endKillingFlow4 S A θ₀ (spacetimePoint4 0 y))) =
      endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A θ₀ y)) i.succ := by
    change endKillingVec4 S A (endKillingFlow4 S A θ₀ (spacetimePoint4 0 y)) i.succ = _
    rw [endKillingVec4_eq_spacetimePoint4_zero S A hflow_mem,
        ← endSpatialFlow3_eq_spatialProj4_endKillingFlow4 S A θ₀ hy]
  rwa [hvec] at hd_i

/-- Trajectory approximation in the outer end chart: for sufficiently large `R_traj`, every
`y ∈ exteriorBall3 R_traj` and `θ ∈ [0, 2π]` satisfy
`(1/2) ‖y‖ ≤ ‖endSpatialFlow3 S A θ y‖ ≤ 2 ‖y‖` and
`‖endSpatialFlow3 S A θ y - expMatFin Ω_inf θ *ᵥ y‖ ≤ C_traj * (1 + Real.log ‖y‖)`. -/
lemma endSpatialFlow3_trajectory_approx
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (C_lim : ℝ)
    (hClim_pos : 0 < C_lim) (hskew : Ω_inf.transpose = -Ω_inf)
    (hlim : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i : Fin 3,
        |endKillingVec4 S A x_end i.succ - (Ω_inf.mulVec (spatialProj4 x_end)) i| ≤
          C_lim * (1 + Real.log (euclidNorm3 (spatialProj4 x_end)))) :
    ∃ (R_traj C_traj : ℝ),
      asymptoticKillingRadius S < R_traj ∧
      0 < C_traj ∧
      ∀ y ∈ exteriorBall3 R_traj,
        (∀ θ : ℝ, exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end ∧
          asymptoticKillingRadius S < euclidNorm3 (endSpatialFlow3 S A θ y)) ∧
        (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
          (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A θ y) ∧
          euclidNorm3 (endSpatialFlow3 S A θ y) ≤ 2 * euclidNorm3 y ∧
          euclidNorm3 (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y) ≤
            C_traj * (1 + Real.log (euclidNorm3 y))) := by
  let R₀ : ℝ := asymptoticKillingRadius S
  have hR₀_gt_end : S.R_end < R₀ := asymptoticKillingRadius_gt_R_end S
  have hR₀_ge1 : (1 : ℝ) ≤ R₀ := asymptoticKillingRadius_ge_one S
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  obtain ⟨R_trap, hRtrap_gt, htrap⟩ := exists_end_orbit_trapping_radius4 S A hR₀_gt_end
  let R_traj : ℝ := max (R_trap + 1) ((24 * Real.pi * C_lim + 2) ^ 2)
  let C_traj : ℝ := 12 * Real.pi * C_lim * (1 + Real.log 2) + 1
  have hRtraj_gt_trap : R_trap < R_traj := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRtraj_gt_R₀ : R₀ < R_traj := lt_trans hRtrap_gt hRtraj_gt_trap
  have hCtraj_pos : 0 < C_traj := by
    dsimp [C_traj]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨R_traj, C_traj, hRtraj_gt_R₀, hCtraj_pos, ?_⟩
  intro y hy
  have hy_trap : y ∈ exteriorBall3 R_trap :=
    exteriorBall3_mono (le_of_lt (lt_trans hR₀_pos hRtrap_gt)) (le_of_lt hRtraj_gt_trap) hy
  have hy_end : y ∈ exteriorBall3 S.R_end :=
    exteriorBall3_mono (le_of_lt S.R_end_pos)
      (le_of_lt (lt_trans hR₀_gt_end hRtraj_gt_R₀)) hy
  have hstay_all : ∀ θ : ℝ,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end ∧
      R₀ < euclidNorm3 (endSpatialFlow3 S A θ y) := fun θ => by
    obtain ⟨h1, h2⟩ := htrap θ y hy_trap
    exact ⟨h1, euclidNorm3_gt_of_mem_exteriorBall3 hR₀_pos h2⟩
  refine ⟨hstay_all, ?_⟩
  -- Define `w(θ) := expMatFin Ω_inf (-θ) *ᵥ endSpatialFlow3 S A θ y`:
  let w : ℝ → Vec3 := fun θ => (expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y)
  have hw0 : w 0 = y := by
    dsimp [w]
    rw [neg_zero, expMatFin_zero, Matrix.one_mulVec, endSpatialFlow3_zero S A hy_end]
  have hw_norm_eq : ∀ θ : ℝ, euclidNorm3 (w θ) = euclidNorm3 (endSpatialFlow3 S A θ y) :=
    fun θ => euclidNorm3_expMatFin_mulVec_of_skew Ω_inf hskew (-θ) _
  have hw_sq_eq : ∀ θ : ℝ, euclidNormSq3 (w θ) = euclidNormSq3 (endSpatialFlow3 S A θ y) :=
    fun θ => euclidNormSq3_expMatFin_mulVec_of_skew Ω_inf hskew (-θ) _
  -- Coordinate derivative of `w(θ)`:
  let w' : ℝ → Vec3 := fun θ =>
    (expMatFin Ω_inf (-θ)).mulVec
      (fun k =>
        endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A θ y)) k.succ -
          (Ω_inf.mulVec (endSpatialFlow3 S A θ y)) k)
  have hw_hd : ∀ θ : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => w τ i) (w' θ i) θ := by
    intro θ i
    have hsum : HasDerivAt
        (fun τ => ∑ j : Fin 3, expMatFin Ω_inf (-τ) i j * endSpatialFlow3 S A τ y j)
        (∑ j : Fin 3,
          (((∑ k : Fin 3, expMatFin Ω_inf (-θ) i k * Ω_inf k j) * (-1)) *
              endSpatialFlow3 S A θ y j +
            expMatFin Ω_inf (-θ) i j *
              endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A θ y)) j.succ)) θ := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) θ := (hasDerivAt_id θ).neg
      have hexp : HasDerivAt (fun τ => expMatFin Ω_inf (-τ) i j)
          ((∑ k : Fin 3, expMatFin Ω_inf (-θ) i k * Ω_inf k j) * (-1)) θ := by
        simpa only [Function.comp_def] using
          (hasDerivAt_expMatFin_entry_right Ω_inf (-θ) i j).comp θ hneg
      exact hexp.mul (hasDerivAt_endSpatialFlow3_coord S A θ hy_end (hstay_all θ).1 j)
    have hfn : (fun τ => w τ i) =
        fun τ => ∑ j : Fin 3, expMatFin Ω_inf (-τ) i j * endSpatialFlow3 S A τ y j := by
      ext τ; rfl
    rw [hfn]
    convert hsum using 1
    dsimp only [w', Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_three]
    ring
  have hw'_norm_le : ∀ θ : ℝ,
      euclidNorm3 (w' θ) ≤
        3 * C_lim * (1 + Real.log (euclidNorm3 (endSpatialFlow3 S A θ y))) := by
    intro θ
    dsimp [w']
    rw [euclidNorm3_expMatFin_mulVec_of_skew Ω_inf hskew (-θ)]
    let δv : Vec3 := fun k =>
      endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A θ y)) k.succ -
        (Ω_inf.mulVec (endSpatialFlow3 S A θ y)) k
    have hrad : R₀ ≤ euclidNorm3 (spatialProj4 (spacetimePoint4 0 (endSpatialFlow3 S A θ y))) := by
      rw [spatialProj4_spacetimePoint4]; exact le_of_lt (hstay_all θ).2
    have hcoord : ∀ k : Fin 3,
        |δv k| ≤ C_lim * (1 + Real.log (euclidNorm3 (endSpatialFlow3 S A θ y))) := fun k => by
      have hk := hlim (spacetimePoint4 0 (endSpatialFlow3 S A θ y)) hrad k
      rwa [spatialProj4_spacetimePoint4] at hk
    have hB_nn : 0 ≤ C_lim * (1 + Real.log (euclidNorm3 (endSpatialFlow3 S A θ y))) := by
      have hge1 : (1 : ℝ) ≤ euclidNorm3 (endSpatialFlow3 S A θ y) :=
        le_trans hR₀_ge1 (le_of_lt (hstay_all θ).2)
      exact mul_nonneg (le_of_lt hClim_pos) (by linarith [Real.log_nonneg hge1])
    have hsq : euclidNormSq3 δv ≤
        (3 * C_lim * (1 + Real.log (euclidNorm3 (endSpatialFlow3 S A θ y)))) ^ 2 := by
      unfold euclidNormSq3
      simp only [Fin.sum_univ_three]
      have h0 := sq_le_sq' (by linarith [(abs_le.mp (hcoord 0)).1]) (abs_le.mp (hcoord 0)).2
      have h1 := sq_le_sq' (by linarith [(abs_le.mp (hcoord 1)).1]) (abs_le.mp (hcoord 1)).2
      have h2 := sq_le_sq' (by linarith [(abs_le.mp (hcoord 2)).1]) (abs_le.mp (hcoord 2)).2
      nlinarith
    rw [← Real.sqrt_sq (by nlinarith [hB_nn] :
      0 ≤ 3 * C_lim * (1 + Real.log (euclidNorm3 (endSpatialFlow3 S A θ y))))]
    exact Real.sqrt_le_sqrt hsq
  -- Differentiate `f_sr(θ) := Real.sqrt (euclidNorm3 (w θ))`: `|f_sr'(θ)| ≤ 3 * C_lim`!
  let f_sr : ℝ → ℝ := fun θ => Real.sqrt (euclidNorm3 (w θ))
  have hfsr_hd : ∀ θ : ℝ,
      ∃ d : ℝ, HasDerivAt f_sr d θ ∧ |d| ≤ 3 * C_lim := by
    intro θ
    have hr_gt1 : (1 : ℝ) < euclidNorm3 (w θ) := by
      rw [hw_norm_eq]; exact lt_of_le_of_lt hR₀_ge1 (hstay_all θ).2
    have hr_pos : 0 < euclidNorm3 (w θ) := lt_trans zero_lt_one hr_gt1
    have hsq_pos : 0 < euclidNormSq3 (w θ) := by
      rw [← sq_euclidNorm3]; positivity
    have hsq_hd : HasDerivAt (fun τ => euclidNormSq3 (w τ))
        (∑ i : Fin 3, 2 * w θ i * w' θ i) θ := by
      unfold euclidNormSq3
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hmul : HasDerivAt (fun τ => w τ i * w τ i) (2 * w θ i * w' θ i) θ :=
        ((hw_hd θ i).mul (hw_hd θ i)).congr_deriv (by ring)
      simpa only [pow_two] using hmul
    have hnorm_hd : HasDerivAt (fun τ => euclidNorm3 (w τ))
        ((∑ i : Fin 3, 2 * w θ i * w' θ i) / (2 * euclidNorm3 (w θ))) θ := by
      unfold euclidNorm3
      exact (hsq_hd.sqrt (ne_of_gt hsq_pos))
    have hsr_hd : HasDerivAt f_sr
        (((∑ i : Fin 3, 2 * w θ i * w' θ i) / (2 * euclidNorm3 (w θ))) /
          (2 * Real.sqrt (euclidNorm3 (w θ)))) θ :=
      hnorm_hd.sqrt (ne_of_gt hr_pos)
    refine ⟨_, hsr_hd, ?_⟩
    -- Cauchy–Schwarz: `|∑ i, w θ i * w' θ i| ≤ euclidNorm3 (w θ) * euclidNorm3 (w' θ)`:
    have hcs : |∑ i : Fin 3, w θ i * w' θ i| ≤ euclidNorm3 (w θ) * euclidNorm3 (w' θ) := by
      have hnn : 0 ≤ euclidNorm3 (w θ) * euclidNorm3 (w' θ) :=
        mul_nonneg (le_of_lt hr_pos) (euclidNorm3_nonneg _)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, sq_euclidNorm3, sq_euclidNorm3]
      unfold euclidNormSq3
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (w θ 0 * w' θ 1 - w θ 1 * w' θ 0),
                 sq_nonneg (w θ 0 * w' θ 2 - w θ 2 * w' θ 0),
                 sq_nonneg (w θ 1 * w' θ 2 - w θ 2 * w' θ 1)]
    have hw'_sr : euclidNorm3 (w' θ) ≤ 6 * C_lim * Real.sqrt (euclidNorm3 (w θ)) := by
      have h1 := hw'_norm_le θ
      rw [← hw_norm_eq] at h1
      have h2 := one_add_log_le_two_sqrt (le_of_lt hr_gt1)
      nlinarith
    have hsimp :
        ((∑ i : Fin 3, 2 * w θ i * w' θ i) / (2 * euclidNorm3 (w θ))) /
          (2 * Real.sqrt (euclidNorm3 (w θ))) =
        (∑ i : Fin 3, w θ i * w' θ i) /
          (2 * euclidNorm3 (w θ) * Real.sqrt (euclidNorm3 (w θ))) := by
      have hsum2 : (∑ i : Fin 3, 2 * w θ i * w' θ i) = 2 * ∑ i : Fin 3, w θ i * w' θ i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum2]
      have hsr_pos : 0 < Real.sqrt (euclidNorm3 (w θ)) := Real.sqrt_pos.mpr hr_pos
      field_simp [ne_of_gt hr_pos, ne_of_gt hsr_pos]
    rw [hsimp, abs_div]
    have hden_pos : 0 < 2 * euclidNorm3 (w θ) * Real.sqrt (euclidNorm3 (w θ)) := by
      have hsr_pos : 0 < Real.sqrt (euclidNorm3 (w θ)) := Real.sqrt_pos.mpr hr_pos
      positivity
    rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    nlinarith
  -- Now prove the bounds for every `θ ∈ [0, 2π]`:
  have hy_norm_gt : R_traj < euclidNorm3 y :=
    euclidNorm3_gt_of_mem_exteriorBall3 (lt_trans hR₀_pos hRtraj_gt_R₀) hy
  have hy_sr_ge : 24 * Real.pi * C_lim + 2 ≤ Real.sqrt (euclidNorm3 y) := by
    have hsq : (24 * Real.pi * C_lim + 2) ^ 2 ≤ euclidNorm3 y :=
      le_trans (le_max_right _ _) (le_of_lt hy_norm_gt)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 24 * Real.pi * C_lim + 2)]
    exact Real.sqrt_le_sqrt hsq
  have hnorm_two : ∀ τ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A τ y) ∧
      euclidNorm3 (endSpatialFlow3 S A τ y) ≤ 2 * euclidNorm3 y := by
    intro τ hτ
    have habs_sr := abs_sub_le_of_deriv_le_on_Icc hτ.1
      (f := f_sr)
      (f' := fun s => Classical.choose (hfsr_hd s))
      (g := fun s => 3 * C_lim * s)
      (g' := fun _ => 3 * C_lim)
      (fun s _ => (Classical.choose_spec (hfsr_hd s)).1)
      (fun s _ => by simpa using (hasDerivAt_id s).const_mul (3 * C_lim))
      (fun s _ => (Classical.choose_spec (hfsr_hd s)).2)
    have hf0 : f_sr 0 = Real.sqrt (euclidNorm3 y) := by dsimp [f_sr]; rw [hw0]
    rw [hf0] at habs_sr
    have hdiff_le : |f_sr τ - Real.sqrt (euclidNorm3 y)| ≤ 6 * Real.pi * C_lim := by
      have : 3 * C_lim * τ - 3 * C_lim * 0 ≤ 6 * Real.pi * C_lim := by nlinarith [hτ.2]
      linarith
    have hquarter : 6 * Real.pi * C_lim ≤ (1 / 4 : ℝ) * Real.sqrt (euclidNorm3 y) := by
      linarith [Real.pi_pos]
    have hlo_sr : (3 / 4 : ℝ) * Real.sqrt (euclidNorm3 y) ≤ f_sr τ := by
      linarith [(abs_le.mp hdiff_le).1]
    have hhi_sr : f_sr τ ≤ (5 / 4 : ℝ) * Real.sqrt (euclidNorm3 y) := by
      linarith [(abs_le.mp hdiff_le).2]
    have hfsr_sq : (f_sr τ) ^ 2 = euclidNorm3 (endSpatialFlow3 S A τ y) := by
      dsimp [f_sr]; rw [hw_norm_eq, Real.sq_sqrt (euclidNorm3_nonneg _)]
    have hy_sq : (Real.sqrt (euclidNorm3 y)) ^ 2 = euclidNorm3 y :=
      Real.sq_sqrt (euclidNorm3_nonneg y)
    have hy_nn : 0 ≤ Real.sqrt (euclidNorm3 y) := Real.sqrt_nonneg _
    have hfsr_nn : 0 ≤ f_sr τ := Real.sqrt_nonneg _
    constructor
    · have h1 : ((3 / 4 : ℝ) * Real.sqrt (euclidNorm3 y)) ^ 2 ≤ (f_sr τ) ^ 2 := by
        nlinarith
      rw [hfsr_sq] at h1
      nlinarith [hy_sq]
    · have h2 : (f_sr τ) ^ 2 ≤ ((5 / 4 : ℝ) * Real.sqrt (euclidNorm3 y)) ^ 2 := by
        nlinarith
      rw [hfsr_sq] at h2
      nlinarith [hy_sq]
  intro θ hθ
  refine ⟨(hnorm_two θ hθ).1, (hnorm_two θ hθ).2, ?_⟩
  -- Bound `euclidNorm3 (endSpatialFlow3 S A θ y - expMatFin Ω_inf θ *ᵥ y) = euclidNorm3 (w θ - w 0)`:
  have hiso :
      euclidNorm3 (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y) =
        euclidNorm3 (w θ - w 0) := by
    rw [hw0, ← euclidNorm3_expMatFin_mulVec_of_skew Ω_inf hskew (-θ)
      (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y)]
    congr 1
    dsimp [w]
    ext i
    have hmul : (expMatFin Ω_inf (-θ)).mulVec ((expMatFin Ω_inf θ).mulVec y) = y := by
      rw [Matrix.mulVec_mulVec, expMatFin_neg_mul, Matrix.one_mulVec]
    have hsub : (expMatFin Ω_inf (-θ)).mulVec
        (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y) =
        (expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y) -
          (expMatFin Ω_inf (-θ)).mulVec ((expMatFin Ω_inf θ).mulVec y) :=
      Matrix.mulVec_sub _ _ _
    rw [hsub, hmul]
  rw [hiso]
  -- Coordinatewise bound `|w θ i - w 0 i| ≤ 6 * π * C_lim * (1 + log (2 ‖y‖))`:
  have hy_ge1 : (1 : ℝ) ≤ euclidNorm3 y :=
    le_trans hR₀_ge1 (le_of_lt (lt_trans hRtraj_gt_R₀ hy_norm_gt))
  have hy_pos : 0 < euclidNorm3 y := lt_of_lt_of_le zero_lt_one hy_ge1
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog_y_nn : 0 ≤ Real.log (euclidNorm3 y) := Real.log_nonneg hy_ge1
  have hcoord_diff : ∀ i : Fin 3,
      |w θ i - w 0 i| ≤
        6 * Real.pi * C_lim * (1 + Real.log 2) * (1 + Real.log (euclidNorm3 y)) := by
    intro i
    have habs_i := abs_sub_le_of_deriv_le_on_Icc hθ.1
      (f := fun τ => w τ i)
      (f' := fun τ => w' τ i)
      (g := fun τ => 3 * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)) * τ)
      (g' := fun _ => 3 * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)))
      (fun τ _ => hw_hd τ i)
      (fun τ _ => by
        simpa using (hasDerivAt_id τ).const_mul
          (3 * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y))))
      (fun τ hτ => by
        have hτ_Icc : τ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hτ.1, le_trans hτ.2 hθ.2⟩
        have h1 : |w' τ i| ≤ euclidNorm3 (w' τ) := by
          have hsq : (w' τ i) ^ 2 ≤ euclidNormSq3 (w' τ) := by
            unfold euclidNormSq3
            exact Finset.single_le_sum (fun j _ => sq_nonneg (w' τ j)) (Finset.mem_univ i)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        have h2 := hw'_norm_le τ
        have h3 : Real.log (euclidNorm3 (endSpatialFlow3 S A τ y)) ≤
            Real.log 2 + Real.log (euclidNorm3 y) := by
          have hpos_φ : 0 < euclidNorm3 (endSpatialFlow3 S A τ y) :=
            lt_trans hR₀_pos (hstay_all τ).2
          have hle_2y := (hnorm_two τ hτ_Icc).2
          calc Real.log (euclidNorm3 (endSpatialFlow3 S A τ y))
              ≤ Real.log (2 * euclidNorm3 y) := Real.log_le_log hpos_φ hle_2y
            _ = Real.log 2 + Real.log (euclidNorm3 y) :=
                Real.log_mul two_ne_zero (ne_of_gt hy_pos)
        nlinarith)
    have h1 : 3 * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)) * θ -
        3 * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)) * 0 ≤
        6 * Real.pi * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)) := by
      have : 0 ≤ 3 * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)) := by positivity
      nlinarith [hθ.2]
    have h2 : 1 + Real.log 2 + Real.log (euclidNorm3 y) ≤
        (1 + Real.log 2) * (1 + Real.log (euclidNorm3 y)) := by
      nlinarith
    have h3 : 6 * Real.pi * C_lim * (1 + Real.log 2 + Real.log (euclidNorm3 y)) ≤
        6 * Real.pi * C_lim * ((1 + Real.log 2) * (1 + Real.log (euclidNorm3 y))) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hsq_le : euclidNormSq3 (w θ - w 0) ≤
      (C_traj * (1 + Real.log (euclidNorm3 y))) ^ 2 := by
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three, Pi.sub_apply]
    have h0 := sq_le_sq' (by linarith [(abs_le.mp (hcoord_diff 0)).1])
      (abs_le.mp (hcoord_diff 0)).2
    have h1 := sq_le_sq' (by linarith [(abs_le.mp (hcoord_diff 1)).1])
      (abs_le.mp (hcoord_diff 1)).2
    have h2 := sq_le_sq' (by linarith [(abs_le.mp (hcoord_diff 2)).1])
      (abs_le.mp (hcoord_diff 2)).2
    dsimp [C_traj]
    have hK_nn : 0 ≤ 6 * Real.pi * C_lim * (1 + Real.log 2) * (1 + Real.log (euclidNorm3 y)) := by
      positivity
    nlinarith [Real.pi_pos]
  rw [← Real.sqrt_sq (mul_nonneg (le_of_lt hCtraj_pos) (by linarith))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Exact `2π`-periodicity of `expMatFin Ω_inf`: because `endSpatialFlow3 S A (2π) y = y` and
`‖y - expMatFin Ω_inf (2π) *ᵥ y‖ = O(1 + log ‖y‖)`, sending `‖y‖ → ∞` along each standard basis
ray forces `expMatFin Ω_inf (2 * Real.pi) = 1`. -/
lemma expMatFin_asymptotic_period_eq_one
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (C_lim : ℝ)
    (hClim_pos : 0 < C_lim) (hskew : Ω_inf.transpose = -Ω_inf)
    (hlim : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i : Fin 3,
        |endKillingVec4 S A x_end i.succ - (Ω_inf.mulVec (spatialProj4 x_end)) i| ≤
          C_lim * (1 + Real.log (euclidNorm3 (spatialProj4 x_end)))) :
    expMatFin Ω_inf (2 * Real.pi) = 1 := by
  obtain ⟨R_traj, C_traj, hRtraj_gt, hCtraj_pos, htraj⟩ :=
    endSpatialFlow3_trajectory_approx S A Ω_inf C_lim hClim_pos hskew hlim
  have hR₀_ge1 : (1 : ℝ) ≤ asymptoticKillingRadius S := asymptoticKillingRadius_ge_one S
  have hRtraj_pos : 0 < R_traj := lt_of_lt_of_le zero_lt_one (le_trans hR₀_ge1 (le_of_lt hRtraj_gt))
  ext i j
  rw [Matrix.one_apply]
  suffices h0 : |expMatFin Ω_inf (2 * Real.pi) i j - (if i = j then 1 else 0)| = 0 by
    have := abs_eq_zero.mp h0; linarith
  refine le_antisymm ?_ (abs_nonneg _)
  by_contra hpos
  push Not at hpos
  let ε : ℝ := |expMatFin Ω_inf (2 * Real.pi) i j - (if i = j then 1 else 0)|
  let t : ℝ := max (R_traj + 1) ((4 * C_traj / ε + 1) ^ 2)
  have ht_gt_traj : R_traj < t := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have ht_ge1 : (1 : ℝ) ≤ t := le_trans hR₀_ge1 (le_of_lt (lt_trans hRtraj_gt ht_gt_traj))
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  let y : Vec3 := t • basisVec3 j
  have hej_sq : euclidNormSq3 (basisVec3 j) = 1 := by
    unfold euclidNormSq3 basisVec3
    fin_cases j <;> simp
  have hy_norm : euclidNorm3 y = t := by
    dsimp [y]; unfold euclidNorm3
    rw [euclidNormSq3_smul, hej_sq, mul_one, Real.sqrt_sq (le_of_lt ht_pos)]
  have hy_mem : y ∈ exteriorBall3 R_traj := by
    change R_traj ^ 2 < euclidNormSq3 y
    rw [← sq_euclidNorm3, hy_norm]; nlinarith
  have hy_end : y ∈ exteriorBall3 S.R_end :=
    exteriorBall3_mono (le_of_lt S.R_end_pos)
      (le_of_lt (lt_trans (asymptoticKillingRadius_gt_R_end S) hRtraj_gt)) hy_mem
  have hb := ((htraj y hy_mem).2 (2 * Real.pi) ⟨by positivity, le_rfl⟩).2.2
  rw [endSpatialFlow3_period S A hy_end, hy_norm] at hb
  have hcoord :
      |(y - (expMatFin Ω_inf (2 * Real.pi)).mulVec y) i| ≤
        euclidNorm3 (y - (expMatFin Ω_inf (2 * Real.pi)).mulVec y) := by
    have hsq : ((y - (expMatFin Ω_inf (2 * Real.pi)).mulVec y) i) ^ 2 ≤
        euclidNormSq3 (y - (expMatFin Ω_inf (2 * Real.pi)).mulVec y) := by
      unfold euclidNormSq3
      exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hval :
      |(y - (expMatFin Ω_inf (2 * Real.pi)).mulVec y) i| = t * ε := by
    have hinner : y i - ((expMatFin Ω_inf (2 * Real.pi)).mulVec y) i =
        -t * (expMatFin Ω_inf (2 * Real.pi) i j - (if i = j then 1 else 0)) := by
      dsimp [y, basisVec3]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mulVec, dotProduct] <;> ring
    change |y i - ((expMatFin Ω_inf (2 * Real.pi)).mulVec y) i| = t * ε
    rw [hinner, abs_mul, abs_neg, abs_of_pos ht_pos]
  have hle1 : t * ε ≤ C_traj * (1 + Real.log t) := by
    rw [← hval]; exact le_trans hcoord hb
  have hle2 : C_traj * (1 + Real.log t) ≤ 2 * C_traj * Real.sqrt t := by
    have := one_add_log_le_two_sqrt ht_ge1
    nlinarith
  have hsr_ge : 4 * C_traj / ε + 1 ≤ Real.sqrt t := by
    have hsq : (4 * C_traj / ε + 1) ^ 2 ≤ t := le_max_right _ _
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * C_traj / ε + 1)]
    exact Real.sqrt_le_sqrt hsq
  have hsr_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have ht_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt (le_of_lt ht_pos)).symm
  have hle3 : Real.sqrt t * ε ≤ 2 * C_traj := by
    have : (Real.sqrt t * Real.sqrt t) * ε ≤ 2 * C_traj * Real.sqrt t := by
      rw [← ht_eq]; exact le_trans hle1 hle2
    nlinarith
  have hgt3 : 4 * C_traj < Real.sqrt t * ε := by
    have h1 : (4 * C_traj / ε + 1) * ε ≤ Real.sqrt t * ε :=
      mul_le_mul_of_nonneg_right hsr_ge (le_of_lt hpos)
    have hε_ne : ε ≠ 0 := ne_of_gt hpos
    have h2 : (4 * C_traj / ε + 1) * ε = 4 * C_traj + ε := by
      field_simp [hε_ne]
    linarith
  linarith

/-- If `rotMat3 (2 * π * ω_f) = 1` with `ω_f ≥ 0`, then `ω_f` is a natural number `ω_f = (m : ℝ)`. -/
lemma nat_freq_of_rotMat3_two_pi_eq_one {ω_f : ℝ} (hω_nn : 0 ≤ ω_f)
    (hrot : rotMat3 (2 * Real.pi * ω_f) = 1) :
    ∃ m : ℕ, ω_f = (m : ℝ) := by
  have hcos : Real.cos (2 * Real.pi * ω_f) = 1 := by
    have := congr_fun (congr_fun hrot 0) 0
    simpa [rotMat3, Matrix.one_apply] using this
  have hsin : Real.sin (2 * Real.pi * ω_f) = 0 := by
    have := congr_fun (congr_fun hrot 1) 0
    simpa [rotMat3, Matrix.one_apply] using this
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  rcases Int.even_or_odd k with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · push_cast at hk
    have hω_eq : ω_f = (z : ℝ) := by
      apply mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      linarith
    have hz_nn : 0 ≤ z := by
      have : (0 : ℝ) ≤ (z : ℝ) := by rw [← hω_eq]; exact hω_nn
      exact_mod_cast this
    refine ⟨z.toNat, ?_⟩
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hz_nn
    rw [hω_eq, hcast]
  · exfalso
    rw [← hk] at hcos
    push_cast at hcos
    have hrew : (2 * (z : ℝ) + 1) * Real.pi = Real.pi + (z : ℝ) * (2 * Real.pi) := by ring
    rw [hrew, Real.cos_add_int_mul_two_pi, Real.cos_pi] at hcos
    norm_num at hcos

/-! ### 3. Global outer Bochner map `Ψ_∞`, `DΨ_∞ = I₃ + O(‖y‖⁻¹)`, injectivity, & `ω = 1` -/

/-- Asymptotic `SO(3)` Bochner linearization map on the outer end chart:
`Ψ_∞(y) = (2π)⁻¹ ∫_0^{2π} expMatFin Ω_inf (-θ) *ᵥ endSpatialFlow3 S A θ y dθ`. -/
def asymptoticBochnerMap3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (y : Vec3) : Vec3 :=
  fun i =>
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y)) i

lemma contDiffOn_endSpatialFlow3_joint
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    {R_tr : ℝ} (hR_gt : S.R_end < R_tr)
    (hstay : ∀ θ : ℝ, ∀ y ∈ exteriorBall3 R_tr,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => endSpatialFlow3 S A p.1 p.2)
      ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_tr) := by
  have hsub_end : exteriorBall3 R_tr ⊆ exteriorBall3 S.R_end :=
    exteriorBall3_mono (le_of_lt S.R_end_pos) (le_of_lt hR_gt)
  have hΦ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => (p.1, S.Φ_end p.2))
      ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_tr) :=
    contDiff_fst.contDiffOn.prodMk
      (((contDiffOn_pi.mpr S.Φ_end_smooth).mono hsub_end).comp contDiff_snd.contDiffOn
        fun _ hp => hp.2)
  have hflow_cd : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => exteriorSpatialFlow3 S A p.1 (S.Φ_end p.2))
      ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_tr) :=
    (contDiffOn_exteriorSpatialFlow3 S A).comp hΦ_cd
      fun _ hp => ⟨trivial, S.Q_end_sub_Q (S.Φ_end_maps (hsub_end hp.2))⟩
  exact (contDiffOn_pi.mpr S.Φ_end_inv_smooth).comp hflow_cd fun p hp => hstay p.1 p.2 hp.2

lemma contDiffOn_asymptoticBochnerIntegrand3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ)
    {R_tr : ℝ} (hR_gt : S.R_end < R_tr)
    (hstay : ∀ θ : ℝ, ∀ y ∈ exteriorBall3 R_tr,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end) (i : Fin 3) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec3 => ((expMatFin Ω_inf (-p.1)).mulVec (endSpatialFlow3 S A p.1 p.2)) i)
      ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_tr) := by
  have hflow := contDiffOn_endSpatialFlow3_joint S A hR_gt hstay
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun p : ℝ × Vec3 => ∑ j : Fin 3, expMatFin Ω_inf (-p.1) i j * endSpatialFlow3 S A p.1 p.2 j)
    ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_tr)
  refine ContDiffOn.sum fun j _ => ?_
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => expMatFin Ω_inf (-p.1) i j) :=
    (contDiff_expMatFin_entry Ω_inf i j).comp contDiff_fst.neg
  have hfj : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => endSpatialFlow3 S A p.1 p.2 j)
      ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_tr) :=
    ((ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ).contDiff).comp_contDiffOn hflow
  exact hexp.contDiffOn.mul hfj

lemma contDiffOn_asymptoticBochnerMap3
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ)
    {R_tr : ℝ} (hR_gt : S.R_end < R_tr)
    (hstay : ∀ θ : ℝ, ∀ y ∈ exteriorBall3 R_tr,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end) :
    ContDiffOn ℝ (⊤ : ℕ∞) (asymptoticBochnerMap3 S A Ω_inf) (exteriorBall3 R_tr) := by
  refine contDiffOn_pi.mpr fun i => ?_
  unfold asymptoticBochnerMap3
  exact contDiffOn_const.mul
    (contDiffOn_top_intervalIntegral_fin (isOpen_exteriorBall3 R_tr)
      (contDiffOn_asymptoticBochnerIntegrand3 S A Ω_inf hR_gt hstay i) 0 (2 * Real.pi))

lemma asymptoticBochnerMap3_equivariant
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ)
    (hper_Ω : expMatFin Ω_inf (2 * Real.pi) = 1)
    {y : Vec3} (hy_end : y ∈ exteriorBall3 S.R_end)
    (hstay : ∀ θ : ℝ, exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end)
    (α : ℝ) :
    asymptoticBochnerMap3 S A Ω_inf (endSpatialFlow3 S A α y) =
      (expMatFin Ω_inf α).mulVec (asymptoticBochnerMap3 S A Ω_inf y) := by
  -- Smoothness/continuity of `g_j(θ) := ((expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y)) j`:
  let g_vec : ℝ → Vec3 := fun θ => (expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y)
  have hg_cont : ∀ j : Fin 3, Continuous (fun θ => g_vec θ j) := by
    intro j
    have hq_y : S.Φ_end y ∈ S.toExterior.Q := S.Q_end_sub_Q (S.Φ_end_maps hy_end)
    have hflow_c : Continuous (fun θ : ℝ => exteriorSpatialFlow3 S A θ (S.Φ_end y)) :=
      (contDiffOn_exteriorSpatialFlow3 S A).continuousOn.comp_continuous
        (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hq_y⟩
    have hφ_c : Continuous (fun θ : ℝ => endSpatialFlow3 S A θ y) :=
      (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn.comp_continuous hflow_c hstay
    change Continuous (fun θ : ℝ => ∑ k : Fin 3, expMatFin Ω_inf (-θ) j k * endSpatialFlow3 S A θ y k)
    refine continuous_finsetSum Finset.univ fun k _ => ?_
    exact ((contDiff_expMatFin_entry Ω_inf j k).continuous.comp continuous_neg).mul
      ((continuous_apply k).comp hφ_c)
  have hexp_neg_per : expMatFin Ω_inf (-(2 * Real.pi)) = 1 := by
    calc expMatFin Ω_inf (-(2 * Real.pi))
        = expMatFin Ω_inf (2 * Real.pi) * expMatFin Ω_inf (-(2 * Real.pi)) := by
          rw [hper_Ω, Matrix.one_mul]
      _ = 1 := expMatFin_mul_neg Ω_inf (2 * Real.pi)
  have hg_per : ∀ j : Fin 3, Function.Periodic (fun θ => g_vec θ j) (2 * Real.pi) := by
    intro j θ
    dsimp [g_vec]
    have h1 : -(θ + 2 * Real.pi) = -θ + -(2 * Real.pi) := by ring
    have h2 : expMatFin Ω_inf (-(θ + 2 * Real.pi)) = expMatFin Ω_inf (-θ) := by
      rw [h1, expMatFin_add, hexp_neg_per, Matrix.mul_one]
    have h3 : endSpatialFlow3 S A (θ + 2 * Real.pi) y = endSpatialFlow3 S A θ y := by
      rw [endSpatialFlow3_add S A θ (2 * Real.pi) hy_end
        (by rw [exteriorSpatialFlow3_period S A (S.Q_end_sub_Q (S.Φ_end_maps hy_end))]
            exact S.Φ_end_maps hy_end),
        endSpatialFlow3_period S A hy_end]
    rw [h2, h3]
  ext i
  unfold asymptoticBochnerMap3
  have hrew : ∀ θ : ℝ,
      ((expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ (endSpatialFlow3 S A α y))) i =
        ∑ j : Fin 3, expMatFin Ω_inf α i j * g_vec (θ + α) j := by
    intro θ
    rw [← endSpatialFlow3_add S A θ α hy_end (hstay α)]
    have hmat : expMatFin Ω_inf (-θ) = expMatFin Ω_inf α * expMatFin Ω_inf (-(θ + α)) := by
      rw [← expMatFin_add]; congr 1; ring
    rw [hmat, ← Matrix.mulVec_mulVec]
    rfl
  simp_rw [hrew]
  have hint_sum :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ j : Fin 3, expMatFin Ω_inf α i j * g_vec (θ + α) j) =
        ∑ j : Fin 3, expMatFin Ω_inf α i j * (∫ θ in (0 : ℝ)..(2 * Real.pi), g_vec (θ + α) j) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact intervalIntegral.integral_const_mul _ _
    · intro j _
      exact ((hg_cont j).comp (continuous_id.add continuous_const)).const_mul _
        |>.intervalIntegrable _ _
  rw [hint_sum, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral_periodic_add (hg_cont j) (hg_per j) α]
  change (2 * Real.pi)⁻¹ * (expMatFin Ω_inf α i j * ∫ t in (0 : ℝ)..(2 * Real.pi), g_vec t j) =
    expMatFin Ω_inf α i j * ((2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), g_vec t j)
  ring

lemma asymptoticBochnerMap3_sub_id_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (hskew : Ω_inf.transpose = -Ω_inf)
    {R_traj C_traj : ℝ} (hR_gt : S.R_end < R_traj) (hC_pos : 0 < C_traj)
    (hstay : ∀ y ∈ exteriorBall3 R_traj, ∀ θ : ℝ,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end)
    (htraj : ∀ y ∈ exteriorBall3 R_traj, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      euclidNorm3 (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y) ≤
        C_traj * (1 + Real.log (euclidNorm3 y))) :
    ∀ y ∈ exteriorBall3 R_traj,
      euclidNorm3 (asymptoticBochnerMap3 S A Ω_inf y - y) ≤
        3 * C_traj * (1 + Real.log (euclidNorm3 y)) := by
  intro y hy
  let g_vec : ℝ → Vec3 := fun θ => (expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y)
  have hg_cont : ∀ i : Fin 3, Continuous (fun θ => g_vec θ i) := fun i =>
    (contDiffOn_asymptoticBochnerIntegrand3 S A Ω_inf hR_gt
      (fun θ z hz => hstay z hz θ) i).continuousOn.comp_continuous
      (continuous_id.prodMk continuous_const) fun θ => ⟨trivial, hy⟩
  have hy_pos : 0 < euclidNorm3 y :=
    lt_trans S.R_end_pos (euclidNorm3_gt_of_mem_exteriorBall3 S.R_end_pos
      (exteriorBall3_mono (le_of_lt S.R_end_pos) (le_of_lt hR_gt) hy))
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hB_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      euclidNorm3 (g_vec θ - y) ≤ C_traj * (1 + Real.log (euclidNorm3 y)) := by
    intro θ hθ
    dsimp [g_vec]
    have hiso : euclidNorm3 ((expMatFin Ω_inf (-θ)).mulVec (endSpatialFlow3 S A θ y) - y) =
        euclidNorm3 (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y) := by
      rw [← euclidNorm3_expMatFin_mulVec_of_skew Ω_inf hskew (-θ)
        (endSpatialFlow3 S A θ y - (expMatFin Ω_inf θ).mulVec y)]
      congr 1
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, expMatFin_neg_mul, Matrix.one_mulVec]
    rw [hiso]; exact htraj y hy θ hθ
  have hB_nn : 0 ≤ C_traj * (1 + Real.log (euclidNorm3 y)) :=
    le_trans (euclidNorm3_nonneg _) (hB_le 0 ⟨le_rfl, le_of_lt hpi_pos⟩)
  have hcoord : ∀ i : Fin 3,
      |asymptoticBochnerMap3 S A Ω_inf y i - y i| ≤
        C_traj * (1 + Real.log (euclidNorm3 y)) := by
    intro i
    have hconst_int : y i = (2 * Real.pi)⁻¹ * ∫ _θ in (0 : ℝ)..(2 * Real.pi), y i := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [ne_of_gt hpi_pos]
    have hdiff_eq : asymptoticBochnerMap3 S A Ω_inf y i - y i =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), (g_vec θ i - y i) := by
      unfold asymptoticBochnerMap3
      conv_lhs => rhs; rw [hconst_int]
      rw [← mul_sub, ← intervalIntegral.integral_sub
        ((hg_cont i).intervalIntegrable _ _) intervalIntegrable_const]
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hpi_pos)]
    have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi),
        ‖g_vec θ i - y i‖ ≤ C_traj * (1 + Real.log (euclidNorm3 y)) := by
      intro θ hθ
      rw [uIoc_of_le (le_of_lt hpi_pos)] at hθ
      rw [Real.norm_eq_abs]
      have hc : |g_vec θ i - y i| ≤ euclidNorm3 (g_vec θ - y) := by
        have hsq : ((g_vec θ - y) i) ^ 2 ≤ euclidNormSq3 (g_vec θ - y) := by
          unfold euclidNormSq3
          exact Finset.single_le_sum (f := fun j : Fin 3 => ((g_vec θ - y) j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      exact le_trans hc (hB_le θ ⟨le_of_lt hθ.1, hθ.2⟩)
    have hint_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), (g_vec θ i - y i)| ≤
        (C_traj * (1 + Real.log (euclidNorm3 y))) * |(2 * Real.pi) - 0| := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      simpa only [Real.norm_eq_abs] using h1
    rw [sub_zero, abs_of_pos hpi_pos] at hint_le
    calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), (g_vec θ i - y i)|
        ≤ (2 * Real.pi)⁻¹ * ((C_traj * (1 + Real.log (euclidNorm3 y))) * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = C_traj * (1 + Real.log (euclidNorm3 y)) := by field_simp [ne_of_gt hpi_pos]
  have hsq : euclidNormSq3 (asymptoticBochnerMap3 S A Ω_inf y - y) ≤
      (3 * C_traj * (1 + Real.log (euclidNorm3 y))) ^ 2 := by
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three, Pi.sub_apply]
    have h0 := sq_le_sq' (by linarith [(abs_le.mp (hcoord 0)).1]) (abs_le.mp (hcoord 0)).2
    have h1 := sq_le_sq' (by linarith [(abs_le.mp (hcoord 1)).1]) (abs_le.mp (hcoord 1)).2
    have h2 := sq_le_sq' (by linarith [(abs_le.mp (hcoord 2)).1]) (abs_le.mp (hcoord 2)).2
    nlinarith
  rw [← Real.sqrt_sq (by nlinarith [hB_nn] : 0 ≤ 3 * C_traj * (1 + Real.log (euclidNorm3 y)))]
  exact Real.sqrt_le_sqrt hsq

/-- Jacobian `DΨ_∞(y) = I₃ + O(‖y‖⁻¹)` on `exteriorBall3 R_D`: differentiates `endSpatialFlow3`
with respect to `y` via 4D Schwarz symmetry `pderiv4_comm` on `spacetimePoint4 θ y` and bootstraps
the linear variation `expMatFin Ω_inf (-θ) *ᵥ D_y φ_end(θ, y) v - v` on compact `[0, 2π]`. -/
lemma fderiv_asymptoticBochnerMap3_sub_id_bound
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (C_lim : ℝ)
    (hClim_pos : 0 < C_lim) (hskew : Ω_inf.transpose = -Ω_inf)
    (hΩ_deriv : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          C_lim / euclidNorm3 (spatialProj4 x_end))
    {R_traj : ℝ} (hRtraj_gt : asymptoticKillingRadius S < R_traj)
    (hstay : ∀ y ∈ exteriorBall3 R_traj, ∀ θ : ℝ,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end ∧
      asymptoticKillingRadius S < euclidNorm3 (endSpatialFlow3 S A θ y))
    (hnorm_lo : ∀ y ∈ exteriorBall3 R_traj, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      (1 / 2 : ℝ) * euclidNorm3 y ≤ euclidNorm3 (endSpatialFlow3 S A θ y)) :
    let R_D : ℝ := max (R_traj + 1) (648 * Real.pi * C_lim + 2)
    let C_D : ℝ := 648 * Real.pi * C_lim + 1
    R_traj < R_D ∧ 0 < C_D ∧
    ∀ y ∈ exteriorBall3 R_D, ∀ v : Vec3,
      euclidNorm3 (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y v - v) ≤
        (C_D / euclidNorm3 y) * euclidNorm3 v := by
  intro R_D C_D
  have hRD_gt_traj : R_traj < R_D := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hCD_pos : 0 < C_D := by dsimp [C_D]; positivity
  refine ⟨hRD_gt_traj, hCD_pos, ?_⟩
  have hR₀_gt_end : S.R_end < asymptoticKillingRadius S := asymptoticKillingRadius_gt_R_end S
  have hRtraj_gt_end : S.R_end < R_traj := lt_trans hR₀_gt_end hRtraj_gt
  have hRtraj_pos : 0 < R_traj := lt_trans S.R_end_pos hRtraj_gt_end
  -- Embed `(θ, y)` into `W₄ := stationaryCylinder4 (exteriorBall3 R_traj)`:
  let W₄ : Set Vec4 := stationaryCylinder4 (exteriorBall3 R_traj)
  have hW₄_open : IsOpen W₄ := isOpen_stationaryCylinder4 (isOpen_exteriorBall3 R_traj)
  let Φ₄ : Fin 3 → Vec4 → ℝ := fun j z => endSpatialFlow3 S A (z 0) (spatialProj4 z) j
  have hΦ₄_cd : ∀ j : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (Φ₄ j) W₄ := by
    intro j
    have hflow := contDiffOn_endSpatialFlow3_joint S A hRtraj_gt_end (fun θ z hz => (hstay z hz θ).1)
    have hlift : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 0, spatialProj4 z)) :=
      (coordCLM4 0).contDiff.prodMk contDiff_spatialProj4
    exact (((ContinuousLinearMap.proj j : Vec3 →L[ℝ] ℝ).contDiff).comp_contDiffOn hflow).comp
      hlift.contDiffOn fun z hz => ⟨trivial, hz⟩
  have hp0_Φ₄ : ∀ j : Fin 3, ∀ z ∈ W₄,
      pderiv4 0 (Φ₄ j) z =
        endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A (z 0) (spatialProj4 z))) j.succ := by
    intro j z hz
    have hy_end : spatialProj4 z ∈ exteriorBall3 S.R_end :=
      exteriorBall3_mono (le_of_lt S.R_end_pos) (le_of_lt hRtraj_gt_end) hz
    have hd_z : DifferentiableAt ℝ (Φ₄ j) z :=
      (((hΦ₄_cd j).contDiffAt (hW₄_open.mem_nhds hz)).of_le (by simp)).differentiableAt one_ne_zero
    have hf_z : HasFDerivAt (Φ₄ j) (fderiv ℝ (Φ₄ j) z) (z + (0 : ℝ) • basisVec4 0) := by
      rw [zero_smul, add_zero]; exact hd_z.hasFDerivAt
    have hd1 := hf_z.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 z 0 0)
    have hfn : (Φ₄ j ∘ fun t : ℝ => z + t • basisVec4 0) =
        fun t : ℝ => endSpatialFlow3 S A (z 0 + t) (spatialProj4 z) j := by
      ext t; dsimp only [Function.comp_def, Φ₄]
      have hsp : spatialProj4 (z + t • basisVec4 0) = spatialProj4 z := by
        ext k; simp [spatialProj4, basisVec4_apply]
      have hz0 : (z + t • basisVec4 0) 0 = z 0 + t := by simp [basisVec4_apply]
      rw [hsp, hz0]
    rw [hfn] at hd1
    have hd2 : HasDerivAt (fun t : ℝ => endSpatialFlow3 S A (z 0 + t) (spatialProj4 z) j)
        (endKillingVec4 S A (spacetimePoint4 0 (endSpatialFlow3 S A (z 0) (spatialProj4 z))) j.succ) 0 := by
      have hsh : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z 0)
      have h0 : z 0 + (0 : ℝ) = z 0 := add_zero _
      have hd_at := hasDerivAt_endSpatialFlow3_coord S A (z 0 + 0) hy_end
        (by rw [h0]; exact (hstay (spatialProj4 z) hz (z 0)).1) j
      have hcomp := hd_at.comp (0 : ℝ) hsh
      rw [h0, mul_one] at hcomp
      exact hcomp
    exact hd1.unique hd2
  -- Now take `y₀ ∈ exteriorBall3 R_D` and `v : Vec3`:
  intro y₀ hy₀ v
  have hy₀_traj : y₀ ∈ exteriorBall3 R_traj :=
    exteriorBall3_mono (le_of_lt hRtraj_pos) (le_of_lt hRD_gt_traj) hy₀
  have hy₀_norm_gt : R_D < euclidNorm3 y₀ :=
    euclidNorm3_gt_of_mem_exteriorBall3 (lt_trans hRtraj_pos hRD_gt_traj) hy₀
  have hy₀_pos : 0 < euclidNorm3 y₀ := lt_trans (lt_trans hRtraj_pos hRD_gt_traj) hy₀_norm_gt
  have hy₀_end : y₀ ∈ exteriorBall3 S.R_end :=
    exteriorBall3_mono (le_of_lt S.R_end_pos) (le_of_lt hRtraj_gt_end) hy₀_traj
  -- Define `Dφ_v(θ) : Vec3 := fun j => ∑ m : Fin 3, v m * pderiv4 m.succ (Φ₄ j) (spacetimePoint4 θ y₀)`:
  let Dφ_v : ℝ → Vec3 := fun θ j =>
    ∑ m : Fin 3, v m * pderiv4 m.succ (Φ₄ j) (spacetimePoint4 θ y₀)
  have hDφ_0 : Dφ_v 0 = v := by
    ext j
    dsimp [Dφ_v]
    have hpm : ∀ m : Fin 3, pderiv4 m.succ (Φ₄ j) (spacetimePoint4 0 y₀) =
        if j = m then 1 else 0 := by
      intro m
      have hz0 : spacetimePoint4 0 y₀ ∈ W₄ := by
        change spatialProj4 (spacetimePoint4 0 y₀) ∈ exteriorBall3 R_traj
        rwa [spatialProj4_spacetimePoint4]
      have hd_z : DifferentiableAt ℝ (Φ₄ j) (spacetimePoint4 0 y₀) :=
        (((hΦ₄_cd j).contDiffAt (hW₄_open.mem_nhds hz0)).of_le (by simp)).differentiableAt one_ne_zero
      have hf_z : HasFDerivAt (Φ₄ j) (fderiv ℝ (Φ₄ j) (spacetimePoint4 0 y₀))
          (spacetimePoint4 0 y₀ + (0 : ℝ) • basisVec4 m.succ) := by
        rw [zero_smul, add_zero]; exact hd_z.hasFDerivAt
      have hd1 := hf_z.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (spacetimePoint4 0 y₀) m.succ 0)
      have hev : (Φ₄ j ∘ fun t : ℝ => spacetimePoint4 0 y₀ + t • basisVec4 m.succ) =ᶠ[nhds 0]
          fun t : ℝ => y₀ j + t * (if j = m then 1 else 0) := by
        have hcont : Continuous (fun t : ℝ => y₀ + t • basisVec3 m) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hnhds : ∀ᶠ t in nhds (0 : ℝ), y₀ + t • basisVec3 m ∈ exteriorBall3 S.R_end :=
          hcont.continuousAt.preimage_mem_nhds
            (by simpa using (isOpen_exteriorBall3 S.R_end).mem_nhds hy₀_end)
        filter_upwards [hnhds] with t ht
        dsimp only [Function.comp_def, Φ₄]
        have hz0_t : (spacetimePoint4 0 y₀ + t • basisVec4 m.succ) 0 = 0 := by
          simp [spacetimePoint4, basisVec4_apply, (Fin.succ_ne_zero m).symm]
        have hsp_t : spatialProj4 (spacetimePoint4 0 y₀ + t • basisVec4 m.succ) =
            y₀ + t • basisVec3 m := by
          ext k; simp [spatialProj4, spacetimePoint4, basisVec4_apply, basisVec3, eq_comm]
        rw [hz0_t, hsp_t, endSpatialFlow3_zero S A ht]
        simp [basisVec3]
      have hd2 : HasDerivAt (fun t : ℝ => y₀ j + t * (if j = m then 1 else 0))
          (if j = m then 1 else 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = m then (1 : ℝ) else 0)).const_add (y₀ j)
      exact (hd1.congr_of_eventuallyEq hev.symm).unique hd2
    simp [hpm]
  -- Evolution equation for `Dφ_v(θ)`:
  have hDφ_hd : ∀ θ : ℝ, ∀ j : Fin 3,
      HasDerivAt (fun τ => Dφ_v τ j)
        (∑ k : Fin 3,
          pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
            (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) * Dφ_v θ k) θ := by
    intro θ j
    have hz_θ : spacetimePoint4 θ y₀ ∈ W₄ := by
      change spatialProj4 (spacetimePoint4 θ y₀) ∈ exteriorBall3 R_traj
      rwa [spatialProj4_spacetimePoint4]
    have hsum : HasDerivAt (fun τ => ∑ m : Fin 3, v m * pderiv4 m.succ (Φ₄ j) (spacetimePoint4 τ y₀))
        (∑ m : Fin 3, v m * pderiv4 0 (pderiv4 m.succ (Φ₄ j)) (spacetimePoint4 θ y₀)) θ := by
      refine HasDerivAt.fun_sum fun m _ => ?_
      have hpm_cd : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 m.succ (Φ₄ j)) W₄ :=
        contDiffOn_pderiv4_top m.succ hW₄_open (hΦ₄_cd j)
      have hpm_d : DifferentiableAt ℝ (pderiv4 m.succ (Φ₄ j)) (spacetimePoint4 θ y₀) :=
        ((hpm_cd.contDiffAt (hW₄_open.mem_nhds hz_θ)).of_le (by simp)).differentiableAt one_ne_zero
      have hsh : HasDerivAt (fun τ : ℝ => spacetimePoint4 θ y₀ + (τ - θ) • basisVec4 0)
          (basisVec4 0) θ := by
        have h1 : HasDerivAt (fun τ : ℝ => τ - θ) 1 θ := by simpa using (hasDerivAt_id θ).sub_const θ
        simpa using (h1.smul_const (basisVec4 0)).const_add (spacetimePoint4 θ y₀)
      have h0 : spacetimePoint4 θ y₀ + (θ - θ) • basisVec4 0 = spacetimePoint4 θ y₀ := by simp
      have hf : HasFDerivAt (pderiv4 m.succ (Φ₄ j))
          (fderiv ℝ (pderiv4 m.succ (Φ₄ j)) (spacetimePoint4 θ y₀))
          (spacetimePoint4 θ y₀ + (θ - θ) • basisVec4 0) := by
        rw [h0]; exact hpm_d.hasFDerivAt
      have hd1 := hf.comp_hasDerivAt θ hsh
      have hfn : ((pderiv4 m.succ (Φ₄ j)) ∘
          fun τ : ℝ => spacetimePoint4 θ y₀ + (τ - θ) • basisVec4 0) =
          fun τ : ℝ => pderiv4 m.succ (Φ₄ j) (spacetimePoint4 τ y₀) := by
        ext τ; dsimp only [Function.comp_def]
        congr 1; ext μ; refine Fin.cases ?_ ?_ μ
        · simp [spacetimePoint4, basisVec4_apply]
        · intro k; simp [spacetimePoint4, basisVec4_apply]
      rw [hfn] at hd1
      exact hd1.const_mul (v m)
    -- Apply Schwarz symmetry `pderiv4_comm 0 m.succ` and chain rule on `pderiv4 0 (Φ₄ j)`:
    convert hsum using 1
    have hcomm_each : ∀ m : Fin 3,
        pderiv4 0 (pderiv4 m.succ (Φ₄ j)) (spacetimePoint4 θ y₀) =
          ∑ k : Fin 3,
            pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
              (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) *
              pderiv4 m.succ (Φ₄ k) (spacetimePoint4 θ y₀) := by
      intro m
      have hcd2 : ContDiffAt ℝ 2 (Φ₄ j) (spacetimePoint4 θ y₀) :=
        ((hΦ₄_cd j).contDiffAt (hW₄_open.mem_nhds hz_θ)).of_le (by simp)
      rw [pderiv4_comm 0 m.succ hcd2]
      have hev : pderiv4 0 (Φ₄ j) =ᶠ[nhds (spacetimePoint4 θ y₀)]
          fun z => endKillingVec4 S A (spacetimePoint4 0 (fun k => Φ₄ k z)) j.succ := by
        filter_upwards [hW₄_open.mem_nhds hz_θ] with z hz
        exact hp0_Φ₄ j z hz
      rw [pderiv4_eq_of_eventuallyEq hev m.succ]
      -- Chain rule for `(fun z => Z (spacetimePoint4 0 (fun k => Φ₄ k z)) j.succ)` along `basisVec4 m.succ`:
      let gZ : Vec4 → ℝ := fun w => endKillingVec4 S A w j.succ
      let Ψ_inner : Vec4 → Vec4 := fun z => spacetimePoint4 0 (fun k => Φ₄ k z)
      have hw_mem : Ψ_inner (spacetimePoint4 θ y₀) ∈
          stationaryCylinder4 (exteriorBall3 S.R_end) := by
        change spatialProj4 (Ψ_inner (spacetimePoint4 θ y₀)) ∈ exteriorBall3 S.R_end
        rw [spatialProj4_spacetimePoint4]
        have hfn_eq : (fun k => Φ₄ k (spacetimePoint4 θ y₀)) = endSpatialFlow3 S A θ y₀ := by
          ext k; dsimp [Φ₄]; rw [spatialProj4_spacetimePoint4]
        rw [hfn_eq]
        exact S.Φ_end_inv_maps (hstay y₀ hy₀_traj θ).1
      have hgZ_d : DifferentiableAt ℝ gZ (Ψ_inner (spacetimePoint4 θ y₀)) :=
        ((((isKillingField4_endKillingVec4 S A).smooth j.succ).contDiffAt
          ((isOpen_stationaryCylinder4 (isOpen_exteriorBall3 S.R_end)).mem_nhds hw_mem)).of_le
            (by simp)).differentiableAt one_ne_zero
      have hΨ_coord_d : ∀ μ : Fin 4, DifferentiableAt ℝ (fun z => Ψ_inner z μ) (spacetimePoint4 θ y₀) := by
        intro μ
        refine Fin.cases ?_ ?_ μ
        · exact differentiableAt_const 0
        · intro k
          exact (((hΦ₄_cd k).contDiffAt (hW₄_open.mem_nhds hz_θ)).of_le
            (by simp)).differentiableAt one_ne_zero
      have hΨ_d : DifferentiableAt ℝ Ψ_inner (spacetimePoint4 θ y₀) :=
        differentiableAt_pi.mpr hΨ_coord_d
      change fderiv ℝ (gZ ∘ Ψ_inner) (spacetimePoint4 θ y₀) (basisVec4 m.succ) = _
      rw [fderiv_comp _ hgZ_d hΨ_d, ContinuousLinearMap.comp_apply]
      have hvec_Ψ : fderiv ℝ Ψ_inner (spacetimePoint4 θ y₀) (basisVec4 m.succ) =
          ∑ k : Fin 3, (pderiv4 m.succ (Φ₄ k) (spacetimePoint4 θ y₀)) • basisVec4 k.succ := by
        ext μ
        have hlhs : (fderiv ℝ Ψ_inner (spacetimePoint4 θ y₀) (basisVec4 m.succ)) μ =
            pderiv4 m.succ (fun z => Ψ_inner z μ) (spacetimePoint4 θ y₀) := by
          change ((coordCLM4 μ).comp (fderiv ℝ Ψ_inner (spacetimePoint4 θ y₀))) (basisVec4 m.succ) = _
          rw [← ((coordCLM4 μ).hasFDerivAt.comp _ hΨ_d.hasFDerivAt).fderiv]
          rfl
        rw [hlhs]
        refine Fin.cases ?_ ?_ μ
        · dsimp only [Ψ_inner, spacetimePoint4]
          simp [pderiv4_const, Finset.sum_apply, basisVec4_apply, (Fin.succ_ne_zero _).symm]
        · intro k
          dsimp only [Ψ_inner, spacetimePoint4]
          simp [Finset.sum_apply, basisVec4_apply]
      rw [hvec_Ψ, map_sum]
      have hfn_eq : Ψ_inner (spacetimePoint4 θ y₀) =
          spacetimePoint4 0 (endSpatialFlow3 S A θ y₀) := by
        ext μ; refine Fin.cases rfl (fun k => ?_) μ
        dsimp [Ψ_inner, Φ₄, spacetimePoint4]; rw [spatialProj4_spacetimePoint4]
      rw [hfn_eq]
      refine Finset.sum_congr rfl fun k _ => by
        rw [ContinuousLinearMap.map_smul, smul_eq_mul]
        change pderiv4 m.succ (Φ₄ k) (spacetimePoint4 θ y₀) *
          pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
            (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) = _
        ring
    dsimp [Dφ_v]
    calc ∑ k : Fin 3,
          pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
            (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) *
            (∑ m : Fin 3, v m * pderiv4 m.succ (Φ₄ k) (spacetimePoint4 θ y₀))
        = ∑ m : Fin 3, v m *
            (∑ k : Fin 3,
              pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
                (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) *
                pderiv4 m.succ (Φ₄ k) (spacetimePoint4 θ y₀)) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ m : Fin 3, v m * pderiv4 0 (pderiv4 m.succ (Φ₄ j)) (spacetimePoint4 θ y₀) := by
          refine Finset.sum_congr rfl fun m _ => by rw [hcomm_each m]
  -- Define `ξ(θ) := (expMatFin Ω_inf (-θ)).mulVec (Dφ_v θ) - v`:
  let ξ : ℝ → Vec3 := fun θ => (expMatFin Ω_inf (-θ)).mulVec (Dφ_v θ) - v
  have hξ0 : ξ 0 = 0 := by
    dsimp [ξ]; rw [neg_zero, expMatFin_zero, Matrix.one_mulVec, hDφ_0, sub_self]
  let ξ' : ℝ → Vec3 := fun θ =>
    (expMatFin Ω_inf (-θ)).mulVec
      (fun j => ∑ k : Fin 3,
        (pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
          (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) - Ω_inf j k) * Dφ_v θ k)
  have hξ_hd : ∀ θ : ℝ, ∀ i : Fin 3, HasDerivAt (fun τ => ξ τ i) (ξ' θ i) θ := by
    intro θ i
    have hsum : HasDerivAt
        (fun τ => (∑ j : Fin 3, expMatFin Ω_inf (-τ) i j * Dφ_v τ j) - v i)
        (∑ j : Fin 3,
          (((∑ k : Fin 3, expMatFin Ω_inf (-θ) i k * Ω_inf k j) * (-1)) * Dφ_v θ j +
            expMatFin Ω_inf (-θ) i j *
              (∑ k : Fin 3,
                pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
                  (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) * Dφ_v θ k))) θ := by
      refine (HasDerivAt.fun_sum fun j _ => ?_).sub_const (v i)
      have hneg : HasDerivAt (fun τ : ℝ => -τ) (-1) θ := (hasDerivAt_id θ).neg
      have hexp : HasDerivAt (fun τ => expMatFin Ω_inf (-τ) i j)
          ((∑ k : Fin 3, expMatFin Ω_inf (-θ) i k * Ω_inf k j) * (-1)) θ := by
        simpa only [Function.comp_def] using
          (hasDerivAt_expMatFin_entry_right Ω_inf (-θ) i j).comp θ hneg
      exact hexp.mul (hDφ_hd θ j)
    have hfn : (fun τ => ξ τ i) =
        fun τ => (∑ j : Fin 3, expMatFin Ω_inf (-τ) i j * Dφ_v τ j) - v i := by
      ext τ; rfl
    rw [hfn]
    convert hsum using 1
    dsimp only [ξ', Matrix.mulVec, dotProduct]
    simp only [Fin.sum_univ_three]
    ring
  have hξ'_le : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      euclidNorm3 (ξ' θ) ≤
        (18 * C_lim / euclidNorm3 y₀) * (euclidNorm3 (ξ θ) + euclidNorm3 v) := by
    intro θ hθ
    dsimp [ξ']
    rw [euclidNorm3_expMatFin_mulVec_of_skew Ω_inf hskew (-θ)]
    have hDφ_norm : euclidNorm3 (Dφ_v θ) ≤ euclidNorm3 (ξ θ) + euclidNorm3 v := by
      have heq : Dφ_v θ = (expMatFin Ω_inf θ).mulVec (ξ θ + v) := by
        dsimp [ξ]
        rw [sub_add_cancel, Matrix.mulVec_mulVec, expMatFin_mul_neg, Matrix.one_mulVec]
      rw [heq, euclidNorm3_expMatFin_mulVec_of_skew Ω_inf hskew θ]
      exact euclidNorm3_add_le _ _
    have hDφ_coord : ∀ k : Fin 3, |Dφ_v θ k| ≤ euclidNorm3 (ξ θ) + euclidNorm3 v := fun k => by
      have hsq : (Dφ_v θ k) ^ 2 ≤ euclidNormSq3 (Dφ_v θ) := by
        unfold euclidNormSq3
        exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ k)
      have h1 : |Dφ_v θ k| ≤ euclidNorm3 (Dφ_v θ) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      exact le_trans h1 hDφ_norm
    have hrad : asymptoticKillingRadius S ≤
        euclidNorm3 (spatialProj4 (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀))) := by
      rw [spatialProj4_spacetimePoint4]
      exact le_of_lt (hstay y₀ hy₀_traj θ).2
    have hlo := hnorm_lo y₀ hy₀_traj θ hθ
    have hΔ_le : ∀ j k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
          (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) - Ω_inf j k| ≤
        2 * C_lim / euclidNorm3 y₀ := by
      intro j k
      have h1 := hΩ_deriv (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) hrad j k
      rw [spatialProj4_spacetimePoint4] at h1
      have h2 : C_lim / euclidNorm3 (endSpatialFlow3 S A θ y₀) ≤
          C_lim / ((1 / 2 : ℝ) * euclidNorm3 y₀) :=
        div_le_div_of_nonneg_left (le_of_lt hClim_pos) (by positivity) hlo
      have h3 : C_lim / ((1 / 2 : ℝ) * euclidNorm3 y₀) = 2 * C_lim / euclidNorm3 y₀ := by ring
      linarith
    let B : ℝ := (2 * C_lim / euclidNorm3 y₀) * (euclidNorm3 (ξ θ) + euclidNorm3 v)
    have hB_nn : 0 ≤ B :=
      mul_nonneg (by positivity) (add_nonneg (euclidNorm3_nonneg _) (euclidNorm3_nonneg _))
    have hrow : ∀ j : Fin 3,
        |∑ k : Fin 3,
          (pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
            (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) - Ω_inf j k) * Dφ_v θ k| ≤ 3 * B := by
      intro j
      calc |∑ k : Fin 3,
              (pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
                (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) - Ω_inf j k) * Dφ_v θ k|
          ≤ ∑ k : Fin 3,
              |(pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
                (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) - Ω_inf j k) * Dφ_v θ k| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin 3, B :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul]
              exact mul_le_mul (hΔ_le j k) (hDφ_coord k) (abs_nonneg _) (by positivity)
        _ = 3 * B := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp only [nsmul_eq_mul, Nat.cast_ofNat]
    let r_vec : Vec3 := fun j => ∑ k : Fin 3,
      (pderiv4 k.succ (fun z => endKillingVec4 S A z j.succ)
        (spacetimePoint4 0 (endSpatialFlow3 S A θ y₀)) - Ω_inf j k) * Dφ_v θ k
    have hsq_le : euclidNormSq3 r_vec ≤ (9 * B) ^ 2 := by
      have h3B_nn : 0 ≤ 3 * B := by positivity
      have h0 : (r_vec 0) ^ 2 ≤ (3 * B) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h3B_nn]; exact hrow 0)
      have h1 : (r_vec 1) ^ 2 ≤ (3 * B) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h3B_nn]; exact hrow 1)
      have h2 : (r_vec 2) ^ 2 ≤ (3 * B) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg h3B_nn]; exact hrow 2)
      have hexp : euclidNormSq3 r_vec = (r_vec 0) ^ 2 + (r_vec 1) ^ 2 + (r_vec 2) ^ 2 := by
        unfold euclidNormSq3; simp only [Fin.sum_univ_three]
      rw [hexp]
      nlinarith only [h0, h1, h2, hB_nn]
    have h9B : 9 * B = (18 * C_lim / euclidNorm3 y₀) * (euclidNorm3 (ξ θ) + euclidNorm3 v) := by
      dsimp [B]; ring
    rw [← h9B, ← Real.sqrt_sq (by positivity : 0 ≤ 9 * B)]
    exact Real.sqrt_le_sqrt hsq_le
  -- Maximize continuous `θ ↦ euclidNorm3 (ξ θ)` on compact `[0, 2π]`:
  have hξ_cont : Continuous ξ :=
    continuous_pi fun i => (fun θ => (hξ_hd θ i).continuousAt) |> continuous_iff_continuousAt.mpr
  obtain ⟨θ_max, hθ_max_mem, hθ_max_ge⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) (2 * Real.pi))).exists_isMaxOn
      ⟨(0 : ℝ), ⟨le_rfl, by positivity⟩⟩
      (continuous_euclidNorm3.comp hξ_cont).continuousOn
  let M_max : ℝ := euclidNorm3 (ξ θ_max)
  have hM_nn : 0 ≤ M_max := euclidNorm3_nonneg _
  have hcoord_max : ∀ i : Fin 3,
      |ξ θ_max i| ≤
        (36 * Real.pi * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v) := by
    intro i
    have habs_i := abs_sub_le_of_deriv_le_on_Icc hθ_max_mem.1
      (f := fun τ => ξ τ i)
      (f' := fun τ => ξ' τ i)
      (g := fun τ => ((18 * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v)) * τ)
      (g' := fun _ => (18 * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v))
      (fun τ _ => hξ_hd τ i)
      (fun τ _ => by
        simpa using (hasDerivAt_id τ).const_mul
          ((18 * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v)))
      (fun τ hτ => by
        have hτ_Icc : τ ∈ Icc (0 : ℝ) (2 * Real.pi) := ⟨hτ.1, le_trans hτ.2 hθ_max_mem.2⟩
        have hc : |ξ' τ i| ≤ euclidNorm3 (ξ' τ) := by
          have hsq : (ξ' τ i) ^ 2 ≤ euclidNormSq3 (ξ' τ) := by
            unfold euclidNormSq3
            exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
        have h1 := le_trans hc (hξ'_le τ hτ_Icc)
        have h2 : euclidNorm3 (ξ τ) ≤ M_max := hθ_max_ge hτ_Icc
        have hfac_nn : 0 ≤ 18 * C_lim / euclidNorm3 y₀ := by positivity
        exact le_trans h1 (mul_le_mul_of_nonneg_left (by linarith) hfac_nn))
    have hξ0_i : ξ 0 i = 0 := by rw [hξ0]; rfl
    rw [hξ0_i, sub_zero] at habs_i
    have hfac_nn : 0 ≤ (18 * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v) :=
      mul_nonneg (by positivity) (add_nonneg hM_nn (euclidNorm3_nonneg v))
    calc |ξ θ_max i|
        ≤ ((18 * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v)) * θ_max := by linarith
      _ ≤ ((18 * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v)) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_left hθ_max_mem.2 hfac_nn
      _ = (36 * Real.pi * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v) := by ring
  have hM_self :
      M_max ≤ (108 * Real.pi * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v) := by
    let K_m : ℝ := (36 * Real.pi * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v)
    have hKm_nn : 0 ≤ K_m :=
      mul_nonneg (by positivity) (add_nonneg hM_nn (euclidNorm3_nonneg v))
    have hsq : euclidNormSq3 (ξ θ_max) ≤ (3 * K_m) ^ 2 := by
      unfold euclidNormSq3
      simp only [Fin.sum_univ_three]
      have h0 := sq_le_sq' (by linarith [(abs_le.mp (hcoord_max 0)).1])
        (abs_le.mp (hcoord_max 0)).2
      have h1 := sq_le_sq' (by linarith [(abs_le.mp (hcoord_max 1)).1])
        (abs_le.mp (hcoord_max 1)).2
      have h2 := sq_le_sq' (by linarith [(abs_le.mp (hcoord_max 2)).1])
        (abs_le.mp (hcoord_max 2)).2
      nlinarith
    have h1 : M_max ≤ 3 * K_m := by
      dsimp [M_max]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * K_m)]
      exact Real.sqrt_le_sqrt hsq
    have h2 : 3 * K_m = (108 * Real.pi * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v) := by
      dsimp [K_m]; ring
    rwa [h2] at h1
  have hhalf : 108 * Real.pi * C_lim / euclidNorm3 y₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hy₀_pos]
    have hge : 648 * Real.pi * C_lim + 2 ≤ euclidNorm3 y₀ :=
      le_trans (le_max_right _ _) (le_of_lt hy₀_norm_gt)
    nlinarith [Real.pi_pos]
  have hM_bound : M_max ≤ (216 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v := by
    have h1 : (108 * Real.pi * C_lim / euclidNorm3 y₀) * M_max ≤ (1 / 2 : ℝ) * M_max :=
      mul_le_mul_of_nonneg_right hhalf hM_nn
    have hdist : (108 * Real.pi * C_lim / euclidNorm3 y₀) * (M_max + euclidNorm3 v) =
        (108 * Real.pi * C_lim / euclidNorm3 y₀) * M_max +
          (108 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v := by ring
    have h2 : 2 * ((108 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v) =
        (216 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v := by ring
    linarith only [hM_self, h1, hdist, h2]
  -- Connect `fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v - v` to `(2π)⁻¹ ∫_0^{2π} ξ(θ) dθ`:
  have hfderiv_coord : ∀ i : Fin 3,
      (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v) i - v i =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ i := by
    intro i
    let F_i : ℝ × Vec3 → ℝ := fun p =>
      ((expMatFin Ω_inf (-p.1)).mulVec (endSpatialFlow3 S A p.1 p.2)) i
    have hFi_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_i ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_traj) :=
      contDiffOn_asymptoticBochnerIntegrand3 S A Ω_inf hRtraj_gt_end
        (fun θ z hz => (hstay z hz θ).1) i
    have hΨ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (asymptoticBochnerMap3 S A Ω_inf) y₀ :=
      (contDiffOn_asymptoticBochnerMap3 S A Ω_inf hRtraj_gt_end
        (fun θ z hz => (hstay z hz θ).1)).contDiffAt
        ((isOpen_exteriorBall3 R_traj).mem_nhds hy₀_traj)
    have hΨ_d : DifferentiableAt ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ :=
      (hΨ_cd.of_le (by simp)).differentiableAt one_ne_zero
    let proj_i : Vec3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hproj : (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v) i =
        fderiv ℝ (fun y => asymptoticBochnerMap3 S A Ω_inf y i) y₀ v := by
      change (proj_i.comp (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀)) v = _
      rw [← (proj_i.hasFDerivAt.comp y₀ hΨ_d.hasFDerivAt).fderiv]
      rfl
    rw [hproj]
    have hd_int := (hasFDerivAt_intervalIntegral_fin (isOpen_exteriorBall3 R_traj)
      (hFi_cd.of_le (by simp)) 0 (2 * Real.pi) hy₀_traj).const_mul (2 * Real.pi)⁻¹
    have hΨ_eq : (fun y => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F_i (θ, y)) =
        fun y => asymptoticBochnerMap3 S A Ω_inf y i := rfl
    rw [hΨ_eq] at hd_int
    rw [hd_int.fderiv]
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul,
      coordCLMFin, ContinuousLinearMap.proj_apply]
    -- Show `∑ m : Fin 3, (∫ θ in 0..2π, fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m)) * v m = ∫ θ in 0..2π, (ξ θ i + v i)`:
    have hFi_prod_open : IsOpen ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_traj) :=
      isOpen_univ.prod (isOpen_exteriorBall3 R_traj)
    have hint_m : ∀ m : Fin 3,
        IntervalIntegrable (fun θ : ℝ => fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m) * v m)
          volume 0 (2 * Real.pi) := by
      intro m
      have hdf_c : ContinuousOn (fderiv ℝ F_i) ((Set.univ : Set ℝ) ×ˢ exteriorBall3 R_traj) :=
        hFi_cd.continuousOn_fderiv_of_isOpen hFi_prod_open (by simp)
      have hc1 : Continuous (fun θ : ℝ => fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m) * v m) :=
        (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVecFin 3 m)).continuous.comp_continuousOn
          hdf_c).comp_continuous (continuous_id.prodMk continuous_const)
          fun θ => ⟨trivial, hy₀_traj⟩).mul continuous_const
      exact hc1.intervalIntegrable _ _
    have hsum_int :
        (∑ m : Fin 3, (∫ θ in (0 : ℝ)..(2 * Real.pi),
          fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m)) * v m) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (∑ m : Fin 3, fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m) * v m) := by
      conv_lhs =>
        arg 2; ext m
        rw [← intervalIntegral.integral_mul_const]
      exact (intervalIntegral.integral_finsetSum fun m _ => hint_m m).symm
    rw [hsum_int]
    -- Identify `∑ m : Fin 3, fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m) * v m = ξ θ i + v i`:
    have hintegrand_eq : ∀ θ : ℝ,
        (∑ m : Fin 3, fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m) * v m) = ξ θ i + v i := by
      intro θ
      dsimp [ξ, Dφ_v]
      rw [sub_add_cancel]
      -- Compute `fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m)` by directional derivative along `y₀ + t • basisVec3 m`:
      have hfm : ∀ m : Fin 3,
          fderiv ℝ F_i (θ, y₀) (0, basisVecFin 3 m) =
            ∑ j : Fin 3, expMatFin Ω_inf (-θ) i j *
              pderiv4 m.succ (Φ₄ j) (spacetimePoint4 θ y₀) := by
        intro m
        have hFi_d : DifferentiableAt ℝ F_i (θ, y₀) :=
          ((hFi_cd.contDiffAt (hFi_prod_open.mem_nhds ⟨trivial, hy₀_traj⟩)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hγ : HasDerivAt (fun t : ℝ => ((θ, y₀) + t • ((0 : ℝ), basisVecFin 3 m)))
            ((0 : ℝ), basisVecFin 3 m) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), basisVecFin 3 m)).const_add
            (θ, y₀)
        have h0 : (θ, y₀) + (0 : ℝ) • ((0 : ℝ), basisVecFin 3 m) = (θ, y₀) := by simp
        have hf1 : HasFDerivAt F_i (fderiv ℝ F_i (θ, y₀))
            ((θ, y₀) + (0 : ℝ) • ((0 : ℝ), basisVecFin 3 m)) := by
          rw [h0]; exact hFi_d.hasFDerivAt
        have hd1 := hf1.comp_hasDerivAt 0 hγ
        have hfn : (F_i ∘ fun t : ℝ => (θ, y₀) + t • ((0 : ℝ), basisVecFin 3 m)) =
            fun t : ℝ => ∑ j : Fin 3, expMatFin Ω_inf (-θ) i j *
              Φ₄ j (spacetimePoint4 θ y₀ + t • basisVec4 m.succ) := by
          ext t; dsimp only [Function.comp_def, F_i, Φ₄, Matrix.mulVec, dotProduct]
          have hp1 : ((θ, y₀) + t • ((0 : ℝ), basisVecFin 3 m)).1 = θ := by simp
          have hp2 : ((θ, y₀) + t • ((0 : ℝ), basisVecFin 3 m)).2 =
              spatialProj4 (spacetimePoint4 θ y₀ + t • basisVec4 m.succ) := by
            ext k; simp [spatialProj4, spacetimePoint4, basisVec4_apply, basisVecFin, eq_comm]
          have hz0_t : (spacetimePoint4 θ y₀ + t • basisVec4 m.succ) 0 = θ := by
            simp [spacetimePoint4, basisVec4_apply, (Fin.succ_ne_zero m).symm]
          rw [hp1, hp2, hz0_t]
        rw [hfn] at hd1
        have hz_θ : spacetimePoint4 θ y₀ ∈ W₄ := by
          change spatialProj4 (spacetimePoint4 θ y₀) ∈ exteriorBall3 R_traj
          rwa [spatialProj4_spacetimePoint4]
        have hd2 : HasDerivAt
            (fun t : ℝ => ∑ j : Fin 3, expMatFin Ω_inf (-θ) i j *
              Φ₄ j (spacetimePoint4 θ y₀ + t • basisVec4 m.succ))
            (∑ j : Fin 3, expMatFin Ω_inf (-θ) i j *
              pderiv4 m.succ (Φ₄ j) (spacetimePoint4 θ y₀)) 0 := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hj_d : DifferentiableAt ℝ (Φ₄ j) (spacetimePoint4 θ y₀) :=
            (((hΦ₄_cd j).contDiffAt (hW₄_open.mem_nhds hz_θ)).of_le
              (by simp)).differentiableAt one_ne_zero
          have hj_f : HasFDerivAt (Φ₄ j) (fderiv ℝ (Φ₄ j) (spacetimePoint4 θ y₀))
              (spacetimePoint4 θ y₀ + (0 : ℝ) • basisVec4 m.succ) := by
            rw [zero_smul, add_zero]; exact hj_d.hasFDerivAt
          exact (hj_f.comp_hasDerivAt 0
            (hasDerivAt_shift_basisVec4 (spacetimePoint4 θ y₀) m.succ 0)).const_mul _
        exact hd1.unique hd2
      simp_rw [hfm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
    simp_rw [hintegrand_eq]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hξi_int : IntervalIntegrable (fun θ : ℝ => ξ θ i) volume 0 (2 * Real.pi) :=
      ((continuous_apply i).comp hξ_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hξi_int intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [ne_of_gt hpi_pos]; ring
  -- Bound each coordinate `|(fderiv ℝ Ψ_∞ y₀ v) i - v i| ≤ M_max`:
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hcoord_fd : ∀ i : Fin 3,
      |(fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v) i - v i| ≤ M_max := by
    intro i
    rw [hfderiv_coord i, abs_mul, abs_of_pos (inv_pos.mpr hpi_pos)]
    have hpt : ∀ θ ∈ uIoc (0 : ℝ) (2 * Real.pi), ‖ξ θ i‖ ≤ M_max := by
      intro θ hθ
      rw [uIoc_of_le (le_of_lt hpi_pos)] at hθ
      rw [Real.norm_eq_abs]
      have hc : |ξ θ i| ≤ euclidNorm3 (ξ θ) := by
        have hsq : (ξ θ i) ^ 2 ≤ euclidNormSq3 (ξ θ) := by
          unfold euclidNormSq3
          exact Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
      exact le_trans hc (hθ_max_ge ⟨le_of_lt hθ.1, hθ.2⟩)
    have hint_le : |∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ i| ≤ M_max * |(2 * Real.pi) - 0| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hpi_pos] at hint_le
    calc (2 * Real.pi)⁻¹ * |∫ θ in (0 : ℝ)..(2 * Real.pi), ξ θ i|
        ≤ (2 * Real.pi)⁻¹ * (M_max * (2 * Real.pi)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M_max := by field_simp [ne_of_gt hpi_pos]
  have hsq_fd :
      euclidNormSq3 (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v - v) ≤ (3 * M_max) ^ 2 := by
    unfold euclidNormSq3
    simp only [Fin.sum_univ_three, Pi.sub_apply]
    have h0 : ((fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v) 0 - v 0) ^ 2 ≤ M_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hM_nn]; exact hcoord_fd 0)
    have h1 : ((fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v) 1 - v 1) ^ 2 ≤ M_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hM_nn]; exact hcoord_fd 1)
    have h2 : ((fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v) 2 - v 2) ^ 2 ≤ M_max ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hM_nn]; exact hcoord_fd 2)
    nlinarith only [h0, h1, h2, hM_nn]
  have h1 : euclidNorm3 (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y₀ v - v) ≤ 3 * M_max := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * M_max)]
    exact Real.sqrt_le_sqrt hsq_fd
  have h2 : 3 * M_max ≤ (C_D / euclidNorm3 y₀) * euclidNorm3 v := by
    have ha : 3 * M_max ≤ (648 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v := by
      have hrew : (648 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v =
          3 * ((216 * Real.pi * C_lim / euclidNorm3 y₀) * euclidNorm3 v) := by ring
      rw [hrew]; linarith only [hM_bound]
    have hb : 648 * Real.pi * C_lim / euclidNorm3 y₀ ≤ C_D / euclidNorm3 y₀ := by
      dsimp [C_D]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hy₀_pos)
    exact le_trans ha (mul_le_mul_of_nonneg_right hb (euclidNorm3_nonneg v))
  exact le_trans h1 h2

/-! ### 4. Global injectivity, smooth inverse of `Ψ_∞`, and unit rotation frequency `ω = 1` -/

private lemma coord_abs_le_euclidNorm3 (u : Vec3) (i : Fin 3) :
    |u i| ≤ euclidNorm3 u := by
  have hsq : (u i) ^ 2 ≤ euclidNormSq3 u := by
    unfold euclidNormSq3
    exact Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

private lemma mem_exteriorBall3_of_gt {R : ℝ} (hR : 0 ≤ R) {u : Vec3}
    (hgt : R < euclidNorm3 u) :
    u ∈ exteriorBall3 R := by
  change R ^ 2 < euclidNormSq3 u
  rw [← sq_euclidNorm3]
  nlinarith [euclidNorm3_nonneg u]

/-- Global injectivity of `Ψ_∞` on `exteriorBall3 R_inj` and global `C^∞` two-sided inverse
`Ψ_∞_inv` onto a domain containing `exteriorBall3 R_out` (`R_out = 2 * R_inj`), with
`‖DΨ_∞_inv(z) v - v‖ ≤ (3 C_D / ‖z‖) ‖v‖`. -/
lemma asymptoticBochnerMap3_global_inverse
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ)
    {R_D C_traj C_D : ℝ}
    (hRD_gt : S.R_end < R_D) (hRD_ge1 : (1 : ℝ) ≤ R_D)
    (hCtraj_pos : 0 < C_traj) (hCD_pos : 0 < C_D)
    (hstay : ∀ y ∈ exteriorBall3 R_D, ∀ θ : ℝ,
      exteriorSpatialFlow3 S A θ (S.Φ_end y) ∈ S.Q_end)
    (hsub_id : ∀ y ∈ exteriorBall3 R_D,
      euclidNorm3 (asymptoticBochnerMap3 S A Ω_inf y - y) ≤
        3 * C_traj * (1 + Real.log (euclidNorm3 y)))
    (hfderiv_id : ∀ y ∈ exteriorBall3 R_D, ∀ v : Vec3,
      euclidNorm3 (fderiv ℝ (asymptoticBochnerMap3 S A Ω_inf) y v - v) ≤
        (C_D / euclidNorm3 y) * euclidNorm3 v) :
    let R_base : ℝ := max (R_D + 1) (max (18 * C_D + 2) ((72 * C_traj + 2) ^ 2))
    let R_inj : ℝ := 2 * R_base
    let R_out : ℝ := 2 * R_inj
    ∃ Ψ_inf_inv : Vec3 → Vec3,
      R_D < R_base ∧ R_base < R_inj ∧ R_inj < R_out ∧
      Set.InjOn (asymptoticBochnerMap3 S A Ω_inf) (exteriorBall3 R_inj) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inf_inv (exteriorBall3 R_out) ∧
      MapsTo Ψ_inf_inv (exteriorBall3 R_out) (exteriorBall3 R_inj) ∧
      (∀ z ∈ exteriorBall3 R_out,
        asymptoticBochnerMap3 S A Ω_inf (Ψ_inf_inv z) = z ∧
        euclidNorm3 (Ψ_inf_inv z - z) ≤ (1 / 3 : ℝ) * euclidNorm3 z ∧
        (2 / 3 : ℝ) * euclidNorm3 z ≤ euclidNorm3 (Ψ_inf_inv z) ∧
        euclidNorm3 (Ψ_inf_inv z) ≤ (4 / 3 : ℝ) * euclidNorm3 z) ∧
      (∀ y ∈ exteriorBall3 R_inj,
        asymptoticBochnerMap3 S A Ω_inf y ∈ exteriorBall3 R_out →
        Ψ_inf_inv (asymptoticBochnerMap3 S A Ω_inf y) = y) ∧
      (∀ z ∈ exteriorBall3 R_out, ∀ v : Vec3,
        euclidNorm3 (fderiv ℝ Ψ_inf_inv z v - v) ≤
          (3 * C_D / euclidNorm3 z) * euclidNorm3 v) := by
  intro R_base R_inj R_out
  let Ψ_inf : Vec3 → Vec3 := asymptoticBochnerMap3 S A Ω_inf
  have hRb_gt_RD : R_D < R_base := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRb_pos : 0 < R_base := lt_of_lt_of_le zero_lt_one (le_trans hRD_ge1 (le_of_lt hRb_gt_RD))
  have hRinj_gt_Rb : R_base < R_inj := by dsimp [R_inj]; linarith
  have hRinj_pos : 0 < R_inj := lt_trans hRb_pos hRinj_gt_Rb
  have hRout_gt_Rinj : R_inj < R_out := by dsimp [R_out]; linarith
  have hRout_pos : 0 < R_out := lt_trans hRinj_pos hRout_gt_Rinj
  have hΨ_cd_RD : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inf (exteriorBall3 R_D) :=
    contDiffOn_asymptoticBochnerMap3 S A Ω_inf hRD_gt fun θ y hy => hstay y hy θ
  have hbase_sub_RD : exteriorBall3 R_base ⊆ exteriorBall3 R_D :=
    exteriorBall3_mono (le_trans zero_le_one hRD_ge1) (le_of_lt hRb_gt_RD)
  have hinj_sub_base : exteriorBall3 R_inj ⊆ exteriorBall3 R_base :=
    exteriorBall3_mono (le_of_lt hRb_pos) (le_of_lt hRinj_gt_Rb)
  -- Uniform small-perturbation estimates on `exteriorBall3 R_base`:
  have hsub_12 : ∀ y ∈ exteriorBall3 R_base,
      euclidNorm3 (Ψ_inf y - y) ≤ (1 / 12 : ℝ) * euclidNorm3 y := by
    intro y hy
    have hy_RD : y ∈ exteriorBall3 R_D := hbase_sub_RD hy
    have hy_gt : R_base < euclidNorm3 y := euclidNorm3_gt_of_mem_exteriorBall3 hRb_pos hy
    have hy_ge1 : (1 : ℝ) ≤ euclidNorm3 y :=
      le_trans hRD_ge1 (le_of_lt (lt_trans hRb_gt_RD hy_gt))
    have hy_pos : 0 < euclidNorm3 y := lt_of_lt_of_le zero_lt_one hy_ge1
    have hsq_ge : (72 * C_traj + 2) ^ 2 ≤ euclidNorm3 y :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_of_lt hy_gt)
    have hsr_ge : 72 * C_traj + 2 ≤ Real.sqrt (euclidNorm3 y) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 72 * C_traj + 2)]
      exact Real.sqrt_le_sqrt hsq_ge
    have hsr_pos : 0 < Real.sqrt (euclidNorm3 y) := Real.sqrt_pos.mpr hy_pos
    have hy_eq : euclidNorm3 y = Real.sqrt (euclidNorm3 y) * Real.sqrt (euclidNorm3 y) :=
      (Real.mul_self_sqrt (le_of_lt hy_pos)).symm
    calc euclidNorm3 (Ψ_inf y - y)
        ≤ 3 * C_traj * (1 + Real.log (euclidNorm3 y)) := hsub_id y hy_RD
      _ ≤ 3 * C_traj * (2 * Real.sqrt (euclidNorm3 y)) :=
          mul_le_mul_of_nonneg_left (one_add_log_le_two_sqrt hy_ge1) (by positivity)
      _ ≤ (1 / 12 : ℝ) * (Real.sqrt (euclidNorm3 y) * Real.sqrt (euclidNorm3 y)) := by
          nlinarith
      _ = (1 / 12 : ℝ) * euclidNorm3 y := by rw [← hy_eq]
  have hfderiv_18 : ∀ y ∈ exteriorBall3 R_base, ∀ v : Vec3,
      euclidNorm3 (fderiv ℝ Ψ_inf y v - v) ≤ (1 / 18 : ℝ) * euclidNorm3 v := by
    intro y hy v
    have hy_RD : y ∈ exteriorBall3 R_D := hbase_sub_RD hy
    have hy_gt : R_base < euclidNorm3 y := euclidNorm3_gt_of_mem_exteriorBall3 hRb_pos hy
    have hy_ge18 : 18 * C_D + 2 ≤ euclidNorm3 y :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_of_lt hy_gt)
    have hdiv : C_D / euclidNorm3 y ≤ 1 / 18 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 18)]
      linarith
    exact le_trans (hfderiv_id y hy_RD v)
      (mul_le_mul_of_nonneg_right hdiv (euclidNorm3_nonneg v))
  have hker_triv : ∀ y ∈ exteriorBall3 R_base, ∀ v : Vec3,
      fderiv ℝ Ψ_inf y v = 0 → v = 0 := by
    intro y hy v hv0
    have hb := hfderiv_18 y hy v
    rw [hv0, zero_sub, euclidNorm3_neg] at hb
    have h0 : euclidNorm3 v = 0 := by linarith [euclidNorm3_nonneg v]
    exact (euclidNorm3_eq_zero_iff v).mp h0
  -- Global injectivity of `Ψ_inf` on `exteriorBall3 R_inj`:
  have hinj : Set.InjOn Ψ_inf (exteriorBall3 R_inj) := by
    intro y₁ hy₁ y₂ hy₂ heq_Ψ
    let z : Vec3 := Ψ_inf y₁
    have hz_eq₂ : Ψ_inf y₂ = z := heq_Ψ.symm
    have hy₁_base : y₁ ∈ exteriorBall3 R_base := hinj_sub_base hy₁
    have hy₂_base : y₂ ∈ exteriorBall3 R_base := hinj_sub_base hy₂
    have hy₁_gt : R_inj < euclidNorm3 y₁ := euclidNorm3_gt_of_mem_exteriorBall3 hRinj_pos hy₁
    have hy₁_le_z : (11 / 12 : ℝ) * euclidNorm3 y₁ ≤ euclidNorm3 z := by
      have htri : euclidNorm3 y₁ ≤ euclidNorm3 z + euclidNorm3 (y₁ - z) := by
        have h : y₁ = z + (y₁ - z) := by abel
        conv_lhs => rw [h]
        exact euclidNorm3_add_le _ _
      have hb : euclidNorm3 (y₁ - z) ≤ (1 / 12 : ℝ) * euclidNorm3 y₁ := by
        rw [euclidNorm3_sub_comm]; exact hsub_12 y₁ hy₁_base
      linarith
    have hy₁_dist : euclidNorm3 (y₁ - z) ≤ (1 / 3 : ℝ) * euclidNorm3 z := by
      have hb : euclidNorm3 (y₁ - z) ≤ (1 / 12 : ℝ) * euclidNorm3 y₁ := by
        rw [euclidNorm3_sub_comm]; exact hsub_12 y₁ hy₁_base
      linarith
    have hy₂_le_z : (11 / 12 : ℝ) * euclidNorm3 y₂ ≤ euclidNorm3 z := by
      have htri : euclidNorm3 y₂ ≤ euclidNorm3 z + euclidNorm3 (y₂ - z) := by
        have h : y₂ = z + (y₂ - z) := by abel
        conv_lhs => rw [h]
        exact euclidNorm3_add_le _ _
      have hb : euclidNorm3 (y₂ - z) ≤ (1 / 12 : ℝ) * euclidNorm3 y₂ := by
        rw [← hz_eq₂, euclidNorm3_sub_comm]; exact hsub_12 y₂ hy₂_base
      linarith
    have hy₂_dist : euclidNorm3 (y₂ - z) ≤ (1 / 3 : ℝ) * euclidNorm3 z := by
      have hb : euclidNorm3 (y₂ - z) ≤ (1 / 12 : ℝ) * euclidNorm3 y₂ := by
        rw [← hz_eq₂, euclidNorm3_sub_comm]; exact hsub_12 y₂ hy₂_base
      linarith
    let γ : ℝ → Vec3 := fun t => (1 - t) • y₁ + t • y₂
    have hγ_base : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ exteriorBall3 R_base := by
      intro t ht
      have hconv_eq : γ t - z = (1 - t) • (y₁ - z) + t • (y₂ - z) := by
        ext i; dsimp [γ]; ring
      have hdist_t : euclidNorm3 (γ t - z) ≤ (1 / 3 : ℝ) * euclidNorm3 z := by
        rw [hconv_eq]
        calc euclidNorm3 ((1 - t) • (y₁ - z) + t • (y₂ - z))
            ≤ euclidNorm3 ((1 - t) • (y₁ - z)) + euclidNorm3 (t • (y₂ - z)) :=
              euclidNorm3_add_le _ _
          _ = (1 - t) * euclidNorm3 (y₁ - z) + t * euclidNorm3 (y₂ - z) := by
              rw [euclidNorm3_smul, euclidNorm3_smul,
                abs_of_nonneg (by linarith [ht.2]), abs_of_nonneg ht.1]
          _ ≤ (1 - t) * ((1 / 3 : ℝ) * euclidNorm3 z) + t * ((1 / 3 : ℝ) * euclidNorm3 z) :=
              add_le_add
                (mul_le_mul_of_nonneg_left hy₁_dist (by linarith [ht.2]))
                (mul_le_mul_of_nonneg_left hy₂_dist ht.1)
          _ = (1 / 3 : ℝ) * euclidNorm3 z := by ring
      have htri : euclidNorm3 z ≤ euclidNorm3 (γ t) + euclidNorm3 (γ t - z) := by
        have h : z = γ t + (z - γ t) := by abel
        conv_lhs => rw [h]
        rw [euclidNorm3_sub_comm]
        exact euclidNorm3_add_le _ _
      have hgt : R_base < euclidNorm3 (γ t) := by
        have : (2 / 3 : ℝ) * ((11 / 12 : ℝ) * R_inj) < euclidNorm3 (γ t) := by
          nlinarith [hy₁_gt, hy₁_le_z, hdist_t, htri]
        dsimp [R_inj] at this
        linarith
      exact mem_exteriorBall3_of_gt (le_of_lt hRb_pos) hgt
    have hcoord_diff : ∀ i : Fin 3,
        |(y₁ - y₂) i| ≤ (1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁) := by
      intro i
      let f_i : ℝ → ℝ := fun t => (Ψ_inf (γ t) - γ t) i
      let f_i' : ℝ → ℝ := fun t => (fderiv ℝ Ψ_inf (γ t) (y₂ - y₁) - (y₂ - y₁)) i
      have hf_hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f_i (f_i' t) t := by
        intro t ht
        have hγ_RD : γ t ∈ exteriorBall3 R_D := hbase_sub_RD (hγ_base t ht)
        have hΨ_d : DifferentiableAt ℝ Ψ_inf (γ t) :=
          ((hΨ_cd_RD.contDiffAt ((isOpen_exteriorBall3 R_D).mem_nhds hγ_RD)).of_le
            (by simp)).differentiableAt one_ne_zero
        have hγ_hd : HasDerivAt γ (y₂ - y₁) t := by
          have hfn : γ = fun τ : ℝ => y₁ + τ • (y₂ - y₁) := by
            ext τ k
            change (1 - τ) * y₁ k + τ * y₂ k = y₁ k + τ * (y₂ k - y₁ k)
            ring
          rw [hfn]
          simpa using ((hasDerivAt_id t).smul_const (y₂ - y₁)).const_add y₁
        have h1 : HasDerivAt (fun τ => Ψ_inf (γ τ) i) ((fderiv ℝ Ψ_inf (γ t) (y₂ - y₁)) i) t :=
          (((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt).comp (γ t)
            hΨ_d.hasFDerivAt).comp_hasDerivAt t hγ_hd
        have h2 : HasDerivAt (fun τ => γ τ i) ((y₂ - y₁) i) t :=
          ((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt).comp_hasDerivAt t hγ_hd
        exact h1.sub h2
      have habs := abs_sub_le_of_deriv_le_on_Icc (zero_le_one : (0 : ℝ) ≤ 1)
        hf_hd
        (g := fun t => ((1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁)) * t)
        (g' := fun _ => (1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁))
        (fun t _ => by simpa using (hasDerivAt_id t).const_mul ((1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁)))
        (fun t ht => le_trans
          (coord_abs_le_euclidNorm3 (fderiv ℝ Ψ_inf (γ t) (y₂ - y₁) - (y₂ - y₁)) i)
          (hfderiv_18 (γ t) (hγ_base t ht) (y₂ - y₁)))
      have hf10 : f_i 1 - f_i 0 = (y₁ - y₂) i := by
        change (Ψ_inf (γ 1) i - γ 1 i) - (Ψ_inf (γ 0) i - γ 0 i) = y₁ i - y₂ i
        have h1 : γ 1 = y₂ := by simp [γ]
        have h0 : γ 0 = y₁ := by simp [γ]
        rw [h1, h0, heq_Ψ]
        ring
      rw [hf10] at habs
      linarith
    have hsq_le : euclidNormSq3 (y₂ - y₁) ≤ (3 / 324 : ℝ) * euclidNormSq3 (y₂ - y₁) := by
      have h0 : ((y₂ - y₁) 0) ^ 2 ≤ ((1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁)) ^ 2 := by
        have hc := hcoord_diff 0
        have hneg : |(y₁ - y₂) 0| = |(y₂ - y₁) 0| := by
          simp only [Pi.sub_apply, abs_sub_comm]
        rw [hneg] at hc
        exact sq_le_sq' (by linarith [(abs_le.mp hc).1]) (abs_le.mp hc).2
      have h1 : ((y₂ - y₁) 1) ^ 2 ≤ ((1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁)) ^ 2 := by
        have hc := hcoord_diff 1
        have hneg : |(y₁ - y₂) 1| = |(y₂ - y₁) 1| := by
          simp only [Pi.sub_apply, abs_sub_comm]
        rw [hneg] at hc
        exact sq_le_sq' (by linarith [(abs_le.mp hc).1]) (abs_le.mp hc).2
      have h2 : ((y₂ - y₁) 2) ^ 2 ≤ ((1 / 18 : ℝ) * euclidNorm3 (y₂ - y₁)) ^ 2 := by
        have hc := hcoord_diff 2
        have hneg : |(y₁ - y₂) 2| = |(y₂ - y₁) 2| := by
          simp only [Pi.sub_apply, abs_sub_comm]
        rw [hneg] at hc
        exact sq_le_sq' (by linarith [(abs_le.mp hc).1]) (abs_le.mp hc).2
      have hexp : euclidNormSq3 (y₂ - y₁) =
          ((y₂ - y₁) 0) ^ 2 + ((y₂ - y₁) 1) ^ 2 + ((y₂ - y₁) 2) ^ 2 := by
        unfold euclidNormSq3; simp only [Fin.sum_univ_three]
      have hsq_n : (euclidNorm3 (y₂ - y₁)) ^ 2 = euclidNormSq3 (y₂ - y₁) :=
        sq_euclidNorm3 (y₂ - y₁)
      nlinarith
    have hsq0 : euclidNormSq3 (y₂ - y₁) = 0 := by
      linarith [euclidNormSq3_nonneg (y₂ - y₁)]
    exact (sub_eq_zero.mp ((euclidNormSq3_eq_zero_iff (y₂ - y₁)).mp hsq0)).symm
  -- Surjectivity onto `exteriorBall3 R_out`:
  have hsurj : ∀ z ∈ exteriorBall3 R_out,
      ∃ y ∈ exteriorBall3 R_inj,
        Ψ_inf y = z ∧
        euclidNorm3 (y - z) ≤ (1 / 3 : ℝ) * euclidNorm3 z ∧
        (2 / 3 : ℝ) * euclidNorm3 z ≤ euclidNorm3 y ∧
        euclidNorm3 y ≤ (4 / 3 : ℝ) * euclidNorm3 z := by
    intro z hz
    have hz_gt : R_out < euclidNorm3 z := euclidNorm3_gt_of_mem_exteriorBall3 hRout_pos hz
    have hz_pos : 0 < euclidNorm3 z := lt_trans hRout_pos hz_gt
    let r_z : ℝ := (1 / 3 : ℝ) * euclidNorm3 z
    let B_z : Set Vec3 := {y : Vec3 | euclidNorm3 (y - z) ≤ r_z}
    have hB_bounds : ∀ y ∈ B_z,
        (2 / 3 : ℝ) * euclidNorm3 z ≤ euclidNorm3 y ∧
        euclidNorm3 y ≤ (4 / 3 : ℝ) * euclidNorm3 z ∧
        y ∈ exteriorBall3 R_inj := by
      intro y hy
      change euclidNorm3 (y - z) ≤ r_z at hy
      have hup : euclidNorm3 y ≤ (4 / 3 : ℝ) * euclidNorm3 z := by
        have h : y = z + (y - z) := by abel
        calc euclidNorm3 y
            = euclidNorm3 (z + (y - z)) := by rw [← h]
          _ ≤ euclidNorm3 z + euclidNorm3 (y - z) := euclidNorm3_add_le _ _
          _ ≤ (4 / 3 : ℝ) * euclidNorm3 z := by dsimp [r_z] at hy; linarith
      have hlo : (2 / 3 : ℝ) * euclidNorm3 z ≤ euclidNorm3 y := by
        have h : z = y + (z - y) := by abel
        have htri : euclidNorm3 z ≤ euclidNorm3 y + euclidNorm3 (y - z) := by
          conv_lhs => rw [h]
          rw [euclidNorm3_sub_comm]
          exact euclidNorm3_add_le _ _
        dsimp [r_z] at hy; linarith
      have hmem : y ∈ exteriorBall3 R_inj := by
        apply mem_exteriorBall3_of_gt (le_of_lt hRinj_pos)
        dsimp [R_out] at hz_gt
        linarith
      exact ⟨hlo, hup, hmem⟩
    have hB_closed : IsClosed B_z :=
      isClosed_le (continuous_euclidNorm3.comp (continuous_id.sub continuous_const))
        continuous_const
    have hB_sub_cb : B_z ⊆ Metric.closedBall z r_z := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by dsimp [r_z]; positivity)).mpr fun i => ?_
      rw [Real.norm_eq_abs]
      exact le_trans (coord_abs_le_euclidNorm3 (y - z) i) hy
    have hB_compact : IsCompact B_z :=
      (isCompact_closedBall z r_z).of_isClosed_subset hB_closed hB_sub_cb
    have hz_in_B : z ∈ B_z := by
      change euclidNorm3 (z - z) ≤ r_z
      rw [sub_self]
      have : euclidNorm3 (0 : Vec3) = 0 := (euclidNorm3_eq_zero_iff 0).mpr rfl
      rw [this]; dsimp [r_z]; positivity
    let φ : Vec3 → ℝ := fun y => euclidNormSq3 (Ψ_inf y - z)
    have hB_sub_RD : B_z ⊆ exteriorBall3 R_D :=
      fun y hy => hbase_sub_RD (hinj_sub_base (hB_bounds y hy).2.2)
    have hφ_cont : ContinuousOn φ B_z := by
      have hsub_c : ContinuousOn (fun y => Ψ_inf y - z) B_z :=
        (hΨ_cd_RD.continuousOn.mono hB_sub_RD).sub continuousOn_const
      exact continuous_euclidNormSq3.comp_continuousOn hsub_c
    obtain ⟨y_star, hy_star_B, hy_min⟩ := hB_compact.exists_isMinOn ⟨z, hz_in_B⟩ hφ_cont
    obtain ⟨hlo_star, hup_star, hy_star_inj⟩ := hB_bounds y_star hy_star_B
    have hy_star_base : y_star ∈ exteriorBall3 R_base := hinj_sub_base hy_star_inj
    have hz_base : z ∈ exteriorBall3 R_base := hinj_sub_base (hB_bounds z hz_in_B).2.2
    -- Show `y_star` lies strictly inside the open ball `{euclidNorm3 (y - z) < r_z}`:
    have hΨz_le : euclidNorm3 (Ψ_inf z - z) ≤ (1 / 12 : ℝ) * euclidNorm3 z :=
      hsub_12 z hz_base
    have hΨstar_z_le : euclidNorm3 (Ψ_inf y_star - z) ≤ (1 / 12 : ℝ) * euclidNorm3 z := by
      have hle_sq : φ y_star ≤ φ z := hy_min hz_in_B
      unfold euclidNorm3
      exact le_trans (Real.sqrt_le_sqrt hle_sq) hΨz_le
    have hΨstar_self_le : euclidNorm3 (Ψ_inf y_star - y_star) ≤ (1 / 9 : ℝ) * euclidNorm3 z := by
      calc euclidNorm3 (Ψ_inf y_star - y_star)
          ≤ (1 / 12 : ℝ) * euclidNorm3 y_star := hsub_12 y_star hy_star_base
        _ ≤ (1 / 12 : ℝ) * ((4 / 3 : ℝ) * euclidNorm3 z) := by linarith
        _ = (1 / 9 : ℝ) * euclidNorm3 z := by ring
    have hy_star_lt : euclidNorm3 (y_star - z) < r_z := by
      have h : y_star - z = (y_star - Ψ_inf y_star) + (Ψ_inf y_star - z) := by abel
      have htri : euclidNorm3 (y_star - z) ≤
          euclidNorm3 (Ψ_inf y_star - y_star) + euclidNorm3 (Ψ_inf y_star - z) := by
        rw [h, euclidNorm3_sub_comm (Ψ_inf y_star) y_star]
        exact euclidNorm3_add_le _ _
      dsimp [r_z]
      linarith
    have hB_nhds : B_z ∈ nhds y_star := by
      let U_z : Set Vec3 := {y : Vec3 | euclidNorm3 (y - z) < r_z}
      have hU_open : IsOpen U_z :=
        isOpen_lt (continuous_euclidNorm3.comp (continuous_id.sub continuous_const))
          continuous_const
      exact Filter.mem_of_superset (hU_open.mem_nhds hy_star_lt)
        fun y (hy : euclidNorm3 (y - z) < r_z) => (le_of_lt hy : y ∈ B_z)
    have hloc_min : IsLocalMin φ y_star := hy_min.isLocalMin hB_nhds
    -- Directional derivative of `φ` at `y_star` vanishes along every `v : Vec3`:
    have hy_star_RD : y_star ∈ exteriorBall3 R_D := hbase_sub_RD hy_star_base
    have hΨ_d_star : DifferentiableAt ℝ Ψ_inf y_star :=
      ((hΨ_cd_RD.contDiffAt ((isOpen_exteriorBall3 R_D).mem_nhds hy_star_RD)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hdir_zero : ∀ v : Vec3,
        ∑ i : Fin 3, (Ψ_inf y_star i - z i) * (fderiv ℝ Ψ_inf y_star v) i = 0 := by
      intro v
      let g_line : ℝ → Vec3 := fun t => y_star + t • v
      have hg_cont : Continuous g_line :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hg_0 : g_line 0 = y_star := by dsimp [g_line]; simp
      have hline_min : IsLocalMin (φ ∘ g_line) 0 := by
        have hloc' : ∀ᶠ y in nhds (g_line 0), φ (g_line 0) ≤ φ y := by
          rw [hg_0]; exact hloc_min
        exact hg_cont.continuousAt.eventually hloc'
      have hg_hd : HasDerivAt g_line v 0 := by
        simpa [g_line] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y_star
      have hΨ_hd0 : HasFDerivAt Ψ_inf (fderiv ℝ Ψ_inf y_star) (g_line 0) := by
        rw [hg_0]; exact hΨ_d_star.hasFDerivAt
      have hcoord_hd : ∀ i : Fin 3,
          HasDerivAt (fun t : ℝ => Ψ_inf (g_line t) i - z i)
            ((fderiv ℝ Ψ_inf y_star v) i) 0 := fun i => by
        have h1 : HasDerivAt (fun t : ℝ => Ψ_inf (g_line t) i)
            ((fderiv ℝ Ψ_inf y_star v) i) 0 :=
          (((ContinuousLinearMap.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt).comp (g_line 0)
            hΨ_hd0).comp_hasDerivAt 0 hg_hd
        exact h1.sub_const (z i)
      have hφ_hd : HasDerivAt (φ ∘ g_line)
          (∑ i : Fin 3, 2 * (Ψ_inf y_star i - z i) * (fderiv ℝ Ψ_inf y_star v) i) 0 := by
        have hfn : φ ∘ g_line =
            fun t : ℝ => ∑ i : Fin 3, (Ψ_inf (g_line t) i - z i) * (Ψ_inf (g_line t) i - z i) := by
          ext t; unfold φ euclidNormSq3; simp only [Function.comp_def, Pi.sub_apply, sq]
        rw [hfn]
        refine HasDerivAt.fun_sum fun i _ => ?_
        have hmul := (hcoord_hd i).mul (hcoord_hd i)
        rw [hg_0] at hmul
        convert hmul using 1
        ring
      have hd0 : deriv (φ ∘ g_line) 0 = 0 := hline_min.deriv_eq_zero
      have hsum2 : (∑ i : Fin 3, 2 * (Ψ_inf y_star i - z i) * (fderiv ℝ Ψ_inf y_star v) i) = 0 :=
        hφ_hd.deriv.symm.trans hd0
      have hfactor : (∑ i : Fin 3, 2 * (Ψ_inf y_star i - z i) * (fderiv ℝ Ψ_inf y_star v) i) =
          2 * ∑ i : Fin 3, (Ψ_inf y_star i - z i) * (fderiv ℝ Ψ_inf y_star v) i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor] at hsum2
      linarith
    -- Since `fderiv ℝ Ψ_inf y_star` is injective on `Vec3`, it is surjective:
    let L_lin : Vec3 →ₗ[ℝ] Vec3 := (fderiv ℝ Ψ_inf y_star : Vec3 →ₗ[ℝ] Vec3)
    have hL_inj : Function.Injective L_lin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact hker_triv y_star hy_star_base
    have hL_surj : Function.Surjective L_lin :=
      LinearMap.injective_iff_surjective.mp hL_inj
    obtain ⟨v₀, hv₀⟩ := hL_surj (Ψ_inf y_star - z)
    have hsq0 : euclidNormSq3 (Ψ_inf y_star - z) = 0 := by
      have hz0 := hdir_zero v₀
      change ∑ i : Fin 3, (Ψ_inf y_star i - z i) * (L_lin v₀) i = 0 at hz0
      rw [hv₀] at hz0
      unfold euclidNormSq3
      simpa only [Pi.sub_apply, sq] using hz0
    have heq_z : Ψ_inf y_star = z :=
      sub_eq_zero.mp ((euclidNormSq3_eq_zero_iff (Ψ_inf y_star - z)).mp hsq0)
    exact ⟨y_star, hy_star_inj, heq_z, hy_star_B, hlo_star, hup_star⟩
  -- Define `Ψ_inf_inv` and prove `C^∞` smoothness and Jacobian bound on `exteriorBall3 R_out`:
  classical
  let Ψ_inf_inv : Vec3 → Vec3 := fun z =>
    if hz : z ∈ exteriorBall3 R_out then Classical.choose (hsurj z hz) else z
  have hinv_spec : ∀ z ∈ exteriorBall3 R_out,
      Ψ_inf_inv z ∈ exteriorBall3 R_inj ∧
      Ψ_inf (Ψ_inf_inv z) = z ∧
      euclidNorm3 (Ψ_inf_inv z - z) ≤ (1 / 3 : ℝ) * euclidNorm3 z ∧
      (2 / 3 : ℝ) * euclidNorm3 z ≤ euclidNorm3 (Ψ_inf_inv z) ∧
      euclidNorm3 (Ψ_inf_inv z) ≤ (4 / 3 : ℝ) * euclidNorm3 z := by
    intro z hz
    simp only [Ψ_inf_inv, hz, ↓reduceDIte]
    exact Classical.choose_spec (hsurj z hz)
  have hleft_inv : ∀ y ∈ exteriorBall3 R_inj,
      Ψ_inf y ∈ exteriorBall3 R_out → Ψ_inf_inv (Ψ_inf y) = y := by
    intro y hy hΨy
    obtain ⟨hy'_inj, hΨy'_eq, _, _, _⟩ := hinv_spec (Ψ_inf y) hΨy
    exact hinj hy'_inj hy hΨy'_eq
  have hΨ_cd_inj : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inf (exteriorBall3 R_inj) :=
    hΨ_cd_RD.mono (hinj_sub_base.trans hbase_sub_RD)
  have hinv_cd : ContDiffOn ℝ (⊤ : ℕ∞) Ψ_inf_inv (exteriorBall3 R_out) := by
    intro z₀ hz₀
    obtain ⟨hy₀_inj, hΨy₀, _, _, _⟩ := hinv_spec z₀ hz₀
    have hdet : ((fderiv ℝ Ψ_inf (Ψ_inf_inv z₀) : Vec3 →ₗ[ℝ] Vec3).det) ≠ 0 :=
      det_clm3_ne_zero_of_ker_trivial _ (hker_triv _ (hinj_sub_base hy₀_inj))
    obtain ⟨U', V', G, _, _, hU'_sub, hV'_open, hz₀_V', hG_cd, _, hG_maps, _, hG_right⟩ :=
      exists_smooth_local_inverse3 (isOpen_exteriorBall3 R_inj) hΨ_cd_inj hy₀_inj hdet
    rw [hΨy₀] at hz₀_V'
    have hev : Ψ_inf_inv =ᶠ[nhds z₀] G := by
      filter_upwards [hV'_open.mem_nhds hz₀_V',
        (isOpen_exteriorBall3 R_out).mem_nhds hz₀] with w hwV hwOut
      have h1 : Ψ_inf_inv w ∈ exteriorBall3 R_inj := (hinv_spec w hwOut).1
      have h2 : G w ∈ exteriorBall3 R_inj := hU'_sub (hG_maps hwV)
      exact hinj h1 h2 ((hinv_spec w hwOut).2.1.trans (hG_right w hwV).symm)
    exact ((hG_cd.contDiffAt (hV'_open.mem_nhds hz₀_V')).congr_of_eventuallyEq
      hev).contDiffWithinAt
  have hinv_fderiv : ∀ z ∈ exteriorBall3 R_out, ∀ v : Vec3,
      euclidNorm3 (fderiv ℝ Ψ_inf_inv z v - v) ≤
        (3 * C_D / euclidNorm3 z) * euclidNorm3 v := by
    intro z hz v
    obtain ⟨hy_inj, hΨy, _, hlo_y, _⟩ := hinv_spec z hz
    have hy_base : Ψ_inf_inv z ∈ exteriorBall3 R_base := hinj_sub_base hy_inj
    have hy_RD : Ψ_inf_inv z ∈ exteriorBall3 R_D := hbase_sub_RD hy_base
    have hz_pos : 0 < euclidNorm3 z :=
      lt_trans hRout_pos (euclidNorm3_gt_of_mem_exteriorBall3 hRout_pos hz)
    have hy_pos : 0 < euclidNorm3 (Ψ_inf_inv z) := by linarith
    have hinv_d : DifferentiableAt ℝ Ψ_inf_inv z :=
      ((hinv_cd.contDiffAt ((isOpen_exteriorBall3 R_out).mem_nhds hz)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hΨ_d : DifferentiableAt ℝ Ψ_inf (Ψ_inf_inv z) :=
      ((hΨ_cd_RD.contDiffAt ((isOpen_exteriorBall3 R_D).mem_nhds hy_RD)).of_le
        (by simp)).differentiableAt one_ne_zero
    have hev_id : (Ψ_inf ∘ Ψ_inf_inv) =ᶠ[nhds z] (fun w : Vec3 => w) := by
      filter_upwards [(isOpen_exteriorBall3 R_out).mem_nhds hz] with w hw
      exact (hinv_spec w hw).2.1
    have hcomp_fd : fderiv ℝ Ψ_inf (Ψ_inf_inv z) (fderiv ℝ Ψ_inf_inv z v) = v := by
      have h1 : fderiv ℝ (Ψ_inf ∘ Ψ_inf_inv) z = ContinuousLinearMap.id ℝ Vec3 := by
        rw [hev_id.fderiv_eq, fderiv_fun_id]
      rw [fderiv_comp z hΨ_d hinv_d] at h1
      exact DFunLike.congr_fun h1 v
    let u : Vec3 := fderiv ℝ Ψ_inf_inv z v
    have hu_diff : u - v = -(fderiv ℝ Ψ_inf (Ψ_inf_inv z) u - u) := by
      dsimp [u]; rw [hcomp_fd]; abel
    have hb18 : euclidNorm3 (u - v) ≤ (1 / 18 : ℝ) * euclidNorm3 u := by
      rw [hu_diff, euclidNorm3_neg]
      exact hfderiv_18 (Ψ_inf_inv z) hy_base u
    have hu_le : euclidNorm3 u ≤ 2 * euclidNorm3 v := by
      have htri : euclidNorm3 u ≤ euclidNorm3 v + euclidNorm3 (u - v) := by
        have h : u = v + (u - v) := by abel
        conv_lhs => rw [h]
        exact euclidNorm3_add_le _ _
      linarith [euclidNorm3_nonneg v]
    have hb_CD : euclidNorm3 (u - v) ≤ (C_D / euclidNorm3 (Ψ_inf_inv z)) * euclidNorm3 u := by
      rw [hu_diff, euclidNorm3_neg]
      exact hfderiv_id (Ψ_inf_inv z) hy_RD u
    have hdiv_y : C_D / euclidNorm3 (Ψ_inf_inv z) ≤ C_D / ((2 / 3 : ℝ) * euclidNorm3 z) :=
      div_le_div_of_nonneg_left (le_of_lt hCD_pos) (by positivity) hlo_y
    calc euclidNorm3 (u - v)
        ≤ (C_D / ((2 / 3 : ℝ) * euclidNorm3 z)) * (2 * euclidNorm3 v) :=
          le_trans hb_CD (mul_le_mul hdiv_y hu_le (euclidNorm3_nonneg u) (by positivity))
      _ = (3 * C_D / euclidNorm3 z) * euclidNorm3 v := by ring
  exact ⟨Ψ_inf_inv, hRb_gt_RD, hRinj_gt_Rb, hRout_gt_Rinj, hinj, hinv_cd,
    (fun z hz => (hinv_spec z hz).1),
    (fun z hz => (hinv_spec z hz).2),
    hleft_inv, hinv_fderiv⟩

/-- Effective `2π`-periodicity of `(A.Z, A.Φ)` forces the asymptotic `𝔰𝔬(3)` generator `Ω_inf`
to have exact unit rotation frequency `skewFreq3 Ω_inf = 1`. -/
lemma asymptotic_skew_freq_eq_one
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4)
    (A : GlobalSmoothExteriorAxisymmetry4 S)
    (Ω_inf : Matrix (Fin 3) (Fin 3) ℝ) (C_lim : ℝ)
    (hClim_pos : 0 < C_lim) (hskew : Ω_inf.transpose = -Ω_inf)
    (hΩ_deriv : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i k : Fin 3,
        |pderiv4 k.succ (fun z => endKillingVec4 S A z i.succ) x_end - Ω_inf i k| ≤
          C_lim / euclidNorm3 (spatialProj4 x_end))
    (hΩ_lin : ∀ x_end : Vec4,
      asymptoticKillingRadius S ≤ euclidNorm3 (spatialProj4 x_end) →
      ∀ i : Fin 3,
        |endKillingVec4 S A x_end i.succ - (Ω_inf.mulVec (spatialProj4 x_end)) i| ≤
          C_lim * (1 + Real.log (euclidNorm3 (spatialProj4 x_end)))) :
    skewFreq3 Ω_inf = 1 := by
  have hper_Ω : expMatFin Ω_inf (2 * Real.pi) = 1 :=
    expMatFin_asymptotic_period_eq_one S A Ω_inf C_lim hClim_pos hskew hΩ_lin
  obtain ⟨R_align, hRRt, hRtR, _, hrot_conj⟩ := exists_so3_align_of_skew3 Ω_inf hskew
  have hrot_2pi : rotMat3 (2 * Real.pi * skewFreq3 Ω_inf) = 1 := by
    have h := hrot_conj (2 * Real.pi)
    rw [hper_Ω, Matrix.mul_one, hRRt, mul_comm (skewFreq3 Ω_inf) (2 * Real.pi)] at h
    exact h.symm
  obtain ⟨m, hm⟩ := nat_freq_of_rotMat3_two_pi_eq_one (Real.sqrt_nonneg _) hrot_2pi
  change skewFreq3 Ω_inf = (m : ℝ) at hm
  rw [hm]
  suffices hm1 : m = 1 by rw [hm1, Nat.cast_one]
  by_contra hne1
  -- Build global injectivity of `Ψ_∞` on `exteriorBall3 R_inj`:
  obtain ⟨R_traj, C_traj, hRtraj_gt, hCtraj_pos, htraj⟩ :=
    endSpatialFlow3_trajectory_approx S A Ω_inf C_lim hClim_pos hskew hΩ_lin
  have hR₀_ge1 : (1 : ℝ) ≤ asymptoticKillingRadius S := asymptoticKillingRadius_ge_one S
  have hR₀_gt_end : S.R_end < asymptoticKillingRadius S := asymptoticKillingRadius_gt_R_end S
  have hRtraj_gt_end : S.R_end < R_traj := lt_trans hR₀_gt_end hRtraj_gt
  obtain ⟨hRD_gt_traj, hCD_pos, hfderiv_id⟩ :=
    fderiv_asymptoticBochnerMap3_sub_id_bound S A Ω_inf C_lim hClim_pos hskew hΩ_deriv
      hRtraj_gt (fun y hy θ => (htraj y hy).1 θ)
      (fun y hy θ hθ => ((htraj y hy).2 θ hθ).1)
  set R_D : ℝ := max (R_traj + 1) (648 * Real.pi * C_lim + 2)
  set C_D : ℝ := 648 * Real.pi * C_lim + 1
  have hRD_gt_end : S.R_end < R_D := lt_trans hRtraj_gt_end hRD_gt_traj
  have hRD_ge1 : (1 : ℝ) ≤ R_D :=
    le_trans hR₀_ge1 (le_of_lt (lt_trans hRtraj_gt hRD_gt_traj))
  have hRD_sub_traj : exteriorBall3 R_D ⊆ exteriorBall3 R_traj :=
    exteriorBall3_mono (le_trans zero_le_one (le_trans hR₀_ge1 (le_of_lt hRtraj_gt)))
      (le_of_lt hRD_gt_traj)
  have hsub_id_RD : ∀ y ∈ exteriorBall3 R_D,
      euclidNorm3 (asymptoticBochnerMap3 S A Ω_inf y - y) ≤
        3 * C_traj * (1 + Real.log (euclidNorm3 y)) :=
    asymptoticBochnerMap3_sub_id_bound S A Ω_inf hskew hRD_gt_end hCtraj_pos
      (fun y hy θ => ((htraj y (hRD_sub_traj hy)).1 θ).1)
      (fun y hy θ hθ => ((htraj y (hRD_sub_traj hy)).2 θ hθ).2.2)
  obtain ⟨_, hRb_gt_RD, hRinj_gt_Rb, _, hinj_Ψ, _, _, _, _, _⟩ :=
    asymptoticBochnerMap3_global_inverse S A Ω_inf hRD_gt_end hRD_ge1 hCtraj_pos hCD_pos
      (fun y hy θ => ((htraj y (hRD_sub_traj hy)).1 θ).1) hsub_id_RD hfderiv_id
  set R_base : ℝ := max (R_D + 1) (max (18 * C_D + 2) ((72 * C_traj + 2) ^ 2))
  set R_inj : ℝ := 2 * R_base
  have hRinj_gt_traj : R_traj < R_inj := lt_trans hRD_gt_traj (lt_trans hRb_gt_RD hRinj_gt_Rb)
  have hRinj_pos : 0 < R_inj := lt_of_lt_of_le zero_lt_one
    (le_trans hRD_ge1 (le_of_lt (lt_trans hRb_gt_RD hRinj_gt_Rb)))
  -- Choose a sub-period `θ₀ ∈ (0, 2π)` and positive integer `N` with `N * θ₀ = 2π` and
  -- `rotMat3 (m * θ₀) = 1`:
  let θ₀ : ℝ := if m = 0 then Real.pi else 2 * Real.pi / (m : ℝ)
  let N_per : ℕ := if m = 0 then 2 else m
  have hθ₀_Icc : θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) ∧ 0 < θ₀ ∧ θ₀ < 2 * Real.pi := by
    by_cases hm0 : m = 0
    · simp only [θ₀, hm0, ↓reduceIte]
      exact ⟨⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩, Real.pi_pos,
        by linarith [Real.pi_pos]⟩
    · have hm_ge2 : 2 ≤ m := by omega
      have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans zero_lt_one hm_gt1
      simp only [θ₀, hm0, ↓reduceIte]
      have hpos : 0 < 2 * Real.pi / (m : ℝ) := div_pos (by positivity) hm_pos
      have hlt : 2 * Real.pi / (m : ℝ) < 2 * Real.pi :=
        div_lt_self (by positivity) hm_gt1
      exact ⟨⟨le_of_lt hpos, le_of_lt hlt⟩, hpos, hlt⟩
  have hN_pos : (0 : ℝ) < (N_per : ℝ) := by
    by_cases hm0 : m = 0
    · simp [N_per, hm0]
    · have : 0 < m := Nat.pos_of_ne_zero hm0
      simp only [N_per, hm0, ↓reduceIte]
      exact_mod_cast this
  have hN_mul : (N_per : ℝ) * θ₀ = 2 * Real.pi := by
    by_cases hm0 : m = 0
    · simp [N_per, θ₀, hm0]
    · simp only [N_per, θ₀, hm0, ↓reduceIte]
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.pos_of_ne_zero hm0)
      field_simp [hm_ne]
  have hexp_θ₀ : expMatFin Ω_inf θ₀ = 1 := by
    have hconj := hrot_conj θ₀
    rw [hm] at hconj
    have hrot1 : rotMat3 ((m : ℝ) * θ₀) = 1 := by
      by_cases hm0 : m = 0
      · simp [hm0, rotMat3_zero]
      · simp only [θ₀, hm0, ↓reduceIte]
        have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast Nat.pos_of_ne_zero hm0)
        have hmul : (m : ℝ) * (2 * Real.pi / (m : ℝ)) = 2 * Real.pi := by field_simp [hm_ne]
        rw [hmul]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rotMat3]
    rw [hrot1] at hconj
    calc expMatFin Ω_inf θ₀
        = (R_align.transpose * R_align) * expMatFin Ω_inf θ₀ * (R_align.transpose * R_align) := by
          rw [hRtR, Matrix.one_mul, Matrix.mul_one]
      _ = R_align.transpose * (R_align * expMatFin Ω_inf θ₀ * R_align.transpose) * R_align := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hconj, Matrix.mul_one, hRtR]
  -- Every `y ∈ exteriorBall3 (3 * R_inj)` is fixed by `endSpatialFlow3 S A θ₀`:
  have hfix_spatial : ∀ y ∈ exteriorBall3 (3 * R_inj),
      endSpatialFlow3 S A θ₀ y = y := by
    intro y hy
    have hy_gt : 3 * R_inj < euclidNorm3 y :=
      euclidNorm3_gt_of_mem_exteriorBall3 (by positivity) hy
    have hy_traj : y ∈ exteriorBall3 R_traj :=
      mem_exteriorBall3_of_gt (le_of_lt (lt_trans (lt_of_lt_of_le zero_lt_one hR₀_ge1) hRtraj_gt))
        (by linarith)
    have hy_inj : y ∈ exteriorBall3 R_inj :=
      mem_exteriorBall3_of_gt (le_of_lt hRinj_pos) (by linarith)
    have hy_end : y ∈ exteriorBall3 S.R_end :=
      exteriorBall3_mono (le_of_lt S.R_end_pos) (le_of_lt hRtraj_gt_end) hy_traj
    have hlo := ((htraj y hy_traj).2 θ₀ hθ₀_Icc.1).1
    have hφ_inj : endSpatialFlow3 S A θ₀ y ∈ exteriorBall3 R_inj :=
      mem_exteriorBall3_of_gt (le_of_lt hRinj_pos) (by linarith)
    have heq_Ψ : asymptoticBochnerMap3 S A Ω_inf (endSpatialFlow3 S A θ₀ y) =
        asymptoticBochnerMap3 S A Ω_inf y := by
      rw [asymptoticBochnerMap3_equivariant S A Ω_inf hper_Ω hy_end
        (fun θ => ((htraj y hy_traj).1 θ).1) θ₀, hexp_θ₀, Matrix.one_mulVec]
    exact hinj_Ψ hφ_inj hy_inj heq_Ψ
  -- Upgrade spatial fixation to full 4D fixation `A.Φ θ₀ x = x` on the open neighborhood
  -- `U_fix := stationaryCylinder4 (S.Q_end ∩ S.Φ_end_inv ⁻¹' exteriorBall3 (3 * R_inj))`:
  let W_fix : Set Vec3 := S.Q_end ∩ S.Φ_end_inv ⁻¹' exteriorBall3 (3 * R_inj)
  have hW_fix_open : IsOpen W_fix :=
    (contDiffOn_pi.mpr S.Φ_end_inv_smooth).continuousOn.isOpen_inter_preimage
      S.Q_end_open (isOpen_exteriorBall3 (3 * R_inj))
  have hW_fix_sub_Q : W_fix ⊆ S.toExterior.Q := fun _ hq => S.Q_end_sub_Q hq.1
  have hfix_4d : ∀ x ∈ stationaryCylinder4 W_fix, A.Φ θ₀ x = x := by
    intro x hx
    let q : Vec3 := spatialProj4 x
    have hq_end : q ∈ S.Q_end := hx.1
    have hq_Q : q ∈ S.toExterior.Q := S.Q_end_sub_Q hq_end
    let y : Vec3 := S.Φ_end_inv q
    have hy_3inj : y ∈ exteriorBall3 (3 * R_inj) := hx.2
    have hq_eq : S.Φ_end y = q := S.Φ_end_right_inv q hq_end
    have hsp_fix : exteriorSpatialFlow3 S A θ₀ q = q := by
      have h1 := congr_arg S.Φ_end (hfix_spatial y hy_3inj)
      unfold endSpatialFlow3 at h1
      rw [hq_eq] at h1
      have hstay_q : exteriorSpatialFlow3 S A θ₀ q ∈ S.Q_end := by
        rw [← hq_eq]
        have hy_traj : y ∈ exteriorBall3 R_traj :=
          exteriorBall3_mono (le_of_lt (lt_trans S.R_end_pos hRtraj_gt_end))
            (by linarith) hy_3inj
        exact ((htraj y hy_traj).1 θ₀).1
      rwa [S.Φ_end_right_inv _ hstay_q] at h1
    let p₀ : Vec4 := spacetimePoint4 0 q
    have hp₀_E : p₀ ∈ S.toExterior.exteriorDomain :=
      (mem_stationaryCylinder4_spacetimePoint4 S.toExterior.Q 0 q).mpr hq_Q
    let c : ℝ := (A.Φ θ₀ p₀) 0
    have hΦ_step : ∀ s : ℝ, A.Φ θ₀ (spacetimePoint4 s q) = spacetimePoint4 (s + c) q := by
      intro s
      have hsh : spacetimePoint4 s q = stationaryFlow4 s p₀ := by
        ext μ; refine Fin.cases ?_ (fun _ => rfl) μ
        dsimp [p₀]; simp [spacetimePoint4, stationaryFlow4]
      rw [hsh, A.periodic_flow.flow_stationary θ₀ s p₀ hp₀_E]
      ext μ
      refine Fin.cases ?_ ?_ μ
      · simp [stationaryFlow4, c]; ring
      · intro i
        change (spatialProj4 (A.Φ θ₀ p₀)) i = q i
        change exteriorSpatialFlow3 S A θ₀ q i = q i
        rw [hsp_fix]
    have hiter : ∀ k : ℕ, A.Φ ((k : ℝ) * θ₀) p₀ = spacetimePoint4 ((k : ℝ) * c) q := by
      intro k
      induction k with
      | zero =>
          simp only [Nat.cast_zero, zero_mul, A.periodic_flow.flow_zero p₀ hp₀_E]
          rfl
      | succ k ih =>
          have hadd : ((k + 1 : ℕ) : ℝ) * θ₀ = θ₀ + (k : ℝ) * θ₀ := by push_cast; ring
          rw [hadd, A.periodic_flow.flow_add θ₀ ((k : ℝ) * θ₀) p₀ hp₀_E, ih, hΦ_step]
          congr 1; push_cast; ring
    have hN := hiter N_per
    rw [hN_mul, A.periodic_flow.flow_period p₀ hp₀_E] at hN
    have hc_mul : (N_per : ℝ) * c = 0 := by
      have h0 := congr_fun hN 0
      simpa [p₀, spacetimePoint4] using h0.symm
    have hc0 : c = 0 := (mul_eq_zero.mp hc_mul).resolve_left (ne_of_gt hN_pos)
    have hx_eq : x = spacetimePoint4 (x 0) q := by
      ext μ; refine Fin.cases rfl (fun _ => rfl) μ
    conv_lhs => rw [hx_eq]
    rw [hΦ_step (x 0), hc0, add_zero, ← hx_eq]
  -- Pick a basepoint `x_base ∈ stationaryCylinder4 W_fix` and apply connected isometry rigidity:
  let y_base : Vec3 := ![(3 * R_inj + 1), 0, 0]
  have hy_base_3inj : y_base ∈ exteriorBall3 (3 * R_inj) := by
    change (3 * R_inj) ^ 2 < euclidNormSq3 y_base
    unfold euclidNormSq3
    simp only [y_base, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [hRinj_pos]
  have hy_base_end : y_base ∈ exteriorBall3 S.R_end :=
    exteriorBall3_mono (le_of_lt S.R_end_pos)
      (by linarith [hRtraj_gt_end, hRinj_gt_traj]) hy_base_3inj
  let q_base : Vec3 := S.Φ_end y_base
  have hq_base_W : q_base ∈ W_fix := by
    refine ⟨S.Φ_end_maps hy_base_end, ?_⟩
    change S.Φ_end_inv (S.Φ_end y_base) ∈ exteriorBall3 (3 * R_inj)
    rwa [S.Φ_end_left_inv y_base hy_base_end]
  let x_base : Vec4 := spacetimePoint4 0 q_base
  have hx_base_W : x_base ∈ stationaryCylinder4 W_fix :=
    (mem_stationaryCylinder4_spacetimePoint4 W_fix 0 q_base).mpr hq_base_W
  have hx_base_E : x_base ∈ S.toExterior.exteriorDomain := hW_fix_sub_Q hx_base_W
  let E : Set Vec4 := S.toExterior.exteriorDomain
  have hE_open : IsOpen E := isOpen_stationaryCylinder4 S.toExterior.isOpen_Q
  have hE_conn : IsConnected E := isConnected_stationaryCylinder4 (isConnected_Q4 S.toExterior)
  have hE_sub_Ω : E ⊆ stationaryCylinder4 S.toExterior.Ω₃ :=
    stationaryCylinder4_mono S.toExterior.Q_sub_Ω₃
  have hgΩ : IsSmoothLorentzianMetric4 S.toExterior.g (stationaryCylinder4 S.toExterior.Ω₃) :=
    S.toExterior.vacuum.toIsSmoothLorentzianMetric4
  have hgE : IsSmoothLorentzianMetric4 S.toExterior.g E :=
    { open_domain := hE_open
      smooth := fun μ ν => (hgΩ.smooth μ ν).mono hE_sub_Ω
      lorentzian := fun x hx => hgΩ.lorentzian x (hE_sub_Ω hx) }
  have hΦ_θ₀_cd : ContDiffOn ℝ (⊤ : ℕ∞) (A.Φ θ₀) E :=
    contDiffOn_pi.mpr fun m =>
      (A.periodic_flow.flow_smooth m).comp (contDiffOn_const.prodMk contDiffOn_id)
        fun _ hy => ⟨trivial, hy⟩
  have hΦ_θ₀_diff : ∀ y ∈ E, DifferentiableAt ℝ (A.Φ θ₀) y := fun y hy =>
    ((hΦ_θ₀_cd.contDiffAt (hE_open.mem_nhds hy)).of_le (by simp)).differentiableAt one_ne_zero
  have hΦ_θ₀_iso : ∀ y ∈ E, pullbackSym2_4 (A.Φ θ₀) S.toExterior.g y = S.toExterior.g y := by
    intro y hy
    ext a b
    rw [pullbackSym2_4_apply]
    have hiso := A.periodic_flow.toIsPeriodicKillingFlow4.isometry hgΩ hE_open hE_sub_Ω θ₀ hy
      (basisVec4 a) (basisVec4 b)
    have hbasis : bilinForm4 (S.toExterior.g y) (basisVec4 a) (basisVec4 b) = S.toExterior.g y a b := by
      unfold bilinForm4; simp [basisVec4_apply]
    rw [← hbasis, ← hiso]
    unfold bilinForm4
    have hd := hΦ_θ₀_diff y hy
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [jacobianMat4_eq_fderiv_apply hd μ a, jacobianMat4_eq_fderiv_apply hd ν b]
  have hev_fix : A.Φ θ₀ =ᶠ[nhds x_base] (fun z : Vec4 => z) := by
    filter_upwards [(isOpen_stationaryCylinder4 hW_fix_open).mem_nhds hx_base_W] with z hz
    exact hfix_4d z hz
  have hjac_base : jacobianMat4 (A.Φ θ₀) x_base = 1 := by
    ext μ a
    simp only [jacobianMat4, Matrix.of_apply, Matrix.one_apply]
    rw [pderiv4_eq_of_eventuallyEq (hev_fix.mono fun z hz => congr_fun hz μ), pderiv4_coord]
  have hall_fix := isometry_eq_id_on_connected_of_fix_and_jacobian_one4
    hgE hE_open hE_conn.isPreconnected Subset.rfl
    (fun m => ((coordCLM4 m).contDiff.comp_contDiffOn hΦ_θ₀_cd).of_le (by simp))
    (fun y hy => A.periodic_flow.flow_maps θ₀ y hy)
    hΦ_θ₀_iso hx_base_E (hfix_4d x_base hx_base_W) hjac_base
  obtain ⟨y_ne, hy_ne_E, hy_ne⟩ :=
    A.periodic_flow.effective_period θ₀ hθ₀_Icc.2.1 hθ₀_Icc.2.2
  exact hy_ne (hall_fix y_ne hy_ne_E)

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
