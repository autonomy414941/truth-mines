import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import TruthMines.QuquartPPTSchmidtNumber.HankelExtremalReduction

/-!
# Irreducible Coupling Density, Boundary Counterexample, Degree-`4` Cramer Parameterization, and Universal `3 × 4` Projective Intersection for Yang–Leung–Tang Question 3.9

Advances the extremal Hankel / Co-Hankel master reduction of Yang–Leung–Tang (2016) Question 3.9
(`HankelExtremalReduction.lean`) via five machine-checked structural results:

1. **Jointly Irreducible Bob Couplings, `GL_2(ℂ) × GL_4(ℂ)` Local-Congruence Invariance, and
   `16`-Word Burnside Polynomial Density (`IsJointlyIrreducibleCoupling`,
   `exists_jointlyIrreducibleCoupling_tendsto`,
   `qutritQuquartQuestion39_of_irreducible_hankel_and_coHankel`)**:
   Every coupling `D : Fin 2 → M_4(ℂ)` is a limit of jointly irreducible couplings
   `D_n = D + (n + 1)⁻¹ • burnsideSeed` (via the nonvanishing univariate `16 × 16` word determinant
   `det wordFlat16(s A_0 + E_0, s B_0 + E_1)` at `s = 0`), and `IsJointlyIrreducibleCoupling` is
   invariant under all invertible `GL_2(ℂ) × GL_4(ℂ)` local congruences. By closedness of
   `InSchmidtCone 2`, `qutritQuquartQuestion39_of_hankel_and_coHankel` sharpens unconditionally to
   jointly irreducible couplings `D`.

2. **Exact Boundary Counterexample Refuting Universal Strict `hker_pt` on Reducible Couplings
   (`agkl_reducible_coupling_rankOne_ker_pt_nonneg`)**:
   On the extremal birank-`(5, 5)` AGKL Hankel PPT state `τ_AGKL = H G_AGKL Hᴴ`, the rank-`1`
   partial-transpose kernel projection `Q_0 = pureProj ψ_1` (`ψ_1 = |0, 0⟩ - 2 |1, 1⟩ ∈ ker τ_AGKL^{T_B}`)
   and the reducible rank-`1` / rank-`2` Bob coupling `D_0 = -E_{1, 2}, D_1 = -E_{2, 3}` satisfy
   `0 ≤ Re ⟨H y, Q_0^{T_B} (H y)⟩` for *every* `y ∈ ℂ⁵` with
   `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (H y))`, proving that restricting strict
   kernel-PT descent to `IsJointlyIrreducibleCoupling D` is mathematically indispensable.

3. **Explicit `c`-Plane Characterization and Homogeneous Degree-`4` Cramer Parameterization of `X_D`
   (`hasSchmidtRankAtMost_two_schurGraphMatrix_iff_cplane`, `hankelCramerVec`,
   `hasSchmidtRankAtMost_two_hankelCramerVec`, `hankelCramerVec_moment_boundary`)**:
   Constructs the explicit degree-`4` polynomial map `hankelCramerVec D : (Fin 3 → ℂ) → (Fin 5 → ℂ)`
   into the Hankel `SR ≤ 2` locus `X_D` via `4 × 5` signed maximal minors, recovering the
   homogeneous degree-`4` rational normal curve `(a_1^4, -a_0 a_1^3, a_0^2 a_1^2, -a_0^3 a_1, a_0^4)`
   along the boundary `a_2 = 0`.

4. **Universal `3 × 4` Projective Intersection (`c_2(𝒪(1)^{⊕ 4}) = 6`) and Unconditional Settlement
   of All Morse-Index-`≥ 3` Kernel-PT Witnesses
   (`exists_nonzero_schurGraph_sr_le_two_on_threeDim_subspace`,
   `exists_ker_pt_witness_neg_of_threeDim_neg_subspace`)**:
   Every `3`-dimensional subspace of `ℂ² ⊗ ℂ⁴` contains a nonzero vector whose `schurGraphMatrix D`
   image has Schmidt rank `≤ 2`, unconditionally settling all Morse-index-`≥ 3` kernel-PT witnesses.

5. **Exact Rank-`1` Partial-Transpose `4`-Square SOS Identity and Moment-Curve Boundary Zero Theorem
   (`rankOne_partialTransposeB_quadForm_sos`, `exists_momentCurve_zero_of_rankOne_partialTransposeB`)**:
   Decomposes `Re ⟨φ, (|ψ⟩⟨ψ|)^{T_B} φ⟩` into three positive squares minus one negative square and
   proves via asymptotic winding (`m = 2`) that every rank-`1` witness `(pureProj ψ)^{T_B}` vanishes
   at a nonzero point `(a_0, a_1, 0)` on the moment-curve boundary of `X_D`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

private theorem sum_smul_mulVec {ι m n : Type*} [Fintype ι] [Fintype n]
    (s : Finset ι) (α : ι → ℂ) (M : ι → Matrix m n ℂ) (x : n → ℂ) :
    (∑ i ∈ s, α i • M i).mulVec x = ∑ i ∈ s, α i • (M i).mulVec x := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => mul_assoc _ _ _

private def polyEvalMatrix {m n : Type*} (s : ℂ) (M : Matrix m n (Polynomial ℂ)) :
    Matrix m n ℂ :=
  fun r c => (M r c).eval s

private theorem polyEvalMatrix_mul {l m n : Type*} [Fintype m] (s : ℂ)
    (M : Matrix l m (Polynomial ℂ)) (N : Matrix m n (Polynomial ℂ)) :
    polyEvalMatrix s (M * N) = polyEvalMatrix s M * polyEvalMatrix s N := by
  ext r c
  simp [polyEvalMatrix, Matrix.mul_apply, Polynomial.eval_finsetSum]

private theorem polyEvalMatrix_one {n : Type*} [DecidableEq n] (s : ℂ) :
    polyEvalMatrix s (1 : Matrix n n (Polynomial ℂ)) = 1 := by
  ext r c
  by_cases h : r = c <;> simp [polyEvalMatrix, Matrix.one_apply, h]

private theorem polyEvalMatrix_pow {n : Type*} [Fintype n] [DecidableEq n] (s : ℂ)
    (M : Matrix n n (Polynomial ℂ)) (k : ℕ) :
    polyEvalMatrix s (M ^ k) = (polyEvalMatrix s M) ^ k := by
  induction k with
  | zero => simp [polyEvalMatrix_one]
  | succ k ih => rw [pow_succ, polyEvalMatrix_mul, ih, pow_succ]

/-! ### Section 1: Jointly irreducible Bob couplings, `GL_2 × GL_4` invariance & `16`-word Burnside density -/

/-- A Bob coupling pair `D : Fin 2 → M_4(ℂ)` is **jointly irreducible** if `(D 0)ᴴ` and `(D 1)ᴴ`
admit no proper nontrivial common invariant subspace `0 < W < ℂ⁴`. -/
def IsJointlyIrreducibleCoupling (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ W : Submodule ℂ (Fin 4 → ℂ),
    (∀ x ∈ W, (D 0)ᴴ.mulVec x ∈ W) →
    (∀ x ∈ W, (D 1)ᴴ.mulVec x ∈ W) →
    W = ⊥ ∨ W = ⊤

/-- Right `GL_4(ℂ)` local-congruence invariance of `IsJointlyIrreducibleCoupling`:
`D_i ↦ Rᴴ * D_i * Sᴴ` conjugates `(D_i)ᴴ ↦ S * (D_i)ᴴ * R`. -/
theorem isJointlyIrreducibleCoupling_localCongruence_right
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ} (hD : IsJointlyIrreducibleCoupling D)
    {R S : Matrix (Fin 4) (Fin 4) ℂ} (hRS : R * S = 1) (hSR : S * R = 1) :
    IsJointlyIrreducibleCoupling (fun i => Rᴴ * D i * Sᴴ) := by
  intro W h0 h1
  let W' : Submodule ℂ (Fin 4 → ℂ) := W.map R.mulVecLin
  have hconj : ∀ i : Fin 2, (Rᴴ * D i * Sᴴ)ᴴ = S * (D i)ᴴ * R := fun i => by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hinv : ∀ (i : Fin 2), (∀ x ∈ W, (Rᴴ * D i * Sᴴ)ᴴ.mulVec x ∈ W) →
      ∀ y ∈ W', (D i)ᴴ.mulVec y ∈ W' := by
    intro i hi y hy
    rcases hy with ⟨x, hxW, rfl⟩
    refine ⟨(S * (D i)ᴴ * R).mulVec x, ?_, ?_⟩
    · rw [← hconj i]; exact hi x hxW
    · change R.mulVec ((S * (D i)ᴴ * R).mulVec x) = (D i)ᴴ.mulVec (R.mulVec x)
      simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hRS, Matrix.one_mul]
  rcases hD W' (hinv 0 h0) (hinv 1 h1) with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro x hxW
    have hRx : R.mulVec x = 0 := by
      have hm : R.mulVecLin x ∈ W' := ⟨x, hxW, rfl⟩
      rw [hbot] at hm; simpa using hm
    calc x = (S * R).mulVec x := by rw [hSR, Matrix.one_mulVec]
      _ = S.mulVec (R.mulVec x) := (Matrix.mulVec_mulVec x S R).symm
      _ = 0 := by rw [hRx, Matrix.mulVec_zero]
  · right
    rw [Submodule.eq_top_iff']
    intro x
    have hm : R.mulVec x ∈ W' := by rw [htop]; trivial
    obtain ⟨z, hzW, hRz⟩ := hm
    change R.mulVec z = R.mulVec x at hRz
    have hzx : z = x := by
      calc z = (S * R).mulVec z := by rw [hSR, Matrix.one_mulVec]
        _ = S.mulVec (R.mulVec z) := (Matrix.mulVec_mulVec z S R).symm
        _ = S.mulVec (R.mulVec x) := by rw [hRz]
        _ = (S * R).mulVec x := Matrix.mulVec_mulVec x S R
        _ = x := by rw [hSR, Matrix.one_mulVec]
    rwa [← hzx]

/-- Left `GL_2(ℂ)` local-congruence invariance of `IsJointlyIrreducibleCoupling`:
`D_j ↦ ∑ i, star (A i j) • D_i` transforms `(D_j)ᴴ ↦ ∑ i, A i j • (D_i)ᴴ`. -/
theorem isJointlyIrreducibleCoupling_localCongruence_left
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ} (hD : IsJointlyIrreducibleCoupling D)
    {A A_inv : Matrix (Fin 2) (Fin 2) ℂ} (hR : A * A_inv = 1) :
    IsJointlyIrreducibleCoupling (fun j => ∑ i : Fin 2, star (A i j) • D i) := by
  intro W h0 h1
  have hj : ∀ j : Fin 2, ∀ x ∈ W, (∑ i : Fin 2, star (A i j) • D i)ᴴ.mulVec x ∈ W := by
    intro j; fin_cases j
    · exact h0
    · exact h1
  have hrec : ∀ k : Fin 2, ∀ x ∈ W, (D k)ᴴ.mulVec x ∈ W := by
    intro k x hxW
    have hEq : (D k)ᴴ = ∑ j : Fin 2, A_inv j k • (∑ i : Fin 2, star (A i j) • D i)ᴴ := by
      ext r c
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.conjTranspose_sum,
        Matrix.conjTranspose_smul, star_star, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum : ∀ i : Fin 2,
          (∑ j : Fin 2, A_inv j k * (A i j * (D i)ᴴ r c)) =
            ((A * A_inv) i k) * (D i)ᴴ r c := fun i => by
        simp only [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsum, hR, Matrix.one_apply]
      simp
    rw [hEq, sum_smul_mulVec]
    exact Submodule.sum_mem W fun j _ => Submodule.smul_mem W _ (hj j x hxW)
  exact hD W (hrec 0) (hrec 1)

private def burnsideE0 (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  fun r c => if r = 0 ∧ c = 0 then 1 else 0

private def burnsideE1 (R : Type*) [Zero R] [One R] : Matrix (Fin 4) (Fin 4) R :=
  fun r c => if r = c + 1 then 1 else 0

private def wordFlat16 {R : Type*} [CommRing R]
    (A B : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) R :=
  fun p q => (B ^ p.1.val * A * B ^ ((4 - p.2.val) % 4)) q.1 q.2

private theorem burnsideE1_pow_apply (k : Fin 4) (r c : Fin 4) :
    ((burnsideE1 ℂ) ^ k.val) r c = if r.val = (c.val + k.val) % 4 then 1 else 0 := by
  fin_cases k <;> fin_cases r <;> fin_cases c <;>
    simp [burnsideE1, pow_succ, pow_zero, Matrix.mul_apply, Matrix.one_apply]

private theorem wordFlat16_seed_eq_one :
    wordFlat16 (burnsideE0 ℂ) (burnsideE1 ℂ) = 1 := by
  ext ⟨i, j⟩ ⟨r, c⟩
  have hexp : ∀ k : Fin 4, ∃ m : Fin 4, m.val = (4 - k.val) % 4 := by
    intro k; fin_cases k
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := hexp j
  change (((burnsideE1 ℂ) ^ i.val * burnsideE0 ℂ) * (burnsideE1 ℂ) ^ ((4 - j.val) % 4)) r c = _
  rw [← hm]
  simp only [Matrix.mul_apply, burnsideE0, burnsideE1_pow_apply]
  have hl : ∀ y : Fin 4,
      (∑ x : Fin 4, (if r.val = (x.val + i.val) % 4 then (1 : ℂ) else 0) *
        (if x = 0 ∧ y = 0 then 1 else 0)) =
      if r = i ∧ y = 0 then 1 else 0 := by
    intro y; fin_cases i <;> fin_cases r <;> fin_cases y <;> simp
  simp_rw [hl]
  have hfull : (∑ y : Fin 4,
      (if r = i ∧ y = 0 then (1 : ℂ) else 0) *
      (if y.val = (c.val + m.val) % 4 then 1 else 0)) =
      (if r = i then (1 : ℂ) else 0) * (if 0 = (c.val + m.val) % 4 then 1 else 0) := by
    fin_cases i <;> fin_cases r <;> simp [Fin.sum_univ_four]
  rw [hfull]
  have hm_eq : (0 = (c.val + m.val) % 4) ↔ (c = j) := by
    have hmj : m.val = (4 - j.val) % 4 := hm
    fin_cases j <;> fin_cases m <;> fin_cases c <;> simp at hmj ⊢
  have hite : (if 0 = (c.val + m.val) % 4 then (1 : ℂ) else 0) = if c = j then 1 else 0 := by
    by_cases hcj : c = j
    · have h0 : 0 = (c.val + m.val) % 4 := hm_eq.mpr hcj
      simp [h0, hcj]
    · have h0 : ¬ (0 = (c.val + m.val) % 4) := fun h => hcj (hm_eq.mp h)
      simp [h0, hcj]
  rw [hite]
  by_cases hir : i = r
  · subst hir
    by_cases hjc : j = c
    · subst hjc; simp
    · have hcj : c ≠ j := Ne.symm hjc
      simp [hjc, hcj]
  · have hri : r ≠ i := Ne.symm hir
    simp [hir, hri]

private theorem isJointlyIrreducibleCoupling_of_wordFlat16_det_ne_zero
    {D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ}
    (hdet : (wordFlat16 (D 0)ᴴ (D 1)ᴴ).det ≠ 0) :
    IsJointlyIrreducibleCoupling D := by
  let A := (D 0)ᴴ
  let B := (D 1)ᴴ
  intro W hA hB
  have hBpow : ∀ (m : ℕ), ∀ x ∈ W, (B ^ m).mulVec x ∈ W := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
      intro x hx
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hB _ (ih x hx)
  have hWord : ∀ p : Fin 4 × Fin 4, ∀ x ∈ W,
      (B ^ p.1.val * A * B ^ ((4 - p.2.val) % 4)).mulVec x ∈ W := by
    intro p x hx
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hBpow p.1.val _ (hA _ (hBpow ((4 - p.2.val) % 4) x hx))
  have hAllMat : ∀ (T : Matrix (Fin 4) (Fin 4) ℂ), ∀ x ∈ W, T.mulVec x ∈ W := by
    intro T x hx
    let M := (wordFlat16 A B)ᵀ
    have hMdet : M.det ≠ 0 := by dsimp [M]; rwa [Matrix.det_transpose]
    let tFlat : Fin 4 × Fin 4 → ℂ := fun q => T q.1 q.2
    let α : Fin 4 × Fin 4 → ℂ := M.det⁻¹ • M.adjugate.mulVec tFlat
    have hMα : M.mulVec α = tFlat := by
      dsimp [α]
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hMdet, one_smul]
    have hT_eq : T = ∑ p : Fin 4 × Fin 4, α p • (B ^ p.1.val * A * B ^ ((4 - p.2.val) % 4)) := by
      ext r c
      have hrc := congrFun hMα (r, c)
      simpa [M, wordFlat16, tFlat, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Matrix.sum_apply, mul_comm] using hrc.symm
    rw [hT_eq, sum_smul_mulVec]
    exact Submodule.sum_mem W fun p _ => Submodule.smul_mem W _ (hWord p x hx)
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    obtain ⟨x₀, hx₀W, hx₀_ne⟩ : ∃ x₀ ∈ W, x₀ ≠ 0 := by
      by_contra hno; push Not at hno
      exact hW ((Submodule.eq_bot_iff W).mpr hno)
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 4, x₀ c₀ ≠ 0 := Function.ne_iff.mp hx₀_ne
    rw [Submodule.eq_top_iff']
    intro y
    let T : Matrix (Fin 4) (Fin 4) ℂ := fun r c => if c = c₀ then y r * (x₀ c₀)⁻¹ else 0
    have hTx : T.mulVec x₀ = y := by
      ext r
      simp only [T, Matrix.mulVec, dotProduct, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
    rw [← hTx]
    exact hAllMat T x₀ hx₀W

/-- **Polynomial Density of Jointly Irreducible Bob Couplings**:
for every `D : Fin 2 → M_4(ℂ)`, the explicit perturbation
`D_n 0 = D 0 + ((n + 1 : ℂ)⁻¹) • E_{0,0}ᴴ`, `D_n 1 = D 1 + ((n + 1 : ℂ)⁻¹) • E_1ᴴ`
is jointly irreducible for all sufficiently large `n : ℕ` and converges entrywise to `D`. -/
theorem exists_jointlyIrreducibleCoupling_tendsto
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ D_seq : ℕ → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ,
      (∃ N : ℕ, ∀ n ≥ N, IsJointlyIrreducibleCoupling (D_seq n)) ∧
      (∀ (i : Fin 2) (r c : Fin 4),
        Filter.Tendsto (fun n => D_seq n i r c) Filter.atTop (nhds (D i r c))) := by
  classical
  let E : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun i => if i = 0 then (burnsideE0 ℂ)ᴴ else (burnsideE1 ℂ)ᴴ
  let D_seq : ℕ → Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
    fun n i => D i + (((n : ℂ) + 1)⁻¹) • E i
  let A_poly : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) :=
    fun r c => Polynomial.C ((D 0)ᴴ r c) * Polynomial.X + Polynomial.C (burnsideE0 ℂ r c)
  let B_poly : Matrix (Fin 4) (Fin 4) (Polynomial ℂ) :=
    fun r c => Polynomial.C ((D 1)ᴴ r c) * Polynomial.X + Polynomial.C (burnsideE1 ℂ r c)
  let P : Polynomial ℂ := (wordFlat16 A_poly B_poly).det
  have hMapMat : ∀ s : ℂ,
      (Polynomial.evalRingHom s).mapMatrix (wordFlat16 A_poly B_poly) =
        wordFlat16 (s • (D 0)ᴴ + burnsideE0 ℂ) (s • (D 1)ᴴ + burnsideE1 ℂ) := by
    intro s
    have hA_ev : polyEvalMatrix s A_poly = s • (D 0)ᴴ + burnsideE0 ℂ := by
      ext r c
      dsimp only [polyEvalMatrix, A_poly]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have hB_ev : polyEvalMatrix s B_poly = s • (D 1)ᴴ + burnsideE1 ℂ := by
      ext r c
      dsimp only [polyEvalMatrix, B_poly]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    ext p q
    change polyEvalMatrix s (B_poly ^ p.1.val * A_poly * B_poly ^ ((4 - p.2.val) % 4)) q.1 q.2 = _
    rw [polyEvalMatrix_mul, polyEvalMatrix_mul, polyEvalMatrix_pow, polyEvalMatrix_pow,
      hA_ev, hB_ev]
    rfl
  have hEval : ∀ s : ℂ, P.eval s =
      (wordFlat16 (s • (D 0)ᴴ + burnsideE0 ℂ) (s • (D 1)ᴴ + burnsideE1 ℂ)).det := by
    intro s
    dsimp [P]
    change Polynomial.evalRingHom s (wordFlat16 A_poly B_poly).det = _
    rw [RingHom.map_det, hMapMat s]
  have hP0 : P.eval 0 = 1 := by
    rw [hEval 0, zero_smul, zero_add, zero_smul, zero_add, wordFlat16_seed_eq_one, Matrix.det_one]
  have hP_ne : P ≠ 0 := fun h => by simp [h] at hP0
  let S : ℕ := P.roots.toFinset.sup (fun z : ℂ => Nat.ceil ‖z‖)
  let N : ℕ := S + 1
  refine ⟨D_seq, ⟨N, ?_⟩, ?_⟩
  · intro n hn
    apply isJointlyIrreducibleCoupling_of_wordFlat16_det_ne_zero
    let s : ℂ := (n : ℂ) + 1
    have hs_norm : (n : ℝ) + 1 = ‖s‖ := by
      dsimp [s]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    have hs_ne : s ≠ 0 := by
      intro h0
      have := congrArg Norm.norm h0
      rw [norm_zero, ← hs_norm] at this
      linarith
    have hPs_ne : P.eval s ≠ 0 := by
      intro hroot
      have hmem : s ∈ P.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr hroot)
      have hceil_le : Nat.ceil ‖s‖ ≤ S :=
        Finset.le_sup (f := fun z : ℂ => Nat.ceil ‖z‖) hmem
      have hSn : S + 1 ≤ n := hn
      have hceil_lt : (Nat.ceil ‖s‖ : ℝ) < (n : ℝ) + 1 := by
        have hnat : Nat.ceil ‖s‖ < n + 1 := by omega
        exact_mod_cast hnat
      have hnorm_le : ‖s‖ ≤ (Nat.ceil ‖s‖ : ℝ) := Nat.le_ceil ‖s‖
      linarith
    rw [hEval s] at hPs_ne
    have hinv_real : star (((n : ℂ) + 1)⁻¹) = ((n : ℂ) + 1)⁻¹ := by
      have hc : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
    have hE0 : E 0 = (burnsideE0 ℂ)ᴴ := rfl
    have hE1 : E 1 = (burnsideE1 ℂ)ᴴ := rfl
    have hD0 : (D_seq n 0)ᴴ = s⁻¹ • (s • (D 0)ᴴ + burnsideE0 ℂ) := by
      change (D 0 + ((n : ℂ) + 1)⁻¹ • E 0)ᴴ = _
      rw [hE0, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hinv_real]
      dsimp [s]; rw [smul_add, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    have hD1 : (D_seq n 1)ᴴ = s⁻¹ • (s • (D 1)ᴴ + burnsideE1 ℂ) := by
      change (D 1 + ((n : ℂ) + 1)⁻¹ • E 1)ᴴ = _
      rw [hE1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, hinv_real]
      dsimp [s]; rw [smul_add, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
    rw [hD0, hD1]
    let dRow : Fin 4 × Fin 4 → ℂ := fun p => (s⁻¹) ^ (p.1.val + 1 + (4 - p.2.val) % 4)
    have hFactor : wordFlat16 (s⁻¹ • (s • (D 0)ᴴ + burnsideE0 ℂ))
          (s⁻¹ • (s • (D 1)ᴴ + burnsideE1 ℂ)) =
        Matrix.diagonal dRow *
          wordFlat16 (s • (D 0)ᴴ + burnsideE0 ℂ) (s • (D 1)ᴴ + burnsideE1 ℂ) := by
      ext p q
      rw [Matrix.diagonal_mul]
      let A1 := s • (D 0)ᴴ + burnsideE0 ℂ
      let B1 := s • (D 1)ᴴ + burnsideE1 ℂ
      change ((s⁻¹ • B1) ^ p.1.val * (s⁻¹ • A1) * (s⁻¹ • B1) ^ ((4 - p.2.val) % 4)) q.1 q.2 =
        dRow p * (B1 ^ p.1.val * A1 * B1 ^ ((4 - p.2.val) % 4)) q.1 q.2
      rw [smul_pow, smul_pow]
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, dRow, pow_add, pow_one,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hFactor, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ hPs_ne
    exact Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (inv_ne_zero hs_ne)
  · intro i r c
    change Filter.Tendsto (fun n : ℕ => D i r c + ((n : ℂ) + 1)⁻¹ * E i r c)
      Filter.atTop (nhds (D i r c))
    have hinv0 : Filter.Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹)) Filter.atTop (nhds 0) := by
      have hreal : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 1) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop
        simpa only [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat
      have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      have heq : (Complex.ofReal ∘ fun n : ℕ => ((n : ℝ) + 1)⁻¹) =
          fun n : ℕ => ((n : ℂ) + 1)⁻¹ := by
        ext n; dsimp; push_cast; rfl
      rwa [heq, Complex.ofReal_zero] at hcomp
    have hmul := hinv0.mul (tendsto_const_nhds (x := E i r c))
    have hadd := (tendsto_const_nhds (x := D i r c)).add hmul
    rw [zero_mul, add_zero] at hadd
    exact hadd

/-- Closedness transfer from jointly irreducible Bob couplings to arbitrary Bob couplings. -/
theorem inSchmidtCone_two_schurGraphDilate_of_jointlyIrreducible
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hirr : ∀ D' : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ,
      IsJointlyIrreducibleCoupling D' → InSchmidtCone 2 (schurGraphDilate D' τ))
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    InSchmidtCone 2 (schurGraphDilate D τ) := by
  obtain ⟨D_seq, ⟨N, hN_irr⟩, h_tendsto⟩ := exists_jointlyIrreducibleCoupling_tendsto D
  have hmem_ev : ∀ n ≥ N,
      toFlat (schurGraphDilate (D_seq n) τ) ∈
        toFlat '' {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ} :=
    fun n hn => ⟨schurGraphDilate (D_seq n) τ, hirr (D_seq n) (hN_irr n hn), rfl⟩
  have hG_tendsto : ∀ (p : Fin 3 × Fin 4) (q : Fin 2 × Fin 4),
      Filter.Tendsto (fun n => schurGraphMatrix (D_seq n) p q) Filter.atTop
        (nhds (schurGraphMatrix D p q)) := by
    intro ⟨p1, p2⟩ ⟨q1, q2⟩
    refine Fin.lastCases ?_ ?_ p1
    · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, Matrix.conjTranspose_apply]
      exact (Complex.continuous_conj.continuousAt.tendsto.comp (h_tendsto q1 q2 p2)).neg
    · intro p'
      simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc]
      exact tendsto_const_nhds
  have hDil_tendsto : Filter.Tendsto (fun n => toFlat (schurGraphDilate (D_seq n) τ))
      Filter.atTop (nhds (toFlat (schurGraphDilate D τ))) := by
    rw [tendsto_pi_nhds]
    intro ⟨u, v⟩
    simp only [toFlat, schurGraphDilate, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine tendsto_finsetSum _ fun q _ => Filter.Tendsto.mul ?_ ?_
    · exact tendsto_finsetSum _ fun p _ => (hG_tendsto u p).mul tendsto_const_nhds
    · exact Complex.continuous_conj.continuousAt.tendsto.comp (hG_tendsto v q)
  have hlim_mem : toFlat (schurGraphDilate D τ) ∈
      toFlat '' {ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ | InSchmidtCone 2 ρ} :=
    (isClosed_inSchmidtConeFlat 2).mem_of_tendsto hDil_tendsto
      (Filter.eventually_atTop.mpr ⟨N, hmem_ev⟩)
  obtain ⟨ρ, hρ_cone, hEq⟩ := hlim_mem
  rwa [toFlat_injective hEq] at hρ_cone

/-- **Sharpened Irreducible-Coupling Hankel & Co-Hankel Master Reduction of Yang–Leung–Tang
Question 3.9 (`3 ⊗ 4`)**:
by `exists_jointlyIrreducibleCoupling_tendsto` and `isClosed_inSchmidtConeFlat 2`, Question 3.9
reduces unconditionally to proving `InSchmidtCone 2 (schurGraphDilate D τ)` solely for **jointly
irreducible** Bob couplings (`IsJointlyIrreducibleCoupling D`) on extremal Hankel and Co-Hankel
`2 ⊗ 4` PPT states. -/
theorem qutritQuquartQuestion39_of_irreducible_hankel_and_coHankel
    (hhankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ := hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ
        IsPPT τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
        InSchmidtCone 2 (schurGraphDilate D τ))
    (hcoHankel : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ),
      IsJointlyIrreducibleCoupling D →
      ∀ (K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ),
        K₅ * K₅_inv = 1 → K₅_inv * K₅ = 1 →
        let τ := partialTransposeB (hankelEmbed24 * (K₅ * K₅ᴴ) * hankelEmbed24ᴴ)
        IsPPT τ → HasOperatorRankAtMost 6 τ →
        InSchmidtCone 2 (schurGraphDilate D τ)) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) :=
  qutritQuquartQuestion39_of_hankel_and_coHankel
    (fun D K₅ K₅_inv hK1 hK2 hP hpt6 =>
      inSchmidtCone_two_schurGraphDilate_of_jointlyIrreducible
        (fun D' hD' => hhankel D' hD' K₅ K₅_inv hK1 hK2 hP hpt6) D)
    (fun D K₅ K₅_inv hK1 hK2 hP hr6 =>
      inSchmidtCone_two_schurGraphDilate_of_jointlyIrreducible
        (fun D' hD' => hcoHankel D' hD' K₅ K₅_inv hK1 hK2 hP hr6) D)

/-! ### Section 2: Exact `c`-plane characterization of `HasSchmidtRankAtMost 2` & reducible AGKL counterexample -/

/-- Three-row linear-dependence characterization of `HasSchmidtRankAtMost 2` on `Fin 3 × n`. -/
theorem hasSchmidtRankAtMost_two_fin3_iff {n : Type*} (Ψ : Fin 3 × n → ℂ) :
    HasSchmidtRankAtMost 2 Ψ ↔
      ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ ∀ b : n, a 0 * Ψ (0, b) + a 1 * Ψ (1, b) + a 2 * Ψ (2, b) = 0 := by
  constructor
  · rintro ⟨u, v, rfl⟩
    let c : Fin 3 → ℂ :=
      fun i =>
        if i = 0 then u 0 1 * u 1 2 - u 0 2 * u 1 1
        else if i = 1 then u 0 2 * u 1 0 - u 0 0 * u 1 2
        else u 0 0 * u 1 1 - u 0 1 * u 1 0
    by_cases hc : c ≠ 0
    · refine ⟨c, hc, fun b => ?_⟩
      have h0 : c 0 = u 0 1 * u 1 2 - u 0 2 * u 1 1 := rfl
      have h1 : c 1 = u 0 2 * u 1 0 - u 0 0 * u 1 2 := rfl
      have h2 : c 2 = u 0 0 * u 1 1 - u 0 1 * u 1 0 := rfl
      rw [h0, h1, h2]
      simp only [Fin.sum_univ_two, Pi.add_apply, vecTensor]
      ring
    · push Not at hc
      have hc0 : u 0 1 * u 1 2 - u 0 2 * u 1 1 = 0 := congrFun hc 0
      have hc1 : u 0 2 * u 1 0 - u 0 0 * u 1 2 = 0 := congrFun hc 1
      have hc2 : u 0 0 * u 1 1 - u 0 1 * u 1 0 = 0 := congrFun hc 2
      by_cases hu00 : u 0 0 ≠ 0
      · let a : Fin 3 → ℂ := fun i => if i = 0 then -u 0 1 else if i = 1 then u 0 0 else 0
        refine ⟨a, fun h => hu00 (congrFun h 1), fun b => ?_⟩
        change (-u 0 1) * (∑ r : Fin 2, vecTensor (u r) (v r) (0, b)) +
          u 0 0 * (∑ r : Fin 2, vecTensor (u r) (v r) (1, b)) +
          0 * (∑ r : Fin 2, vecTensor (u r) (v r) (2, b)) = 0
        simp only [Fin.sum_univ_two, vecTensor]
        linear_combination (v 1 b) * hc2
      · push Not at hu00
        by_cases hu01 : u 0 1 ≠ 0
        · let a : Fin 3 → ℂ := fun i => if i = 0 then 1 else 0
          refine ⟨a, fun h => one_ne_zero (congrFun h 0), fun b => ?_⟩
          have hu10 : u 1 0 = 0 := by
            have : -(u 0 1 * u 1 0) = 0 := by rw [hu00] at hc2; linear_combination hc2
            exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_left hu01
          change 1 * (∑ r : Fin 2, vecTensor (u r) (v r) (0, b)) +
            0 * (∑ r : Fin 2, vecTensor (u r) (v r) (1, b)) +
            0 * (∑ r : Fin 2, vecTensor (u r) (v r) (2, b)) = 0
          simp [Fin.sum_univ_two, vecTensor, hu00, hu10]
        · push Not at hu01
          by_cases hu02 : u 0 2 ≠ 0
          · let a : Fin 3 → ℂ := fun i => if i = 0 then 1 else 0
            refine ⟨a, fun h => one_ne_zero (congrFun h 0), fun b => ?_⟩
            have hu10 : u 1 0 = 0 := by
              have : u 0 2 * u 1 0 = 0 := by rw [hu00] at hc1; linear_combination hc1
              exact (mul_eq_zero.mp this).resolve_left hu02
            change 1 * (∑ r : Fin 2, vecTensor (u r) (v r) (0, b)) +
              0 * (∑ r : Fin 2, vecTensor (u r) (v r) (1, b)) +
              0 * (∑ r : Fin 2, vecTensor (u r) (v r) (2, b)) = 0
            simp [Fin.sum_univ_two, vecTensor, hu00, hu10]
          · push Not at hu02
            by_cases hu10 : u 1 0 = 0
            · let a : Fin 3 → ℂ := fun i => if i = 0 then 1 else 0
              refine ⟨a, fun h => one_ne_zero (congrFun h 0), fun b => ?_⟩
              change 1 * (∑ r : Fin 2, vecTensor (u r) (v r) (0, b)) +
                0 * (∑ r : Fin 2, vecTensor (u r) (v r) (1, b)) +
                0 * (∑ r : Fin 2, vecTensor (u r) (v r) (2, b)) = 0
              simp [Fin.sum_univ_two, vecTensor, hu00, hu10]
            · let a : Fin 3 → ℂ := fun i => if i = 0 then -u 1 1 else if i = 1 then u 1 0 else 0
              refine ⟨a, fun h => hu10 (congrFun h 1), fun b => ?_⟩
              change (-u 1 1) * (∑ r : Fin 2, vecTensor (u r) (v r) (0, b)) +
                u 1 0 * (∑ r : Fin 2, vecTensor (u r) (v r) (1, b)) +
                0 * (∑ r : Fin 2, vecTensor (u r) (v r) (2, b)) = 0
              simp only [Fin.sum_univ_two, vecTensor, hu00, hu01]
              ring
  · rintro ⟨a, ha_ne, hrel⟩
    by_cases ha2 : a 2 ≠ 0
    · let u : Fin 2 → Fin 3 → ℂ := fun r i =>
        if r = 0 then (if i = 0 then 1 else if i = 1 then 0 else -(a 0 / a 2))
        else (if i = 0 then 0 else if i = 1 then 1 else -(a 1 / a 2))
      refine ⟨u, ![fun b => Ψ (0, b), fun b => Ψ (1, b)], ?_⟩
      ext ⟨i, b⟩
      have hb := hrel b
      rw [Finset.sum_apply, Fin.sum_univ_two]
      fin_cases i
      · simp [u, vecTensor]
      · simp [u, vecTensor]
      · dsimp [u, vecTensor]; field_simp [ha2]; linear_combination hb
    · push Not at ha2
      by_cases ha1 : a 1 ≠ 0
      · let u : Fin 2 → Fin 3 → ℂ := fun r i =>
          if r = 0 then (if i = 0 then 1 else if i = 1 then -(a 0 / a 1) else 0)
          else (if i = 2 then 1 else 0)
        refine ⟨u, ![fun b => Ψ (0, b), fun b => Ψ (2, b)], ?_⟩
        ext ⟨i, b⟩
        have hb := hrel b; rw [ha2, zero_mul, add_zero] at hb
        rw [Finset.sum_apply, Fin.sum_univ_two]
        fin_cases i
        · simp [u, vecTensor]
        · dsimp [u, vecTensor]; field_simp [ha1]; linear_combination hb
        · simp [u, vecTensor]
      · push Not at ha1
        have ha0 : a 0 ≠ 0 := by
          intro ha0
          apply ha_ne; ext i; fin_cases i <;> assumption
        let u : Fin 2 → Fin 3 → ℂ := fun r i =>
          if r = 0 then (if i = 1 then 1 else 0) else (if i = 2 then 1 else 0)
        refine ⟨u, ![fun b => Ψ (1, b), fun b => Ψ (2, b)], ?_⟩
        ext ⟨i, b⟩
        have hb := hrel b; rw [ha1, ha2, zero_mul, zero_mul, add_zero, add_zero] at hb
        have h0b : Ψ (0, b) = 0 := (mul_eq_zero.mp hb).resolve_left ha0
        rw [Finset.sum_apply, Fin.sum_univ_two]
        fin_cases i
        · simp [u, vecTensor, h0b]
        · simp [u, vecTensor]
        · simp [u, vecTensor]

/-- Explicit `c`-plane characterization of `HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec φ)`. -/
theorem hasSchmidtRankAtMost_two_schurGraphMatrix_iff_cplane
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (φ : Fin 2 × Fin 4 → ℂ) :
    HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec φ) ↔
      ∃ a : Fin 3 → ℂ, a ≠ 0 ∧
        ((a 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a 2 • (D 0)ᴴ).mulVec (fun c => φ (0, c)) +
          (a 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a 2 • (D 1)ᴴ).mulVec (fun c => φ (1, c))) = 0 := by
  rw [hasSchmidtRankAtMost_two_fin3_iff]
  have hrow0 : ∀ b : Fin 4, (schurGraphMatrix D).mulVec φ (0, b) = φ (0, b) := fun b => by
    change (schurGraphMatrix D).mulVec φ (Fin.castSucc (0 : Fin 2), b) = φ (0, b)
    simp only [schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.lastCases_castSucc]
    simp
  have hrow1 : ∀ b : Fin 4, (schurGraphMatrix D).mulVec φ (1, b) = φ (1, b) := fun b => by
    change (schurGraphMatrix D).mulVec φ (Fin.castSucc (1 : Fin 2), b) = φ (1, b)
    simp only [schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.lastCases_castSucc]
    simp
  have hrow2 : ∀ b : Fin 4, (schurGraphMatrix D).mulVec φ (2, b) =
      -((D 0)ᴴ.mulVec (fun c => φ (0, c)) b + (D 1)ᴴ.mulVec (fun c => φ (1, c)) b) := fun b => by
    change (schurGraphMatrix D).mulVec φ (Fin.last 2, b) = _
    simp only [schurGraphMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.lastCases_last, Matrix.conjTranspose_apply, neg_mul,
      Finset.sum_neg_distrib, neg_add]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun b => ?_
  rw [hrow0 b, hrow1 b, hrow2 b]
  simp only [Pi.add_apply, Pi.zero_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linear_combination h

/-- Exact Hankel Gram matrix `G_AGKL = diag(1, 1/2, 1/4, 1/2, 1) - (1/2)(E_{0, 4} + E_{4, 0})`. -/
noncomputable def agklGram5 : Matrix (Fin 5) (Fin 5) ℂ :=
  ![![1, 0, 0, 0, -(1 / 2)],
    ![0, 1 / 2, 0, 0, 0],
    ![0, 0, 1 / 4, 0, 0],
    ![0, 0, 0, 1 / 2, 0],
    ![-(1 / 2), 0, 0, 0, 1]]

/-- Canonical birank-`(5, 5)` AGKL Hankel state `τ_AGKL = hankelEmbed24 * agklGram5 * hankelEmbed24ᴴ`. -/
noncomputable def agklHankelState : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  hankelEmbed24 * agklGram5 * hankelEmbed24ᴴ

/-- Reducible Bob coupling `D_0 = -E_{1, 2}, D_1 = -E_{2, 3}`. -/
def agklReducibleCoupling : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ :=
  fun i r c =>
    if i = 0 then (if r = 1 ∧ c = 2 then (-1 : ℂ) else 0)
    else (if r = 2 ∧ c = 3 then (-1 : ℂ) else 0)

/-- Rank-`1` kernel vector `ψ_1 = |0, 0⟩ - 2 |1, 1⟩ ∈ ker(partialTransposeB agklHankelState)`. -/
def agklKerVec1 : Fin 2 × Fin 4 → ℂ :=
  fun p =>
    if p = (0, 0) then 1
    else if p = (1, 1) then -2
    else 0

private theorem hankelEmbed24_mulVec_apply (y : Fin 5 → ℂ) (i : Fin 2) (b : Fin 4) :
    hankelEmbed24.mulVec y (i, b) = if i = 0 then y b.castSucc else y b.succ := by
  fin_cases i <;> fin_cases b <;>
    simp [hankelEmbed24, Matrix.mulVec, dotProduct]

private theorem agklHankelState_apply (i j : Fin 2) (a b : Fin 4) :
    agklHankelState (i, a) (j, b) =
      agklGram5 (if i = 0 then a.castSucc else a.succ) (if j = 0 then b.castSucc else b.succ) := by
  dsimp [agklHankelState]
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    simp [hankelEmbed24, Matrix.mul_apply]

/-- **Exact Boundary Counterexample Refuting Universal Strict `hker_pt` on Reducible Couplings**. -/
theorem agkl_reducible_coupling_rankOne_ker_pt_nonneg :
    IsPPT agklHankelState ∧
    (pureProj agklKerVec1).PosSemidef ∧
    pureProj agklKerVec1 ≠ 0 ∧
    pureProj agklKerVec1 * partialTransposeB agklHankelState = 0 ∧
    ¬ IsJointlyIrreducibleCoupling agklReducibleCoupling ∧
    ∀ y : Fin 5 → ℂ,
      HasSchmidtRankAtMost 2
        ((schurGraphMatrix agklReducibleCoupling).mulVec (hankelEmbed24.mulVec y)) →
      0 ≤ (star (hankelEmbed24.mulVec y) ⬝ᵥ
        (partialTransposeB (pureProj agklKerVec1)).mulVec (hankelEmbed24.mulVec y)).re := by
  have hhalf_nn : (0 : ℂ) ≤ (1 / 2 : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hquarter_nn : (0 : ℂ) ≤ (1 / 4 : ℂ) :=
    Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hG_psd : agklGram5.PosSemidef := by
    let v0 : Fin 5 → ℂ := ![1, 0, 0, 0, -1]
    let v1 : Fin 5 → ℂ := ![1, 0, 0, 0, 0]
    let v2 : Fin 5 → ℂ := ![0, 0, 0, 0, 1]
    let v3 : Fin 5 → ℂ := ![0, 1, 0, 0, 0]
    let v4 : Fin 5 → ℂ := ![0, 0, 1, 0, 0]
    let v5 : Fin 5 → ℂ := ![0, 0, 0, 1, 0]
    have hG_eq : agklGram5 =
        (1 / 2 : ℂ) • pureProj v0 + (1 / 2 : ℂ) • pureProj v1 +
        (1 / 2 : ℂ) • pureProj v2 + (1 / 2 : ℂ) • pureProj v3 +
        (1 / 4 : ℂ) • pureProj v4 + (1 / 2 : ℂ) • pureProj v5 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [agklGram5, v0, v1, v2, v3, v4, v5, pureProj] <;> norm_num
    rw [hG_eq]
    exact ((((((pureProj_posSemidef v0).smul hhalf_nn).add
      ((pureProj_posSemidef v1).smul hhalf_nn)).add
      ((pureProj_posSemidef v2).smul hhalf_nn)).add
      ((pureProj_posSemidef v3).smul hhalf_nn)).add
      ((pureProj_posSemidef v4).smul hquarter_nn)).add
      ((pureProj_posSemidef v5).smul hhalf_nn)
  have hτ_psd : agklHankelState.PosSemidef := by
    obtain ⟨t, ψ, hEq⟩ := (posSemidef_iff_exists_sum_pureProj agklGram5).mp hG_psd
    have hτ_eq : agklHankelState = ∑ k : Fin t, pureProj (hankelEmbed24.mulVec (ψ k)) := by
      dsimp [agklHankelState]
      rw [hEq, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext p q
      simp only [Matrix.mul_apply, pureProj, Matrix.conjTranspose_apply, Matrix.mulVec,
        dotProduct, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hτ_eq]
    exact posSemidef_sum_pureProj Finset.univ _
  have hτ_pt_psd : (partialTransposeB agklHankelState).PosSemidef := by
    let w0 : Fin 2 × Fin 4 → ℂ := fun p => if p = (0, 3) then 1 else if p = (1, 0) then -1 else 0
    let w1 : Fin 2 × Fin 4 → ℂ := fun p => if p = (0, 0) then 2 else if p = (1, 1) then 1 else 0
    let w2 : Fin 2 × Fin 4 → ℂ := fun p => if p = (0, 2) then 1 else if p = (1, 3) then 2 else 0
    let w3 : Fin 2 × Fin 4 → ℂ := fun p => if p = (0, 1) then 1 else if p = (1, 2) then 1 else 0
    let w4 : Fin 2 × Fin 4 → ℂ := fun p => if p = (0, 1) then 1 else 0
    let w5 : Fin 2 × Fin 4 → ℂ := fun p => if p = (1, 2) then 1 else 0
    have hpt_eq : partialTransposeB agklHankelState =
        (1 / 2 : ℂ) • pureProj w0 + (1 / 4 : ℂ) • pureProj w1 +
        (1 / 4 : ℂ) • pureProj w2 + (1 / 4 : ℂ) • pureProj w3 +
        (1 / 4 : ℂ) • pureProj w4 + (1 / 4 : ℂ) • pureProj w5 := by
      ext ⟨i, a⟩ ⟨j, b⟩
      change agklHankelState (i, b) (j, a) = _
      rw [agklHankelState_apply]
      fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
        simp [agklGram5, w0, w1, w2, w3, w4, w5, pureProj] <;> norm_num
    rw [hpt_eq]
    exact ((((((pureProj_posSemidef w0).smul hhalf_nn).add
      ((pureProj_posSemidef w1).smul hquarter_nn)).add
      ((pureProj_posSemidef w2).smul hquarter_nn)).add
      ((pureProj_posSemidef w3).smul hquarter_nn)).add
      ((pureProj_posSemidef w4).smul hquarter_nn)).add
      ((pureProj_posSemidef w5).smul hquarter_nn)
  refine ⟨⟨hτ_psd, hτ_pt_psd⟩, pureProj_posSemidef agklKerVec1, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congr_fun (congr_fun h0 (0, 0)) (0, 0)
    simp [pureProj, agklKerVec1] at h1
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Matrix.zero_apply, Fintype.sum_prod_type, partialTransposeB,
      agklHankelState_apply]
    fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
      simp [pureProj, agklKerVec1, agklGram5, Fin.sum_univ_two, Fin.sum_univ_four, map_ofNat] <;>
      norm_num
  · intro hirr
    let W : Submodule ℂ (Fin 4 → ℂ) :=
      { carrier := {x | x 0 = 0 ∧ x 1 = 0}
        add_mem' := fun hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
        zero_mem' := ⟨rfl, rfl⟩
        smul_mem' := fun c _ hx => ⟨by simp [hx.1], by simp [hx.2]⟩ }
    have hW0 : ∀ x ∈ W, (agklReducibleCoupling 0)ᴴ.mulVec x ∈ W := fun x _ =>
      ⟨by simp [agklReducibleCoupling, Matrix.mulVec, dotProduct],
       by simp [agklReducibleCoupling, Matrix.mulVec, dotProduct]⟩
    have hW1 : ∀ x ∈ W, (agklReducibleCoupling 1)ᴴ.mulVec x ∈ W := fun x _ =>
      ⟨by simp [agklReducibleCoupling, Matrix.mulVec, dotProduct],
       by simp [agklReducibleCoupling, Matrix.mulVec, dotProduct]⟩
    rcases hirr W hW0 hW1 with hbot | htop
    · have hm : (![0, 0, 1, 0] : Fin 4 → ℂ) ∈ W := ⟨rfl, rfl⟩
      rw [hbot] at hm
      have h2 := congrFun (show (![0, 0, 1, 0] : Fin 4 → ℂ) = 0 from hm) 2
      norm_num at h2
    · have hm : (![1, 0, 0, 0] : Fin 4 → ℂ) ∈ W := by rw [htop]; trivial
      exact one_ne_zero hm.1
  · intro y hsr
    let φ := hankelEmbed24.mulVec y
    have hφ : ∀ (i : Fin 2) (b : Fin 4), φ (i, b) = if i = 0 then y b.castSucc else y b.succ :=
      hankelEmbed24_mulVec_apply y
    have hquad : (star φ ⬝ᵥ (partialTransposeB (pureProj agklKerVec1)).mulVec φ).re =
        Complex.normSq (y 0) + 4 * Complex.normSq (y 2) - 4 * Complex.normSq (y 1) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
        Fin.sum_univ_four, partialTransposeB, pureProj, agklKerVec1, hφ,
        Pi.star_apply, Complex.star_def, Complex.normSq_apply]
      norm_num
      ring
    change 0 ≤ (star φ ⬝ᵥ (partialTransposeB (pureProj agklKerVec1)).mulVec φ).re
    rw [hquad]
    obtain ⟨a, ha_ne, hrel⟩ :=
      (hasSchmidtRankAtMost_two_schurGraphMatrix_iff_cplane agklReducibleCoupling φ).mp hsr
    have hc0 : a 0 * y 0 + a 1 * y 1 = 0 := by
      have h := congrFun hrel 0
      simpa [hφ, agklReducibleCoupling, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hc1 : a 0 * y 1 + a 1 * y 2 = 0 := by
      have h := congrFun hrel 1
      simpa [hφ, agklReducibleCoupling, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h
    have hc2 : a 0 * y 2 + a 1 * y 3 + a 2 * y 1 = 0 := by
      have h := congrFun hrel 2
      simp only [hφ, agklReducibleCoupling, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Pi.add_apply, Pi.zero_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.conjTranspose_apply, smul_eq_mul] at h
      norm_num at h
      linear_combination h
    by_cases hy1 : y 1 = 0
    · rw [hy1, Complex.normSq_zero]
      have h0 := Complex.normSq_nonneg (y 0)
      have h2 := Complex.normSq_nonneg (y 2)
      linarith
    · have ha0 : a 0 ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_add] at hc0
        have ha1 : a 1 = 0 := (mul_eq_zero.mp hc0).resolve_right hy1
        rw [h0, ha1, zero_mul, zero_mul, add_zero, zero_add] at hc2
        have ha2 : a 2 = 0 := (mul_eq_zero.mp hc2).resolve_right hy1
        apply ha_ne; ext i; fin_cases i <;> assumption
      have ha1 : a 1 ≠ 0 := by
        intro h1
        rw [h1, zero_mul, add_zero] at hc1
        exact ha0 ((mul_eq_zero.mp hc1).resolve_right hy1)
      have hprod : y 0 * y 2 = y 1 * y 1 := by
        have hmul : (a 0 * a 1) * (y 0 * y 2 - y 1 * y 1) = 0 := by
          linear_combination a 1 * y 2 * hc0 - a 1 * y 1 * hc1
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha0 ha1))
      have hnsq : Complex.normSq (y 1) * Complex.normSq (y 1) =
          Complex.normSq (y 0) * Complex.normSq (y 2) := by
        rw [← Complex.normSq_mul, ← Complex.normSq_mul, hprod]
      have hsqrt : Complex.normSq (y 1) =
          Real.sqrt (Complex.normSq (y 0)) * Real.sqrt (Complex.normSq (y 2)) := by
        rw [← Real.sqrt_mul (Complex.normSq_nonneg _), ← hnsq,
          Real.sqrt_mul_self (Complex.normSq_nonneg _)]
      have hsq_nonneg : 0 ≤ (Real.sqrt (Complex.normSq (y 0)) -
          2 * Real.sqrt (Complex.normSq (y 2))) ^ 2 := sq_nonneg _
      have hexp : (Real.sqrt (Complex.normSq (y 0)) -
          2 * Real.sqrt (Complex.normSq (y 2))) ^ 2 =
          Complex.normSq (y 0) + 4 * Complex.normSq (y 2) - 4 * Complex.normSq (y 1) := by
        rw [hsqrt]
        have hs0 : Real.sqrt (Complex.normSq (y 0)) * Real.sqrt (Complex.normSq (y 0)) =
            Complex.normSq (y 0) := Real.mul_self_sqrt (Complex.normSq_nonneg _)
        have hs2 : Real.sqrt (Complex.normSq (y 2)) * Real.sqrt (Complex.normSq (y 2)) =
            Complex.normSq (y 2) := Real.mul_self_sqrt (Complex.normSq_nonneg _)
        nlinarith [hs0, hs2]
      linarith

/-! ### Section 3: Explicit degree-`4` `hankelCramerVec` parameterization of `X_D` & moment-curve boundary -/

/-- Signed `4 × 4` maximal-minor Cramer vector in `ker L` for any `4 × 5` matrix `L`. -/
def cramerVec45 (L : Matrix (Fin 4) (Fin 5) ℂ) : Fin 5 → ℂ :=
  fun k => (-1 : ℂ) ^ k.val * (L.submatrix id k.succAbove).det

/-- Five-line cofactor identity `L.mulVec (cramerVec45 L) = 0`. -/
theorem mulVec_cramerVec45_eq_zero (L : Matrix (Fin 4) (Fin 5) ℂ) :
    L.mulVec (cramerVec45 L) = 0 := by
  ext i
  let M : Matrix (Fin 5) (Fin 5) ℂ := Fin.cases (L i) L
  have hzero : M.det = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext k; rfl)
  rw [Matrix.det_succ_row_zero] at hzero
  have hsub : ∀ k : Fin 5, M.submatrix Fin.succ k.succAbove = L.submatrix id k.succAbove :=
    fun k => by ext r c; rfl
  simp only [Matrix.mulVec, dotProduct, cramerVec45, Pi.zero_apply]
  calc (∑ k : Fin 5, L i k * ((-1 : ℂ) ^ k.val * (L.submatrix id k.succAbove).det))
      = ∑ k : Fin 5, (-1 : ℂ) ^ k.val * M 0 k * (M.submatrix Fin.succ k.succAbove).det := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsub k]
        have hM0 : M 0 k = L i k := rfl
        rw [hM0]; ring
    _ = 0 := hzero

/-- The `4 × 5` Hankel pencil matrix representing
`(a_0 I_4 - a_2 (D 0)ᴴ) y_{0..3} + (a_1 I_4 - a_2 (D 1)ᴴ) y_{1..4}` on `y : Fin 5 → ℂ`. -/
def hankelCramerMatrix (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 3 → ℂ) :
    Matrix (Fin 4) (Fin 5) ℂ :=
  fun r k =>
    (∑ c : Fin 4, if k = c.castSucc then
      (a 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a 2 • (D 0)ᴴ) r c else 0) +
    (∑ c : Fin 4, if k = c.succ then
      (a 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a 2 • (D 1)ᴴ) r c else 0)

/-- Homogeneous degree-`4` polynomial parameterization `(a_0, a_1, a_2) ↦ hankelCramerVec D a ∈ X_D`. -/
def hankelCramerVec (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (a : Fin 3 → ℂ) : Fin 5 → ℂ :=
  cramerVec45 (hankelCramerMatrix D a)

theorem hankelCramerMatrix_mulVec_eq (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (a : Fin 3 → ℂ) (y : Fin 5 → ℂ) :
    (hankelCramerMatrix D a).mulVec y =
      (a 0 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a 2 • (D 0)ᴴ).mulVec
        (fun c => hankelEmbed24.mulVec y (0, c)) +
      (a 1 • (1 : Matrix (Fin 4) (Fin 4) ℂ) - a 2 • (D 1)ᴴ).mulVec
        (fun c => hankelEmbed24.mulVec y (1, c)) := by
  simp_rw [hankelEmbed24_mulVec_apply]
  ext r
  fin_cases r <;>
    simp [hankelCramerMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_five] <;>
    ring

/-- Every point `hankelCramerVec D a` (`a ≠ 0`) produces a Schmidt-rank-`≤ 2` vector under
`(schurGraphMatrix D) ∘ hankelEmbed24`. -/
theorem hasSchmidtRankAtMost_two_hankelCramerVec
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    HasSchmidtRankAtMost 2
      ((schurGraphMatrix D).mulVec (hankelEmbed24.mulVec (hankelCramerVec D a))) := by
  rw [hasSchmidtRankAtMost_two_schurGraphMatrix_iff_cplane]
  refine ⟨a, ha, ?_⟩
  rw [← hankelCramerMatrix_mulVec_eq]
  exact mulVec_cramerVec45_eq_zero (hankelCramerMatrix D a)

/-- Along the boundary plane `a_2 = 0`, `hankelCramerVec D ![a_0, a_1, 0]` equals the homogeneous
degree-`4` moment curve `![a_1^4, -a_0 * a_1^3, a_0^2 * a_1^2, -a_0^3 * a_1, a_0^4]`. -/
theorem hankelCramerVec_moment_boundary
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (a₀ a₁ : ℂ) :
    hankelCramerVec D ![a₀, a₁, 0] =
      ![a₁ ^ 4, -(a₀ * a₁ ^ 3), a₀ ^ 2 * a₁ ^ 2, -(a₀ ^ 3 * a₁), a₀ ^ 4] := by
  have hM : ∀ (r : Fin 4) (k : Fin 5),
      hankelCramerMatrix D ![a₀, a₁, 0] r k =
        (if k = r.castSucc then a₀ else 0) + (if k = r.succ then a₁ else 0) := by
    intro r k
    fin_cases r <;> fin_cases k <;>
      simp [hankelCramerMatrix, Fin.sum_univ_four, Matrix.one_apply]
  ext k
  fin_cases k <;>
    (dsimp only [hankelCramerVec, cramerVec45]
     rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
     conv_lhs =>
       simp [Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, hM]
     conv_rhs => simp
     ring)

/-! ### Section 4: Universal `3 × 4` projective intersection (`c_2(𝒪(1)^{⊕ 4}) = 6`) & Morse-index-`≥ 3` settlement -/

private theorem krylov3_det_zero_exists_left_eigenvector
    (B : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ)
    (hdet : (Matrix.of fun i (j : Fin 3) => ((B ^ j.val).mulVec v) i).det = 0) :
    ∃ (a : Fin 3 → ℂ) (μ : ℂ), a ≠ 0 ∧ Bᵀ.mulVec a = μ • a ∧ v ⬝ᵥ a = 0 := by
  classical
  let K : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i (j : Fin 3) => ((B ^ j.val).mulVec v) i
  have hKt_det : Kᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hdet
  obtain ⟨a₀, ha₀_ne, hKa₀⟩ : ∃ a₀ : Fin 3 → ℂ, a₀ ≠ 0 ∧ Kᵀ.mulVec a₀ = 0 := by
    by_contra hno; push Not at hno
    have hker_bot : LinearMap.ker Kᵀ.mulVecLin = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun x hx => by
        by_contra hne; exact hno x hne hx
    have hrn := LinearMap.finrank_range_add_finrank_ker Kᵀ.mulVecLin
    rw [hker_bot, finrank_bot, add_zero] at hrn
    have htop : LinearMap.range Kᵀ.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hrn
    have hsurj : ∀ j : Fin 3, ∃ col : Fin 3 → ℂ, Kᵀ.mulVec col = Pi.single j 1 := fun j => by
      have hm : Pi.single j (1 : ℂ) ∈ LinearMap.range Kᵀ.mulVecLin := by rw [htop]; trivial
      obtain ⟨col, hcol⟩ := hm
      exact ⟨col, hcol⟩
    choose col hcol using hsurj
    let R : Matrix (Fin 3) (Fin 3) ℂ := fun i j => col j i
    have hKR : Kᵀ * R = 1 := by
      ext i j
      change (Kᵀ.mulVec (col j)) i = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [hcol j, Pi.single_apply, Matrix.one_apply]
    have h1 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = (1 : Matrix (Fin 3) (Fin 3) ℂ).det := Matrix.det_one.symm
        _ = (Kᵀ * R).det := by rw [hKR]
        _ = Kᵀ.det * R.det := Matrix.det_mul Kᵀ R
        _ = 0 := by rw [hKt_det, zero_mul]
    exact one_ne_zero h1
  let g : Fin 3 → (Fin 3 → ℂ) := fun j => (B ^ j.val).mulVec v
  let W : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ (Set.range g)
  have hB_inv_W : ∀ x ∈ W, B.mulVec x ∈ W := by
    intro x hx
    refine Submodule.span_induction (fun y hy => ?_) (by simp)
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [Matrix.mulVec_add]; exact Submodule.add_mem W h₁ h₂)
      (fun c y _ hy => by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem W c hy) hx
    obtain ⟨j, rfl⟩ := hy
    fin_cases j
    · change B.mulVec ((B ^ 0).mulVec v) ∈ W
      have : B.mulVec ((B ^ 0).mulVec v) = g 1 := by simp [g]
      rw [this]; exact Submodule.subset_span ⟨1, rfl⟩
    · change B.mulVec ((B ^ 1).mulVec v) ∈ W
      have : B.mulVec ((B ^ 1).mulVec v) = g 2 := by simp [g, pow_two, Matrix.mulVec_mulVec]
      rw [this]; exact Submodule.subset_span ⟨2, rfl⟩
    · change B.mulVec ((B ^ 2).mulVec v) ∈ W
      have hB3 : B * (B ^ 2) = B ^ 3 := by rw [← pow_succ']
      rw [Matrix.mulVec_mulVec, hB3]
      let pB : Polynomial ℂ := B.charpoly
      have hdeg : pB.natDegree = 3 := by
        dsimp [pB]; rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
      have htop : pB.coeff 3 = 1 := by
        rw [← hdeg]; exact (Matrix.charpoly_monic B).leadingCoeff
      have hCH : Polynomial.aeval B pB = 0 := Matrix.aeval_self_charpoly B
      rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ, htop, one_smul] at hCH
      have hpow3 : B ^ 3 = -∑ m ∈ Finset.range 3, pB.coeff m • B ^ m :=
        eq_neg_of_add_eq_zero_right hCH
      rw [hpow3, Matrix.neg_mulVec]
      refine Submodule.neg_mem W ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
      refine Submodule.add_mem W (Submodule.add_mem W ?_ ?_) ?_
      · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨1, rfl⟩)
      · exact Submodule.smul_mem W _ (Submodule.subset_span ⟨2, rfl⟩)
  let E : Submodule ℂ (Fin 3 → ℂ) :=
    { carrier := {a | ∀ x ∈ W, x ⬝ᵥ a = 0}
      add_mem' := fun ha hb x hx => by rw [dotProduct_add, ha x hx, hb x hx, add_zero]
      zero_mem' := fun x _ => dotProduct_zero x
      smul_mem' := fun c a ha x hx => by rw [dotProduct_smul, ha x hx, smul_zero] }
  have ha₀_E : a₀ ∈ E := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ a₀ = 0)
      (fun y hy => ?_) (zero_dotProduct a₀)
      (fun y₁ y₂ _ _ h₁ h₂ => by rw [add_dotProduct, h₁, h₂, add_zero])
      (fun c y _ hy => by rw [smul_dotProduct, hy, smul_zero]) hx
    rcases hy with ⟨j, rfl⟩
    have hj := congrFun hKa₀ j
    simpa [K, g, Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hj
  have hBt_inv_E : ∀ a ∈ E, Bᵀ.mulVec a ∈ E := by
    intro a haE x hxW
    have hEq : x ⬝ᵥ Bᵀ.mulVec a = B.mulVec x ⬝ᵥ a := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hEq]
    exact haE (B.mulVec x) (hB_inv_W x hxW)
  obtain ⟨a, haE, ha_ne, μ, hBta⟩ :=
    exists_eigenvector_in_invariant_submodule Bᵀ E ⟨a₀, ha₀_E, ha₀_ne⟩ hBt_inv_E
  refine ⟨a, μ, ha_ne, hBta, haE v ?_⟩
  have hv_g0 : v = g 0 := by simp [g]
  rw [hv_g0]
  exact Submodule.subset_span ⟨0, rfl⟩

private theorem exists_pencil_krylov3_det_zero
    (A₀ A₁ : Matrix (Fin 3) (Fin 3) ℂ) (v₀ v₁ : Fin 3 → ℂ) :
    ∃ c₀ c₁ : ℂ, (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
      (Matrix.of fun i (j : Fin 3) =>
        (((c₀ • A₀ + c₁ • A₁) ^ j.val).mulVec (c₀ • v₀ + c₁ • v₁)) i).det = 0 := by
  classical
  let vP : Fin 3 → Polynomial ℂ := fun i => Polynomial.C (v₀ i) * Polynomial.X + Polynomial.C (v₁ i)
  let BP : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    fun i j => Polynomial.C (A₀ i j) * Polynomial.X + Polynomial.C (A₁ i j)
  let KP : Matrix (Fin 3) (Fin 3) (Polynomial ℂ) :=
    Matrix.of fun i (j : Fin 3) => ((BP ^ j.val).mulVec vP) i
  let P : Polynomial ℂ := KP.det
  have hEvalKP : ∀ t : ℂ, P.eval t =
      (Matrix.of fun i (j : Fin 3) =>
        (((t • A₀ + A₁) ^ j.val).mulVec (t • v₀ + v₁)) i).det := by
    intro t
    dsimp [P]
    change Polynomial.evalRingHom t KP.det = _
    rw [RingHom.map_det]
    congr 1
    have hB_ev : polyEvalMatrix t BP = t • A₀ + A₁ := by
      ext r c
      dsimp only [polyEvalMatrix, BP]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    have hv_ev : (fun r => (vP r).eval t) = t • v₀ + v₁ := by
      ext r
      dsimp only [vP]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    ext i j
    change (((BP ^ j.val).mulVec vP) i).eval t = (((t • A₀ + A₁) ^ j.val).mulVec (t • v₀ + v₁)) i
    have hpow_ev : polyEvalMatrix t (BP ^ j.val) = (t • A₀ + A₁) ^ j.val := by
      rw [polyEvalMatrix_pow, hB_ev]
    rw [← hpow_ev, ← hv_ev]
    simp [polyEvalMatrix, Matrix.mulVec, dotProduct, Polynomial.eval_finsetSum]
  by_cases hdeg : P.degree ≠ 0
  · obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root P hdeg
    rw [Polynomial.IsRoot.def, hEvalKP t₀] at ht₀
    exact ⟨t₀, 1, Or.inr one_ne_zero, by simpa using ht₀⟩
  · push Not at hdeg
    have hnat0 : P.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq hdeg)
    have hcoeff6 : P.coeff 6 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hdeg_le : ∀ (p q : Polynomial ℂ) (m n : ℕ),
        (∀ k > m, p.coeff k = 0) → (∀ k > n, q.coeff k = 0) →
        (∀ k > m + n, (p * q).coeff k = 0) ∧
        (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
      intro p q m n hp hq
      constructor
      · intro k hk
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨r, s⟩ hrs => ?_
        rw [Finset.mem_antidiagonal] at hrs
        by_cases hr : r > m
        · rw [hp r hr, zero_mul]
        · rw [hq s (by omega), mul_zero]
      · rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
        · intro ⟨r, s⟩ hrs hne
          rw [Finset.mem_antidiagonal] at hrs
          by_cases hr : r > m
          · rw [hp r hr, zero_mul]
          · have hs : s > n := by
              have hrm : r ≠ m := fun h => hne (Prod.ext h (by omega))
              omega
            rw [hq s hs, mul_zero]
        · intro hnot
          exfalso; exact hnot (Finset.mem_antidiagonal.mpr rfl)
    have hlin_deg : ∀ (a₁ a₀ : ℂ),
        (∀ k > 1, (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).coeff k = 0) ∧
        (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).coeff 1 = a₁ := by
      intro a₁ a₀
      constructor
      · intro k hk
        have h1 : 1 ≠ k := by omega
        have h0 : k ≠ 0 := by omega
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp [h1, h0]
      · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
        simp
    have hBP_step : ∀ (w : Fin 3 → Polynomial ℂ) (v : Fin 3 → ℂ) (d : ℕ),
        (∀ r : Fin 3, (∀ k > d, (w r).coeff k = 0) ∧ (w r).coeff d = v r) →
        ∀ i : Fin 3,
          (∀ k > d + 1, ((BP.mulVec w) i).coeff k = 0) ∧
          ((BP.mulVec w) i).coeff (d + 1) = (A₀.mulVec v) i := by
      intro w v d hw i
      have hterm : ∀ r : Fin 3,
          (∀ k > 1 + d, (BP i r * w r).coeff k = 0) ∧
          (BP i r * w r).coeff (1 + d) = A₀ i r * v r := fun r => by
        have h1 := hdeg_le (BP i r) (w r) 1 d (hlin_deg (A₀ i r) (A₁ i r)).1 (hw r).1
        rw [(hlin_deg (A₀ i r) (A₁ i r)).2, (hw r).2] at h1
        exact h1
      have hd1 : d + 1 = 1 + d := Nat.add_comm d 1
      rw [hd1]
      dsimp only [Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      constructor
      · intro k hk
        simp only [Polynomial.coeff_add, (hterm 0).1 k hk, (hterm 1).1 k hk, (hterm 2).1 k hk,
          add_zero]
      · simp only [Polynomial.coeff_add, (hterm 0).2, (hterm 1).2, (hterm 2).2]
    have hcol0 : ∀ i : Fin 3,
        (∀ k > 1, (KP i 0).coeff k = 0) ∧ (KP i 0).coeff 1 = v₀ i := fun i => by
      have h0 : KP i 0 = vP i := by dsimp [KP]; rw [pow_zero, Matrix.one_mulVec]
      rw [h0]; exact hlin_deg (v₀ i) (v₁ i)
    have hcol1 : ∀ i : Fin 3,
        (∀ k > 2, (KP i 1).coeff k = 0) ∧ (KP i 1).coeff 2 = (A₀.mulVec v₀) i := fun i => by
      have h1 : KP i 1 = (BP.mulVec (fun r => KP r 0)) i := by
        dsimp [KP]; rw [pow_one, pow_zero, Matrix.one_mulVec]
      rw [h1]; exact hBP_step (fun r => KP r 0) v₀ 1 hcol0 i
    have hcol2 : ∀ i : Fin 3,
        (∀ k > 3, (KP i 2).coeff k = 0) ∧ (KP i 2).coeff 3 = ((A₀ ^ 2).mulVec v₀) i := fun i => by
      have h2 : KP i 2 = (BP.mulVec (fun r => KP r 1)) i := by
        dsimp [KP]; rw [pow_two, ← Matrix.mulVec_mulVec, pow_one]
      have hA2 : (A₀.mulVec (A₀.mulVec v₀)) i = ((A₀ ^ 2).mulVec v₀) i := by
        rw [pow_two, ← Matrix.mulVec_mulVec]
      rw [h2, ← hA2]
      exact hBP_step (fun r => KP r 1) (A₀.mulVec v₀) 2 hcol1 i
    have htriple : ∀ (i₀ i₁ i₂ : Fin 3),
        (KP i₀ 0 * (KP i₁ 1 * KP i₂ 2)).coeff 6 =
          v₀ i₀ * (A₀.mulVec v₀) i₁ * ((A₀ ^ 2).mulVec v₀) i₂ := fun i₀ i₁ i₂ => by
      have h12 := hdeg_le (KP i₁ 1) (KP i₂ 2) 2 3 (hcol1 i₁).1 (hcol2 i₂).1
      have h012 := hdeg_le (KP i₀ 0) (KP i₁ 1 * KP i₂ 2) 1 (2 + 3) (hcol0 i₀).1 h12.1
      change (KP i₀ 0 * (KP i₁ 1 * KP i₂ 2)).coeff (1 + (2 + 3)) = _
      rw [h012.2, h12.2, (hcol0 i₀).2, (hcol1 i₁).2, (hcol2 i₂).2, mul_assoc]
    have htop_eq : P.coeff 6 =
        (Matrix.of fun i (j : Fin 3) => (((A₀ ^ j.val).mulVec v₀) i)).det := by
      dsimp [P]
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      have ht0 : (KP 0 0 * KP 1 1 * KP 2 2).coeff 6 =
          v₀ 0 * (A₀.mulVec v₀) 1 * ((A₀ ^ 2).mulVec v₀) 2 := by
        rw [mul_assoc, htriple 0 1 2]
      have ht1 : (KP 0 1 * KP 1 2 * KP 2 0).coeff 6 =
          v₀ 2 * (A₀.mulVec v₀) 0 * ((A₀ ^ 2).mulVec v₀) 1 := by
        have hc : KP 0 1 * KP 1 2 * KP 2 0 = KP 2 0 * (KP 0 1 * KP 1 2) := by ring
        rw [hc, htriple 2 0 1]
      have ht2 : (KP 0 2 * KP 1 0 * KP 2 1).coeff 6 =
          v₀ 1 * (A₀.mulVec v₀) 2 * ((A₀ ^ 2).mulVec v₀) 0 := by
        have hc : KP 0 2 * KP 1 0 * KP 2 1 = KP 1 0 * (KP 2 1 * KP 0 2) := by ring
        rw [hc, htriple 1 2 0]
      have ht3 : (KP 0 2 * KP 1 1 * KP 2 0).coeff 6 =
          v₀ 2 * (A₀.mulVec v₀) 1 * ((A₀ ^ 2).mulVec v₀) 0 := by
        have hc : KP 0 2 * KP 1 1 * KP 2 0 = KP 2 0 * (KP 1 1 * KP 0 2) := by ring
        rw [hc, htriple 2 1 0]
      have ht4 : (KP 0 1 * KP 1 0 * KP 2 2).coeff 6 =
          v₀ 1 * (A₀.mulVec v₀) 0 * ((A₀ ^ 2).mulVec v₀) 2 := by
        have hc : KP 0 1 * KP 1 0 * KP 2 2 = KP 1 0 * (KP 0 1 * KP 2 2) := by ring
        rw [hc, htriple 1 0 2]
      have ht5 : (KP 0 0 * KP 1 2 * KP 2 1).coeff 6 =
          v₀ 0 * (A₀.mulVec v₀) 2 * ((A₀ ^ 2).mulVec v₀) 1 := by
        have hc : KP 0 0 * KP 1 2 * KP 2 1 = KP 0 0 * (KP 2 1 * KP 1 2) := by ring
        rw [hc, htriple 0 2 1]
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, ht0, ht1, ht2, ht3, ht4, ht5,
        Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
        Matrix.one_mulVec]
      ring
    rw [htop_eq] at hcoeff6
    refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
    simpa using hcoeff6

/-- **Universal `3 × 4` Linear-Form Pencil Rank-Drop Theorem (`c_2(𝒪(1)^{⊕ 4}) = 6`)**. -/
theorem exists_nonzero_left_kernel_of_three_by_four_pencil
    (M : Fin 3 → Matrix (Fin 3) (Fin 4) ℂ) :
    ∃ (c a : Fin 3 → ℂ), c ≠ 0 ∧ a ≠ 0 ∧
      (c 0 • M 0 + c 1 • M 1 + c 2 • M 2)ᵀ.mulVec a = 0 := by
  classical
  by_cases hM2 : ∃ a : Fin 3 → ℂ, a ≠ 0 ∧ (M 2)ᵀ.mulVec a = 0
  · obtain ⟨a, ha_ne, ha_ker⟩ := hM2
    let c : Fin 3 → ℂ := fun i => if i = 2 then 1 else 0
    refine ⟨c, a, fun h => one_ne_zero (congrFun h 2), ha_ne, ?_⟩
    have hc0 : c 0 = 0 := rfl
    have hc1 : c 1 = 0 := rfl
    have hc2 : c 2 = 1 := rfl
    rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_add, zero_add, one_smul]
    exact ha_ker
  · push Not at hM2
    -- Gram matrix `G2 = M 2 * (M 2)ᴴ` has trivial kernel `⊥`, hence is surjective:
    let G2 : Matrix (Fin 3) (Fin 3) ℂ := M 2 * (M 2)ᴴ
    have hG2_ker : LinearMap.ker G2.mulVecLin = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      change (M 2 * (M 2)ᴴ).mulVec x = 0 at hx
      let y : Fin 4 → ℂ := (M 2)ᴴ.mulVec x
      have hnorm : (∑ b : Fin 4, Complex.normSq (y b)) = 0 := by
        have h1 : star x ⬝ᵥ (M 2 * (M 2)ᴴ).mulVec x = star y ⬝ᵥ y := by
          rw [← Matrix.mulVec_mulVec]
          dsimp [y]
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : star y ⬝ᵥ y = ∑ b : Fin 4, ((Complex.normSq (y b) : ℝ) : ℂ) := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hx, dotProduct_zero, h2] at h1
        exact Complex.ofReal_eq_zero.mp (by simpa using h1.symm)
      have hy0 : y = 0 := by
        ext b
        have hb0 := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => Complex.normSq_nonneg (y c)).mp
          hnorm b (Finset.mem_univ b)
        exact Complex.normSq_eq_zero.mp hb0
      have hMt_sx : (M 2)ᵀ.mulVec (star x) = 0 := by
        ext b
        have hb := congrFun hy0 b
        have hconj := congrArg (starRingEnd ℂ) hb
        simpa [y, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.transpose_apply,
          Pi.star_apply, map_sum, map_mul] using hconj
      by_contra hx_ne
      have hsx_ne : star x ≠ 0 := fun h => hx_ne (by simpa using congrArg star h)
      exact hM2 (star x) hsx_ne hMt_sx
    have hG2_surj : LinearMap.range G2.mulVecLin = ⊤ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker G2.mulVecLin
      rw [hG2_ker, finrank_bot, add_zero] at hrn
      exact Submodule.eq_top_of_finrank_eq hrn
    have hG2_inv_ex : ∀ j : Fin 3, ∃ col : Fin 3 → ℂ, G2.mulVec col = Pi.single j 1 := fun j => by
      have hm : Pi.single j (1 : ℂ) ∈ LinearMap.range G2.mulVecLin := by rw [hG2_surj]; trivial
      obtain ⟨col, hcol⟩ := hm
      exact ⟨col, hcol⟩
    choose gCol hgCol using hG2_inv_ex
    let G2_inv : Matrix (Fin 3) (Fin 3) ℂ := fun i j => gCol j i
    have hG2_mul : G2 * G2_inv = 1 := by
      ext i j
      change (G2.mulVec (gCol j)) i = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j
      rw [hgCol j, Pi.single_apply, Matrix.one_apply]
    let R : Matrix (Fin 4) (Fin 3) ℂ := (M 2)ᴴ * G2_inv
    have hM2R : M 2 * R = 1 := by
      dsimp [R]; rw [← Matrix.mul_assoc]; exact hG2_mul
    have hM2_surj : LinearMap.range (M 2).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨R.mulVec y, ?_⟩
      change (M 2).mulVec (R.mulVec y) = y
      rw [Matrix.mulVec_mulVec, hM2R, Matrix.one_mulVec]
    obtain ⟨w₀, hw₀_ne, hM2w₀⟩ : ∃ w₀ : Fin 4 → ℂ, w₀ ≠ 0 ∧ (M 2).mulVec w₀ = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (M 2).mulVecLin
      rw [hM2_surj, finrank_top, Module.finrank_pi, Fintype.card_fin,
        Module.finrank_pi, Fintype.card_fin] at hrn
      have hpos : 0 < Module.finrank ℂ (LinearMap.ker (M 2).mulVecLin) := by omega
      have hne : LinearMap.ker (M 2).mulVecLin ≠ ⊥ := fun hb => by
        rw [hb, finrank_bot] at hpos; exact lt_irrefl 0 hpos
      obtain ⟨w₀, hw₀_ker, hw₀_ne⟩ : ∃ w₀ ∈ LinearMap.ker (M 2).mulVecLin, w₀ ≠ 0 := by
        by_contra hno; push Not at hno
        exact hne ((Submodule.eq_bot_iff _).mpr hno)
      exact ⟨w₀, hw₀_ne, hw₀_ker⟩
    let Q : Matrix (Fin 4) (Fin 4) ℂ := fun b c =>
      if h : c.val < 3 then R b ⟨c.val, h⟩ else w₀ b
    have hQ_ker_bot : LinearMap.ker Q.mulVecLin = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      change Q.mulVec x = 0 at hx
      let x3 : Fin 3 → ℂ := fun j => x j.castSucc
      have hQx : Q.mulVec x = R.mulVec x3 + x 3 • w₀ := by
        ext b
        simp [Q, x3, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three]
        ring
      rw [hQx] at hx
      have hM2_app := congrArg (M 2).mulVec hx
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hM2R, Matrix.one_mulVec,
        Matrix.mulVec_smul, hM2w₀, smul_zero, add_zero, Matrix.mulVec_zero] at hM2_app
      have hR0 : R.mulVec x3 = 0 := by rw [hM2_app, Matrix.mulVec_zero]
      rw [hR0, zero_add] at hx
      have hx3 : x 3 = 0 := (smul_eq_zero.mp hx).resolve_right hw₀_ne
      ext c
      fin_cases c
      · exact congrFun hM2_app 0
      · exact congrFun hM2_app 1
      · exact congrFun hM2_app 2
      · exact hx3
    have hQ_surj : LinearMap.range Q.mulVecLin = ⊤ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Q.mulVecLin
      rw [hQ_ker_bot, finrank_bot, add_zero] at hrn
      exact Submodule.eq_top_of_finrank_eq hrn
    let A₀ : Matrix (Fin 3) (Fin 3) ℂ := M 0 * R
    let A₁ : Matrix (Fin 3) (Fin 3) ℂ := M 1 * R
    let v₀ : Fin 3 → ℂ := (M 0).mulVec w₀
    let v₁ : Fin 3 → ℂ := (M 1).mulVec w₀
    obtain ⟨c₀, c₁, hc01_ne, hKry_zero⟩ := exists_pencil_krylov3_det_zero A₀ A₁ v₀ v₁
    obtain ⟨a, μ, ha_ne, hBta, hva⟩ :=
      krylov3_det_zero_exists_left_eigenvector (c₀ • A₀ + c₁ • A₁) (c₀ • v₀ + c₁ • v₁) hKry_zero
    let c : Fin 3 → ℂ := fun i => if i = 0 then c₀ else if i = 1 then c₁ else -μ
    have hc_ne : c ≠ 0 := by
      intro h0
      rcases hc01_ne with hc0 | hc1
      · exact hc0 (congrFun h0 0)
      · exact hc1 (congrFun h0 1)
    refine ⟨c, a, hc_ne, ha_ne, ?_⟩
    let Lc : Matrix (Fin 3) (Fin 4) ℂ := c 0 • M 0 + c 1 • M 1 + c 2 • M 2
    let u : Fin 4 → ℂ := Lcᵀ.mulVec a
    have hLcR : Lc * R = c₀ • A₀ + c₁ • A₁ + (-μ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      have hc0 : c 0 = c₀ := rfl
      have hc1 : c 1 = c₁ := rfl
      have hc2 : c 2 = -μ := rfl
      dsimp [Lc, A₀, A₁]
      rw [hc0, hc1, hc2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, hM2R]
    have hLcw : Lc.mulVec w₀ = c₀ • v₀ + c₁ • v₁ := by
      have hc0 : c 0 = c₀ := rfl
      have hc1 : c 1 = c₁ := rfl
      have hc2 : c 2 = -μ := rfl
      dsimp [Lc, v₀, v₁]
      rw [hc0, hc1, hc2, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.smul_mulVec, hM2w₀, smul_zero, add_zero]
    have hQtu_cast : ∀ j : Fin 3, (Qᵀ.mulVec u) j.castSucc = ((Lc * R)ᵀ.mulVec a) j := fun j => by
      have hQj : ∀ b : Fin 4, Q b j.castSucc = R b j := fun b => by
        simp [Q, j.isLt]
      simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hQj, Matrix.mul_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    have hQtu_last : (Qᵀ.mulVec u) 3 = Lc.mulVec w₀ ⬝ᵥ a := by
      have hQ3 : ∀ b : Fin 4, Q b 3 = w₀ b := fun b => by
        dsimp [Q]
      simp only [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hQ3,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    have hQtu : Qᵀ.mulVec u = 0 := by
      have hBta_zero : ((c₀ • A₀ + c₁ • A₁ + (-μ) • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᵀ.mulVec a) = 0 := by
        rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
          Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBta]
        ext j; simp
      ext k
      fin_cases k
      · exact (hQtu_cast 0).trans (by rw [hLcR]; exact congrFun hBta_zero 0)
      · exact (hQtu_cast 1).trans (by rw [hLcR]; exact congrFun hBta_zero 1)
      · exact (hQtu_cast 2).trans (by rw [hLcR]; exact congrFun hBta_zero 2)
      · exact hQtu_last.trans (by rw [hLcw]; exact hva)
    ext b
    change u b = 0
    have hm : Pi.single b (1 : ℂ) ∈ LinearMap.range Q.mulVecLin := by rw [hQ_surj]; trivial
    obtain ⟨z, hz⟩ := hm
    have hdot : Q.mulVec z ⬝ᵥ u = z ⬝ᵥ Qᵀ.mulVec u := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    have hbu : Pi.single b (1 : ℂ) ⬝ᵥ u = 0 := by
      change Q.mulVec z = Pi.single b 1 at hz
      rw [← hz, hdot, hQtu, dotProduct_zero]
    rw [dotProduct] at hbu
    simpa [Pi.single_apply] using hbu

/-- **Universal `3`-Dimensional Subspace `SR ≤ 2` Intersection Theorem**. -/
theorem exists_nonzero_schurGraph_sr_le_two_on_threeDim_subspace
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (ξ : Fin 3 → Fin 2 × Fin 4 → ℂ) :
    ∃ c : Fin 3 → ℂ, c ≠ 0 ∧
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (∑ k : Fin 3, c k • ξ k)) := by
  let M : Fin 3 → Matrix (Fin 3) (Fin 4) ℂ :=
    fun k => Matrix.of fun i b => (schurGraphMatrix D).mulVec (ξ k) (i, b)
  obtain ⟨c, a, hc_ne, ha_ne, hker⟩ := exists_nonzero_left_kernel_of_three_by_four_pencil M
  refine ⟨c, hc_ne, (hasSchmidtRankAtMost_two_fin3_iff _).mpr ⟨a, ha_ne, fun b => ?_⟩⟩
  have hb := congrFun hker b
  have hlin : (schurGraphMatrix D).mulVec (∑ k : Fin 3, c k • ξ k) =
      ∑ k : Fin 3, c k • (schurGraphMatrix D).mulVec (ξ k) := by
    simp [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin]
  simp only [M, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hb ⊢
  linear_combination hb

/-- **Unconditional Settlement of All Morse-Index-`≥ 3` Kernel-PT Witnesses**. -/
theorem exists_ker_pt_witness_neg_of_threeDim_neg_subspace
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (τ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (v : Fin 3 → Fin 2 × Fin 4 → ℂ)
    (hneg : ∀ c : Fin 3 → ℂ, c ≠ 0 →
      (star (∑ k : Fin 3, c k • τ.mulVec (v k)) ⬝ᵥ
        (partialTransposeB Q₀).mulVec (∑ k : Fin 3, c k • τ.mulVec (v k))).re < 0) :
    ∃ vStar : Fin 2 × Fin 4 → ℂ,
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec vStar)) ∧
      (star (τ.mulVec vStar) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec vStar)).re < 0 := by
  obtain ⟨c, hc_ne, hsr⟩ :=
    exists_nonzero_schurGraph_sr_le_two_on_threeDim_subspace D (fun k => τ.mulVec (v k))
  refine ⟨∑ k : Fin 3, c k • v k, ?_, ?_⟩
  · have hmv : τ.mulVec (∑ k : Fin 3, c k • v k) = ∑ k : Fin 3, c k • τ.mulVec (v k) := by
      simp [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul]
    rwa [hmv]
  · have hmv : τ.mulVec (∑ k : Fin 3, c k • v k) = ∑ k : Fin 3, c k • τ.mulVec (v k) := by
      simp [Fin.sum_univ_three, Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmv]
    exact hneg c hc_ne

/-! ### Section 5: Exact rank-`1` partial-transpose `4`-square SOS identity & moment-curve zero theorem -/

/-- **Exact `4`-Square SOS Signature `(3, 1)` Identity for Rank-`1` Partial Transpose on `ℂ² ⊗ ℂ⁴`**. -/
theorem rankOne_partialTransposeB_quadForm_sos
    (ψ φ : Fin 2 × Fin 4 → ℂ) :
    (star φ ⬝ᵥ (partialTransposeB (pureProj ψ)).mulVec φ).re =
      Complex.normSq (∑ b : Fin 4, ψ (0, b) * φ (0, b)) +
      Complex.normSq (∑ b : Fin 4, ψ (1, b) * φ (1, b)) +
      (1 / 2 : ℝ) * Complex.normSq
        ((∑ b : Fin 4, ψ (0, b) * φ (1, b)) + (∑ b : Fin 4, ψ (1, b) * φ (0, b))) -
      (1 / 2 : ℝ) * Complex.normSq
        ((∑ b : Fin 4, ψ (0, b) * φ (1, b)) - (∑ b : Fin 4, ψ (1, b) * φ (0, b))) := by
  simp only [dotProduct, Matrix.mulVec, partialTransposeB, pureProj, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_four, Pi.star_apply, Complex.star_def, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Moment-Curve Boundary Zero Theorem for Every Rank-`1` Partial-Transpose Witness**. -/
theorem exists_momentCurve_zero_of_rankOne_partialTransposeB
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (ψ : Fin 2 × Fin 4 → ℂ) :
    ∃ a₀ a₁ : ℂ, (a₀ ≠ 0 ∨ a₁ ≠ 0) ∧
      let y := hankelCramerVec D ![a₀, a₁, 0]
      y ≠ 0 ∧
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (hankelEmbed24.mulVec y)) ∧
      (star (hankelEmbed24.mulVec y) ⬝ᵥ
        (partialTransposeB (pureProj ψ)).mulVec (hankelEmbed24.mulVec y)).re = 0 := by
  by_cases hv3 : ψ (1, 3) = 0
  · refine ⟨(1 : ℂ), (0 : ℂ), Or.inl one_ne_zero, ?_⟩
    dsimp only
    let vInf : Fin 5 → ℂ := ![(0 : ℂ), (0 : ℂ), (0 : ℂ), (0 : ℂ), (1 : ℂ)]
    have hy : hankelCramerVec D ![(1 : ℂ), (0 : ℂ), (0 : ℂ)] = vInf := by
      rw [hankelCramerVec_moment_boundary]
      ext k; fin_cases k <;> simp [vInf]
    have ha_ne : (![(1 : ℂ), (0 : ℂ), (0 : ℂ)] : Fin 3 → ℂ) ≠ 0 :=
      fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h (0 : Fin 3))
    refine ⟨?_, hasSchmidtRankAtMost_two_hankelCramerVec D ha_ne, ?_⟩
    · rw [hy]; intro h0; exact one_ne_zero (α := ℂ) (by simpa [vInf] using congrFun h0 (4 : Fin 5))
    · rw [hy, rankOne_partialTransposeB_quadForm_sos]
      have hH0 : ∀ b : Fin 4, hankelEmbed24.mulVec vInf (0, b) = 0 := by
        intro b; rw [hankelEmbed24_mulVec_apply]; fin_cases b <;> simp [vInf]
      have hH1 : ∀ b : Fin 4, hankelEmbed24.mulVec vInf (1, b) =
          if b = 3 then 1 else 0 := by
        intro b; rw [hankelEmbed24_mulVec_apply]; fin_cases b <;> simp [vInf]
      simp [hH0, hH1, hv3]
  · let p : ℂ → ℂ := fun z => ∑ b : Fin 4, ψ (0, b) * z ^ b.val
    let q : ℂ → ℂ := fun z => ∑ b : Fin 4, ψ (1, b) * z ^ b.val
    let f : ℂ → ℂ := fun z => (ψ (1, 3))⁻¹ * (p z + star z * q z)
    have hf_cont : Continuous f := by
      refine continuous_const.mul (Continuous.add ?_ (Complex.continuous_conj.mul ?_))
      · exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_pow b.val)
      · exact continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_pow b.val)
    let C : ℝ :=
      ‖(ψ (1, 3))⁻¹‖ *
        (‖ψ (0, 0)‖ + ‖ψ (0, 1)‖ + ‖ψ (0, 2)‖ + ‖ψ (0, 3)‖ +
         ‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖)
    let R : ℝ := max 1 (C + 1)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 (C + 1))
    have hR_ge1 : 1 ≤ R := le_max_left 1 (C + 1)
    have hR_gtC : C < R := lt_of_lt_of_le (lt_add_one C) (le_max_right 1 (C + 1))
    obtain ⟨z₀, hz₀⟩ := exists_zero_of_winding_asymptotic hf_cont hR_pos
      (m := 2) (by decide : (2 : ℤ) ≠ 0) (fun θ => by
        let e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        let se : ℂ := star e
        have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
        have hse_norm : ‖se‖ = 1 := by change ‖star e‖ = 1; rw [norm_star, he_norm]
        have he_st : se * e = 1 := by
          change (starRingEnd ℂ) (Complex.exp ((θ : ℂ) * Complex.I)) *
            Complex.exp ((θ : ℂ) * Complex.I) = 1
          rw [← Complex.exp_conj]
          have hc : (starRingEnd ℂ) ((θ : ℂ) * Complex.I) = -((θ : ℂ) * Complex.I) := by
            simp [Complex.conj_ofReal]
          rw [hc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have hst2 : star (Complex.exp (((2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) = se ^ 2 := by
          have hexp2 : Complex.exp (((2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) = e ^ 2 := by
            dsimp [e]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [hexp2, star_pow]
        let z : ℂ := (R : ℂ) * e
        have hz_norm : ‖z‖ = R := by
          dsimp [z]; rw [norm_mul, he_norm, mul_one, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hR_pos]
        have hsz : star z = (R : ℂ) * se := by
          change (starRingEnd ℂ) ((R : ℂ) * e) = (R : ℂ) * (starRingEnd ℂ) e
          rw [map_mul, Complex.conj_ofReal]
        let rem : ℂ := se ^ 2 * ((ψ (1, 3))⁻¹ *
          (p z + star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2)))
        have hlead : se ^ 2 * ((ψ (1, 3))⁻¹ * (star z * (ψ (1, 3) * z ^ 3))) = ((R ^ 4 : ℝ) : ℂ) := by
          rw [hsz]
          dsimp [z]
          have h1 : se ^ 2 * ((ψ (1, 3))⁻¹ * (((R : ℂ) * se) * (ψ (1, 3) * ((R : ℂ) * e) ^ 3))) =
              ((ψ (1, 3))⁻¹ * ψ (1, 3)) * (R : ℂ) ^ 4 * (se * e) ^ 3 := by ring
          rw [h1, inv_mul_cancel₀ hv3, one_mul, he_st, one_pow, mul_one]
          push_cast; rfl
        have hdecomp : star (Complex.exp (((2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * f z =
            ((R ^ 4 : ℝ) : ℂ) + rem := by
          rw [hst2]
          have hq_exp : q z = ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2 + ψ (1, 3) * z ^ 3 := by
            dsimp [q]; rw [Fin.sum_univ_four]; simp
          have hf_exp : f z = (ψ (1, 3))⁻¹ *
              (p z + star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2 + ψ (1, 3) * z ^ 3)) := by
            dsimp [f]; rw [hq_exp]
          rw [hf_exp]
          have hsplit : se ^ 2 * ((ψ (1, 3))⁻¹ *
              (p z + star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2 + ψ (1, 3) * z ^ 3))) =
              se ^ 2 * ((ψ (1, 3))⁻¹ * (star z * (ψ (1, 3) * z ^ 3))) + rem := by
            dsimp [rem]; ring
          rw [hsplit, hlead]
        have hpow_le : ∀ k : ℕ, k ≤ 3 → R ^ k ≤ R ^ 3 := fun k hk =>
          pow_le_pow_right₀ hR_ge1 hk
        have hp_norm : ‖p z‖ ≤ (‖ψ (0, 0)‖ + ‖ψ (0, 1)‖ + ‖ψ (0, 2)‖ + ‖ψ (0, 3)‖) * R ^ 3 := by
          have hp_exp : p z = ψ (0, 0) + ψ (0, 1) * z + ψ (0, 2) * z ^ 2 + ψ (0, 3) * z ^ 3 := by
            dsimp [p]; rw [Fin.sum_univ_four]; simp
          rw [hp_exp]
          calc ‖ψ (0, 0) + ψ (0, 1) * z + ψ (0, 2) * z ^ 2 + ψ (0, 3) * z ^ 3‖
              ≤ ‖ψ (0, 0) + ψ (0, 1) * z + ψ (0, 2) * z ^ 2‖ + ‖ψ (0, 3) * z ^ 3‖ := norm_add_le _ _
            _ ≤ ‖ψ (0, 0) + ψ (0, 1) * z‖ + ‖ψ (0, 2) * z ^ 2‖ + ‖ψ (0, 3) * z ^ 3‖ := by
                linarith [norm_add_le (ψ (0, 0) + ψ (0, 1) * z) (ψ (0, 2) * z ^ 2)]
            _ ≤ ‖ψ (0, 0)‖ + ‖ψ (0, 1) * z‖ + ‖ψ (0, 2) * z ^ 2‖ + ‖ψ (0, 3) * z ^ 3‖ := by
                linarith [norm_add_le (ψ (0, 0)) (ψ (0, 1) * z)]
            _ = ‖ψ (0, 0)‖ * R ^ 0 + ‖ψ (0, 1)‖ * R ^ 1 + ‖ψ (0, 2)‖ * R ^ 2 + ‖ψ (0, 3)‖ * R ^ 3 := by
                simp [norm_pow, hz_norm]
            _ ≤ (‖ψ (0, 0)‖ + ‖ψ (0, 1)‖ + ‖ψ (0, 2)‖ + ‖ψ (0, 3)‖) * R ^ 3 := by
                nlinarith [hpow_le 0 (by omega), hpow_le 1 (by omega), hpow_le 2 (by omega),
                  norm_nonneg (ψ (0, 0)), norm_nonneg (ψ (0, 1)), norm_nonneg (ψ (0, 2)),
                  norm_nonneg (ψ (0, 3))]
        have hq_norm : ‖star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2)‖ ≤
            (‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖) * R ^ 3 := by
          rw [norm_mul, norm_star, hz_norm]
          have hsub : ‖ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2‖ ≤
              (‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖) * R ^ 2 := by
            have hR2 : ∀ k ≤ 2, R ^ k ≤ R ^ 2 := fun k hk => pow_le_pow_right₀ hR_ge1 hk
            calc ‖ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2‖
                ≤ ‖ψ (1, 0) + ψ (1, 1) * z‖ + ‖ψ (1, 2) * z ^ 2‖ := norm_add_le _ _
              _ ≤ ‖ψ (1, 0)‖ + ‖ψ (1, 1) * z‖ + ‖ψ (1, 2) * z ^ 2‖ := by
                  linarith [norm_add_le (ψ (1, 0)) (ψ (1, 1) * z)]
              _ = ‖ψ (1, 0)‖ * R ^ 0 + ‖ψ (1, 1)‖ * R ^ 1 + ‖ψ (1, 2)‖ * R ^ 2 := by
                  simp [norm_pow, hz_norm]
              _ ≤ (‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖) * R ^ 2 := by
                  nlinarith [hR2 0 (by omega), hR2 1 (by omega),
                    norm_nonneg (ψ (1, 0)), norm_nonneg (ψ (1, 1)), norm_nonneg (ψ (1, 2))]
          calc R * ‖ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2‖
              ≤ R * ((‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖) * R ^ 2) :=
                mul_le_mul_of_nonneg_left hsub (le_of_lt hR_pos)
            _ = (‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖) * R ^ 3 := by ring
        have hrem_norm : ‖rem‖ ≤ C * R ^ 3 := by
          change ‖se ^ 2 * ((ψ (1, 3))⁻¹ *
            (p z + star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2)))‖ ≤ C * R ^ 3
          rw [norm_mul, norm_pow, hse_norm, one_pow, one_mul, norm_mul]
          dsimp [C]
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          calc ‖p z + star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2)‖
              ≤ ‖p z‖ + ‖star z * (ψ (1, 0) + ψ (1, 1) * z + ψ (1, 2) * z ^ 2)‖ := norm_add_le _ _
            _ ≤ (‖ψ (0, 0)‖ + ‖ψ (0, 1)‖ + ‖ψ (0, 2)‖ + ‖ψ (0, 3)‖ +
                  ‖ψ (1, 0)‖ + ‖ψ (1, 1)‖ + ‖ψ (1, 2)‖) * R ^ 3 := by linarith
        have hre_ge : -‖rem‖ ≤ rem.re := neg_le_of_abs_le (Complex.abs_re_le_norm rem)
        change 0 < (star (Complex.exp (((2 : ℤ) : ℂ) * (θ : ℂ) * Complex.I)) * f z).re
        rw [hdecomp, Complex.add_re, Complex.ofReal_re]
        have hR3_pos : 0 < R ^ 3 := pow_pos hR_pos 3
        have hCR3 : C * R ^ 3 < R ^ 4 := by
          calc C * R ^ 3 < R * R ^ 3 := mul_lt_mul_of_pos_right hR_gtC hR3_pos
            _ = R ^ 4 := by ring
        linarith)
    have hpq0 : p z₀ + star z₀ * q z₀ = 0 :=
      (mul_eq_zero.mp hz₀).resolve_left (inv_ne_zero hv3)
    refine ⟨-z₀, 1, Or.inr one_ne_zero, ?_⟩
    dsimp only
    have hy : hankelCramerVec D ![-z₀, 1, 0] = ![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] := by
      rw [hankelCramerVec_moment_boundary]
      ext k; fin_cases k <;> simp <;> ring
    refine ⟨?_, hasSchmidtRankAtMost_two_hankelCramerVec D
      (fun h => one_ne_zero (α := ℂ) (by simpa using congrFun h (1 : Fin 3))), ?_⟩
    · rw [hy]; intro h0; exact one_ne_zero (α := ℂ) (by simpa using congrFun h0 (0 : Fin 5))
    · rw [hy, rankOne_partialTransposeB_quadForm_sos]
      have hH0 : ∀ b : Fin 4,
          hankelEmbed24.mulVec (![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] : Fin 5 → ℂ) (0, b) =
            z₀ ^ b.val := by
        intro b; rw [hankelEmbed24_mulVec_apply]; fin_cases b <;> simp
      have hH1 : ∀ b : Fin 4,
          hankelEmbed24.mulVec (![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] : Fin 5 → ℂ) (1, b) =
            z₀ * z₀ ^ b.val := by
        intro b; rw [hankelEmbed24_mulVec_apply]; fin_cases b <;> simp <;> ring
      have hL00 : (∑ b : Fin 4, ψ (0, b) *
          hankelEmbed24.mulVec (![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] : Fin 5 → ℂ) (0, b)) = p z₀ := by
        dsimp [p]; refine Finset.sum_congr rfl fun b _ => by rw [hH0 b]
      have hL01 : (∑ b : Fin 4, ψ (0, b) *
          hankelEmbed24.mulVec (![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] : Fin 5 → ℂ) (1, b)) = z₀ * p z₀ := by
        dsimp [p]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by rw [hH1 b]; ring
      have hL10 : (∑ b : Fin 4, ψ (1, b) *
          hankelEmbed24.mulVec (![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] : Fin 5 → ℂ) (0, b)) = q z₀ := by
        dsimp [q]; refine Finset.sum_congr rfl fun b _ => by rw [hH0 b]
      have hL11 : (∑ b : Fin 4, ψ (1, b) *
          hankelEmbed24.mulVec (![1, z₀, z₀ ^ 2, z₀ ^ 3, z₀ ^ 4] : Fin 5 → ℂ) (1, b)) = z₀ * q z₀ := by
        dsimp [q]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by rw [hH1 b]; ring
      rw [hL00, hL01, hL10, hL11]
      have hp_eq : p z₀ = -(star z₀ * q z₀) := eq_neg_of_add_eq_zero_left hpq0
      rw [hp_eq]
      simp only [Complex.star_def, Complex.normSq_apply, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring

end TruthMines.QuquartPPTSchmidtNumber
