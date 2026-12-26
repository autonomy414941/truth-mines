/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TruthMines.Core.Probability.FreeProbability.GUECharacteristic
public import TruthMines.Core.Probability.FreeProbability.GUEEigenvalueProbability
public import TruthMines.Core.Probability.FreeProbability.WishartEmpirical

/-! # The genuine finite-dimensional GUE spectral law

Equality of the full matrix probability measures is proved by
characteristic functions. The Hermitian Gaussian matrix is precisely a
Haar conjugate of the squared-Vandermonde Gaussian spectral probability.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped BigOperators NNReal ENNReal Topology
namespace TruthMines.Core.Probability.GaussianSpectral
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactGraph
variable {N : ℕ}

theorem continuous_standardGUE (N : ℕ) :
    Continuous (standardGUE (N:=N) : (GUECoordinates PUnit.{1} N→ℂ)→Matrix (Fin N) (Fin N) ℂ) := by
  unfold standardGUE
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_const.mul ((continuous_apply _).add (continuous_apply _).star)

def standardGUELaw (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (standardGUE N) (iidComplexGaussian (GUECoordinates PUnit.{1} N))

def gueOrbitalLaw (N : ℕ) [NeZero N] : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) ((gueEigenvalueLaw N).prod (unHaar N))

theorem standardGUELaw_probability (N : ℕ) : IsProbabilityMeasure (standardGUELaw N) := by
  unfold standardGUELaw
  infer_instance

theorem gueOrbitalLaw_probability (N : ℕ) [NeZero N] : IsProbabilityMeasure (gueOrbitalLaw N) := by
  haveI := gueEigenvalueLaw_probability N
  unfold gueOrbitalLaw
  infer_instance

/-- Use the native real-linear self-adjoint part of a complex matrix. -/
def hermitianPart (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (selfAdjointPart ℝ A).val

theorem hermitianPart_isHermitian (A : Matrix (Fin N) (Fin N) ℂ) : (hermitianPart A).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (selfAdjointPart ℝ A).property

theorem trace_re_hermitianPart (A H : Matrix (Fin N) (Fin N) ℂ) (hH : H.IsHermitian) :
    (hermitianPart A*H).trace.re=(A*H).trace.re := by
  have he : (Aᴴ*H).trace=star (A*H).trace := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hH.eq,Matrix.trace_mul_comm]
  unfold hermitianPart
  rw [selfAdjointPart_apply_coe,Matrix.star_eq_conjTranspose,Matrix.smul_mul,Matrix.trace_smul,
    Matrix.add_mul,Matrix.trace_add,he,Complex.real_smul,Complex.re_ofReal_mul,Complex.add_re,Complex.star_def,Complex.conj_re]
  norm_num [invOf_eq_inv]
  ring

/-- Real trace pairing separates the full native complex matrix space. -/
def realTracePair (N : ℕ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ where
  toFun H :=
    { toFun := fun A=>(A*H).trace.re
      map_add' := fun A B=>by simp [Matrix.add_mul,Matrix.trace_add,Complex.add_re]
      map_smul' := fun r A=>by simp [Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul] }
  map_add' H K := by
    apply LinearMap.ext
    intro A
    change (A*(H+K)).trace.re=(A*H).trace.re+(A*K).trace.re
    rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  map_smul' r H := by
    apply LinearMap.ext
    intro A
    change (A*(r • H)).trace.re=r*(A*H).trace.re
    rw [Matrix.mul_smul,Matrix.trace_smul,Complex.real_smul,Complex.re_ofReal_mul]

theorem realTracePair_ne_zero (H : Matrix (Fin N) (Fin N) ℂ) (h : H≠0) : realTracePair N H≠0 := by
  intro he
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin N,H i j≠0 := by
    by_contra! hn
    exact h (Matrix.ext hn)
  have hc := congrArg (fun L : Matrix (Fin N) (Fin N) ℂ→ₗ[ℝ]ℝ=>L (Matrix.single j i (star (H i j)))) he
  change (Matrix.single j i (star (H i j))*H).trace.re=0 at hc
  rw [Matrix.trace_single_mul,smul_eq_mul,mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re] at hc
  exact hij (Complex.normSq_eq_zero.mp hc)

theorem continuous_realTracePair (N : ℕ) :
    Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ=>realTracePair N p.1 p.2) := by
  change Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ=>(p.2*p.1).trace.re)
  exact Complex.continuous_re.comp (continuous_snd.mul continuous_fst).matrix_trace

theorem standardGUELaw_character (N : ℕ) (A : Matrix (Fin N) (Fin N) ℂ) :
    (∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂standardGUELaw N)=
      Complex.exp (-(hermitianPart A*hermitianPart A).trace/2) := by
  rw [standardGUELaw,integral_map (continuous_standardGUE N).measurable.aemeasurable (by fun_prop)]
  have he (z : GUECoordinates PUnit.{1} N→ℂ) :
      (A*standardGUE N z).trace.re=(hermitianPart A*standardGUE N z).trace.re :=
    (trace_re_hermitianPart A _ (standardGUE_hermitian N z)).symm
  simp_rw [he]
  exact standardGUE_character _ (hermitianPart_isHermitian A)

/-- The trace character of a Haar-conjugated random diagonal, for
any actual real spectral probability. The test is reduced by the
native Hermitian spectral theorem. -/
theorem spectralOrbitalLaw_character (N : ℕ) [NeZero N] (P : Measure (Fin N→ℝ))
    [IsProbabilityMeasure P] (A : Matrix (Fin N) (Fin N) ℂ) :
    (∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂Measure.map
      (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2) (P.prod (unHaar N)))=
      ∫ x,hcizUN Complex.I (realDiagonal (hermitianPart_isHermitian A).eigenvalues) (realDiagonal x) ∂P := by
  let B := hermitianPart A
  have hB : B.IsHermitian := hermitianPart_isHermitian A
  rw [integral_map (continuous_orbitalDiagonal N).measurable.aemeasurable (by fun_prop)]
  have he (p : (Fin N→ℝ)×UN N) :
      Complex.exp (((A*orbitalDiagonal p.1 p.2).trace.re:ℂ)*Complex.I)=
        Complex.exp (Complex.I*(B*orbitalDiagonal p.1 p.2).trace) := by
    rw [← trace_re_hermitianPart A _ (orbitalDiagonal_hermitian p.1 p.2),mul_comm]
    congr 2
    apply Complex.ext <;> simp [B,orbitalTrace_hermitian_im _ _ hB (orbitalDiagonal_hermitian p.1 p.2)]
  simp_rw [he]
  have hcont : Continuous (fun p : (Fin N→ℝ)×UN N=>Complex.exp (Complex.I*(B*orbitalDiagonal p.1 p.2).trace)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.mul (continuous_orbitalDiagonal N)).matrix_trace)
  have hi : Integrable (fun p : (Fin N→ℝ)×UN N=>Complex.exp (Complex.I*(B*orbitalDiagonal p.1 p.2).trace))
      (P.prod (unHaar N)) :=
    Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun p=>
      le_of_eq (orbitalCharacter_norm B hB p.1 p.2)))
  rw [integral_prod _ hi]
  change (∫ x : Fin N→ℝ,∫ u : UN N,Complex.exp (Complex.I*(B*orbitalDiagonal x u).trace)
    ∂unHaar N ∂P)=_
  have hhciz (x : Fin N→ℝ) :
      (∫ u : UN N,Complex.exp (Complex.I*(B*orbitalDiagonal x u).trace) ∂unHaar N)=
        hcizUN Complex.I B (realDiagonal x) := by
    simp [hcizUN,orbitalDiagonal,Matrix.mul_assoc]
  simp_rw [hhciz,hcizUN_left_spectral Complex.I hB]
  rfl

theorem gueOrbitalLaw_character (N : ℕ) [NeZero N] (A : Matrix (Fin N) (Fin N) ℂ) :
    (∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂gueOrbitalLaw N)=
      Complex.exp (-(hermitianPart A*hermitianPart A).trace/2) := by
  haveI : IsProbabilityMeasure (gueEigenvalueLaw N) := gueEigenvalueLaw_probability N
  rw [gueOrbitalLaw,spectralOrbitalLaw_character N (gueEigenvalueLaw N) A]
  let B := hermitianPart A
  have hB : B.IsHermitian := hermitianPart_isHermitian A
  rw [integral_gueEigenvalueLaw]
  change (spectralNormalizer N:ℂ)⁻¹*orbitalSpectralIntegral N hB.eigenvalues=_
  rw [orbitalSpectralIntegral_eq,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast (spectralNormalizer_pos N).ne'),one_mul]
  congr 2
  rw [← GaussianWick.Wishart.trace_pow_eigenvalues N 2 B hB,pow_two]

set_option maxHeartbeats 800000 in
/-- Equality of all real trace characteristics determines the actual
finite matrix probability measures. -/
theorem matrixLaw_ext_character (N : ℕ) (P Q : Measure (Matrix (Fin N) (Fin N) ℂ))
    [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      (∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂P)=
        ∫ H,Complex.exp (((A*H).trace.re:ℂ)*Complex.I) ∂Q) : P=Q := by
  let V := Fin N→Fin N→ℂ
  let e := Matrix.ofMeasurableEquiv (Fin N) (Fin N) ℂ
  let P' : Measure V := Measure.map e.symm P
  let Q' : Measure V := Measure.map e.symm Q
  haveI : IsFiniteMeasure P' := by dsimp [P']; infer_instance
  haveI : IsFiniteMeasure Q' := by dsimp [Q']; infer_instance
  let L : (Fin N→Fin N→ℂ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ := realTracePair N
  have hL : Continuous (fun p : (Fin N→Fin N→ℂ) × Matrix (Fin N) (Fin N) ℂ=>L p.1 p.2) :=
    continuous_realTracePair N
  have hn : ∀ v ≠ 0,L v ≠ 0 := realTracePair_ne_zero (N:=N)
  have he : P'=Q' := by
    apply MeasureTheory.ext_of_integral_char_eq (L:=L) Real.continuous_probChar Real.probChar_ne_one hn hL
    intro w
    dsimp only [P',Q']
    rw [integral_map_equiv,integral_map_equiv]
    change (∫ H,Complex.exp (((w*H).trace.re:ℂ)*Complex.I) ∂P)=
      ∫ H,Complex.exp (((w*H).trace.re:ℂ)*Complex.I) ∂Q
    exact h w
  have hm := congrArg (Measure.map e) he
  simp only [P',Q',Measure.map_map e.measurable e.symm.measurable,MeasurableEquiv.self_comp_symm,
    Measure.map_id] at hm
  exact hm

/-- Equality of the full actual matrix laws; hence the Gaussian
Vandermonde-square law is the unordered eigenvalue distribution. -/
theorem standardGUE_orbital_law (N : ℕ) [NeZero N] :
    standardGUELaw N=gueOrbitalLaw N := by
  haveI := standardGUELaw_probability N
  haveI := gueOrbitalLaw_probability N
  apply matrixLaw_ext_character N
  intro A
  rw [standardGUELaw_character,gueOrbitalLaw_character]

/-- The actual unordered spectrum of each native unitary orbit is the
diagonal tuple, including repetitions and multiplicities. -/
theorem orbitalDiagonal_charpoly (x : Fin N→ℝ) (u : UN N) :
    (orbitalDiagonal x u).charpoly=∏ i, (Polynomial.X-Polynomial.C (x i:ℂ)) := by
  unfold orbitalDiagonal
  rw [Matrix.charpoly_mul_comm,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,Matrix.UnitaryGroup.star_mul_self,one_mul,
    realDiagonal,Matrix.charpoly_diagonal]

def gueMatrixLaw (N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  Measure.map (fun z : GUECoordinates PUnit.{1} N→ℂ=>gueMatrix N z PUnit.unit)
    (iidComplexGaussian (GUECoordinates PUnit.{1} N))

/-- The canonical variance-1/N GUE matrix law equals the native Haar
unitary orbit of the standard spectral density scaled by 1/sqrt(N). -/
theorem gueMatrix_orbital_law (N : ℕ) [NeZero N] :
    gueMatrixLaw N=Measure.map (fun p : (Fin N→ℝ)×UN N=>(Real.sqrt N:ℂ)⁻¹ • orbitalDiagonal p.1 p.2)
      ((gueEigenvalueLaw N).prod (unHaar N)) := by
  let scale : Matrix (Fin N) (Fin N) ℂ→Matrix (Fin N) (Fin N) ℂ := fun H=>(Real.sqrt N:ℂ)⁻¹ • H
  have hs : Measurable scale := by
    unfold scale
    apply Continuous.measurable
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  have he : (fun z : GUECoordinates PUnit.{1} N→ℂ=>gueMatrix N z PUnit.unit)=scale∘standardGUE N := by
    funext z
    simp only [Function.comp_apply,scale,standardGUE_eq,smul_smul]
    rw [inv_mul_cancel₀ (by exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)).ne'),one_smul]
  rw [gueMatrixLaw,he,← Measure.map_map hs (continuous_standardGUE N).measurable]
  change Measure.map scale (standardGUELaw N)=_
  rw [standardGUE_orbital_law,gueOrbitalLaw,Measure.map_map hs (continuous_orbitalDiagonal N).measurable]
  rfl

/-- The complete unordered spectrum, encoded by evaluating the native
characteristic polynomial at N+1 distinct fixed scalars. -/
def spectralValues (A : Matrix (Fin N) (Fin N) ℂ) : Fin (N+1)→ℂ :=
  fun i=>(Matrix.scalar _ (i.val:ℂ)-A).det

def eigenvalueValues (x : Fin N→ℝ) : Fin (N+1)→ℂ :=
  fun i=>∏ j : Fin N,((i.val:ℂ)-(x j:ℂ))

theorem continuous_spectralValues (N : ℕ) :
    Continuous (spectralValues : Matrix (Fin N) (Fin N) ℂ→Fin (N+1)→ℂ) := by
  apply continuous_pi
  intro i
  exact (continuous_const.sub continuous_id).matrix_det

theorem continuous_eigenvalueValues (N : ℕ) :
    Continuous (eigenvalueValues : (Fin N→ℝ)→Fin (N+1)→ℂ) := by
  unfold eigenvalueValues
  fun_prop

/-- Equality of the finite spectral encodings is equality of
characteristic polynomials and therefore of eigenvalue multisets. -/
theorem spectralValues_charpoly_iff (A B : Matrix (Fin N) (Fin N) ℂ) :
    spectralValues A=spectralValues B ↔ A.charpoly=B.charpoly := by
  constructor
  · intro h
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq A.charpoly B.charpoly
      (f:=fun i : Fin (N+1)=>(i.val:ℂ))
    · intro i j hij
      exact Fin.ext (Nat.cast_injective hij)
    · intro i
      simpa only [Matrix.eval_charpoly,spectralValues] using congrFun h i
    · simp
  · intro h
    funext i
    simpa only [Matrix.eval_charpoly,spectralValues] using congrArg (fun p=>Polynomial.eval (i.val:ℂ) p) h

theorem orbitalDiagonal_spectralValues (x : Fin N→ℝ) (u : UN N) :
    spectralValues (orbitalDiagonal x u)=eigenvalueValues x := by
  funext i
  rw [spectralValues,← Matrix.eval_charpoly,orbitalDiagonal_charpoly]
  simp [eigenvalueValues,Polynomial.eval_prod]

/-- The exact joint unordered eigenvalue probability (including
multiplicities), in a faithful continuous encoding. -/
theorem standardGUELaw_spectral_law (N : ℕ) [NeZero N] :
    Measure.map spectralValues (standardGUELaw N)=
      Measure.map eigenvalueValues (gueEigenvalueLaw N) := by
  rw [standardGUE_orbital_law,gueOrbitalLaw,
    Measure.map_map (continuous_spectralValues N).measurable (continuous_orbitalDiagonal N).measurable]
  have he : spectralValues ∘ (fun p : (Fin N→ℝ)×UN N=>orbitalDiagonal p.1 p.2)=
      eigenvalueValues ∘ Prod.fst := funext fun p=>orbitalDiagonal_spectralValues p.1 p.2
  rw [he,← Measure.map_map (continuous_eigenvalueValues N).measurable measurable_fst,
    Measure.map_fst_prod,measure_univ,one_smul]

end TruthMines.Core.Probability.GaussianSpectral
