-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticRationalClassParam4

/-! # The genuine global orbital term equals the rescaled Yun value -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial NumberField
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- The genuine rational representative's real orbital density depends
on exactly its frozen integer coefficients. -/
theorem quarticArchOrbital_atPolynomial4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (a : Fin 3→ℤ) (c : ℤ)
    (hγ : γ.val.charpoly=(steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ))
    (f : RealGL4→ℂ) :
    archOrbitalIntegral4 γ f=realOrbitalAtCoeff4 f (fun i => (a i:ℝ)) (c:ℝ) := by
  unfold archOrbitalIntegral4
  rw [hγ,map_steinbergCharPoly4,steinbergCharPoly4_eq]
  dsimp only
  congr 1
  · funext i
    fin_cases i <;> simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] <;> norm_num
  · norm_num [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]

/-- Actual class-volume times finite orbital weights equals the true
normalized real density times the entire reduced ideal series at one. -/
theorem quarticParamClassValue4 (p : ℕ) (hp : p.Prime) (k : ℕ)
    (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) (t : QuarticIntegralParam4 p k)
    (L : ℂ→ℂ) (hL : Continuous L)
    (hEq : ∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ =>
      (quarticReducedCoeffZ t.2.val (t.1.val*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ)^s) (L s)) :
    regularEllipticClassTerm4 p hp k f (quarticParamClass4 p k hp t) =
      archNormalizedOrbital4 f (t.1.val:ℝ) (rescaleQuarticCoeff4 p k (fun i => (t.2.val i:ℝ)))*L 1 := by
  let a := t.2.val
  let ε := t.1.val
  let c := ε*(p:ℤ)^k
  let P := steinbergCharPoly 4 a c
  let E₀ := monogenicRationalAlgebra4 P
  let : Fact (Irreducible (P.map (algebraMap ℤ ℚ))) := ⟨t.2.property⟩
  let : NumberField E₀ := monogenicRationalNumberField4 P
  let γ := quarticParamRepresentative4 p k hp t
  have hg : IsRegularEllipticGL4Q γ := quarticParamRepresentative4_elliptic p k hp t
  have hγ : γ.val.charpoly=P.map (algebraMap ℤ ℚ) := quarticParamRepresentative4_charpoly p k hp t
  have hε : ε=1∨ε= -1 := by
    rcases Finset.mem_insert.mp (show ε∈({1,-1}:Finset ℤ) from t.1.property) with h|h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.mp h)
  have hc : c≠0 := mul_ne_zero (by rcases hε with h|h <;> rw [h] <;> norm_num)
    (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  have hd : γ.val.det=(ε:ℚ)*(p:ℚ)^k := by
    change (quarticRationalCompanion4 a c hc).val.det=_
    rw [quarticRationalCompanion4_det]
    simp [c]
  have hord := rationalDetOrdersFromShell4 γ p hp k ε hε hd
  let I := globalYunIndex4 P (quarticMonic4 a c)
  let C₁ := globalYunConductorCorrection4 P (quarticMonic4 a c) 1
  have hres : L 1=C₁*(dedekindZeta_residue E₀:ℂ) := quarticYunValueAtOne4 a c L hL hEq
  have hvol := quarticCentralizerVolume4 P γ hγ
  have hfin := globalFiniteOrbitalFactor4 P (quarticMonic4 a c) γ hγ p hp k hord
  have harch := quarticArchOrbital_atPolynomial4 γ a c hγ f
  have hD := quarticFieldDiscriminant4_ne_zero a c
  have hsqrt : Real.sqrt |quarticDiscPoly (fun i => (a i:ℝ)) (c:ℝ)| =
      (I:ℝ)*Real.sqrt |(NumberField.discr E₀:ℝ)| := by
    rw [quarticFieldDiscriminant4_real,abs_mul,abs_of_nonneg (sq_nonneg _),
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]
  let r := (p:ℝ)^(-(k:ℝ)/4)
  have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hdetScale : r^4*(c:ℝ)=(ε:ℝ) := by
    change r^4*((ε*(p:ℤ)^k:ℤ):ℝ)=_
    push_cast
    exact quarticRootDilation4_det p k hp (ε:ℝ)
  have hscale : archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a i:ℝ))) =
      (r^6:ℝ) • archNormalizedOrbital4 f (c:ℝ) (fun i => (a i:ℝ)) := by
    rw [rescaleQuarticCoeff4_eq_dilation p k hp,←hdetScale]
    exact normalizedOrbital_dilate4 f hf r hr (fun i => (a i:ℝ)) (c:ℝ) (by exact_mod_cast hc) hD
  change regularEllipticClassTerm4 p hp k f (quarticParamClass4 p k hp t)=
    archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a i:ℝ)))*L 1
  rw [regularEllipticClassTerm4_eq_rep p hp k f _ γ rfl hg,hvol,harch,hfin,hscale,hres,
    archNormalizedOrbital4,ite_eq_left hD,hsqrt,quarticShellWeight4_dilation,Complex.real_smul]
  push_cast
  ring

end TruthMines.Results.GL4BeyondEndoscopy
